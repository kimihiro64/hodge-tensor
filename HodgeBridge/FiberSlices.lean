/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocalRetraction

/-!
# Contributions of local slices in a product overlap
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (B S : TopCat.{0})

abbrev sliceProduct := TopCat.of (Prod B S)

def baseMap : Quiver.Hom (sliceProduct B S) B :=
  TopCat.ofHom (ContinuousMap.mk Prod.fst continuous_fst)

def normalMap : Quiver.Hom (sliceProduct B S) S :=
  TopCat.ofHom (ContinuousMap.mk Prod.snd continuous_snd)

def sliceAtPoint (b : B) : Quiver.Hom S (sliceProduct B S) :=
  TopCat.ofHom (ContinuousMap.mk (fun s => (b, s)) (continuous_const.prodMk continuous_id))

def retractAt (s : S) : Quiver.Hom (sliceProduct B S) (sliceProduct B S) :=
  TopCat.ofHom (ContinuousMap.mk (fun t => (t.1, s)) (continuous_fst.prodMk continuous_const))

private def slab (P : Opens B) : Opens (sliceProduct B S) :=
  Opens.mk (Set.preimage Prod.fst (P : Set B)) (P.isOpen.preimage continuous_fst)

private theorem slab_sat (P : Opens B) (s : S) :
    saturated (retractAt B S s) (slab B S P) := fun _ => Iff.rfl

private abbrev carrier (P : Opens B) :=
  (Opens.toTopCat (sliceProduct B S)).obj (slab B S P)

private def vertical (P : Opens B) : Quiver.Hom (carrier B S P) S :=
  TopCat.ofHom (ContinuousMap.mk (fun z => z.val.2) (continuous_snd.comp continuous_subtype_val))

private def insertAt (P : Opens B) (b : P) : Quiver.Hom S (carrier B S P) :=
  TopCat.ofHom (ContinuousMap.mk (fun t => Subtype.mk (b.val, t) b.property)
    ((continuous_const.prodMk continuous_id).subtype_mk _))

set_option maxHeartbeats 1100000 in
private theorem slab_generated (P : Opens B) [ContractibleSpace P] :
    Exists fun b : P => forall (n : Nat) (x : OpenGroup n (slab B S P)),
      homologyMap Rat n (insertAt B S P b) (homologyMap Rat n (vertical B S P) x) = x := by
  refine Exists.elim (id_nullhomotopic P) fun b hb => Exists.intro b ?_
  let H := hb.some
  let T := carrier B S P
  let v := vertical B S P
  let j := insertAt B S P b
  let u : T -> P := fun z => Subtype.mk z.val.1 z.property
  have cu : Continuous u := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let h : Prod unitInterval T -> P := fun z => H (z.1, u z.2)
  have ch : Continuous h := H.continuous.comp (continuous_fst.prodMk (cu.comp continuous_snd))
  let g : Prod unitInterval T -> T :=
    fun z => Subtype.mk ((h z).val, v z.2) (h z).property
  have cg : Continuous g :=
    ((continuous_subtype_val.comp ch).prodMk
      (v.hom.continuous.comp continuous_snd)).subtype_mk _
  have ht : Nonempty (TopCat.Homotopy (CategoryStruct.id T) (CategoryStruct.comp v j)) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk g cg) ?_ ?_)
    next =>
      intro z
      apply Subtype.ext
      apply Prod.ext
      next => exact congrArg Subtype.val (H.map_zero_left (u z))
      next => rfl
    next =>
      intro z
      apply Subtype.ext
      apply Prod.ext
      next => exact congrArg Subtype.val (H.map_one_left (u z))
      next => rfl
  intro n x
  have eq : homologyMap Rat n (CategoryStruct.id T) =
      homologyMap Rat n (CategoryStruct.comp v j) :=
    congrArg ModuleCat.Hom.hom
      (ht.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)
  rw [homologyMap_id, homologyMap_comp] at eq
  exact DFunLike.congr_fun eq.symm x

/-- A basis of contractible opens downstairs gives arbitrarily small
saturated neighborhoods of the whole vertical slice. -/
private theorem choose_slab (basis : hasPatchBasis B) (s : S)
    (R : Opens (sliceProduct B S)) (hr : saturated (retractAt B S s) R)
    (t : sliceProduct B S) (ht : Membership.mem R t) :
    Exists fun P : Opens B =>
      ContractibleSpace P /\ slab B S P <= R /\ Membership.mem (slab B S P) t := by
  let i : B -> Prod B S := fun b => (b, s)
  have ci : Continuous i := continuous_id.prodMk continuous_const
  let W : Opens B := Opens.mk (Set.preimage i (R : Set (sliceProduct B S))) (R.isOpen.preimage ci)
  refine Exists.elim (basis t.1 W ((hr t).mpr ht)) fun P hp =>
    Exists.intro P (And.intro hp.2.1 (And.intro ?_ hp.1))
  exact fun z hz => (hr z).mp (hp.2.2 hz)

local macro "degreeZeroAug" : term =>
  return Lean.mkIdent (Lean.Name.str `TopCat "singularHomology\u2080\u03b5")

theorem retract_fixed (basis : hasPatchBasis B) [PathConnectedSpace S] (s : S)
    (k : Nat) (van : forall n, 0 < n -> n < k -> Subsingleton (Homology Rat S n)) :
    fixedLocally (retractAt B S s) k := by
  intro R hr t ht
  refine Exists.elim (choose_slab B S basis s R hr t ht) fun P hp =>
    Exists.intro (slab B S P) (And.intro hp.2.1 (And.intro hp.2.2
      (Exists.intro (slab_sat B S P s) ?_)))
  have ct : ContractibleSpace P := hp.1
  refine Exists.elim (slab_generated B S P) fun b hb => ?_
  intro n hn x
  let v := vertical B S P
  let f := onPatch (slab_sat B S P s)
  have eq : homologyMap Rat n v (homologyMap Rat n f x) = homologyMap Rat n v x := by
    by_cases z : n = 0
    next =>
      subst n
      have inj : Function.Injective (totalH S) :=
        (ModuleCat.mono_iff_injective (degreeZeroAug S (ModuleCat.of Rat Rat))).mp
          (by infer_instance)
      apply inj
      rw [total_natural, total_natural, total_natural]
    next => exact (van n (Nat.pos_of_ne_zero z) hn).elim _ _
  exact (hb n _).symm.trans
    ((congrArg (homologyMap Rat n (insertAt B S P b)) eq).trans (hb n x))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4500 in
/-- At the threshold a functional vanishing on the horizontal slice
and on each individual vertical slice vanishes on the whole product. -/
theorem test_slices (basis : hasPatchBasis B) [PathConnectedSpace S] (s : S)
    (k : Nat) (van : forall n, 0 < n -> n < k -> Subsingleton (Homology Rat S n))
    {D : Type} [AddCommGroup D] [Module Rat D]
    (F : LinearMap (RingHom.id Rat) (Homology Rat (sliceProduct B S) k) D)
    (bottom : forall y, F (homologyMap Rat k (retractAt B S s) y) = 0)
    (side : forall b y, F (homologyMap Rat k (sliceAtPoint B S b) y) = 0)
    (x : Homology Rat (sliceProduct B S) k) : F x = 0 := by
  let Y := sliceProduct B S
  let R : Opens Y := Top.top
  let T := (Opens.toTopCat Y).obj R
  let j : Quiver.Hom T Y := TopCat.ofHom (ContinuousMap.mk Subtype.val continuous_subtype_val)
  let u : Quiver.Hom Y T := TopCat.ofHom (ContinuousMap.mk (fun t => Subtype.mk t trivial)
    (continuous_id.subtype_mk _))
  let r := retractAt B S s
  have hr : saturated r R := fun _ => Iff.rfl
  let L := F.comp (homologyMap Rat k j)
  have back : L (homologyMap Rat k u x) = F x := by
    have eq : CategoryStruct.comp u j = CategoryStruct.id Y := rfl
    have act := homologyMap_comp Rat k u j
    rw [eq, homologyMap_id] at act
    exact congrArg F (DFunLike.congr_fun act.symm x)
  rw [<- back]
  refine assemble_zero hr k L ?_ ?_ ?_ _
  next =>
    intro y
    have eq : CategoryStruct.comp (onPatch hr) j = CategoryStruct.comp j r := rfl
    have act := congrArg (homologyMap Rat k) eq
    rw [homologyMap_comp, homologyMap_comp] at act
    exact (congrArg F (DFunLike.congr_fun act y)).trans (bottom _)
  next =>
    intro n hn W _ hw
    exact fixedLocally.everywhere k (retract_fixed B S basis s k van) (fun _ => rfl)
      n (by omega) W hw
  next =>
    intro t ht
    refine Exists.elim (choose_slab B S basis s R hr t ht) fun P hp =>
      Exists.intro (slab B S P) (Exists.intro hp.2.1
        (And.intro (slab_sat B S P s) (And.intro hp.2.2 ?_)))
    have ct : ContractibleSpace P := hp.1
    refine Exists.elim (slab_generated B S P) fun b hb => ?_
    intro y
    let i := (Opens.toTopCat Y).map (homOfLE hp.2.1)
    let v := insertAt B S P b
    have eq : CategoryStruct.comp v (CategoryStruct.comp i j) = sliceAtPoint B S b.val := rfl
    have comp := homologyMap_comp Rat k v (CategoryStruct.comp i j)
    rw [eq, homologyMap_comp] at comp
    rw [<- hb k y]
    exact (congrArg F (DFunLike.congr_fun comp.symm (homologyMap Rat k (vertical B S P) y))).trans
      (side _ _)

end
end LegendreTensor.Hodge
