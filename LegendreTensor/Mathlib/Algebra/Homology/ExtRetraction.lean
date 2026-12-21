/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Homology.PointExt

/-!
# Extensions on a sum of copies

An extension commuting with the matrix units is determined by any
diagonal block. The sum of the blocks detects it up to torsion.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
universe u v w
namespace CategoryTheory.Abelian.Ext

local macro "extOf" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080")
local macro "ofComp" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_comp_mk\u2080")
local macro "ofTotal" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_sum")
local macro "ofIdComp" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_id_comp")

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}

local macro "compOfId" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "comp_mk\u2080_id")
local macro "ofZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_zero")

variable {I : Type*} (i : I -> Quiver.Hom X Y) (p : I -> Quiver.Hom Y X)
  (split : forall j, CategoryStruct.comp (i j) (p j) = CategoryStruct.id X)
  (off : forall j k, Not (j = k) -> CategoryStruct.comp (i j) (p k) = 0)
  {n : Nat}

/-- Restrict to one diagonal block in the Yoneda category. -/
def corner (j : I) (a : Ext.{w} Y Y n) : Ext.{w} X X n :=
  ((extOf (i j)).comp a (zero_add n)).comp (extOf (p j)) (add_zero n)

/-- Commutation with the endomorphisms from the j-th to the k-th copy. -/
def CommutesWithCopies (a : Ext.{w} Y Y n) : Prop :=
  forall j k, (extOf (CategoryStruct.comp (p j) (i k))).comp a (zero_add n) =
    a.comp (extOf (CategoryStruct.comp (p j) (i k))) (add_zero n)

include split in
private theorem row_corner (a : Ext.{w} Y Y n) (ha : CommutesWithCopies i p a)
    (j k : I) :
    (extOf (i k)).comp a (zero_add n) =
      (corner i p j a).comp (extOf (i k)) (add_zero n) := by
  unfold corner
  rw [comp_assoc_of_third_deg_zero, ofComp,
    comp_assoc_of_third_deg_zero (extOf (i j)) a, <- ha j k,
    <- comp_assoc_of_second_deg_zero, ofComp, <- Category.assoc, split, Category.id_comp]

include split in
theorem corner_eq (a : Ext.{w} Y Y n) (ha : CommutesWithCopies i p a) (j k : I) :
    corner i p k a = corner i p j a := by
  change ((extOf (i k)).comp a (zero_add n)).comp _ _ = _
  rw [row_corner i p split a ha j k, comp_assoc_of_third_deg_zero, ofComp,
    split, compOfId]

variable [Fintype I]
  (total : Finset.sum Finset.univ (fun j => CategoryStruct.comp (p j) (i j)) =
    CategoryStruct.id Y)

/-- Replicate a single extension in all summands. -/
def repeatBlocks (b : Ext.{w} X X n) : Ext.{w} Y Y n :=
  Finset.sum Finset.univ (fun j =>
    ((extOf (p j)).comp b (zero_add n)).comp (extOf (i j)) (add_zero n))

include split total in
theorem repeat_corner (a : Ext.{w} Y Y n) (ha : CommutesWithCopies i p a) (j : I) :
    repeatBlocks i p (corner i p j a) = a := by
  unfold repeatBlocks
  have h (k : I) :
      ((extOf (p k)).comp (corner i p j a) (zero_add n)).comp (extOf (i k)) (add_zero n) =
        (extOf (CategoryStruct.comp (p k) (i k))).comp a (zero_add n) := by
    rw [comp_assoc_of_third_deg_zero, <- row_corner i p split a ha j k,
      <- comp_assoc_of_second_deg_zero, ofComp]
  simp only [h, <- sum_comp, <- ofTotal, total, ofIdComp]

include split off in
private theorem repeat_row (b : Ext.{w} X X n) (j : I) :
    (extOf (i j)).comp (repeatBlocks i p b) (zero_add n) =
      b.comp (extOf (i j)) (add_zero n) := by
  unfold repeatBlocks
  rw [comp_sum, Finset.sum_eq_single j]
  next =>
    rw [<- comp_assoc_of_third_deg_zero, <- comp_assoc_of_second_deg_zero,
      ofComp, split, ofIdComp]
  next =>
    intro k _ h
    rw [<- comp_assoc_of_third_deg_zero, <- comp_assoc_of_second_deg_zero,
      ofComp, off j k (Ne.symm h), ofZero, zero_comp, zero_comp]
  next => simp

include split off in
theorem corner_repeat (b : Ext.{w} X X n) (j : I) :
    corner i p j (repeatBlocks i p b) = b := by
  unfold corner
  rw [repeat_row i p split off, comp_assoc_of_third_deg_zero, ofComp, split, compOfId]

include split off in
private theorem repeat_column (b : Ext.{w} X X n) (j : I) :
    (repeatBlocks i p b).comp (extOf (p j)) (add_zero n) =
      (extOf (p j)).comp b (zero_add n) := by
  unfold repeatBlocks
  rw [sum_comp, Finset.sum_eq_single j]
  next =>
    rw [comp_assoc_of_third_deg_zero, ofComp, split, compOfId]
  next =>
    intro k _ h
    rw [comp_assoc_of_third_deg_zero, ofComp, off k j h, ofZero, comp_zero]
  next => simp

include split off in
theorem repeat_commutes (b : Ext.{w} X X n) :
    CommutesWithCopies i p (repeatBlocks i p b) := by
  intro j k
  rw [<- ofComp, comp_assoc_of_second_deg_zero, repeat_row i p split off,
    <- comp_assoc_of_third_deg_zero (repeatBlocks i p b), repeat_column i p split off,
    comp_assoc_of_third_deg_zero]

include split in
theorem sum_corner (a : Ext.{w} Y Y n) (ha : CommutesWithCopies i p a) (j : I) :
    Finset.sum Finset.univ (fun k => corner i p k a) =
      HSMul.hSMul (Fintype.card I) (corner i p j a) := by
  have e : (fun k => corner i p k a) = (fun _ : I => corner i p j a) :=
    funext (corner_eq i p split a ha j)
  rw [e, Finset.sum_const, Finset.card_univ]

include split total in
/-- The sum of the diagonal blocks vanishes exactly on classes
annihilated by the number of copies. -/
theorem sum_corner_zero_iff (a : Ext.{w} Y Y n) (ha : CommutesWithCopies i p a) (j : I) :
    Finset.sum Finset.univ (fun k => corner i p k a) = 0 <->
      HSMul.hSMul (Fintype.card I) a = 0 := by
  rw [sum_corner i p split a ha j]
  constructor
  next =>
    intro h
    let f : AddMonoidHom (Ext.{w} X X n) (Ext.{w} Y Y n) :=
      { toFun := repeatBlocks i p
        map_zero' := by simp only [repeatBlocks, comp_zero, zero_comp, Finset.sum_const_zero]
        map_add' := fun b c => by
          simp only [repeatBlocks, comp_add, add_comp, Finset.sum_add_distrib] }
    have h0 := congrArg f h
    rw [map_nsmul, map_zero, show f (corner i p j a) = a from
      repeat_corner i p split total a ha j] at h0
    exact h0
  next =>
    intro h
    let f : AddMonoidHom (Ext.{w} Y Y n) (Ext.{w} X X n) :=
      { toFun := corner i p j
        map_zero' := by rw [corner, comp_zero, zero_comp]
        map_add' := fun b c => by rw [corner, comp_add, add_comp]; rfl }
    have h0 := congrArg f h
    rw [map_nsmul, map_zero] at h0
    exact h0

variable (R : Type*) [CommRing R] [Linear R C]

omit [Fintype I] in
/-- The submodule of extensions commuting with every matrix unit. -/
def copyClasses (n : Nat) : Submodule R (Ext.{w} Y Y n) where
  carrier := {a | CommutesWithCopies i p a}
  zero_mem' := by
    intro j k
    rw [comp_zero, zero_comp]
  add_mem' := by
    intro a b ha hb j k
    rw [comp_add, add_comp, ha j k, hb j k]
  smul_mem' := by
    intro r a ha j k
    rw [comp_smul, smul_comp, ha j k]

/-- Diagonal restriction on the classes that commute with the matrix units. -/
def cornerMap (n : Nat) (j : I) :
    LinearMap (RingHom.id R) (copyClasses.{u, v, w} i p R n) (Ext.{w} X X n) where
  toFun a := corner i p j a.val
  map_add' := by
    intro a b
    change corner i p j (a.val + b.val) = _
    rw [corner, comp_add, add_comp]
    rfl
  map_smul' := by
    intro r a
    change corner i p j (HSMul.hSMul r a.val) = _
    rw [corner, comp_smul, smul_comp]
    rfl

include split total off in
/-- A single diagonal block parametrizes exactly all commuting classes. -/
theorem cornerMap_bijective (n : Nat) (j : I) :
    Function.Bijective (cornerMap.{u, v, w} i p R n j) := by
  constructor
  next =>
    intro a b h
    change corner i p j a.val = corner i p j b.val at h
    apply Subtype.ext
    exact (repeat_corner i p split total a.val a.property j).symm.trans
      ((congrArg (repeatBlocks i p) h).trans (repeat_corner i p split total b.val b.property j))
  next =>
    intro b
    exact Exists.intro (Subtype.mk (repeatBlocks i p b) (repeat_commutes i p split off b))
      (corner_repeat i p split off b j)

end CategoryTheory.Abelian.Ext

namespace ModuleCat

open Polynomial
attribute [local instance] planeQuotient

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (m : Nat)

/-- Include one copy into the given power. -/
def copyIn (j : Fin m) :
    Quiver.Hom (of R (Fin 1 -> M)) (of R (Fin m -> M)) :=
  ofHom ((LinearMap.single R (fun _ : Fin m => M) j).comp (LinearMap.proj 0))

/-- Project to one copy, modelled as a power of exponent one. -/
def copyOut (j : Fin m) :
    Quiver.Hom (of R (Fin m -> M)) (of R (Fin 1 -> M)) :=
  ofHom (LinearMap.pi (fun _ => LinearMap.proj j))

private theorem copy_split (j : Fin m) :
    CategoryStruct.comp (copyIn R M m j) (copyOut R M m j) =
      CategoryStruct.id (of R (Fin 1 -> M)) := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  funext a
  change (Pi.single j (v 0) : Fin m -> M) j = v a
  rw [Pi.single_eq_same, Subsingleton.elim a 0]

private theorem copy_off (j k : Fin m) (h : Not (j = k)) :
    CategoryStruct.comp (copyIn R M m j) (copyOut R M m k) = 0 := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  funext a
  change (Pi.single j (v 0) : Fin m -> M) k = 0
  exact Pi.single_eq_of_ne (Ne.symm h) _

private theorem copy_total :
    Finset.sum Finset.univ
      (fun j => CategoryStruct.comp (copyOut R M m j) (copyIn R M m j)) =
        CategoryStruct.id (of R (Fin m -> M)) := by
  apply hom_ext
  rw [hom_sum]
  apply LinearMap.ext
  intro v
  rw [LinearMap.sum_apply]
  change Finset.sum Finset.univ (fun j => (Pi.single j (v j) : Fin m -> M)) = v
  funext a
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

private theorem scalar_torsion (K : Type u) [Field K] [Algebra K R]
    (a : M) : HSMul.hSMul m a = 0 <-> (m : K) = 0 \/ a = 0 := by
  let f := (RestrictScalars.addEquiv K R M).symm
  rw [<- map_eq_zero_iff f f.injective, map_nsmul, <- Nat.cast_smul_eq_nsmul K,
    smul_eq_zero, map_eq_zero_iff f f.injective]

/-- In the split power the sum detects every commuting class if the
multiplicity is nonzero in the field. Otherwise the sum always vanishes. -/
theorem copyTrace_zero_iff (K : Type u) [Field K] [Algebra K R] (hm : 0 < m)
    {n : Nat} (a : Ext.{u} (of R (Fin m -> M)) (of R (Fin m -> M)) n)
    (ha : Ext.CommutesWithCopies (copyIn R M m) (copyOut R M m) a) :
    Finset.sum Finset.univ
      (fun j => Ext.corner (copyIn R M m) (copyOut R M m) j a) = 0 <->
        (m : K) = 0 \/ a = 0 := by
  rw [Ext.sum_corner_zero_iff _ _ (copy_split R M m) (copy_total R M m) a ha (Fin.mk 0 hm),
    Fintype.card_fin]
  exact scalar_torsion R _ m K a

private theorem scalar_id_zero {S : Type u} [CommRing S] [Algebra R S]
    (hm : 0 < m) (r : R) :
    HSMul.hSMul r (LinearMap.id : Module.End R (Fin m -> S)) = 0 <->
      algebraMap R S r = 0 := by
  constructor
  next =>
    intro h
    have e := congrFun (DFunLike.congr_fun h (fun _ => (1 : S))) (Fin.mk 0 hm)
    change HSMul.hSMul r (1 : S) = 0 at e
    rwa [Algebra.smul_def, mul_one] at e
  next =>
    intro h
    apply LinearMap.ext
    intro v
    funext j
    change HSMul.hSMul r (v j) = 0
    rw [Algebra.smul_def, h, zero_mul]

/-- For the regular-pair generator, the diagonal sum on scalar multiples
has precisely the quotient kernel unless the multiplicity vanishes. -/
theorem regularPair_copy_trace {S : Type u} [CommRing S] [Algebra R S]
    (K : Type u) [Field K] [Algebra K R] (hm : 0 < m)
    (x y : R) (inj : Function.Injective (fun v : R => x * v))
    (divide : forall v w : R, y * v = x * w -> Dvd.dvd x v)
    (h : Function.Exact (pairRow R x y) (Algebra.linearMap R S))
    (onto : Function.Surjective (algebraMap R S)) :
    Exists fun e : Ext.{u} (of R (Fin m -> S)) (of R (Fin m -> S)) 2 =>
      Function.Bijective (extTwoAction (N := Fin m -> S) e) /\
      forall r : R, Ext.CommutesWithCopies (copyIn R S m) (copyOut R S m) (HSMul.hSMul r e) /\
        (Finset.sum Finset.univ
          (fun j => Ext.corner (copyIn R S m) (copyOut R S m) j (HSMul.hSMul r e)) = 0 <->
          (m : K) = 0 \/ algebraMap R S r = 0) := by
  refine Exists.elim (regularPairCopies x y (Fin m) inj divide h onto) (fun e he => ?_)
  have central : Ext.CommutesWithCopies (copyIn R S m) (copyOut R S m) e := by
    intro j k
    let f := CategoryStruct.comp (copyOut R S m j) (copyIn R S m k)
    have c := he.1 f.hom
    rw [extTwoAction_apply] at c
    exact c
  have unital : extTwoAction e (LinearMap.id : Module.End R (Fin m -> S)) = e := by
    rw [extTwoAction_apply]
    simp
  refine Exists.intro e (And.intro he.2 ?_)
  intro r
  have comm : Ext.CommutesWithCopies (copyIn R S m) (copyOut R S m) (HSMul.hSMul r e) :=
    (Ext.copyClasses (copyIn R S m) (copyOut R S m) R 2).smul_mem r central
  refine And.intro comm ?_
  have zero : HSMul.hSMul r e = 0 <-> algebraMap R S r = 0 := by
    rw [<- scalar_id_zero R m hm r, <- map_eq_zero_iff (extTwoAction e) he.2.1,
      map_smul, unital]
  rw [copyTrace_zero_iff R S m K hm _ comm, zero]

private theorem restrict_rank {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (K : Type u) [Field K] [Algebra K R]
    (f : LinearMap (RingHom.id R) A B) (hf : Function.Bijective f) :
    Module.finrank K (RestrictScalars K R A) =
      Module.finrank K (RestrictScalars K R B) := by
  let a := RestrictScalars.addEquiv K R A
  let b := RestrictScalars.addEquiv K R B
  let e := LinearEquiv.ofBijective f hf
  apply LinearEquiv.finrank_eq
  refine
    { toAddEquiv := (a.trans e.toAddEquiv).trans b.symm
      map_smul' := ?_ }
  intro c v
  change b.symm (e (a (HSMul.hSMul c v))) = HSMul.hSMul c (b.symm (e (a v)))
  rw [RestrictScalars.smul_def, RestrictScalars.smul_def]
  change b.symm (e (HSMul.hSMul (algebraMap K R c) (a v))) =
    b.symm (HSMul.hSMul (algebraMap K R c) (e (a v)))
  rw [map_smul]

variable (K : Type u) [Field K] (k : Nat)

theorem pointCopy_finrank (hm : 0 < m) :
    Module.finrank K (RestrictScalars K (Polynomial (Polynomial K))
      (Ext.copyClasses.{u+1, u, u}
        (copyIn (Polynomial (Polynomial K)) (AdjoinRoot ((X : Polynomial K) ^ k)) m)
        (copyOut (Polynomial (Polynomial K)) (AdjoinRoot ((X : Polynomial K) ^ k)) m)
        (Polynomial (Polynomial K)) 2)) = k := by
  let A := Polynomial (Polynomial K)
  let S := AdjoinRoot ((X : Polynomial K) ^ k)
  have h := Ext.cornerMap_bijective (copyIn A S m) (copyOut A S m)
    (copy_split A S m) (copy_off A S m) (copy_total A S m) A 2 (Fin.mk 0 hm)
  refine (restrict_rank A K _ h).trans ?_
  change pointExtDim K k 1 = k
  rw [pointExtDim_eq, one_mul, one_mul]

private theorem rank_bound {K : Type u} [Field K] {V W : Type*}
    [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
    (f : LinearMap (RingHom.id K) V W) (hinj : Function.Injective f)
    (pos : 0 < Module.finrank K W) : Module.finrank K V <= Module.finrank K W := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  let : Module.Finite K W := Module.finite_of_finrank_pos pos
  exact LinearMap.finrank_le_finrank_of_injective hinj

private theorem rank_bound_submodule (K : Type u) [Field K] [Algebra K R]
    (S : Submodule R M)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ev : LinearMap (RingHom.id K) H (RestrictScalars K R M))
    (inside : forall h, Membership.mem S (RestrictScalars.addEquiv K R M (ev h)))
    (pos : 0 < Module.finrank K (RestrictScalars K R S)) :
    Module.finrank K (LinearMap.range ev) <= Module.finrank K (RestrictScalars K R S) := by
  let a := RestrictScalars.addEquiv K R M
  let b := RestrictScalars.addEquiv K R S
  have mem (x : LinearMap.range ev) : Membership.mem S (a x.val) := by
    refine Exists.elim x.property (fun h hh => ?_)
    rw [<- hh]
    exact inside h
  let f : LinearMap (RingHom.id K) (LinearMap.range ev) (RestrictScalars K R S) :=
    { toFun := fun x => b.symm (Subtype.mk _ (mem x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z => a.symm (b z).val) h)
  exact @rank_bound K _ (LinearMap.range ev) (RestrictScalars K R S)
    _ _ _ (RestrictScalars.module K R S) f inj pos

/-- The rank and the kernel test on the same evaluation. Commutation
with the maps between copies is required only on the actual image. -/
theorem pointEvaluation (hm : 0 < m) (hk : 0 < k)
    (mult : Not ((m : K) = 0))
    {H : Type*} [AddCommGroup H] [Module K H]
    (ev : LinearMap (RingHom.id K) H
      (RestrictScalars K (Polynomial (Polynomial K)) (Ext.{u}
        (of (Polynomial (Polynomial K)) (Fin m -> AdjoinRoot ((X : Polynomial K) ^ k)))
        (of (Polynomial (Polynomial K)) (Fin m -> AdjoinRoot ((X : Polynomial K) ^ k))) 2)))
    (inside : forall h, Ext.CommutesWithCopies
      (copyIn (Polynomial (Polynomial K)) (AdjoinRoot ((X : Polynomial K) ^ k)) m)
      (copyOut (Polynomial (Polynomial K)) (AdjoinRoot ((X : Polynomial K) ^ k)) m)
      (RestrictScalars.addEquiv K (Polynomial (Polynomial K)) _ (ev h))) :
    Module.finrank K (LinearMap.range ev) <= k /\
    forall h, Finset.sum Finset.univ (fun j => Ext.corner
      (copyIn (Polynomial (Polynomial K)) (AdjoinRoot ((X : Polynomial K) ^ k)) m)
      (copyOut (Polynomial (Polynomial K)) (AdjoinRoot ((X : Polynomial K) ^ k)) m)
      j (RestrictScalars.addEquiv K (Polynomial (Polynomial K)) _ (ev h))) = 0 <->
        ev h = 0 := by
  let A := Polynomial (Polynomial K)
  let S := AdjoinRoot ((X : Polynomial K) ^ k)
  constructor
  next =>
    have rank := pointCopy_finrank m K k hm
    refine le_trans ?_ rank.le
    exact rank_bound_submodule A _ K (Ext.copyClasses (copyIn A S m) (copyOut A S m) A 2)
      ev inside (hk.trans_eq rank.symm)
  next =>
    intro h
    rw [copyTrace_zero_iff A S m K hm _ (inside h), or_iff_right mult]
    exact map_eq_zero_iff _ (RestrictScalars.addEquiv K A _).injective

end ModuleCat
end
