/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.BaseChange
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Regrouping
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectrumCompact

/-!
# Simultaneous scalar extension on a directed family of finite placements

An extension on a larger site set induces extensions on all smaller
sets at their prescribed scales. Using one common upper index for each
finite list of tests permits a compactness argument over the entire
family. The ground points and their compatibility are inputs.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t s

variable {I K : Type u} [Fintype I] [Fintype K] {F : Type w} {E : Type t} [Field F] [Field E]

/-- Entrywise change of coefficients commutes with arbitrary placements,
    including repeated sites and empty fibers. -/
theorem baseChange_regroup (c : RingHom F E) (x : I -> K) (b : Classes.{u, v, w} I F) :
    baseChange c (regroup x b) = regroup x (baseChange c b) := by
  refine induction b ?_
  intro P
  rfl

variable [Nonempty I]
    {f : RingHom (Classes.{u, max v u, w} K F) NNReal}
    {g : RingHom (Classes.{u, max v u, t} K E) NNReal}
    {p : RingHom (Classes.{u, max v u, w} I F) NNReal}

omit [Fintype I] in
/-- A lift preserves the occupied scale, as detected by the binary diagonal. -/
theorem range_price_baseChange [Finite I] (c : RingHom F E) (x : I -> K) (hf : Monotone f)
    (hg : Monotone g) (ext : g.comp (baseChange c) = f) (a : Real) :
    labelPrice g a (Set.range x) = labelPrice f a (Set.range x) := by
  let : Fintype I := Fintype.ofFinite I
  rw [labelPrice_range.{u, max v u, t, u} g x hg, labelPrice_range.{u, max v u, w, u} f x hf]
  have eq : placedValue.{u, max v u, t, u} g x 2 = placedValue.{u, max v u, w, u} f x 2 := by
    change g (regroup x (2 : Classes.{u, max v u, t} I E)) =
      f (regroup x (2 : Classes.{u, max v u, w} I F))
    rw [<- ext, RingHom.comp_apply, baseChange_regroup, map_ofNat]
  rw [eq]

/-- Restrict one extension to an occupied subset. The new point agrees
    with every evaluation of the prescribed old point at that subset. -/
theorem lift_regroup (c : RingHom F E) (x : I -> K) (hf : Monotone f)
    (hg : Monotone g) (ext : g.comp (baseChange c) = f) (hp : Monotone p)
    {a b : Real} (ha : 0 < a) (hb : 0 < b)
    (compat : forall z, bitPrice f a (regroup x z) = bitPrice p b z) :
    Exists fun q : RingHom (Classes.{u, max v u, t} I E) NNReal =>
      And (Monotone q) (And (q.comp (baseChange c) = p)
        (forall z, bitPrice g a (regroup x z) = bitPrice q b z)) := by
  have scale : labelPrice f a (Set.range x) = b := by
    rw [labelPrice_range.{u, max v u, w, u} f x hf]
    change bitPrice f a (regroup x (2 : Classes.{u, max v u, w} I F)) = b
    rw [compat, bitPrice, map_ofNat, NNReal.coe_ofNat]
    have pos := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
    exact ((div_eq_iff pos.ne').mp rfl).symm
  have scale' := (range_price_baseChange c x hf hg ext a).trans scale
  have e := exists_matches.{u, v, t, u} g x hg ha (by rw [scale']; exact hb)
  have agree (z : Classes.{u, max v u, t} I E) :
      bitPrice g a (regroup x z) = bitPrice e.choose b z := by
    rw [<- scale']
    exact e.choose_spec.2 z
  refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro ?_ agree))
  have h : Matches.{u, v, w, u} f x a p :=
    And.intro hp (fun z => by rw [scale]; exact compat z)
  apply Matches.unique _ h (by rw [scale]; exact hb)
  refine And.intro (fun _ _ l => e.choose_spec.1 (baseChange_mono c l)) ?_
  intro z
  rw [scale, <- ext]
  change bitPrice g a (baseChange c (regroup x z)) =
    bitPrice e.choose b (baseChange c z)
  rw [baseChange_regroup]
  exact agree _

private def coordPrice (a : Real) (y : NNReal) : Real :=
  a / Real.log 2 * Real.log (max 1 (y : Real))

private theorem coordPrice_cont (a : Real) : Continuous (coordPrice a) := by
  have pos (y : NNReal) : Not (max 1 (y : Real) = 0) :=
    (zero_lt_one.trans_le (le_max_left _ _)).ne'
  exact continuous_const.mul ((continuous_const.max NNReal.continuous_coe).log pos)

private theorem coordPrice_eq (q : RingHom (Classes.{u, v, t} I E) NNReal)
    (hq : Monotone q) (a : Real) (z : Classes.{u, v, t} I E) :
    coordPrice a (q z) = bitPrice q a z := by
  unfold coordPrice bitPrice
  by_cases h : z = 0
  case pos => simp [h]
  case neg =>
    have le := hq (one_le_of_ne_zero h)
    rw [map_one] at le
    rw [max_eq_right (show 1 <= (q z : Real) by exact_mod_cast le)]

private theorem closed_all {A : Type*} [TopologicalSpace A] {J : Sort*}
    {P : A -> J -> Prop} (h : forall j, IsClosed {x | P x j}) :
    IsClosed {x | forall j, P x j} := by
  rw [show {x | forall j, P x j} = Set.iInter (fun j => {x | P x j}) from
    Set.ext (fun x => by simp)]
  exact isClosed_iInter h

/-- The compact fiber over the given ground-field point in the pointwise topology. -/
theorem compact_lifts (c : RingHom F E) (p : RingHom (Classes.{u, v, w} I F) NNReal) :
    IsCompact {h : Classes.{u, v, t} I E -> NNReal |
      And (spectralPoints I E h) (forall z, h (baseChange c z) = p z)} := by
  have cl : IsClosed {h : Classes.{u, v, t} I E -> NNReal |
      forall z, h (baseChange c z) = p z} :=
    closed_all (fun z => isClosed_eq (continuous_apply _) continuous_const)
  exact isCompact_spectralPoints.inter_right cl

variable {D : Type s} [Preorder D] {S : D -> Type u} [forall i, Fintype (S i)]
    {x : forall i j : D, i <= j -> S i -> S j} {a : D -> Real}

/-- Compatibility of all scaled tensor evaluations along the placement maps. -/
def CoherentPrices (x : forall i j : D, i <= j -> S i -> S j) (a : D -> Real)
    (p : forall i, RingHom (Classes.{u, max v u, w} (S i) F) NNReal) : Prop :=
  forall (i j : D) (h : i <= j) z,
    bitPrice (p j) (a j) (regroup (x i j h) z) = bitPrice (p i) (a i) z

variable [forall i, Nonempty (S i)] [Nonempty D] [IsDirectedOrder D]
    [Algebra F E] {P : forall i, RingHom (Classes.{u, max v u, w} (S i) F) NNReal}

private theorem finite_lifts
    (comp : forall (i j k : D) (l : i <= j) (m : j <= k),
      (fun y => x j k m (x i j l y)) = x i k (l.trans m))
    (ha : forall i, 0 < a i) (hp : forall i, Monotone (P i)) (agree : CoherentPrices x a P)
    (L : Finset D) :
    Exists fun Q : forall i, RingHom (Classes.{u, max v u, t} (S i) E) NNReal =>
      And (forall i, And (Monotone (Q i)) ((Q i).comp (baseChange (algebraMap F E)) = P i))
        (forall j, Membership.mem L j -> forall i (h : i <= j) z,
          bitPrice (Q j) (a j) (regroup (x i j h) z) = bitPrice (Q i) (a i) z) := by
  have bound := L.exists_le
  let k := bound.choose
  have e (i : D) := (scalar_extension_iff (E := E) (P i)).mp (hp i)
  let g := (e k).choose
  have choices (i : D) : Exists fun q : RingHom (Classes.{u, max v u, t} (S i) E) NNReal =>
      And (And (Monotone q) (q.comp (baseChange (algebraMap F E)) = P i))
        (forall h : i <= k, forall z,
          bitPrice g (a k) (regroup (x i k h) z) = bitPrice q (a i) z) := by
    by_cases h : i <= k
    case pos =>
      have d := lift_regroup (algebraMap F E) (x i k h) (hp k) (e k).choose_spec.1
        (e k).choose_spec.2 (hp i) (ha k) (ha i) (agree i k h)
      exact Exists.intro d.choose (And.intro (And.intro d.choose_spec.1 d.choose_spec.2.1)
        (fun _ => d.choose_spec.2.2))
    case neg =>
      exact Exists.intro (e i).choose (And.intro (e i).choose_spec (fun l => False.elim (h l)))
  refine Exists.intro (fun i => (choices i).choose)
    (And.intro (fun i => (choices i).choose_spec.1) ?_)
  intro j hj i h z
  have m : j <= k := bound.choose_spec j hj
  rw [<- (choices j).choose_spec.2 m, <- (choices i).choose_spec.2 (h.trans m),
    regroup_comp, comp i j k h m]

/-- On a directed family of finite site sets with composable placements,
    compatibility over the ground field is necessary and sufficient for a
    single compatible system of extensions preserving every ground value.
    The real scales are fixed and strictly positive. -/
theorem coherent_scalar_extension_iff (E : Type t) [Field E] [Algebra F E]
    (comp : forall (i j k : D) (l : i <= j) (m : j <= k),
      (fun y => x j k m (x i j l y)) = x i k (l.trans m))
    (ha : forall i, 0 < a i) (hp : forall i, Monotone (P i)) :
    CoherentPrices x a P <->
      Exists fun Q : forall i, RingHom (Classes.{u, max v u, t} (S i) E) NNReal =>
        And (forall i, And (Monotone (Q i)) ((Q i).comp (baseChange (algebraMap F E)) = P i))
          (CoherentPrices x a Q) := by
  constructor
  case mpr =>
    intro e i j h z
    have d := e.choose_spec.2 i j h (baseChange (algebraMap F E) z)
    rw [<- baseChange_regroup] at d
    rw [<- (e.choose_spec.1 i).2, <- (e.choose_spec.1 j).2]
    exact d
  case mp =>
    intro agree
    let V := fun i => Classes.{u, max v u, t} (S i) E -> NNReal
    let K : forall i, Set (V i) := fun i h =>
      And (spectralPoints (S i) E h) (forall z, h (baseChange (algebraMap F E) z) = P i z)
    have compact : IsCompact (Set.pi Set.univ K) :=
      isCompact_univ_pi (fun i => compact_lifts (algebraMap F E) (P i))
    let test : D -> Set (forall i, V i) := fun j H =>
      forall i (l : i <= j) z,
        coordPrice (a j) (H j (regroup (x i j l) z)) = coordPrice (a i) (H i z)
    have closed (j : D) : IsClosed (test j) := by
      have cont (i : D) (z : Classes.{u, max v u, t} (S i) E) :
          Continuous (fun H : forall i, V i => coordPrice (a i) (H i z)) :=
        (coordPrice_cont _).comp ((continuous_apply z).comp (continuous_apply i))
      exact closed_all (fun i => closed_all (fun l => closed_all (fun z =>
        isClosed_eq (cont j (regroup (x i j l) z)) (cont i z))))
    have all := compact.inter_iInter_nonempty test closed
    have hit : (Inter.inter (Set.pi Set.univ K) (Set.iInter test)).Nonempty := by
      apply all
      intro L
      have e := finite_lifts (E := E) comp ha hp agree L
      refine Exists.intro (fun i => (e.choose i : V i)) (And.intro ?_ ?_)
      next =>
        apply Set.mem_univ_pi.mpr
        intro i
        have h := e.choose_spec.1 i
        exact And.intro (Exists.intro (e.choose i) (And.intro h.1 rfl))
          (fun z => DFunLike.congr_fun h.2 z)
      next =>
        refine Set.mem_iInter.mpr (fun j => Set.mem_iInter.mpr (fun hj => ?_))
        intro i l z
        change coordPrice _ (e.choose j _) = coordPrice _ (e.choose i _)
        rw [coordPrice_eq _ (e.choose_spec.1 j).1, coordPrice_eq _ (e.choose_spec.1 i).1]
        exact e.choose_spec.2 j hj i l z
    have mem (i : D) : K i (hit.choose i) := Set.mem_univ_pi.mp hit.choose_spec.1 i
    have pts (i : D) := (mem i).1
    let Q := fun i => (pts i).choose
    have monoQ (i : D) : Monotone (Q i) := (pts i).choose_spec.1
    have eq (i : D) : hit.choose i = (Q i : V i) := (pts i).choose_spec.2
    refine Exists.intro Q (And.intro (fun i => And.intro (monoQ i) ?_) ?_)
    next =>
      apply RingHom.ext
      intro z
      have v := (mem i).2 z
      rw [eq] at v
      exact v
    next =>
      intro i j h z
      have t := Set.mem_iInter.mp hit.choose_spec.2 j i h z
      rw [eq, eq] at t
      rw [<- coordPrice_eq _ (monoQ j), <- coordPrice_eq _ (monoQ i)]
      exact t

end TensorGeometry.Classes

end
