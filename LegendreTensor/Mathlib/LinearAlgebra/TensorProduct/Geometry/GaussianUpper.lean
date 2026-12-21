/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianSpectrum
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionPrices

/-!
# A common spectral upper bound and sharp interval prices

Every finite Euclidean placement on at least two sites admits one
ordinary spectral point dominated by the Gaussian cut price. On the real
line the same point gives the exact price for every closed interval of
readers, including intervals with tied positions and zero width.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

open Classes

universe u v z

variable {S : Type u} [Fintype S] {F : Type z} [Field F]

/-- Positive total weight gives the weighted theorem. At zero total
weight every point works, and at least two sites still supply one. -/
theorem exists_below_nonneg [Nontrivial S] {T : Type*} [Fintype T]
    {c : T -> S -> Prop} {w : T -> Real} (hc : Proper c) (hw : forall t, 0 <= w t) :
    Exists fun f : RingHom (Classes.{u, v, z} S F) NNReal => Below c w f := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Finset.univ) (fun t _ => hw t)) with zero | pos
  next =>
    have h := (Classes.exists_point_iff_nontrivial.{u, v, z} (F := F)).mpr
      (inferInstance : Nontrivial S)
    refine Exists.intro h.choose (And.intro h.choose_spec ?_)
    intro a
    have e := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun t _ => hw t)).mp zero.symm
    have eq : w = fun _ => 0 := funext fun t => e t (Finset.mem_univ _)
    simp [eq]
  next => exact exists_dominated hc hw pos

variable [DecidableEq S] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
open Classical in
/-- Existence for Gaussian cut weights over any coefficient field. -/
theorem exists_gaussian_below [Nontrivial S] (x : S -> E) :
    Exists fun f : RingHom (Classes.{u, v, z} S F) NNReal =>
      Below side (gaussianWeight x) f :=
  exists_below_nonneg proper_side (gaussianWeight_nonneg x)

open Classical in
/-- Transfer the bound for this point to the actual iterated integral.
The same point can also be used for the label tests. -/
theorem Below.gaussian_upper [Nonempty S] {x : S -> E}
    {f : RingHom (Classes.{u, v, 0} S Real) NNReal}
    (h : Below side (gaussianWeight x) f)
    {X : S -> Type v} [forall s, Fintype (X s)] (A : Tensor Real X) :
    gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log (f (ofTensor A) : Real) <=
      gaussianPrice x A := by
  classical
  rw [(gaussian_price x A).2, <- gaussian_total]
  exact h.2 (ofTensor A)

/-- One spectral point gives all the upper estimates, independent of the tensor. -/
theorem exists_gaussian_upper [Nontrivial S] (x : S -> E) :
    Exists fun f : RingHom (Classes.{u, v, 0} S Real) NNReal =>
      And (Monotone f) (forall {X : S -> Type v} [forall s, Fintype (X s)] (A : Tensor Real X),
        gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log (f (ofTensor A) : Real) <=
          gaussianPrice x A) := by
  have e := exists_gaussian_below.{u, v, 0} (F := Real) x
  exact Exists.intro e.choose (And.intro e.choose_spec.1 (fun A => e.choose_spec.gaussian_upper A))

variable (x : S -> Real)

omit [DecidableEq S] [Fintype S] in
/-- The line width depends only on the two extreme coordinates. -/
theorem line_width (I : Finset S) (hi : I.Nonempty) :
    gaussianWidth x I hi = I.sup' hi x - I.inf' hi x := by
  classical
  have l := Finset.exists_mem_eq_inf' hi x
  have r := Finset.exists_mem_eq_sup' hi x
  let a := l.choose
  let b := r.choose
  have ha : Membership.mem I a := l.choose_spec.1
  have hb : Membership.mem I b := r.choose_spec.1
  have lo (s : S) (hs : Membership.mem I s) : x a <= x s :=
    l.choose_spec.2.ge.trans (Finset.inf'_le x hs)
  have up (s : S) (hs : Membership.mem I s) : x s <= x b :=
    (Finset.le_sup' x hs).trans r.choose_spec.2.le
  have hp : ({a, b} : Finset S).Nonempty := Finset.insert_nonempty _ _
  have tops (g : Real) :
      I.sup' hi (fun s => inner Real g (x s)) =
        ({a, b} : Finset S).sup' hp (fun s => inner Real g (x s)) := by
    rw [Finset.sup'_insert (Finset.singleton_nonempty b), Finset.sup'_singleton]
    apply le_antisymm
    next =>
      apply (Finset.sup'_le_iff _ _).mpr
      intro i h
      simp only [Real.inner_apply]
      rcases le_total 0 g with pos | neg
      next => exact le_sup_of_le_right (mul_le_mul_of_nonneg_left (up i h) pos)
      next => exact le_sup_of_le_left (mul_le_mul_of_nonpos_left (lo i h) neg)
    next =>
      exact sup_le (Finset.le_sup' (fun s => inner Real g (x s)) ha)
        (Finset.le_sup' (fun s => inner Real g (x s)) hb)
  have reduce : gaussianWidth x I hi = gaussianWidth x {a, b} hp := by
    unfold gaussianWidth
    rw [funext tops]
  have step (g : Real) :
      ({a, b} : Finset S).sup' hp (fun s => inner Real g (x s)) -
        ({a, b} : Finset S).inf' hp (fun s => inner Real g (x s)) =
      abs (inner Real g (x b - x a)) := by
    rw [Finset.sup'_insert (Finset.singleton_nonempty b),
      Finset.inf'_insert (Finset.singleton_nonempty b), Finset.sup'_singleton,
      Finset.inf'_singleton, sup_sub_inf_eq_abs_sub, inner_sub_right]
  rw [reduce, <- gaussian_range, r.choose_spec.2, l.choose_spec.2]
  simp only [step]
  have m := (ProjectionOverlap.segment_moments (ProbabilityTheory.stdGaussian Real)
    (fun g => (innerSL Real g).toLinearMap) Classes.gaussian_segment).2 (x b - x a)
  change Real.sqrt (2 * Real.pi) * MeasureTheory.integral (ProbabilityTheory.stdGaussian Real)
    (fun g => abs (inner Real g (x b - x a))) = _ at m
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (lo b hb))] at m
  change _ = x b - x a
  linarith

variable {f : RingHom (Classes.{u, v, z} S F) NNReal}

open Classical in
/-- A shared bit costs at most the length of any interval enclosing
its readers. The sites inside that interval need not all be readers. -/
theorem Below.line_le (h : Below side (gaussianWeight x) f)
    (p : S -> Prop) (ne : Exists p) {l r : Real}
    (contain : forall s, p s -> And (l <= x s) (x s <= r)) :
    labelPrice f (Finset.univ.sum (gaussianWeight x)) p <= r - l := by
  classical
  let I := Finset.univ.filter p
  have mem (s : S) : Membership.mem I s <-> p s := by simp [I]
  have hi : I.Nonempty := Exists.intro ne.choose ((mem _).mpr ne.choose_spec)
  refine le_trans (h.label_le proper_side p ne) ?_
  rw [show p = fun s => Membership.mem I s from funext fun s => propext (mem s).symm,
    gaussian_mass x I hi, line_width]
  exact sub_le_sub ((Finset.sup'_le_iff _ _).mpr fun s hs => (contain s ((mem s).mp hs)).2)
    ((Finset.le_inf'_iff _ _).mpr fun s hs => (contain s ((mem s).mp hs)).1)

variable [Nonempty S]

open Classical in
/-- One point prices every closed reader interval exactly. The interval
contains all sites between its endpoints, including the ties. -/
theorem Below.line_eq (h : Below side (gaussianWeight x) f)
    (a b : S) (order : x a <= x b) :
    labelPrice f (Finset.univ.sum (gaussianWeight x))
      (fun s => And (x a <= x s) (x s <= x b)) = x b - x a := by
  classical
  let I := fun s => And (x a <= x s) (x s <= x b)
  let L := fun s => x s <= x a
  let R := fun s => x b <= x s
  let M := Finset.univ.sum (gaussianWeight x)
  have pos : 0 <= M := Finset.sum_nonneg fun t _ => gaussianWeight_nonneg x t
  have ia : I a := And.intro le_rfl order
  have ib : I b := And.intro order le_rfl
  have l := h.line_le x L (Exists.intro a le_rfl)
    (l := Finset.univ.inf' Finset.univ_nonempty x) (r := x a)
    (fun s hs => And.intro (Finset.inf'_le x (Finset.mem_univ _)) hs)
  have r := h.line_le x R (Exists.intro b le_rfl)
    (l := x b) (r := Finset.univ.sup' Finset.univ_nonempty x)
    (fun s hs => And.intro hs (Finset.le_sup' x (Finset.mem_univ _)))
  have first := labelPrice_union f h.1 pos L I a le_rfl ia
  have full := labelPrice_union f h.1 pos (fun s => Or (L s) (I s)) R b (Or.inr ib) le_rfl
  have union : (fun s => Or (Or (L s) (I s)) (R s)) = fun _ => True := by
    funext s
    apply propext
    refine iff_true_intro ?_
    rcases le_total (x s) (x a) with lo | hi
    next => exact Or.inl (Or.inl lo)
    rcases le_total (x s) (x b) with l | r
    next => exact Or.inl (Or.inr (And.intro hi l))
    next => exact Or.inr r
  rw [union, labelPrice_all] at full
  have width : M = Finset.univ.sup' Finset.univ_nonempty x -
      Finset.univ.inf' Finset.univ_nonempty x := (gaussian_total x).trans (line_width x _ _)
  refine le_antisymm (h.line_le x I (Exists.intro a ia) (fun _ hi => hi)) ?_
  change x b - x a <= labelPrice f M I
  change labelPrice f M L <= _ at l
  change labelPrice f M R <= _ at r
  linarith only [l, r, first, full, width]

/-- Exact price in bits for any finite alphabet on a closed interval
of readers at the same dominated point. -/
theorem Below.interval_price (h : Below side (gaussianWeight x) f)
    (a b : S) (order : x a <= x b) {J : Type v} [Fintype J] (j : J) :
    bitPrice f (gaussianWidth x Finset.univ Finset.univ_nonempty)
        (ofTensor (shared F (fun s => And (x a <= x s) (x s <= x b)) j)) =
      (x b - x a) * (Real.log (Fintype.card J) / Real.log 2) := by
  rw [<- gaussian_total, bitPrice_shared f h.1 _ _ a (And.intro le_rfl order) j,
    h.line_eq x a b order]

/-- One point for the line, quantified before all tensors, endpoints,
and alphabets. This is exact on interval labels even with three or
more distinct occupied positions. -/
theorem exists_interval_point [Nontrivial S] :
    Exists fun g : RingHom (Classes.{u, v, 0} S Real) NNReal =>
      And (Monotone g) (And
        (forall {X : S -> Type v} [forall s, Fintype (X s)] (A : Tensor Real X),
          gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log (g (ofTensor A) : Real) <=
            gaussianPrice x A)
        (forall (a b : S), x a <= x b -> forall {J : Type v} [Fintype J] (j : J),
          bitPrice g (gaussianWidth x Finset.univ Finset.univ_nonempty)
              (ofTensor (shared Real (fun s => And (x a <= x s) (x s <= x b)) j)) =
            (x b - x a) * (Real.log (Fintype.card J) / Real.log 2))) := by
  have e := exists_gaussian_below.{u, v, 0} (F := Real) x
  refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro ?_ ?_))
  next =>
    intro X fin A
    exact e.choose_spec.gaussian_upper A
  next =>
    intro a b order J fin j
    exact e.choose_spec.interval_price x a b order j

omit [DecidableEq S] [Fintype S] [Nonempty S] in
private theorem split_cover (p q t : S -> Prop) (o : S) (hp : p o) (hq : q o)
    (cover : forall i, Or (p i) (q i)) (l : Nonempty (Subtype t))
    (r : Nonempty (Subtype (fun s => Not (t s)))) :
    Or (SplitsReaders t p) (SplitsReaders t q) := by
  let a := Classical.choice l
  let b := Classical.choice r
  by_cases h : t o
  case pos =>
    rcases cover b.val with e | e
    next => exact Or.inl (And.intro (Exists.intro o (And.intro hp h))
      (Exists.intro b.val (And.intro e b.property)))
    next => exact Or.inr (And.intro (Exists.intro o (And.intro hq h))
      (Exists.intro b.val (And.intro e b.property)))
  case neg =>
    rcases cover a.val with e | e
    next => exact Or.inl (And.intro (Exists.intro a.val (And.intro e a.property))
      (Exists.intro o (And.intro hp h)))
    next => exact Or.inr (And.intro (Exists.intro a.val (And.intro e a.property))
      (Exists.intro o (And.intro hq h)))

omit [DecidableEq S] [Nonempty S] in
open Classical in
private theorem cut_cost (p q t : S -> Prop) (o : S) (hp : p o) (hq : q o)
    (cover : forall i, Or (p i) (q i)) (l : Nonempty (Subtype t))
    (r : Nonempty (Subtype (fun s => Not (t s)))) {J : Type v} [Fintype J] (j : J) :
    Real.log (Fintype.card J + (1 : Real)) <=
      Real.log (cutRank t (ofTensor (direct (shared Real p j) (shared Real q j)))) := by
  let g : RingHom (Classes.{u, v, 0} S Real) NNReal := cutPoint t l r
  have hj : 1 <= (Fintype.card J : Real) := by
    let : Nonempty J := Nonempty.intro j
    exact_mod_cast Fintype.card_pos
  let A := ofTensor (shared Real p j)
  let B := ofTensor (shared Real q j)
  have add : ofTensor (direct (shared Real p j) (shared Real q j)) = A + B := rfl
  have cast : (cutRank t (A+B) : Real) = (g (A+B) : Real) := (NNReal.coe_natCast _).symm
  rw [add, cast, map_add, NNReal.coe_add]
  apply Real.log_le_log (by positivity)
  have ga : g A = if SplitsReaders t p then (Fintype.card J : NNReal) else 1 :=
    cutPoint_shared t l r p j (Exists.intro o hp)
  have gb : g B = if SplitsReaders t q then (Fintype.card J : NNReal) else 1 :=
    cutPoint_shared t l r q j (Exists.intro o hq)
  rw [ga, gb]
  rcases split_cover p q t o hp hq cover l r with h | h
  next =>
    rw [ite_eq_left h]
    split <;> simp only [NNReal.coe_natCast, NNReal.coe_one] <;> linarith
  next =>
    rw [ite_eq_left h]
    split <;> simp only [NNReal.coe_natCast, NNReal.coe_one] <;> linarith

open Classical in
private theorem outer_bound (p q : S -> Prop) (o : S) (hp : p o) (hq : q o)
    (cover : forall i, Or (p i) (q i)) {J : Type v} [Fintype J] (j : J) :
    gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log (Fintype.card J + (1 : Real)) <=
      gaussianPrice x (direct (shared Real p j) (shared Real q j)) := by
  rw [<- gaussian_total, (gaussian_price x _).2, Finset.sum_mul, price]
  apply Finset.sum_le_sum
  intro P _
  exact mul_le_mul_of_nonneg_left
    (cut_cost p q (side P) o hp hq cover (proper_side P).1 (proper_side P).2 j)
    (gaussianWeight_nonneg x P)

variable {g : RingHom (Classes.{u, v, 0} S Real) NNReal}
    {J : Type v} [Fintype J]

open Classical in
private theorem interval_log (h : Below side (gaussianWeight x) g)
    (a b : S) (order : x a <= x b) (j : J) :
    let A := ofTensor (shared Real (fun s => And (x a <= x s) (x s <= x b)) j)
    And (0 < (g A : Real))
      (gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log (g A : Real) =
        (x b - x a) * Real.log (Fintype.card J)) := by
  let A := ofTensor (shared Real (fun s => And (x a <= x s) (x s <= x b)) j)
  have ge : g 1 <= g A := h.1 (one_le_shared Real _ a (And.intro le_rfl order) j)
  rw [map_one] at ge
  refine And.intro (NNReal.coe_pos.mpr (zero_lt_one.trans_le ge)) ?_
  have eq := h.interval_price x a b order j
  unfold bitPrice at eq
  rw [div_mul_eq_mul_div, <- mul_div_assoc] at eq
  have ne := (Real.log_pos one_lt_two).ne'
  have mul := congrArg (fun y => y * Real.log 2) eq
  rwa [div_mul_cancel_of_imp (fun e => (ne e).elim),
    div_mul_cancel_of_imp (fun e => (ne e).elim)] at mul

/-- Two adjacent closed intervals of equal positive length covering the
placement exhibit a strict saving at the common point. The full price of
the direct sum is included. The lower bound on the gap uses natural logs. -/
theorem Below.adjacent_gain (h : Below side (gaussianWeight x) g)
    (a b c : S) (left : forall s, x a <= x s) (right : forall s, x s <= x c)
    (lt : x a < x b) (equal : x b - x a = x c - x b)
    (j : J) (hd : 1 < Fintype.card J) :
    let A := shared Real (fun s => And (x a <= x s) (x s <= x b)) j
    let B := shared Real (fun s => And (x b <= x s) (x s <= x c)) j
    let M := gaussianWidth x Finset.univ Finset.univ_nonempty
    let D := (Fintype.card J : Real)
    let gap := (x b - x a) * (2 * Real.log (D+1) - Real.log D - 2 * Real.log 2)
    And (0 < gap)
      (gap <= gaussianPrice x (direct A B) - M * Real.log (g (ofTensor (direct A B)) : Real)) := by
  let p := fun s => And (x a <= x s) (x s <= x b)
  let q := fun s => And (x b <= x s) (x s <= x c)
  let A := shared Real p j
  let B := shared Real q j
  let M := gaussianWidth x Finset.univ Finset.univ_nonempty
  let D := (Fintype.card J : Real)
  have width : M = 2 * (x b - x a) := by
    have top : Finset.univ.sup' Finset.univ_nonempty x = x c :=
      le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ => right i)
        (Finset.le_sup' x (Finset.mem_univ _))
    have low : Finset.univ.inf' Finset.univ_nonempty x = x a :=
      le_antisymm (Finset.inf'_le x (Finset.mem_univ _))
        ((Finset.le_inf'_iff _ _).mpr fun i _ => left i)
    unfold M
    rw [line_width, top, low]
    linarith
  have mp : 0 < M := by
    rw [width]
    exact mul_pos zero_lt_two (sub_pos.mpr lt)
  have L := interval_log x h a b lt.le j
  have R := interval_log x h b c (right b) j
  have logs : M * Real.log (g (ofTensor A) : Real) = M * Real.log (g (ofTensor B) : Real) :=
    L.2.trans ((congrArg (fun u => u * Real.log D) equal).trans R.2.symm)
  have same : (g (ofTensor B) : Real) = (g (ofTensor A) : Real) := by
    apply Real.log_injOn_pos R.1 L.1
    apply sub_eq_zero.mp
    apply Or.resolve_left _ mp.ne'
    apply mul_eq_zero.mp
    rw [mul_sub, logs, sub_self]
  have value : M * Real.log (g (ofTensor (direct A B)) : Real) =
      M * Real.log 2 + (x b - x a) * Real.log D := by
    rw [show ofTensor (direct A B) = ofTensor A + ofTensor B from rfl,
      map_add, NNReal.coe_add, same, <- two_mul, Real.log_mul (by norm_num) L.1.ne', mul_add]
    exact congrArg (fun v => M * Real.log 2 + v) L.2
  have cover (s : S) : Or (p s) (q s) :=
    (le_total (x s) (x b)).imp (And.intro (left s)) (fun t => And.intro t (right s))
  have raw : M * Real.log (D + 1) <= gaussianPrice x (direct A B) :=
    outer_bound x p q b (And.intro lt.le le_rfl) (And.intro le_rfl (right b)) cover j
  have dx : 1 < D := by
    unfold D
    exact_mod_cast hd
  have strict : Real.log D + 2 * Real.log 2 < 2 * Real.log (D+1) := by
    have sq : D * 2^2 < (D+1)^2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr dx)]
    have dg : 0 < D := zero_lt_one.trans dx
    have z := Real.log_lt_log (by positivity) sq
    rw [Real.log_mul dg.ne' (by norm_num), Real.log_pow, Real.log_pow] at z
    norm_num at z
    exact z
  refine And.intro (mul_pos (sub_pos.mpr lt) ?_) ?_
  next =>
    change 0 < 2 * Real.log (D+1) - Real.log D - 2 * Real.log 2
    linarith
  next =>
    change (x b - x a) * (2 * Real.log (D+1) - Real.log D - 2 * Real.log 2) <=
      gaussianPrice x (direct A B) - M * Real.log (g (ofTensor (direct A B)) : Real)
    rw [value, width]
    rw [width] at raw
    linarith only [raw]

end WeightedCut

end TensorGeometry

end
