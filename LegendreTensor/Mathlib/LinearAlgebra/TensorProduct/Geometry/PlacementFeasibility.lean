/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelNetwork
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RestrictedSpectrum
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SitePrices

/-!
# Positive price on the occupied sites

For a fixed spectral point, one positive wire is necessary and sufficient.
A suitable cut attains full price whenever two sites occur. Omitting
a site permits collapse. A common point separates all distinct pairs
simultaneously by interpolation on the complements of singletons.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t

variable {S : Type u} {I : Type t} {F : Type w} [Fintype S] [Field F]
    (f : RingHom (Classes.{u, v, w} S F) NNReal)

/-- A star from any one occupied site bounds the local scale. -/
theorem labelPrice_star [Fintype I] (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (x : I -> S) (o : I) :
    labelPrice f a (Set.range x) <= Finset.univ.sum (fun i => wireDist f a (x o) (x i)) := by
  refine labelPrice_le_wires f hf ha _ (fun _ => x o) x _
    (Exists.intro (x o) (Exists.intro o rfl)) ?_
  intro c h
  by_cases k : c (x o)
  case pos =>
    have i := h.2.choose_spec.1
    refine Exists.intro i.choose (And.intro (Finset.mem_univ _) ?_)
    exact And.intro (Exists.intro (x o) (And.intro (Or.inl rfl) k))
      (Exists.intro h.2.choose (And.intro (Or.inr i.choose_spec.symm) h.2.choose_spec.2))
  case neg =>
    have i := h.1.choose_spec.1
    refine Exists.intro i.choose (And.intro (Finset.mem_univ _) ?_)
    exact And.intro (Exists.intro h.1.choose (And.intro (Or.inr i.choose_spec.symm)
      h.1.choose_spec.2)) (Exists.intro (x o) (And.intro (Or.inl rfl) k))

/-- A positive wire from one chosen occupied site detects positive scale. -/
theorem labelPrice_pos_iff_wire [Finite I] (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (x : I -> S) (o : I) :
    0 < labelPrice f a (Set.range x) <-> Exists fun i => 0 < wireDist f a (x o) (x i) := by
  constructor
  case mp =>
    intro h
    apply Classical.byContradiction
    intro no
    let : Fintype I := Fintype.ofFinite I
    have k (i : I) (_ : Membership.mem Finset.univ i) : wireDist f a (x o) (x i) <= 0 :=
      le_of_not_gt (fun lt => no (Exists.intro i lt))
    exact (h.trans_le (labelPrice_star f hf ha x o)).not_ge (Finset.sum_nonpos k)
  case mpr =>
    intro h
    exact h.choose_spec.trans_le (wireDist_le_labelPrice f hf ha (Set.range x)
      (Exists.intro o rfl) (Exists.intro h.choose rfl))

/-- One wire from the chosen center to each remaining index suffices
    to decide normalization of this particular point. -/
theorem exists_placed_power_iff_wire [Fintype I] (x : I -> S)
    (g : RingHom (Classes.{u, max v t, w} S F) NNReal) (hg : Monotone g) (o : I) :
    (Exists fun r : Real => And (0 < r)
      (Exists fun h : RingHom (Classes.{t, v, w} I F) NNReal =>
        And (Monotone h) (forall b, h b = placedValue g x b ^ r))) <->
    Exists fun i => 0 < wireDist g 1 (x o) (x i) := by
  let : Nonempty I := Nonempty.intro o
  rw [exists_placed_power_iff g x hg,
    <- labelPrice_range_pos_iff.{u, v, w, t} g x hg zero_lt_one,
    labelPrice_pos_iff_wire g hg zero_le_one x o]

open Classical in
/-- A singleton cut charges a binary label either the full scale or zero. -/
theorem sitePoint_price [Nontrivial S] (s : S) (p : S -> Prop) (hp : Exists p) (a : Real) :
    labelPrice (sitePoint.{u, v, w} (F := F) s) a p =
      if SplitsReaders (fun t => t = s) p then a else 0 := by
  unfold labelPrice bitPrice sitePoint
  rw [cutPoint_shared _ _ _ p _ hp]
  split
  case isTrue =>
    rw [Fintype.card_ulift, Fintype.card_fin, NNReal.coe_natCast, Nat.cast_two]
    exact ((div_eq_iff (Real.log_pos (show (1 : Real) < 2 from one_lt_two)).ne').mp rfl).symm
  case isFalse => rw [NNReal.coe_one, Real.log_one, mul_zero]

/-- A point can charge full price exactly when two sites occur, for
    positive ambient scale. A cut already attains the optimum. -/
theorem exists_full_price_iff (F : Type w) [Field F] [Finite I] {a : Real} (ha : 0 < a)
    (x : I -> S) (o : I) :
    (Exists fun g : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone g) (labelPrice g a (Set.range x) = a)) <->
      Exists fun i => Not (x i = x o) := by
  constructor
  case mp =>
    intro e
    have z := (labelPrice_pos_iff_wire e.choose e.choose_spec.1 ha.le x o).mp
      (ha.trans_eq e.choose_spec.2.symm)
    refine Exists.intro z.choose ?_
    intro h
    have b : 0 < wireDist e.choose a (x o) (x z.choose) := z.choose_spec
    rw [h] at b
    simp only [wireDist, or_self, labelPrice_single, lt_self_iff_false] at b
  case mpr =>
    intro e
    have : Nontrivial S := nontrivial_of_ne _ _ e.choose_spec
    refine Exists.intro (sitePoint (x o)) (And.intro (sitePoint_mono _) ?_)
    have split : SplitsReaders (fun t => t = x o) (Set.range x) :=
      And.intro (Exists.intro (x o) (And.intro (Exists.intro o rfl) rfl))
        (Exists.intro (x e.choose) (And.intro (Exists.intro e.choose rfl) e.choose_spec))
    have occ : Exists (Set.range x) := Exists.intro (x o) (Exists.intro o rfl)
    rw [sitePoint_price _ (Set.range x) occ, ite_eq_left split]

/-- An omitted site can be isolated for zero price. Full coverage forces
    the entire scale for every point. -/
theorem all_positive_price_iff (F : Type w) [Field F] [Nonempty I] {a : Real} (ha : 0 < a)
    (x : I -> S) :
    (forall g : RingHom (Classes.{u, v, w} S F) NNReal, Monotone g ->
      0 < labelPrice g a (Set.range x)) <-> Function.Surjective x := by
  constructor
  case mp =>
    intro h s
    apply Classical.byContradiction
    intro no
    let o := Classical.arbitrary I
    have : Nontrivial S := nontrivial_of_ne (x o) s (fun e => no (Exists.intro o e))
    have b := h (sitePoint s) (sitePoint_mono _)
    have miss : Not (SplitsReaders (fun t => t = s) (Set.range x)) := by
      intro split
      exact no (Exists.intro split.1.choose_spec.1.choose
        (split.1.choose_spec.1.choose_spec.trans split.1.choose_spec.2))
    have occ : Exists (Set.range x) := Exists.intro (x o) (Exists.intro o rfl)
    rw [sitePoint_price _ (Set.range x) occ, ite_eq_right miss] at b
    exact (lt_irrefl _) b
  case mpr =>
    intro h g _
    have eq : (Set.range x : S -> Prop) = fun _ => True :=
      funext (fun s => propext (iff_true_intro (h s)))
    rw [eq, labelPrice_all]
    exact ha

variable [Nontrivial S]

private def otherReaders (F : Type w) [Field F] (s : S) : Classes.{u, v, w} S F :=
  ofTensor (shared F (fun t => Not (t = s)) binaryZero.{v})

private theorem other_one (F : Type w) [Field F] (s : S) :
    sitePoint s (otherReaders.{u, v, w} F s) = 1 := by
  let p := fun t => Not (t = s)
  have hp : Exists p := exists_ne s
  have miss : Not (SplitsReaders (fun t => t = s) p) :=
    fun h => h.1.choose_spec.1 h.1.choose_spec.2
  unfold otherReaders sitePoint
  rw [cutPoint_shared _ _ _ _ _ hp, ite_eq_right miss]

private theorem other_le (F : Type w) [Field F] (s t : S) :
    sitePoint t (otherReaders.{u, v, w} F s) <= 2 := by
  have h := sitePoint_mono.{u, v, w} (F := F) t
    (shared_le_card (fun i => Not (i = s)) binaryZero.{v})
  rw [map_natCast, Fintype.card_ulift, Fintype.card_fin, Nat.cast_two] at h
  exact h

private theorem other_product (F : Type w) [Field F] (s : S) :
    (Finset.univ.prod fun t => sitePoint t (otherReaders.{u, v, w} F s)) <=
      2 ^ (Fintype.card S - 1) := by
  classical
  rw [<- Finset.prod_erase_mul _ _ (Finset.mem_univ s), other_one, mul_one]
  apply le_trans (Finset.prod_le_prod (fun t _ => other_le F s t))
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]

private theorem common_caps (F : Type w) [Field F] (S : Type u) [Fintype S] [Nontrivial S] :
    Exists fun g : RingHom (Classes.{u, v, w} S F) NNReal => And (Monotone g)
      (forall s : S, g (otherReaders F s) ^ Fintype.card S <= 2 ^ (Fintype.card S - 1)) := by
  let k := Fintype.card S
  let X := fun s : S => otherReaders.{u, v, w} F s ^ k
  let p := fun _ : S => (2 : NNReal) ^ (k - 1)
  have pos : 0 < Finset.univ.sum (fun _ : S => (1 : Nat)) := by
    simpa using (show 0 < Fintype.card S from Fintype.card_pos)
  have e := exists_site_interpolation (X := X) (p := p) _ pos (by
    intro s
    simp only [X, p, map_pow, pow_one, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, Finset.prod_pow]
    exact pow_le_pow_left' (other_product F s) k)
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro s
  simpa only [X, p, map_pow] using e.choose_spec.2 s

private theorem other_price (hf : Monotone f) (s : S) {a : Real} (ha : 0 <= a)
    (h : f (otherReaders F s) ^ Fintype.card S <= 2 ^ (Fintype.card S - 1)) :
    (Fintype.card S : Real) * labelPrice f a (fun t => Not (t = s)) <=
      ((Fintype.card S - 1 : Nat) : Real) * a := by
  have o := exists_ne s
  have ge : 1 <= f (otherReaders F s) := by
    simpa only [map_one, otherReaders] using hf
      (one_le_shared F (fun t => Not (t = s)) o.choose o.choose_spec binaryZero.{v})
  have lo := NNReal.coe_pos.mpr (zero_lt_one.trans_le ge)
  have cmp := NNReal.coe_le_coe.mpr h
  rw [NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_ofNat] at cmp
  have log := Real.log_le_log (pow_pos lo _) cmp
  rw [Real.log_pow, Real.log_pow] at log
  have two := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  have c := mul_le_mul_of_nonneg_left log (div_nonneg ha two.le)
  have norm : a / Real.log 2 * Real.log 2 = a := ((div_eq_iff two.ne').mp rfl).symm
  rw [mul_left_comm _ (Fintype.card S : Real), mul_left_comm (a / Real.log 2)
    ((Fintype.card S - 1 : Nat) : Real), norm] at c
  exact c

omit [Nontrivial S] in
private theorem join_other (hf : Monotone f) (s t : S) (ne : Not (t = s))
    {a : Real} (ha : 0 <= a) :
    a <= labelPrice f a (fun i => Not (i = s)) + wireDist f a s t := by
  let p := fun i => Not (i = s)
  let q := fun i => Or (i = s) (i = t)
  have eq : (fun i => Or (p i) (q i)) = fun _ => True := by
    funext i
    apply propext
    exact iff_true_intro (Or.symm ((Classical.em (i = s)).imp Or.inl id))
  have h := labelPrice_union f hf ha p q t ne (Or.inr rfl)
  rw [eq, labelPrice_all] at h
  exact h

/-- A single point simultaneously separates every pair, at every
    nonnegative scale. No cut or price can be chosen anew for a pair. -/
theorem exists_separating_point (F : Type w) [Field F] (S : Type u) [Fintype S]
    [Nontrivial S] :
    Exists fun g : RingHom (Classes.{u, v, w} S F) NNReal => And (Monotone g)
      (forall a : Real, 0 <= a -> forall s t : S, Not (t = s) ->
        a <= (Fintype.card S : Real) * wireDist g a s t) := by
  have e := common_caps.{u, v, w} F S
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro a ha s t ne
  have low := mul_le_mul_of_nonneg_left (join_other e.choose e.choose_spec.1 s t ne ha)
    (show 0 <= (Fintype.card S : Real) from Nat.cast_nonneg _)
  have up := other_price e.choose e.choose_spec.1 s ha (e.choose_spec.2 s)
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_one] at up
  linarith only [low, up]

/-- One point works for all placements on these sites. Each nonconstant
    placement gets at least a cardinality fraction of the full scale. -/
theorem exists_uniform_placements (F : Type w) [Field F] (S : Type u)
    [Fintype S] [Nontrivial S] :
    Exists fun g : RingHom (Classes.{u, v, w} S F) NNReal => And (Monotone g)
      (forall a : Real, 0 <= a -> forall (L : Type t) (x : L -> S) (i j : L),
        Not (x j = x i) -> a <= (Fintype.card S : Real) * labelPrice g a (Set.range x)) := by
  have e := exists_separating_point.{u, v, w} F S
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro a ha L x i j ne
  exact (e.choose_spec.2 a ha (x i) (x j) ne).trans (mul_le_mul_of_nonneg_left
    (wireDist_le_labelPrice e.choose e.choose_spec.1 ha (Set.range x)
      (Exists.intro i rfl) (Exists.intro j rfl)) (Nat.cast_nonneg _))

/-- The same ambient point admits a spectral normalization on every
    nonconstant finite placement. The local points all price their
    tensors by restriction of that same ambient functional. -/
theorem exists_common_ambient (F : Type w) [Field F] (S : Type u)
    [Fintype S] [Nontrivial S] :
    Exists fun g : RingHom (Classes.{u, max v t, w} S F) NNReal => And (Monotone g)
      (forall (L : Type t) [Fintype L] (x : L -> S) (i j : L), Not (x j = x i) ->
        Exists fun r : Real => And (0 < r)
          (Exists fun h : RingHom (Classes.{t, v, w} L F) NNReal =>
            And (Monotone h) (forall b, h b = placedValue g x b ^ r))) := by
  have e := exists_separating_point.{u, max v t, w} F S
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro L _ x i j ne
  apply (exists_placed_power_iff_wire x e.choose e.choose_spec.1 i).mpr
  refine Exists.intro j (lt_of_not_ge ?_)
  intro no
  have bad := (e.choose_spec.2 1 zero_le_one (x i) (x j) ne).trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) no)
  exact (zero_lt_one : (0 : Real) < 1).not_ge bad

end TensorGeometry.Classes

end
