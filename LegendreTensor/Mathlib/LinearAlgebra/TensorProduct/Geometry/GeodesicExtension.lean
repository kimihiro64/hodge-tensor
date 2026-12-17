/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExtensionTest
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireCoupling

/-!
# Geodesic extension using a common distribution of retractions

Within the family of extensions of a fixed point, one point lies below
the weighted geometric mean of any finite collection of points. Applying
this to retractions gives simultaneous costs for every new tensor. With
two retractions the triangle inequality forces both segment distances.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w t r

variable {W : Type r} [Fintype W] {m : W -> Real}

private theorem prodPowers (hm : forall j, 0 <= m j) (one : Finset.univ.sum m = 1)
    (b : NNReal) : Finset.univ.prod (fun j => b ^ m j) = b := by
  classical
  have step (s : Finset W) : s.prod (fun j => b ^ m j) = b ^ (s.sum m) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, NNReal.rpow_zero]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih,
        NNReal.rpow_add_of_nonneg b (hm j) (Finset.sum_nonneg (fun i _ => hm i))]
  rw [step, one, NNReal.rpow_one]

section Average

variable {I : Type t} {S : Type u} {F : Type w} [Fintype I] [Fintype S] [Field F]
    [Nonempty S]

/-- The geometric mean need not be additive. There is a single
    monotone semiring map below it with the prescribed old values. -/
theorem exists_geometric_extension (x : I -> S)
    (f : RingHom (Classes.{t, v, w} I F) NNReal) (hf : Monotone f)
    (g : W -> RingHom (Classes.{u, max v t, w} S F) NNReal)
    (hg : forall j, Monotone (g j)) (old : forall j a, g j (regroup x a) = f a)
    (hm : forall j, 0 <= m j) (one : Finset.univ.sum m = 1) :
    Exists fun h : RingHom (Classes.{u, max v t, w} S F) NNReal =>
      And (Monotone h) (And (forall a, h (regroup x a) = f a)
        (forall b, h b <= Finset.univ.prod (fun j => (g j b) ^ m j))) := by
  let A := Classes.{t, v, w} I F
  let B := Classes.{u, max v t, w} S F
  let C : B -> NNReal := fun b => Finset.univ.prod fun j => (g j b) ^ m j
  have mono : Monotone C := fun _ _ le =>
    Finset.prod_le_prod (fun j _ => NNReal.rpow_le_rpow (hg j le) (hm j))
  have eq (a : A) : C (regroup x a) = f a := by
    simp only [C, old]
    exact prodPowers hm one _
  have mul (b c : B) : C (b*c) = C b * C c := by
    simp only [C, map_mul, NNReal.mul_rpow, Finset.prod_mul_distrib]
  have nat (n : Nat) : C (n : B) = n := by
    simp only [C, map_natCast]
    exact prodPowers hm one _
  let p := fun b => (C b : Real)
  have test : ExtensionTest x f (id : B -> B) p := by
    intro b t hb
    have same : (C b : Real) = t := by
      induction hb with
      | nat n => rw [nat, NNReal.coe_natCast]
      | input i _ =>
        cases i with
        | inl a => exact congrArg (fun z : NNReal => (z : Real)) (eq a)
        | inr b => rfl
      | mul _ _ l r => rw [mul, NNReal.coe_mul, l, r]
    intro a ha
    rw [<- same, <- eq a]
    exact NNReal.coe_le_coe.mpr (mono ha)
  have e := (exists_extension_iff x f hf id p (fun b => (C b).2)).mpr test
  exact Exists.intro e.choose (And.intro e.choose_spec.1
    (And.intro e.choose_spec.2.1 (fun b => NNReal.coe_le_coe.mp (e.choose_spec.2.2 b))))

end Average

variable {I S : Type u} {F : Type w} [Fintype I] [Fintype S] [Field F]

/-- Preserving all tensor values under placement preserves the old
    wire distances at every scale. -/
theorem wire_of_extension (x : I -> S)
    (f : RingHom (Classes.{u, max v u, w} I F) NNReal)
    (g : RingHom (Classes.{u, max v u, w} S F) NNReal) (hg : Monotone g)
    (old : forall a, g (regroup x a) = f a) (a : Real) (i j : I) :
    wireDist g a (x i) (x j) = wireDist f a i j := by
  let p := fun b => Or (b = i) (b = j)
  let q := fun b => Or (b = x i) (b = x j)
  have image : readerImage x p = q := by
    funext s
    apply propext
    constructor
    case mp =>
      intro h
      rw [<- h.choose_spec.2]
      exact h.choose_spec.1.imp (congrArg x) (congrArg x)
    case mpr =>
      intro h
      exact Or.elim h (fun r => Exists.intro i (And.intro (Or.inl rfl) r.symm))
        (fun r => Exists.intro j (And.intro (Or.inr rfl) r.symm))
  have eq : bitPrice g a (regroup x (ofTensor (shared F p binaryZero.{max v u}))) =
      labelPrice f a p := by rw [bitPrice, old]; rfl
  rw [regroup_shared, image, bitPrice_shared g hg a q (x i) (Or.inl rfl),
    Fintype.card_ulift, Fintype.card_ulift, Fintype.card_fin, Nat.cast_two,
    div_self (Real.log_pos (show (1 : Real) < 2 from one_lt_two)).ne', mul_one] at eq
  exact eq

private theorem wireMean (g : W -> RingHom (Classes.{u, v, w} S F) NNReal)
    (hg : forall j, Monotone (g j))
    (h : RingHom (Classes.{u, v, w} S F) NNReal) (hh : Monotone h)
    (bound : forall b, h b <= Finset.univ.prod (fun j => (g j b) ^ m j))
    (a : Real) (ha : 0 <= a) (p q : S) :
    wireDist h a p q <= Finset.univ.sum (fun j => m j * wireDist (g j) a p q) := by
  let P := fun s => Or (s = p) (s = q)
  let T := ofTensor (shared F P binaryZero.{v})
  have pos (k : RingHom (Classes.{u, v, w} S F) NNReal) (hk : Monotone k) :
      0 < (k T : Real) := by
    have l := hk (one_le_shared F P p (Or.inl rfl) binaryZero.{v})
    rw [map_one] at l
    exact NNReal.coe_lt_coe.mpr (zero_lt_one.trans_le l)
  have le := NNReal.coe_le_coe.mpr (bound T)
  rw [NNReal.coe_prod] at le
  have logs := Real.log_le_log (pos h hh) le
  have nz (j : W) : Not (((g j T ^ m j : NNReal) : Real) = 0) := by
    rw [NNReal.coe_rpow]
    exact (Real.rpow_pos_of_pos (pos _ (hg j)) _).ne'
  rw [Real.log_prod (fun j _ => nz j)] at logs
  have k := div_nonneg ha (Real.log_pos (show (1 : Real) < 2 from one_lt_two)).le
  refine (mul_le_mul_of_nonneg_left logs k).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [NNReal.coe_rpow, Real.log_rpow (pos _ (hg j))]
  exact mul_left_comm _ _ _

variable [Nonempty S]

/-- Choose any joint law of retractions to the old sites. One extension
    pays at most the geometric mean for all tensors and the corresponding
    arithmetic mean for every pair of sites at every nonnegative scale. -/
theorem exists_retraction_mean (x : I -> S)
    (f : RingHom (Classes.{u, max v u, w} I F) NNReal) (hf : Monotone f)
    (r : W -> S -> I) (left : forall j i, r j (x i) = i)
    (hm : forall j, 0 <= m j) (one : Finset.univ.sum m = 1) :
    Exists fun h : RingHom (Classes.{u, max v u, w} S F) NNReal =>
      And (Monotone h) (And (forall b, h (regroup x b) = f b)
        (And (forall b, h b <= Finset.univ.prod (fun j => (f (regroup (r j) b)) ^ m j))
          (forall a : Real, 0 <= a -> forall p q,
            wireDist h a p q <= Finset.univ.sum
              (fun j => m j * wireDist f a (r j p) (r j q))))) := by
  have sur (j) : Function.Surjective (r j) := fun i => Exists.intro (x i) (left j i)
  have t := fun j => exists_wire_pullback.{u, max v u, w, u} (r j) (sur j) f hf
  let g := fun j => (t j).choose
  have hg (j) : Monotone (g j) := (t j).choose_spec.1
  have price (j b) : g j b = f (regroup (r j) b) := (t j).choose_spec.2.1 b
  have old (j b) : g j (regroup x b) = f b := by
    rw [price, regroup_comp, show (fun i => r j (x i)) = id from funext (left j),
      regroup_id]
  have e := exists_geometric_extension x f hf g hg old hm one
  have l := e.choose_spec
  refine Exists.intro e.choose (And.intro l.1 (And.intro l.2.1 (And.intro ?_ ?_)))
  next =>
    intro b
    simpa only [price] using l.2.2 b
  next =>
    intro a ha p q
    refine (wireMean g hg _ l.1 l.2.2 a ha p q).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun d => m j * d) ((t j).choose_spec.2.2 a p q)

omit [Nonempty S] in
/-- A site sent only to two endpoints lies exactly at its marginal
    fraction on their segment. The same point can serve many such sites. -/
theorem fraction_of_mean (x : I -> S)
    (f : RingHom (Classes.{u, max v u, w} I F) NNReal) (hf : Monotone f)
    (g : RingHom (Classes.{u, max v u, w} S F) NNReal) (hg : Monotone g)
    (old : forall b, g (regroup x b) = f b)
    (r : W -> S -> I) (left : forall j i, r j (x i) = i)
    (one : Finset.univ.sum m = 1) {a : Real} (ha : 0 <= a)
    (bound : forall p q, wireDist g a p q <=
      Finset.univ.sum (fun j => m j * wireDist f a (r j p) (r j q)))
    (z : S) (p q : I) (coin : W -> Bool) (ends : forall j, r j z = cond (coin j) q p)
    (s : Real) (mass : Finset.univ.sum (fun j => if coin j then m j else 0) = s) :
    AtFraction g a (x p) (x q) z s := by
  have sym (i j) : wireDist f a i j = wireDist f a j i :=
    (wirePseudoMetric f hf ha).dist_comm _ _
  have self (i) : wireDist f a i i = 0 := (wirePseudoMetric f hf ha).dist_self _
  have lo : wireDist g a z (x p) <= s * wireDist f a q p := by
    refine (bound z (x p)).trans (le_of_eq ?_)
    rw [<- mass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [ends, left]
    cases coin j <;> simp [self]
  have hi : wireDist g a z (x q) <= (1-s) * wireDist f a q p := by
    refine (bound z (x q)).trans (le_of_eq ?_)
    rw [<- mass, <- one, <- Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [ends, left]
    cases coin j <;> simp [self, sym p q]
  have triangle := wireDist_triangle g hg ha (x q) z (x p)
  have flip : wireDist g a (x q) z = wireDist g a z (x q) :=
    (wirePseudoMetric g hg ha).dist_comm _ _
  have keep := wire_of_extension x f g hg old a q p
  rw [flip, keep] at triangle
  unfold AtFraction
  rw [keep]
  exact And.intro (le_antisymm hi (by linarith only [triangle, lo]))
    (le_antisymm lo (by linarith only [triangle, hi]))

/-- Adjoin one fresh site at any prescribed fraction. All old tensor
    values are retained and the same extension works at every scale. -/
theorem exists_geodesic_extension
    (f : RingHom (Classes.{u, max v u, w} I F) NNReal) (hf : Monotone f)
    (p q : I) (s : Real) (hs : 0 <= s) (ht : s <= 1) :
    Exists fun g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal =>
      And (Monotone g) (And (forall b, g (regroup some b) = f b)
        (forall a : Real, 0 <= a -> AtFraction g a (some p) (some q) none s)) := by
  let m := fun t : Bool => if t then s else 1-s
  let r := fun t : Bool => fun z : Option I => z.elim (cond t q p) id
  have left (t i) : r t (some i) = i := rfl
  have hm (t : Bool) : 0 <= m t := by
    cases t with
    | false => exact sub_nonneg.mpr ht
    | true => exact hs
  have one : Finset.univ.sum m = 1 := by simp [m]
  have mass : Finset.univ.sum (fun j : Bool => if id j then m j else 0) = s := by simp [m]
  have e := exists_retraction_mean some f hf r left hm one
  have h := e.choose_spec
  refine Exists.intro e.choose (And.intro h.1 (And.intro h.2.1 ?_))
  intro a ha
  exact fraction_of_mean some f hf e.choose h.1 h.2.1 r left one ha
    (h.2.2.2 a ha) none p q id (fun _ => rfl) s mass

/-- Exact extension in terms of two lengths at any nonnegative scale.
    This also covers coincident endpoints and zero old distance. -/
theorem exists_extension_lengths
    (f : RingHom (Classes.{u, max v u, w} I F) NNReal) (hf : Monotone f)
    (p q : I) {a l r : Real} (ha : 0 <= a) (hl : 0 <= l) (hr : 0 <= r)
    (sum : l + r = wireDist f a p q) :
    Exists fun g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal =>
      And (Monotone g) (And (forall b, g (regroup some b) = f b)
        (And (wireDist g a (some p) none = l) (wireDist g a none (some q) = r))) := by
  have frac : Exists fun s : Real => And (0 <= s) (And (s <= 1) (s * (l+r) = l)) := by
    rcases (add_nonneg hl hr).eq_or_lt with z | pos
    case inl => exact Exists.intro 0 (And.intro le_rfl (And.intro zero_le_one (by linarith)))
    case inr =>
      refine Exists.intro (l / (l+r)) (And.intro (div_nonneg hl pos.le) (And.intro ?_ ?_))
      next => exact (div_le_one pos).mpr (le_add_of_nonneg_right hr)
      next => exact ((div_eq_iff pos.ne').mp rfl).symm
  let s := frac.choose
  have e := exists_geodesic_extension f hf p q s frac.choose_spec.1 frac.choose_spec.2.1
  let g := e.choose
  have h := e.choose_spec
  have d : wireDist g a (some q) (some p) = l+r := by
    rw [wire_of_extension some f g h.1 h.2.1 a q p, sum]
    exact (wirePseudoMetric f hf ha).dist_comm _ _
  have z : AtFraction g a (some p) (some q) none s := h.2.2 a ha
  unfold AtFraction at z
  rw [d, frac.choose_spec.2.2] at z
  have flip : wireDist g a (some p) none = wireDist g a none (some p) :=
    (wirePseudoMetric g h.1 ha).dist_comm _ _
  refine Exists.intro g (And.intro h.1 (And.intro h.2.1 (And.intro (flip.trans z.2) ?_)))
  rw [z.1, sub_mul, one_mul, frac.choose_spec.2.2]
  ring

end TensorGeometry.Classes

end
