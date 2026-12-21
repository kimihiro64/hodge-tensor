/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularComparison
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Semiring

/-!
# The modular preorder on rational tensor classes

Definition 5.1 of Arithmetic tensor geometry (11 December 2026) on
dyadic tensors in fixed bases. The natural height slope is chosen once
for all large powers, after the copy rate and precision are specified.
The transitivity proof is the substitution step of Lemma 5.2.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Modular

open Sweep

universe u v w

variable {A : Type u} {X Y Z : A -> Type v}

/-- Dyadic coefficients in the given bases. -/
def Dyadic (T : Tensor Real X) : Prop :=
  forall x, Exists fun d => Cleared 2 d (T x)

/-- Alphabet at each site of the grouped nth power. -/
abbrev Words (X : A -> Type v) (n : Nat) (i : A) := Fin n -> X i

/-- Grouping the copies by site gives one coefficient product per assignment. -/
def power (T : Tensor Real X) (n : Nat) : Tensor Real (Words X n) :=
  fun x => Finset.univ.prod fun j => T (fun i => x i j)

/-- Real copy budget 2^(eps n), with eps measured in bits. -/
def budget (eps : Real) (n : Nat) : Real :=
  Real.exp (eps * n * Real.log 2)

variable [Fintype A] [forall i, Fintype (X i)] [forall i, Fintype (Y i)]
    [forall i, Fintype (Z i)]

/-- Definition 5.1 on dyadic representatives at two or more sites.
For each positive copy rate and integral precision rate, one height
slope and a starting power suffice for every subsequent power. -/
def Order (T : Tensor Real X) (U : Tensor Real Y) : Prop :=
  And (2 <= Fintype.card A) (And (Dyadic T) (And (Dyadic U)
    (forall eps : Real, 0 < eps -> forall c : Nat, 0 < c ->
      Exists fun H : Nat => Exists fun N : Nat => forall n : Nat, N <= n ->
        Test (budget eps n) (H * n) (c * n) (power T n) (power U n))))

theorem budget_split (eps : Real) (n : Nat) :
    budget (eps / 2) n * budget (eps / 2) n = budget eps n := by
  unfold budget
  rw [<- Real.exp_add]
  congr 1
  ring

theorem budget_bound {eps : Real} {k : Nat} (h : eps <= k) (n : Nat) :
    budget eps n <= (2 : Real) ^ (k * n) := by
  have t : Real.exp (((k * n : Nat) : Real) * Real.log 2) = (2 : Real) ^ (k * n) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : Real) < 2)]
  rw [<- t, budget, Real.exp_le_exp, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    (Real.log_pos one_lt_two).le

omit [Fintype A] in
/-- A single exponential rate bounds every site dimension in the powers. -/
theorem alphabet_bound [Finite A] (Y : A -> Type v) [forall i, Fintype (Y i)] :
    Exists fun a : Nat => forall n i,
      (Fintype.card (Words Y n i) : Real) <= 2 ^ (a * n) := by
  let _ := Fintype.ofFinite A
  refine Exists.intro (Finset.univ.sum fun i => Fintype.card (Y i)) ?_
  intro n i
  have cap := Finset.single_le_sum (f := fun j => Fintype.card (Y j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have p := Nat.pow_le_pow_left (cap.trans (Nat.lt_two_pow_self.le)) n
  change (Fintype.card (Fin n -> Y i) : Real) <= _
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact_mod_cast p

variable {T : Tensor Real X} {U : Tensor Real Y} {V : Tensor Real Z}

/-- The same tensor in the same bases passes using one identity restriction. -/
theorem Order.refl (sites : 2 <= Fintype.card A) (h : Dyadic T) : Order T T := by
  refine And.intro sites (And.intro h (And.intro h ?_))
  intro eps he c _
  refine Exists.intro 0 (Exists.intro 0 ?_)
  intro n _
  refine Exists.intro PUnit.{v+1} (Exists.intro inferInstance (And.intro ?_ ?_))
  next =>
    rw [Fintype.card_punit, Nat.cast_one, budget]
    exact Real.one_le_exp (mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg _))
      (Real.log_pos one_lt_two).le)
  next =>
    refine Exists.intro (fun _ => identity Real (Words X n)) (And.intro ?_ ?_)
    next =>
      intro _ i y x
      simp only [identity]
      split
      next => exact height_one _
      next => exact height_zero _
    next =>
      intro x
      simp only [batch, actIdentity, Fintype.sum_unique]
      exact Approx.refl _ _

omit [forall i, Fintype (X i)] in
/-- In a chain of comparisons the copy exponents add. The intermediate
accuracy pays for all outer coordinates, copies and matrix entries. -/
theorem Order.trans (outer : Order T U) (inner : Order U V) : Order T V := by
  classical
  refine And.intro outer.1 (And.intro outer.2.1 (And.intro inner.2.2.1 ?_))
  intro eps he c _
  have half : 0 < eps / 2 := by linarith
  refine Exists.elim (alphabet_bound Y) (fun a hA => ?_)
  refine Exists.elim (exists_nat_gt (eps / 2)) (fun m hm => ?_)
  refine Exists.elim (outer.2.2.2 (eps / 2) half (c + 1) (Nat.succ_pos _))
    (fun h out => ?_)
  let s := Fintype.card A
  let k := h * s + (c + 1 + m + a * s)
  have kp : 0 < k := by unfold k; omega
  refine Exists.elim (inner.2.2.2 (eps / 2) half k kp) (fun b ins => ?_)
  refine Exists.elim out (fun n1 ho => ?_)
  refine Exists.elim ins (fun n2 hi => ?_)
  refine Exists.intro (h + b + a) (Exists.intro (max 1 (max n1 n2)) ?_)
  intro n large
  have hn : 1 <= n := (le_max_left _ _).trans large
  have both := (le_max_right _ _).trans large
  have first := ho n ((le_max_left _ _).trans both)
  have second := hi n ((le_max_right _ _).trans both)
  have firstRate : c * n + 1 <= (c + 1) * n := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_left hn _
  have secondRate :
      h * n * Fintype.card A + (c * n + 1 + m * n + a * n * Fintype.card A)
        <= k * n := by
    unfold k s
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_right_comm h (Fintype.card A) n, Nat.mul_right_comm a (Fintype.card A) n]
    exact Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_right firstRate _) _) _
  have composed := substitute (hA n) (budget_bound hm.le n)
    (first.weaken firstRate) (second.weaken secondRate)
  rw [budget_split, <- Nat.add_mul, <- Nat.add_mul] at composed
  exact composed

/-- The grouped power of a matrix acts on all letters of its own leg. -/
def wordMap (f : LocalMap Real Y X) (n : Nat) : LocalMap Real (Words Y n) (Words X n) :=
  fun i x y => Finset.univ.prod fun j => f i (x j) (y j)

omit [forall i, Fintype (X i)] in
/-- Tensor powers commute with the local action, in the same bases. -/
theorem act_wordMap (f : LocalMap Real Y X) (n : Nat) (U : Tensor Real Y) :
    act (wordMap f n) (power U n) = power (act f U) n := by
  classical
  let flip : Equiv ((i : A) -> Words Y n i) (Fin n -> (i : A) -> Y i) :=
    { toFun := fun y j i => y i j
      invFun := fun y i j => y j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  funext x
  unfold power act
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv flip _ _ ?_
  intro y
  rw [Finset.prod_mul_distrib]
  unfold kernel wordMap
  rw [Finset.prod_comm]
  rfl

open Classical in
/-- Scale a single site's map. The scalar is paid exactly once. -/
def onSite (o : A) (r : Real) (f : LocalMap Real Y X) : LocalMap Real Y X :=
  fun i x y => (if i = o then r else 1) * f i x y

omit [forall i, Fintype (X i)] in
theorem act_onSite (o : A) (r : Real) (f : LocalMap Real Y X)
    (U : Tensor Real Y) (x : (i : A) -> X i) :
    act (onSite o r f) U x = r * act f U x := by
  classical
  simp only [act, kernel, onSite, Finset.prod_mul_distrib, Fintype.prod_ite_eq',
    Finset.mul_sum, mul_assoc]

/-- An arbitrary finite real array has a uniform exponential upper bound. -/
theorem finite_bound {J : Type w} [Finite J] (f : J -> Real) :
    Exists fun k : Nat => forall j, |f j| <= (2 : Real) ^ k := by
  let _ := Fintype.ofFinite J
  let k := Finset.univ.sum fun j => Nat.ceil |f j|
  refine Exists.intro k ?_
  intro j
  have h : Nat.ceil |f j| <= k := Finset.single_le_sum (f := fun j => Nat.ceil |f j|)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h.trans Nat.lt_two_pow_self.le)

/-- Dyadic approximation with a controlled denominator and magnitude. -/
theorem round_unit {r : Real} (hr : 0 <= r) (le : r <= 1) (d : Nat) :
    Exists fun t => And (Height d t) (|r - t| * (2 : Real) ^ d <= 1) := by
  let b := (2 : Real) ^ d
  have hb : 0 < b := pow_pos (by norm_num) _
  have big : 1 <= b := by simpa only [pow_zero] using two_mono (Nat.zero_le d)
  let z := Int.floor (r * b)
  let t := (z : Real) / b
  have eq : t * b = (z : Real) := div_mul_cancel_of_imp (fun a => (hb.ne' a).elim)
  have hz : 0 <= z := Int.floor_nonneg.mpr (mul_nonneg hr hb.le)
  have ht : 0 <= t := div_nonneg (by exact_mod_cast hz : (0 : Real) <= z) hb.le
  have tr : t <= r := le_of_mul_le_mul_right (eq.le.trans (Int.floor_le _)) hb
  refine Exists.intro t (And.intro (And.intro ?_ ?_) ?_)
  next =>
    refine Exists.intro z ?_
    rw [pow_zero, one_mul, mul_comm]
    exact eq
  next =>
    rw [abs_of_nonneg ht]
    exact (tr.trans le).trans big
  next =>
    rw [abs_of_nonneg (sub_nonneg.mpr tr), sub_mul]
    change r * b - t * b <= 1
    rw [eq]
    have a : r * b < (z : Real) + 1 := Int.lt_floor_add_one _
    linarith

omit [forall i, Fintype (X i)] in
/-- A uniformly bounded dyadic map followed by one bounded scalar can be
simulated on all powers. Only the common scalar is rounded. -/
theorem Order.of_scaled [forall i, Finite (X i)] (sites : 2 <= Fintype.card A)
    (ht : Dyadic T) (hu : Dyadic U)
    (f : LocalMap Real Y X) {h : Nat} (hf : Bounded h f) {r : Real}
    (hr : 0 <= r) (le : r <= 1)
    (eq : forall x, T x = r * act f U x) : Order T U := by
  classical
  let _ : forall i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  refine And.intro sites (And.intro ht (And.intro hu ?_))
  intro eps he c _
  have someSite : Nonempty A := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) sites)
  let o := Classical.choice someSite
  refine Exists.elim (finite_bound (act f U)) (fun k cap => ?_)
  refine Exists.intro (c + k + h) (Exists.intro 0 ?_)
  intro n _
  have rpow : r ^ n <= 1 := by
    induction n with
    | zero => exact (pow_zero r).le
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul (ih (Nat.zero_le n)) le hr zero_le_one).trans (one_mul _).le
  refine Exists.elim (round_unit (pow_nonneg hr n) rpow ((c + k) * n)) (fun t good => ?_)
  refine Exists.intro PUnit.{v+1} (Exists.intro inferInstance (And.intro ?_ ?_))
  next =>
    rw [Fintype.card_punit, Nat.cast_one, budget]
    exact Real.one_le_exp (mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg _))
      (Real.log_pos one_lt_two).le)
  next =>
    refine Exists.intro (fun _ => onSite o t (wordMap f n)) (And.intro ?_ ?_)
    next =>
      intro _ i x y
      have p : Height (h * n) (wordMap f n i x y) := by
        simpa only [Finset.card_univ, Fintype.card_fin, wordMap] using
          height_product Finset.univ (fun j => f i (x j) (y j)) (fun j => hf i _ _)
      have q : Height ((c + k) * n) (if i = o then t else 1) := by
        split
        next => exact good.1
        next => exact height_one _
      rw [Nat.add_mul]
      exact q.mul p
    next =>
      intro x
      simp only [batch, Fintype.sum_unique, act_onSite, act_wordMap]
      let v := power (act f U) n x
      have hx : power T n x = r ^ n * v := by
        simp only [v, power, eq, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      have vmax : |v| <= (2 : Real) ^ (k * n) := by
        unfold v power
        rw [Finset.abs_prod, pow_mul]
        have aux (s : Finset (Fin n)) :
            s.prod (fun j => |act f U (fun i => x i j)|) <= ((2 : Real) ^ k) ^ s.card := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
            exact mul_le_mul (cap _) ih
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) (pow_nonneg (by norm_num) _)
        simpa only [Finset.card_univ, Fintype.card_fin] using aux Finset.univ
      refine Exists.intro 0 (And.intro (grid_zero _ _) ?_)
      rw [sub_zero, hx, <- sub_mul, abs_mul]
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left vmax (abs_nonneg _)) (pow_nonneg (by norm_num) _))
      rw [mul_assoc, <- pow_add, Nat.add_comm (k * n), <- Nat.add_mul]
      exact good.2

/-- Clear a finite family of rational coefficients by one positive
integer. The resulting integer family has a common finite height. -/
theorem clear_family {J : Type w} [Finite J] (f : J -> Rat) :
    Exists fun D : Nat => And (0 < D)
      (Exists fun h : Nat => forall j, Height h ((D : Real) * (f j : Real))) := by
  let _ := Fintype.ofFinite J
  let D := Finset.univ.prod fun j => (f j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (f j).den_pos
  refine Exists.intro D (And.intro hD ?_)
  refine Exists.elim (finite_bound (fun j => (D : Real) * (f j : Real))) (fun h cap => ?_)
  refine Exists.intro h (fun j => And.intro ?_ (cap j))
  have p : Dvd.dvd (f j).den D :=
    Finset.dvd_prod_of_mem (fun k => (f k).den) (Finset.mem_univ j)
  have q : Grid 2 0 ((D : Real) * (f j : Real)) := by
    refine Exists.elim p (fun b eq => ?_)
    refine Exists.intro ((b : Int) * (f j).num) ?_
    have pos : (0 : Real) < (f j).den := Nat.cast_pos.mpr (f j).den_pos
    rw [eq, Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast, pow_zero, one_mul,
      mul_comm _ (b : Real), mul_assoc, mul_comm ((f j).den : Real),
      div_mul_cancel_of_imp (fun z => (pos.ne' z).elim)]
  exact q.cleared _

omit [forall i, Fintype (X i)] in
/-- Exact rational restrictions imply the modular relation. Clear the
local matrices once, and round only the reciprocal of the resulting
common multiplier on each power. -/
theorem Order.of_rational [forall i, Finite (X i)] (sites : 2 <= Fintype.card A)
    (ht : Dyadic T) (hu : Dyadic U)
    (g : LocalMap Rat Y X)
    (eq : act (fun i x y => (g i x y : Real)) U = T) : Order T U := by
  classical
  let _ : forall i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  let J := Sigma fun i => Prod (X i) (Y i)
  let entries (j : J) := g j.1 j.2.1 j.2.2
  refine Exists.elim (clear_family entries) (fun D data => ?_)
  refine Exists.elim data.2 (fun h cap => ?_)
  let f : LocalMap Real Y X := fun i x y => (D : Real) * (g i x y : Real)
  have hf : Bounded h f := fun i x y => cap (Sigma.mk i (x,y))
  let b := (D : Real) ^ Fintype.card A
  have hb : 1 <= b := by
    have d : 1 <= D := data.1
    have m := Nat.pow_le_pow_left d (Fintype.card A)
    rw [one_pow] at m
    unfold b
    exact_mod_cast m
  have bp := zero_lt_one.trans_le hb
  have inv : 1 / b * b = 1 := div_mul_cancel_of_imp (fun a => (bp.ne' a).elim)
  have small : 1 / b <= 1 :=
    le_of_mul_le_mul_right (inv.le.trans (by simpa using hb : 1 <= 1 * b)) bp
  refine Order.of_scaled sites ht hu f hf (div_nonneg zero_le_one bp.le) small ?_
  intro x
  have a : act f U x = b * T x := by
    rw [<- eq]
    simp only [act, f, kernel, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, b, Finset.mul_sum, mul_assoc]
  rw [a, <- mul_assoc, inv, one_mul]

/-- Real coordinates of an array over the rationals. -/
def embed (P : Presentation.{u, v, 0} A Rat) : Tensor Real P.alphabet :=
  fun x => (P.coeff x : Real)

variable {P Q : Presentation.{u, v, 0} A Rat}

/-- Conversion of the rational local action to the dyadic comparison. -/
theorem of_exact (sites : 2 <= Fintype.card A)
    (hp : Dyadic (embed P)) (hq : Dyadic (embed Q))
    (h : Classes.ofRep P <= Classes.ofRep Q) : Order (embed P) (embed Q) := by
  classical
  have r := Classes.ofRep_le.mp h
  refine Exists.elim r (fun g hg => ?_)
  apply Order.of_rational sites hp hq g
  funext x
  unfold embed
  rw [<- hg]
  simp only [act, kernel, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]

private theorem scalar_image (o : A) (q : Rat) (V : Tensor Rat X) :
    Restricts (fun x => q * V x) V := by
  classical
  refine Exists.intro (fun i x y =>
    (if i = o then q else 1) * identity Rat X i x y) ?_
  funext x
  have h := congrFun (actIdentity V) x
  change _ = q * V x
  exact Eq.trans (show _ = q * act (identity Rat X) V x by
    simp only [act, kernel, Finset.prod_mul_distrib, Fintype.prod_ite_eq',
      Finset.mul_sum, mul_assoc]) (congrArg (fun t => q * t) h)

/-- Every rational class at a nonempty set of sites has a dyadic representative. -/
theorem dyadic_rep (o : A) (a : Classes.{u, v, 0} A Rat) :
    Exists fun P => And (Classes.ofRep P = a) (Dyadic (embed P)) := by
  classical
  induction a using Classes.induction with
  | h U =>
    refine Exists.elim (clear_family U.coeff) (fun D data => ?_)
    let V : Presentation.{u, v, 0} A Rat :=
      { alphabet := U.alphabet
        coeff := fun x => (D : Rat) * U.coeff x }
    refine Exists.intro V (And.intro ?_ ?_)
    next =>
      apply le_antisymm
      next => exact Classes.ofRep_le.mpr (scalar_image o D U.coeff)
      next =>
        apply Classes.ofRep_le.mpr
        have p : (0 : Rat) < D := Nat.cast_pos.mpr data.1
        have m := scalar_image o (1 / (D : Rat)) V.coeff
        have eq : (fun x => (1 / (D : Rat)) * V.coeff x) = U.coeff := by
          funext x
          change 1 / (D : Rat) * (D * U.coeff x) = U.coeff x
          rw [<- mul_assoc, div_mul_cancel_of_imp (fun z => (p.ne' z).elim), one_mul]
        rw [eq] at m
        exact m
    next =>
      intro x
      refine Exists.intro data.2.choose ?_
      change Cleared 2 _ ((((D : Rat) * U.coeff x) : Rat) : Real)
      rw [Rat.cast_mul, Rat.cast_natCast]
      exact (data.2.choose_spec x).1

/-- The modular relation on the existing quotient by mutual restriction.
The order on that quotient remains the ordinary restriction order. -/
def ClassOrder (a b : Classes.{u, v, 0} A Rat) : Prop :=
  Exists fun P => Exists fun Q => And (Classes.ofRep P = a)
    (And (Classes.ofRep Q = b) (Order (embed P) (embed Q)))

variable {a b c : Classes.{u, v, 0} A Rat}

/-- Any dyadic representatives test the very same relation. -/
theorem classOrder_iff (hp : Dyadic (embed P)) (hq : Dyadic (embed Q)) :
    ClassOrder (Classes.ofRep P) (Classes.ofRep Q) <-> Order (embed P) (embed Q) := by
  constructor
  next =>
    intro r
    refine Exists.elim r (fun X hx => ?_)
    refine Exists.elim hx (fun Y hy => ?_)
    have h := hy.2.2
    exact ((of_exact h.1 hp h.2.1 hy.1.ge).trans h).trans
      (of_exact h.1 h.2.2.1 hq hy.2.1.le)
  next =>
    intro h
    exact Exists.intro P (Exists.intro Q (And.intro rfl (And.intro rfl h)))

theorem ClassOrder.of_le (sites : 2 <= Fintype.card A) (h : a <= b) : ClassOrder a b := by
  let o := Classical.choice (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) sites))
  refine Exists.elim (dyadic_rep o a) (fun P hp => ?_)
  refine Exists.elim (dyadic_rep o b) (fun Q hq => ?_)
  refine Exists.intro P (Exists.intro Q (And.intro hp.1 (And.intro hq.1 ?_)))
  exact of_exact sites hp.2 hq.2 (hp.1.le.trans (h.trans hq.1.ge))

theorem ClassOrder.refl (sites : 2 <= Fintype.card A) (a : Classes.{u, v, 0} A Rat) :
    ClassOrder a a := ClassOrder.of_le sites le_rfl

theorem ClassOrder.trans (ab : ClassOrder a b) (bc : ClassOrder b c) : ClassOrder a c := by
  refine Exists.elim ab (fun P ha => ?_)
  refine Exists.elim ha (fun Q left => ?_)
  refine Exists.elim bc (fun U hb => ?_)
  refine Exists.elim hb (fun V right => ?_)
  have m := of_exact left.2.2.1 left.2.2.2.2.1 right.2.2.2.1
    (left.2.1.le.trans right.1.ge)
  exact Exists.intro P (Exists.intro V (And.intro left.1 (And.intro right.2.1
    ((left.2.2.trans m).trans right.2.2))))

end TensorGeometry.Modular

end
