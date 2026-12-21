/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ActiveCut

/-!
# Finite weighted cut ranks

The exact formula and the uniform loss under two errors apply to any
finite family of cuts and any nonnegative weights. Each shared label
pays once per cut that separates its readers. Logs are natural.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

open SharedCut

variable {S T W : Type*} {J : W -> Type*}

/-- A cut separates a label if each side has at least one reader. -/
def Separates (p I : S -> Prop) : Prop :=
  And (Exists fun s => And (p s) (I s)) (Exists fun s => And (Not (p s)) (I s))

variable [Fintype T] (c : T -> S -> Prop) (w : T -> Real)

open Classical in
/-- Mass of cuts meeting the reader set on both sides. -/
def mass (I : S -> Prop) : Real :=
  Finset.univ.sum fun t => if Separates (c t) I then w t else 0

variable [Fintype S]

open Classical in
/-- Weighted log rank. At rank zero this uses the Lean convention log 0 = 0.
The multiplicative estimates below prove positivity before taking logarithms. -/
def price {X : S -> Type*} [forall s, Fintype (X s)] (A : Tensor Real X) : Real :=
  Finset.univ.sum fun t => w t * Real.log (flatten (c t) A).rank

variable [Fintype W] [forall j, Fintype (J j)] [forall j, Nonempty (J j)]
variable (I : W -> S -> Prop)

open Classical in
/-- The crossing rank as a product over all labels with unit factors for
the labels whose readers lie on just one side. -/
theorem rank_formula (h : forall j, Exists (I j)) (p : S -> Prop) :
    (flatten p (activeProduct I J)).rank =
      (Finset.univ.prod fun j => if Separates p (I j) then Fintype.card (J j) else 1) := by
  classical
  rw [active_rank I p h]
  let P := crossing (seen p I) (seen (fun s => Not (p s)) I)
  have eq := Finset.prod_subtype (p := P) (F := inferInstance) (Finset.univ.filter P)
    (fun j => by simp) (fun j => Fintype.card (J j))
  rw [Finset.prod_filter] at eq
  exact eq.symm

open Classical in
/-- Each label contributes its log alphabet size on precisely the cuts
that separate its readers. -/
theorem log_rank_formula (h : forall j, Exists (I j)) (p : S -> Prop) :
    Real.log (flatten p (activeProduct I J)).rank =
      (Finset.univ.sum fun j =>
        if Separates p (I j) then Real.log (Fintype.card (J j)) else 0) := by
  classical
  rw [rank_formula I h, Nat.cast_prod, Real.log_prod]
  next =>
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : Separates p (I j) <;> simp [hs]
  next =>
    intro j _
    by_cases hs : Separates p (I j) <;> simp [hs, Fintype.card_ne_zero]

open Classical in
/-- Integrating a product is linear in the separating masses. No
independence or distinctness of the cuts is required. -/
theorem product_price (h : forall j, Exists (I j)) :
    price c w (activeProduct I J) =
      Finset.univ.sum fun j => mass c w (I j) * Real.log (Fintype.card (J j)) := by
  classical
  simp only [price, log_rank_formula I h, Finset.mul_sum, mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hs : Separates (c t) (I j) <;> simp [hs]

open Classical in
/-- The rank loss is charged once per unit of cut mass, regardless of
the number of labels or the number of internal assignments. -/
theorem robust_price (hw : forall t, 0 <= w t) (h : forall j, Exists (I j))
    (Z G : Tensor Real (Active I J))
    {base b q : Nat} {e : Real} (hp : 2 <= base) (hq : 1 <= q)
    (den : forall x, Exists fun k : Int => (base : Real)^b * Z x = k)
    (high : forall x, Exists fun k : Int => G x = (base : Real)^q * k)
    (he : 0 <= e) (hlt : e < 1)
    (err : (Finset.univ.sum fun x => (activeProduct I J x - (Z x + G x))^2) <=
      e^2 * (Finset.univ.sum fun x => (activeProduct I J x)^2)) :
    (Finset.univ.sum fun j => mass c w (I j) * Real.log (Fintype.card (J j))) -
      price c w Z <= Finset.univ.sum w *
        (Real.log ((b + (q : Real)) * Real.log base) -
          Real.log ((q * Real.log base - Real.log 2) * (1-e^2) +
            Real.log 2 - Real.log (1+e))) := by
  classical
  rw [<- product_price (J := J) c w I h]
  unfold price
  rw [<- Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [<- mul_sub]
  exact mul_le_mul_of_nonneg_left
    (active_log_rank I h Z G hp hq den high he hlt err (c t)).2 (hw t)

/-- One actual shared label with a d-symbol alphabet. -/
def label (A : S -> Prop) (d : Nat) :=
  activeProduct (fun _ : Unit => A) (fun _ => Fin d)

open Classical in
/-- A single shared label has rank d or one according to the cut. -/
theorem label_rank {A : S -> Prop} (hA : Exists A) {d : Nat} (hd : 0 < d) (p : S -> Prop) :
    (flatten p (label A d)).rank = if Separates p A then d else 1 := by
  classical
  let : Nonempty (Fin d) := Nonempty.intro (Fin.mk 0 hd)
  unfold label
  have h := rank_formula (J := fun _ : Unit => Fin d) (fun _ => A) (fun _ => hA) p
  rw [Fintype.prod_unique, Fintype.card_fin] at h
  let M := flatten p (activeProduct (fun _ : Unit => A) (fun _ => Fin d))
  exact Eq.trans (congrArg (fun t => @Matrix.rank _ _ Real t _ M)
    (Subsingleton.elim _ _)) h

open Classical in
/-- Cost of one label in terms of the mass of the separating cuts. -/
theorem label_price {A : S -> Prop} (hA : Exists A) {d : Nat} (hd : 0 < d) :
    price c w (label A d) = mass c w A * Real.log d := by
  classical
  simp only [price, mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [label_rank hA hd]
  by_cases h : Separates (c t) A <;> simp [h]

/-- Each cut in the family has a site on both sides. -/
def Proper (c : T -> S -> Prop) : Prop :=
  forall t, And (Nonempty (Subtype (c t))) (Nonempty (Subtype (fun s => Not (c t s))))

universe v

open Classical in
/-- The price of a direct sum is the sum of logs of rank sums, weighted
by the original cuts. This uses the actual tensor direct sum. -/
theorem direct_price {X Y : S -> Type v} [forall s, Fintype (X s)] [forall s, Fintype (Y s)]
    (hc : Proper c) (A : Tensor Real X) (B : Tensor Real Y) :
    price c w (direct A B) = Finset.univ.sum fun t =>
      w t * Real.log (((flatten (c t) A).rank : Real) + (flatten (c t) B).rank) := by
  classical
  unfold price
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [flatten_direct_rank _ (hc t).1 (hc t).2, Nat.cast_add]

/-- The two unit-length threshold intervals for the sites at 0, 1 and 2. -/
def lineCuts (i : Bool) (s : Fin 3) : Prop :=
  if i then s = 0 else Not (s = 2)

/-- First adjacent pair of readers. -/
def firstPair (s : Fin 3) : Prop := Not (s = 2)

/-- Second adjacent pair of readers. -/
def lastPair (s : Fin 3) : Prop := Not (s = 0)

private theorem proper_line : Proper lineCuts := by
  intro i
  cases i <;> exact And.intro (Nonempty.intro (Subtype.mk 0 (by simp [lineCuts])))
    (Nonempty.intro (Subtype.mk 2 (by simp [lineCuts])))

open Classical in
/-- A direct sum violates the maximum rule for the two threshold cuts.
The one-bit allowance on each interval is included. -/
theorem line_example {d : Nat} (hd : 1 < d) :
    let A := label firstPair d
    let B := label lastPair d
    let f := fun _ : Bool => (1 : Real)
    And (price lineCuts f A = Real.log d)
      (And (price lineCuts f B = Real.log d)
        (And (price lineCuts f (direct A B) = 2 * Real.log (d + (1 : Real)))
          (max (price lineCuts f A) (price lineCuts f B) + 2 * Real.log 2 <
            price lineCuts f (direct A B)))) := by
  classical
  let P := firstPair
  let Q := lastPair
  have hp : Exists P := Exists.intro 0 (by simp [P, firstPair])
  have hq : Exists Q := Exists.intro 2 (by simp [Q, lastPair])
  have p0 : Separates (lineCuts true) P :=
    And.intro (Exists.intro 0 (by simp [lineCuts, P, firstPair]))
      (Exists.intro 1 (by simp [lineCuts, P, firstPair]))
  have q1 : Separates (lineCuts false) Q :=
    And.intro (Exists.intro 1 (by simp [lineCuts, Q, lastPair]))
      (Exists.intro 2 (by simp [lineCuts, Q, lastPair]))
  have p1 : Not (Separates (lineCuts false) P) := by
    intro h
    exact h.2.choose_spec.1 h.2.choose_spec.2
  have q0 : Not (Separates (lineCuts true) Q) := by
    intro h
    exact h.1.choose_spec.2 h.1.choose_spec.1
  have dpos : 0 < d := by omega
  have dx : (1 : Real) < d := by exact_mod_cast hd
  have dg : (0 : Real) < d := by linarith
  have strict : Real.log d + 2 * Real.log 2 < 2 * Real.log (d + (1 : Real)) := by
    have lt : (d : Real) * 2^2 < (d + (1 : Real))^2 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr dx)]
    have h := Real.log_lt_log (by positivity) lt
    rw [Real.log_mul dg.ne' (by norm_num), Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  have ap : price lineCuts (fun _ => 1) (label P d) = Real.log d := by
    rw [label_price _ _ hp dpos]
    rw [mass, Fintype.sum_bool]
    simp [p0, p1]
  have bp : price lineCuts (fun _ => 1) (label Q d) = Real.log d := by
    rw [label_price _ _ hq dpos]
    rw [mass, Fintype.sum_bool]
    simp [q0, q1]
  have sum : price lineCuts (fun _ => 1) (direct (label P d) (label Q d)) =
      2 * Real.log (d + (1 : Real)) := by
    rw [direct_price _ _ proper_line, Fintype.sum_bool]
    rw [label_rank hp dpos, label_rank hq dpos, label_rank hp dpos, label_rank hq dpos]
    simp [p0, p1, q0, q1, add_comm (1 : Real), two_mul]
  refine And.intro ap (And.intro bp (And.intro sum ?_))
  rw [ap, bp, sum, max_self]
  exact strict

end WeightedCut

end TensorGeometry

end
