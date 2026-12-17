/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SiteContraction

/-!
# The weighted star as a universal tensor

The center carries the full tuple of leaf indices. Its rows are arbitrary
arrays, including arrays that do not factor over the leaves. Weights add
under tensor product. A star with one active leaf is a shared label.
These identities relate the power test for one resource to all old
arrays in the prescribed dimensions.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {I : Type u} {F : Type w} [Field F]

/-- The alphabet of a leaf of integer weight n i. -/
abbrev StarLeaf (n : I -> Nat) (i : I) := ULift.{max u v} (Fin (2 ^ n i))

/-- The center stores one symbol from every leaf. -/
def StarPort (n : I -> Nat) : Option I -> Type (max u v)
  | none => (i : I) -> StarLeaf.{u,v} n i
  | some i => StarLeaf.{u,v} n i

variable [Fintype I]

open Classical in
/-- Enumerate assignments at the center and single symbols at the leaves. -/
instance instStarPort (n : I -> Nat) (s : Option I) : Fintype (StarPort.{u,v} n s) :=
  match s with
  | none => inferInstanceAs (Fintype ((i : I) -> StarLeaf.{u,v} n i))
  | some i => inferInstanceAs (Fintype (StarLeaf.{u,v} n i))

open Classical in
/-- The incidence tensor of the complete leaf tuple and its projections. -/
def starArray (F : Type w) [Field F] (n : I -> Nat) : Tensor F (StarPort.{u,v} n) :=
  fun x => if (x none : (i : I) -> StarLeaf.{u,v} n i) = (fun i => x (some i)) then 1 else 0

/-- The class of the weighted star at a fresh center. -/
def starClass (F : Type w) [Field F] (n : I -> Nat) :
    Classes.{u, max v u, w} (Option I) F :=
  ofTensor (starArray F n)

open Classical in
/-- The row at the center can be any old array. -/
theorem contract_star (n : I -> Nat) (T : Tensor F (StarLeaf.{u,v} n)) :
    siteContract (starArray F n) T = T := by
  funext x
  change (Finset.univ.sum fun y : (i : I) -> StarLeaf.{u,v} n i =>
    T y * (if y = x then (1 : F) else 0)) = T x
  rw [Finset.sum_eq_single (show (i : I) -> StarLeaf.{u,v} n i from x)]
  next => rw [ite_eq_left rfl, mul_one]
  next => intro b _ h; rw [ite_eq_right h, mul_zero]
  next => exact fun h => False.elim (h (Finset.mem_univ _))

/-- Recovering an old tensor from the star is equivalent to restricting
    some array of precisely the specified shape. -/
theorem recover_star_iff (n : I -> Nat) (a : Classes.{u, max v u, w} I F) :
    regroup some a <= starClass F n <->
      Exists fun T : Tensor F (StarLeaf.{u,v} n) => a <= ofTensor T := by
  rw [starClass, regroup_le_iff_contract]
  constructor
  case mp =>
    intro h
    exact Exists.intro _ h.choose_spec
  case mpr =>
    intro h
    refine Exists.intro h.choose ?_
    rw [contract_star]
    exact h.choose_spec

private def starOrigin (n : I -> Nat) (i : I) : StarLeaf.{u,v} n i :=
  ULift.up (Fin.mk 0 (Nat.pow_pos (by decide : 0 < 2)))

/-- A star has a nonzero coefficient even if every leaf is trivial. -/
theorem one_le_star (F : Type w) [Field F] (n : I -> Nat) :
    1 <= starClass.{u,v,w} F n := by
  let b : (s : Option I) -> StarPort.{u,v} n s := fun s =>
    match s with
    | none => starOrigin n
    | some i => starOrigin n i
  have h : starArray F n b = 1 := by rw [starArray, ite_eq_left rfl]
  apply Restricts.unitOfEntry none b
  change IsUnit (starArray F n b)
  rw [h]
  exact isUnit_one

open Classical in
/-- Independent leaf widths multiply, so integer weights add. -/
theorem star_add (F : Type w) [Field F] (n m : I -> Nat) :
    starClass.{u,v,w} F (fun i => n i + m i) = starClass F n * starClass F m := by
  let k := fun i => n i + m i
  let e (i : I) : Equiv (StarLeaf.{u,v} k i)
      (Prod (StarLeaf.{u,v} n i) (StarLeaf.{u,v} m i)) :=
    Fintype.equivOfCardEq (by simp [StarLeaf, k, pow_add])
  let L : Presentation.{u, max v u, w} (Option I) F :=
    { alphabet := _, coeff := starArray F k }
  let R : Presentation.{u, max v u, w} (Option I) F :=
    { alphabet := _, coeff := tensor (starArray F n) (starArray F m) }
  let d := (Equiv.piCongrRight e).trans
    (Equiv.arrowProdEquivProdArrow I (StarLeaf.{u,v} n) (StarLeaf.{u,v} m))
  let u : (s : Option I) -> Equiv (L.alphabet s) (R.alphabet s) := fun s =>
    match s with
    | none => d
    | some i => e i
  refine ofEquiv (A := L) (B := R) u ?_
  intro x
  let a : (i : I) -> StarLeaf.{u,v} k i := x none
  let b : (i : I) -> StarLeaf.{u,v} k i := fun i => x (some i)
  have same : a = b <-> And ((d a).1 = (d b).1) ((d a).2 = (d b).2) :=
    Iff.intro (fun h => by rw [h]; exact And.intro rfl rfl)
      (fun h => d.injective (Prod.ext h.1 h.2))
  change starArray F k x =
    tensor (starArray F n) (starArray F m) (fun s => u s (x s))
  unfold tensor starArray
  split
  next h =>
    have t := same.mp h
    split
    next =>
      split
      next => exact (one_mul _).symm
      next no => exact False.elim (no t.2)
    next no => exact False.elim (no t.1)
  next h =>
    split
    next h1 =>
      have h2 : Not ((d a).2 = (d b).2) := fun l => h (same.mpr (And.intro h1 l))
      split
      next yes => exact False.elim (h2 yes)
      next => exact (mul_zero _).symm
    next => rw [zero_mul]

/-- The k-th positive power has k times the weight at every leaf. -/
theorem star_pow (F : Type w) [Field F] (n : I -> Nat) (k : Nat) (hk : 0 < k) :
    (starClass.{u,v,w} F n)^k = starClass F (fun i => k * n i) := by
  cases k with
  | zero => exact False.elim ((lt_irrefl _) hk)
  | succ k =>
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, <- star_add]
      simp only [Nat.succ_mul]

private def tupleAt (n : I -> Nat) (s : Option I) :
    ((i : I) -> StarLeaf.{u,v} n i) -> StarPort.{u,v} n s :=
  match s with
  | none => id
  | some i => fun x => x i

open Classical in
private theorem star_push (F : Type w) [Field F] (n : I -> Nat) :
    starArray.{u,v,w} F n =
      push (tupleAt n) (diagonal (Option I) F ((i : I) -> StarLeaf.{u,v} n i)) := by
  funext x
  rw [starArray, pushDiagonal]
  let a : (i : I) -> StarLeaf.{u,v} n i := x none
  rw [Finset.sum_eq_single a]
  next =>
    have eq : (fun s => tupleAt n s a) = x <-> a = (fun i => x (some i)) := by
      constructor
      case mp =>
        intro h
        exact funext fun i => congrFun h (some i)
      case mpr =>
        intro h
        funext s
        cases s with
        | none => rfl
        | some i => exact congrFun h i
    split
    next h => exact (ite_eq_left (eq.mpr h)).symm
    next h => exact (ite_eq_right (fun e => h (eq.mp e))).symm
  next =>
    intro b _ hb
    exact ite_eq_right (fun e => hb (congrFun e none))
  next => simp

open Classical in
private theorem oneLeaf (F : Type w) [Field F] (n : I -> Nat) (i : I)
    (zero : forall j, Not (j = i) -> n j = 0) :
    starClass.{u,v,w} F n =
      ofTensor (shared F (fun s => Or (s = none) (s = some i)) (starOrigin.{u,v} n)) := by
  let J := (j : I) -> StarLeaf.{u,v} n j
  let p := fun s => Or (s = none) (s = some i)
  let z : J := starOrigin n
  let : Nonempty J := Nonempty.intro z
  have tiny (s : Option I) (hs : Not (p s)) : Subsingleton (StarPort.{u,v} n s) := by
    cases s with
    | none => exact False.elim (hs (Or.inl rfl))
    | some j =>
      have j0 := zero j (fun e => hs (Or.inr (congrArg some e)))
      have one : Fintype.card (StarLeaf.{u,v} n j) = 1 := by simp [StarLeaf, j0]
      have u := Fintype.card_eq_one_iff.mp one
      exact { allEq := fun a b => (u.choose_spec a).trans (u.choose_spec b).symm }
  have inj (s) (hs : p s) : Function.Injective (tupleAt.{u,v} n s) := by
    intro a b e
    rcases hs with h | h
    next => subst s; exact e
    next =>
      subst s
      funext j
      by_cases r : j = i
      case pos => subst j; exact e
      case neg =>
        have u := tiny (some j) (fun t => t.elim (fun l => by cases l)
          (fun l => r (Option.some.inj l)))
        exact u.elim (a j) (b j)
  let get : (s : Option I) -> StarPort.{u,v} n s -> J :=
    fun s b => if p s then Function.invFun (tupleAt n s) b else z
  unfold starClass
  rw [star_push]
  apply le_antisymm
  next =>
    refine Exists.intro (send F (tupleAt n)) ?_
    change push (tupleAt n) (shared F p z) = push (tupleAt n) (diagonal (Option I) F J)
    rw [shared, pushPush]
    congr 1
    funext s b
    by_cases h : p s
    case pos => rw [ite_eq_left h]
    case neg => exact (tiny s h).elim _ _
  next =>
    refine Exists.intro (send F get) ?_
    change push get (push (tupleAt n) (diagonal (Option I) F J)) = shared F p z
    rw [pushPush, shared]
    congr 1
    funext s b
    unfold get
    by_cases h : p s
    case pos =>
      rw [ite_eq_left h, ite_eq_left h]
      exact Function.leftInverse_invFun (inj s h) b
    case neg => rw [ite_eq_right h, ite_eq_right h]

variable (g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal)

private theorem positiveStar (hg : Monotone g) (n : I -> Nat) :
    0 < (g (starClass F n) : Real) := by
  have h := hg (one_le_star F n)
  rw [map_one] at h
  exact NNReal.coe_lt_coe.mpr (zero_lt_one.trans_le h)

private theorem addPrice (hg : Monotone g) (a : Real) (n m : I -> Nat) :
    bitPrice g a (starClass F (fun i => n i + m i)) =
      bitPrice g a (starClass F n) + bitPrice g a (starClass F m) := by
  rw [star_add, bitPrice, bitPrice, bitPrice, map_mul, NNReal.coe_mul,
    Real.log_mul (positiveStar g hg n).ne' (positiveStar g hg m).ne', mul_add]

open Classical in
private theorem leafPrice (hg : Monotone g) (a : Real) (n : I -> Nat) (i : I)
    (zero : forall j, Not (j = i) -> n j = 0) :
    bitPrice g a (starClass F n) = n i * wireDist g a none (some i) := by
  have card : Fintype.card ((j : I) -> StarLeaf.{u,v} n j) = 2 ^ n i := by
    rw [Fintype.card_pi, Finset.prod_eq_single i]
    next => simp [StarLeaf]
    next => intro j _ h; simp [StarLeaf, zero j h]
    next => simp
  have pos := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  rw [oneLeaf F n i zero, bitPrice_shared g hg a _ none (Or.inl rfl), card, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow, mul_div_assoc, div_self pos.ne', mul_one, mul_comm]
  rfl

/-- At every scale the star costs exactly the weighted sum of the wires
    from the fresh center to the old sites. -/
theorem bitPrice_star (hg : Monotone g) (a : Real) (n : I -> Nat) :
    bitPrice g a (starClass F n) =
      Finset.univ.sum (fun i => (n i : Real) * wireDist g a none (some i)) := by
  classical
  let w := fun s : Finset I => fun i => if Membership.mem s i then n i else 0
  have step (s : Finset I) :
      bitPrice g a (starClass F (w s)) =
        s.sum (fun i => (n i : Real) * wireDist g a none (some i)) := by
    induction s using Finset.induction_on with
    | empty =>
      let empty : Finset I := {}
      have h := addPrice g hg a (w empty) (w empty)
      have e : (fun i => w empty i + w empty i) = w empty := by
        funext i
        simp [w, empty]
      rw [e] at h
      rw [Finset.sum_empty]
      change bitPrice g a (starClass F (w empty)) = 0
      linarith only [h]
    | insert i s hi ih =>
      let z := fun j => if j = i then n i else 0
      have eq : w (insert i s) = fun j => z j + w s j := by
        funext j
        by_cases h : j = i
        case pos => subst j; simp [w, z, hi]
        case neg => simp [w, z, h]
      have single (j) (h : Not (j = i)) : z j = 0 := ite_eq_right h
      rw [eq, addPrice g hg, ih, leafPrice g hg a z i single, Finset.sum_insert hi]
      simp [z]
  have h := step Finset.univ
  have e : w Finset.univ = n := by funext i; simp [w]
  rwa [e] at h

/-- All arrays of the required dimensions must fit the budget at every
    exponent. These tests also suffice for one extension to meet the cap. -/
theorem exists_star_cap_iff [Nonempty I]
    (f : RingHom (Classes.{u, max v u, w} I F) NNReal) (hf : Monotone f)
    (n : I -> Nat) (c : Real) (hc : 0 <= c) :
    (Exists fun h : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal =>
      And (Monotone h) (And (forall a, h (regroup some a) = f a)
        ((h (starClass F n) : Real) <= c))) <->
    forall k : Nat, 0 < k ->
      forall T : Tensor F (StarLeaf.{u,v} (fun i => k * n i)),
        (f (ofTensor T) : Real) <= c^k := by
  rw [exists_resource_cap_iff f hf _ c hc]
  constructor
  case mp =>
    intro h k hk T
    apply h k hk
    rw [star_pow F n k hk, recover_star_iff]
    exact Exists.intro T le_rfl
  case mpr =>
    intro test k hk a l
    rw [star_pow F n k hk, recover_star_iff] at l
    exact (NNReal.coe_le_coe.mpr (hf l.choose_spec)).trans (test k hk l.choose)

/-- All normalized base-two values in the defining supremum. Only
    nonzero tensors at positive integral exponents are included. -/
def starRates (f : RingHom (Classes.{u, max v u, w} I F) NNReal) (n : I -> Nat) :
    Set Real := fun y =>
  Exists fun k : Nat => And (0 < k)
    (Exists fun T : Tensor F (StarLeaf.{u,v} (fun i => k * n i)) =>
      And (Not (T = 0)) (y = Real.log (f (ofTensor T) : Real) / Real.log 2 / k))

/-- All weighted distances obtainable while keeping the same old point. -/
def starCosts (f : RingHom (Classes.{u, max v u, w} I F) NNReal) (n : I -> Nat) :
    Set Real := fun y =>
  Exists fun h : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal =>
    And (Monotone h) (And (forall a, h (regroup some a) = f a)
      (y = Finset.univ.sum (fun i => (n i : Real) * wireDist h 1 none (some i))))

private theorem rate_le {x : Real} (pos : 0 < x) {k : Nat} (hk : 0 < k) (r : Real) :
    Real.log x / Real.log 2 / k <= r <-> x <= Real.exp (r * Real.log 2) ^ k := by
  have h2 := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  have t : 0 < (k : Real) := Nat.cast_pos.mpr hk
  have cancel (b d : Real) (hd : 0 < d) : b/d*d = b := ((div_eq_iff hd.ne').mp rfl).symm
  have scale := mul_pos t h2
  have e : Real.log x / Real.log 2 / k * (k * Real.log 2) = Real.log x := by
    rw [<- mul_assoc, cancel _ _ t, cancel _ _ h2]
  rw [<- Real.log_le_log_iff pos (pow_pos (Real.exp_pos _) _), Real.log_pow, Real.log_exp,
    mul_left_comm (k : Real) r]
  constructor
  case mp =>
    intro h
    have z := mul_le_mul_of_nonneg_right h scale.le
    rwa [e] at z
  case mpr =>
    intro h
    apply le_of_mul_le_mul_right _ scale
    rwa [e]

private theorem cost_le (hg : Monotone g) (n : I -> Nat) (r : Real) :
    Finset.univ.sum (fun i => (n i : Real) * wireDist g 1 none (some i)) <= r <->
    (g (starClass F n) : Real) <= Real.exp (r * Real.log 2) := by
  have e := rate_le (positiveStar g hg n) (Nat.succ_pos 0) r
  rw [<- bitPrice_star g hg, bitPrice, one_div_mul_eq_div]
  simpa only [Nat.cast_one, div_one, pow_one] using e

variable [Nonempty I] (f : RingHom (Classes.{u, max v u, w} I F) NNReal)

private theorem array_pos (hf : Monotone f) {n : I -> Nat} {T : Tensor F (StarLeaf.{u,v} n)}
    (nz : Not (T = 0)) : 0 < (f (ofTensor T) : Real) := by
  have l := one_le_atSites T id nz
  change 1 <= regroup id (ofTensor T) at l
  rw [regroup_id] at l
  have h := hf l
  rw [map_one] at h
  exact NNReal.coe_lt_coe.mpr (zero_lt_one.trans_le h)

/-- A budget is feasible for one common extension precisely when it
    bounds every rate at every positive integer scale. -/
theorem star_budget_iff (hf : Monotone f) (n : I -> Nat) (r : Real) :
    (Exists fun y => And (starCosts f n y) (y <= r)) <->
      forall x, starRates f n x -> x <= r := by
  let c := Real.exp (r * Real.log 2)
  have hc : 0 < c := Real.exp_pos _
  have cap := exists_star_cap_iff f hf n c hc.le
  constructor
  case mp =>
    intro y x hx
    have h := y.choose_spec.1
    have price := (cost_le h.choose h.choose_spec.1 n r).mp
      (h.choose_spec.2.2.ge.trans y.choose_spec.2)
    have bound := cap.mp (Exists.intro h.choose (And.intro h.choose_spec.1
      (And.intro h.choose_spec.2.1 price)))
    have k := hx.choose_spec
    rw [k.2.choose_spec.2]
    exact (rate_le (array_pos f hf k.2.choose_spec.1) k.1 r).mpr (bound _ k.1 k.2.choose)
  case mpr =>
    intro test
    have bound (k : Nat) (hk : 0 < k) (T : Tensor F (StarLeaf.{u,v} (fun i => k * n i))) :
        (f (ofTensor T) : Real) <= c^k := by
      by_cases h : T = 0
      case pos =>
        have z : ofTensor T = 0 := ofRep_zero _ (fun i => congrFun h i)
        rw [z, map_zero, NNReal.coe_zero]
        exact pow_nonneg hc.le _
      case neg =>
        exact (rate_le (array_pos f hf h) hk r).mp
          (test _ (Exists.intro k (And.intro hk (Exists.intro T (And.intro h rfl)))))
    have e := cap.mpr bound
    exact Exists.intro _ (And.intro (Exists.intro e.choose (And.intro e.choose_spec.1
      (And.intro e.choose_spec.2.1 rfl)))
      ((cost_le e.choose e.choose_spec.1 n r).mpr e.choose_spec.2.2))

/-- The weighted star minimum equals the supremum of the normalized
    tensor values. The minimum is attained for each weight profile. -/
theorem weighted_star_minimum (hf : Monotone f) (n : I -> Nat) :
    IsLeast (starCosts f n) (sSup (starRates f n)) := by
  have ne : (starRates f n).Nonempty := by
    let T : Tensor F (StarLeaf.{u,v} (fun i => 1 * n i)) := fun _ => 1
    have nz : Not (T = 0) :=
      fun h => one_ne_zero (congrFun h (starOrigin (fun i => 1 * n i)))
    exact Exists.intro _ (Exists.intro 1 (And.intro (Nat.succ_pos 0)
      (Exists.intro T (And.intro nz rfl))))
  have lower (y) (hy : starCosts f n y) : sSup (starRates f n) <= y :=
    csSup_le ne (fun x hx => (star_budget_iff f hf n y).mp
      (Exists.intro y (And.intro hy le_rfl)) x hx)
  have bd : BddAbove (starRates f n) := by
    let i := Classical.arbitrary I
    have e := exists_geodesic_extension f hf i i 0 le_rfl zero_le_one
    let r := Finset.univ.sum (fun j => (n j : Real) * wireDist e.choose 1 none (some j))
    have hr : starCosts f n r := Exists.intro e.choose
      (And.intro e.choose_spec.1 (And.intro e.choose_spec.2.1 rfl))
    exact Exists.intro r (fun x hx => (star_budget_iff f hf n r).mp
      (Exists.intro r (And.intro hr le_rfl)) x hx)
  have e := (star_budget_iff f hf n _).mpr (fun _ hx => le_csSup bd hx)
  have eq := le_antisymm e.choose_spec.2 (lower _ e.choose_spec.1)
  refine And.intro ?_ (fun _ => lower _)
  rw [<- eq]
  exact e.choose_spec.1

end TensorGeometry.Classes

end
