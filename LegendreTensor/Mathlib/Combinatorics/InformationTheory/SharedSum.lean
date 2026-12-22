/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinated comparisons of sums in a dyadic cyclic group

One test is chosen for all inputs. Each sender reports a rounded
multiple of its addend. The same family of multipliers works for every
list length. Its selection uses a potential over nonzero differences.
-/

set_option autoImplicit false

namespace FiniteChannel
noncomputable section

namespace Dyadic

variable {N : Nat} [NeZero N]

private def small (d : ZMod N) : Prop :=
  Exists fun z : Int => (z : ZMod N) = d /\ 8*z.natAbs <= N

omit [NeZero N] in
private theorem half_turn (d : ZMod N) (hd : Not (d = 0)) (t : Nat)
    (h : (2 : ZMod N) ^ t * d = 0) :
    Exists fun b : ZMod N => Not (b*d = 0) /\ 2*(b*d) = 0 := by
  induction t with
  | zero => simp [hd] at h
  | succ t ih =>
    by_cases e : (2 : ZMod N)^t * d = 0
    next => exact ih e
    next =>
      rw [pow_succ', mul_assoc] at h
      exact Exists.intro (2^t) (And.intro e h)

private theorem separate {x y : ZMod N} (hx : small x) (hy : small y)
    (h : 2 * (x - y) = 0) : x = y := by
  refine Exists.elim hx fun z hz => Exists.elim hy fun w hw => ?_
  have m : ((2*(z-w) : Int) : ZMod N) = 0 := by
    rw [Int.cast_mul, Int.cast_sub, hz.1, hw.1, Int.cast_ofNat]
    exact h
  have a : (2 * (z-w)).natAbs < (N : Int).natAbs := by
    rw [Int.natAbs_mul]
    change 2*(z-w).natAbs < N
    have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
    have p := hz.2
    have q := hw.2
    have k := Int.natAbs_sub_le z w
    omega
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp m) a
  have v : z = w := by omega
  rw [<- hz.1, <- hw.1, v]

private def hit (d a : ZMod N) : Nat := by
  classical
  exact if small (a*d) then 1 else 0

private theorem pair (d b : ZMod N) (hne : Not (b * d = 0)) (hz : 2 * (b * d) = 0)
    (a : ZMod N) : 2 ^ hit d a + 2 ^ hit d (a+b) <= 3 := by
  have h (p : small (a*d)) (q : small ((a+b)*d)) : False := by
    have e := separate q p (by rwa [add_mul, add_sub_cancel_left])
    rw [add_mul] at e
    exact hne (add_left_cancel (e.trans (add_zero _).symm))
  unfold hit
  split <;> split <;> norm_num
  exact h (by assumption) (by assumption)

private def shifts (N : Nat) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.erase 0

private def count {k : Nat} (A : Fin k -> ZMod N) (d : ZMod N) :=
  Finset.univ.sum (fun i => hit d (A i))

private def weight {k : Nat} (A : Fin k -> ZMod N) :=
  (shifts N).sum (fun d => 2 ^ count A d)

private theorem add_test (t k : Nat) (A : Fin k -> ZMod (2^t)) :
    Exists fun B : Fin (k+1) -> ZMod (2^t) => 2 * weight B <= 3 * weight A := by
  let B := fun a : ZMod (2^t) => (Fin.cons a A : Fin (k+1) -> ZMod (2^t))
  have eq (a d : ZMod (2^t)) : count (B a) d = hit d a + count A d := by
    unfold count
    rw [Fin.sum_univ_succ]
    simp [B]
  have avg (d : ZMod (2^t)) (hd : Membership.mem (shifts (2^t)) d) :
      Finset.univ.sum (fun a => 2 * 2 ^ count (B a) d) <=
      Finset.univ.sum (fun _ : ZMod (2^t) => 3 * 2 ^ count A d) := by
    have ne := (Finset.mem_erase.mp hd).1
    have root : (2 : ZMod (2^t))^t * d = 0 := by
      have v := ZMod.natCast_self (2^t)
      rw [Nat.cast_pow, Nat.cast_ofNat] at v
      rw [v, zero_mul]
    refine Exists.elim (half_turn d ne t root) fun b hb => ?_
    let f := fun a => 2 ^ count (B a) d
    have re : Finset.univ.sum f = Finset.univ.sum (fun a => f (a+b)) :=
      (Fintype.sum_equiv (Equiv.addRight b) _ f (fun a => rfl)).symm
    rw [<- Finset.mul_sum, two_mul]
    change Finset.univ.sum f + Finset.univ.sum f <= _
    conv_lhs => rhs; rw [re]
    rw [<- Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    simp only [f, eq, pow_add, <- add_mul]
    exact Nat.mul_le_mul_right _ (pair d b hb.1 hb.2 a)
  have total :
      Finset.univ.sum (fun a => 2 * weight (B a)) <=
      Finset.univ.sum (fun _ : ZMod (2^t) => 3 * weight A) := by
    simp only [weight, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := shifts (2^t))]
    exact Finset.sum_le_sum avg
  by_contra! no
  exact (not_lt.mpr total) (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a _ => no (B a)))

private theorem budget (t k : Nat) :
    Exists fun A : Fin k -> ZMod (2^t) => 2^k * weight A <= 3^k * 2^t := by
  induction k with
  | zero =>
    refine Exists.intro (fun _ => 0) ?_
    simp [weight, shifts, count, Finset.card_erase_of_mem, ZMod.card]
  | succ k ih =>
    refine Exists.elim ih fun A h => Exists.elim (add_test t k A) fun B b => ?_
    exact Exists.intro B (calc
      2^(k+1) * weight B = 2^k * (2 * weight B) := by ring
      _ <= 2^k * (3 * weight A) := Nat.mul_le_mul_left _ b
      _ = 3 * (2^k * weight A) := by ring
      _ <= 3 * (3^k * 2^t) := Nat.mul_le_mul_left 3 h
      _ = 3^(k+1) * 2^t := by ring)

private theorem family (t : Nat) (ht : 0 < t) :
    Exists fun A : Fin (8*t) -> ZMod (2^t) =>
      forall d, Not (d = 0) -> count A d < 6*t := by
  refine Exists.elim (budget t (8*t)) fun A h => Exists.intro A ?_
  intro d ne
  have hd : Membership.mem (shifts (2^t)) d :=
    Finset.mem_erase.mpr (And.intro ne (Finset.mem_univ _))
  have lo : 2 ^ count A d <= weight A :=
    Finset.single_le_sum (f := fun e => 2 ^ count A e) (fun _ _ => Nat.zero_le _) hd
  have bound : 3^(8*t) * 2^t < 2^(8*t) * 2^(6*t) := by
    rw [pow_mul, pow_mul, pow_mul, <- mul_pow, <- mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num) ht.ne'
  by_contra! bad
  have le := (Nat.pow_le_pow_right (by decide : 0 < 2) bad).trans lo
  exact (not_le.mpr bound) ((Nat.mul_le_mul_left _ le).trans h)

/-- A sender reveals one of K equal-width intervals after multiplication. -/
def letter (K : Nat) (hk : 0 < K) (a x : ZMod N) : Fin K :=
  Fin.mk (K * (a*x).val / N) ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne N))).mpr
    (Nat.mul_lt_mul_of_pos_left (a*x).val_lt hk))

/-- The contribution of one input to the aggregate residue. -/
def symbol (s : Nat) (a x : ZMod N) : ZMod (8*s+1) :=
  ((letter (8*s+1) (by omega) a x).val : ZMod (8*s+1))

private def fits (s : Nat) (d : ZMod N) (u : ZMod (8 * s + 1)) (n : Nat) : Prop :=
  Exists fun z : Int => Exists fun j : Int =>
    (z : ZMod N) = d /\ (j : ZMod (8*s+1)) = u /\
    0 <= ((8*s+1 : Nat) : Int)*z - N*j /\
    ((8*s+1 : Nat) : Int)*z - N*j <= (n : Int)*N

private theorem rounded (s : Nat) (a : ZMod N) (xs : List (ZMod N)) :
    fits s (a*xs.sum) (xs.map (symbol s a)).sum xs.length := by
  induction xs with
  | nil => exact Exists.intro 0 (Exists.intro 0 (by simp))
  | cons x xs ih =>
    refine Exists.elim ih fun z hz => Exists.elim hz fun j h => ?_
    let u := (a*x).val
    let v := (8*s+1)*u / N
    have l : (N : Int)*v <= ((8*s+1 : Nat) : Int)*u := by
      exact_mod_cast Nat.mul_div_le ((8*s+1)*u) N
    have r : ((8*s+1 : Nat) : Int)*u < (N : Int)*(v+1) := by
      exact_mod_cast Nat.lt_mul_div_succ ((8*s+1)*u) (Nat.pos_of_ne_zero (NeZero.ne N))
    refine Exists.intro ((u : Int)+z) (Exists.intro ((v : Int)+j)
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
    next => simp [u, h.1, mul_add]
    next =>
      rw [Int.cast_add, Int.cast_natCast, h.2.1, List.map_cons, List.sum_cons]
      rfl
    next => linarith only [l, h.2.2.1]
    next =>
      rw [List.length_cons, Nat.cast_add xs.length 1, Nat.cast_one]
      linarith only [r, h.2.2.2]

omit [NeZero N] in
private theorem collision_small (s : Nat) (x y : ZMod N) (u : ZMod (8 * s + 1))
    (p : fits s x u s) (q : fits s y u s) : small (x-y) := by
  refine Exists.elim p fun z hz => Exists.elim hz fun j h => ?_
  refine Exists.elim q fun w hw => Exists.elim hw fun l g => ?_
  have e : ((j-l : Int) : ZMod (8*s+1)) = 0 := by
    rw [Int.cast_sub, h.2.1, g.2.1, sub_self]
  refine Exists.elim ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e) fun b hb => ?_
  let r := z-w-(N : Int)*b
  refine Exists.intro r (And.intro ?_ ?_)
  next =>
    simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero, h.1, g.1]
  next =>
    have eq : ((8*s+1 : Nat) : Int) * r =
        (((8*s+1 : Nat) : Int)*z - N*j) - (((8*s+1 : Nat) : Int)*w - N*l) := by
      unfold r
      linarith only [congrArg (fun c : Int => (N : Int)*c) hb]
    have e1 : ((8*s+1 : Nat) : Int)*r <= (s : Int)*N := by
      linarith only [eq, h.2.2.2, g.2.2.1]
    have e2 : -((s : Int)*N) <= ((8*s+1 : Nat) : Int)*r := by
      linarith only [eq, g.2.2.2, h.2.2.1]
    have key : (8*s+1)*r.natAbs <= s*N := by
      have m : (((8*s+1 : Nat) : Int)*r).natAbs <= s*N := by
        rw [<- Nat.cast_mul] at e1 e2
        omega
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at m
    by_contra! bad
    have v : r.natAbs > 0 := by omega
    nlinarith only [key, Nat.mul_le_mul_left s bad.le, v]

/-- Decoder of one cyclic residue. Only the proposed sum and the
sum of the rounded symbols modulo the alphabet size enter the test. -/
def accept (s : Nat) (a : ZMod N) (u : ZMod (8 * s + 1)) (g : ZMod N) : Nat := by
  classical
  exact if fits s (a*g) u s then 1 else 0

/-- Number of accepting choices, with all senders using the same index. -/
def votes {k : Nat} (A : Fin k -> ZMod N) (s : Nat) (xs : List (ZMod N)) (g : ZMod N) : Nat :=
  Finset.univ.sum fun i => accept s (A i) (xs.map (symbol s (A i))).sum g

private theorem accept_le (s : Nat) (xs : List (ZMod N)) (len : xs.length = s)
    (a g : ZMod N) :
    accept s a (xs.map (symbol s a)).sum g <= hit (xs.sum-g) a := by
  have m := rounded s a xs
  rw [len] at m
  unfold accept
  split
  next h =>
    have z := collision_small s _ _ _ m h
    rw [<- mul_sub] at z
    simp [hit, z]
  next => exact Nat.zero_le _

/-- The addends may depend on the test index. Only their length and
total must be common. -/
def stableRows {t : Nat} (A : Fin (8*t) -> ZMod (2^t)) : Prop :=
  forall (s : Nat) (xs : Fin (8*t) -> List (ZMod (2^t))) (x : ZMod (2^t)),
    (forall i, (xs i).length = s) -> (forall i, (xs i).sum = x) ->
    (forall i, accept s (A i) ((xs i).map (symbol s (A i))).sum x = 1) /\
    forall g, Not (x = g) ->
      Finset.univ.sum (fun i => accept s (A i) ((xs i).map (symbol s (A i))).sum g) < 6*t

/-- Rejection is controlled by the difference of the two totals,
independently of every decomposition of the true total. -/
theorem shared_rows (t : Nat) (ht : 0 < t) :
    Exists fun A : Fin (8*t) -> ZMod (2^t) => stableRows A := by
  refine Exists.elim (family t ht) fun A h => Exists.intro A ?_
  intro s xs x len sums
  constructor
  next =>
    intro i
    have m := rounded s (A i) (xs i)
    rw [len i, sums i] at m
    simp [accept, m]
  next =>
    intro g ne
    refine lt_of_le_of_lt ?_ (h (x-g) (sub_ne_zero.mpr ne))
    apply Finset.sum_le_sum
    intro i _
    have e := accept_le s (xs i) (len i) (A i) g
    rw [sums i] at e
    exact e

theorem votes_of_rows {t : Nat} {A : Fin (8*t) -> ZMod (2^t)} (h : stableRows A)
    (s : Nat) (xs : List (ZMod (2^t))) (len : xs.length = s) :
    votes A s xs xs.sum = 8*t /\
    forall g, Not (xs.sum = g) -> votes A s xs g < 6*t := by
  have ok := h s (fun _ => xs) xs.sum (fun _ => len) (fun _ => rfl)
  exact And.intro (by simp [votes, ok.1]) ok.2

/-- A list of eight tests per input bit suffices simultaneously for all
lengths. Each input reports a single symbol from an alphabet linear in
the length. Counting the index of the common test is essential. -/
theorem shared_sum (t : Nat) (ht : 0 < t) :
    Exists fun A : Fin (8*t) -> ZMod (2^t) =>
      forall (s : Nat) (xs : List (ZMod (2^t))), xs.length = s ->
        votes A s xs xs.sum = 8*t /\
        forall g, Not (xs.sum = g) -> votes A s xs g < 6*t := by
  exact Exists.elim (shared_rows t ht) fun A h =>
    Exists.intro A (fun s xs len => votes_of_rows h s xs len)

private theorem kernel {M : Nat} [NeZero M] (x y : ZMod M) (c : Complex) :
    Finset.univ.sum (fun k : Fin M =>
      ZMod.stdAddChar x ^ k.val * (ZMod.stdAddChar (-y) ^ k.val * (c / (M : Complex)))) =
      if x = y then c else 0 := by
  have split (k : Fin M) : ZMod.stdAddChar x ^ k.val *
      (ZMod.stdAddChar (-y) ^ k.val * (c / (M : Complex))) =
      ZMod.stdAddChar (x-y) ^ k.val * (c / (M : Complex)) := by
    rw [<- mul_assoc, <- mul_pow, <- AddChar.map_add_eq_mul, sub_eq_add_neg]
  simp only [split, <- Finset.sum_mul]
  by_cases e : x = y
  next =>
    have hn : Not ((M : Complex) = 0) := Nat.cast_ne_zero.mpr (NeZero.ne M)
    simp [e, AddChar.map_zero_eq_one]
    field_simp
  next =>
    have h : ZMod.stdAddChar (x-y) ^ M = 1 := by
      rw [<- AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    have v := geom_sum_mul (ZMod.stdAddChar (x-y)) M
    rw [h, sub_self, Finset.sum_range] at v
    have z := (mul_eq_zero.mp v).resolve_right (fun q => e (sub_eq_zero.mp
      (ZMod.injective_stdAddChar ((sub_eq_zero.mp q).trans
        (ZMod.stdAddChar (N := M)).map_zero_eq_one.symm))))
    rw [z, zero_mul, ite_eq_right e]

private theorem factor {M : Nat} [NeZero M] (x : ZMod M) (f : ZMod M -> Complex) :
    Finset.univ.sum (fun k : Fin M => ZMod.stdAddChar x ^ k.val *
      Finset.univ.sum (fun y => ZMod.stdAddChar (-y) ^ k.val * (f y / (M : Complex)))) =
        f x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [kernel, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem product (s : Nat) (a : ZMod N) (xs : List (ZMod N)) (k : Nat) :
    (xs.map (fun x => ZMod.stdAddChar (symbol s a x) ^ k)).prod =
      ZMod.stdAddChar (xs.map (symbol s a)).sum ^ k := by
  induction xs with
  | nil => simp [AddChar.map_zero_eq_one]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
      AddChar.map_add_eq_mul, mul_pow]

/-- Local Fourier factor for a selected multiplier and frequency. -/
def response {k : Nat} (A : Fin k -> ZMod N) (s : Nat)
    (i : Prod (Fin k) (Fin (8 * s + 1))) : ZMod N -> Complex :=
  fun x => ZMod.stdAddChar (symbol s (A i.1) x) ^ i.2.val

/-- One Fourier expansion per row, with coefficients independent of the input. -/
theorem row_response {k : Nat} (A : Fin k -> ZMod N) (s : Nat) :
    Exists fun R : Prod (Fin k) (Fin (8*s+1)) -> ZMod N -> Complex =>
    forall (i : Fin k) (xs : List (ZMod N)) (g : ZMod N),
      Finset.univ.sum (fun j => (xs.map (response A s (i,j))).prod * R (i,j) g) =
        (accept s (A i) (xs.map (symbol s (A i))).sum g : Complex) := by
  let R := fun (i : Prod (Fin k) (Fin (8*s+1))) (g : ZMod N) =>
    Finset.univ.sum (fun y : ZMod (8*s+1) =>
      ZMod.stdAddChar (-y) ^ i.2.val *
        ((accept s (A i.1) y g : Complex) / ((8 * s + 1 : Nat) : Complex)))
  refine Exists.intro R ?_
  intro i xs g
  have expand (k : Fin (8*s+1)) : (xs.map (response A s (i,k))).prod =
      ZMod.stdAddChar (xs.map (symbol s (A i))).sum ^ k.val :=
    product s (A i) xs k.val
  simp only [R, expand]
  exact factor _ (fun y => (accept s (A i) y g : Complex))

/-- Expose the exact local response used in the scalar expansion. -/
theorem votes_response {k : Nat} (A : Fin k -> ZMod N) (s : Nat) :
    Exists fun R : Prod (Fin k) (Fin (8*s+1)) -> ZMod N -> Complex =>
    forall (xs : List (ZMod N)) (g : ZMod N),
      Finset.univ.sum (fun i => (xs.map (response A s i)).prod * R i g) =
        (votes A s xs g : Complex) := by
  refine Exists.elim (row_response A s) fun R h => Exists.intro R ?_
  intro xs g
  rw [Fintype.sum_prod_type, votes, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => h i xs g)

/-- Separated scalar expansion of the actual vote count. One factor
depends only on the guess, and one on each individual addend. -/
theorem votes_factor {k : Nat} (A : Fin k -> ZMod N) (s : Nat) :
    Exists fun L : Prod (Fin k) (Fin (8*s+1)) -> ZMod N -> Complex =>
    Exists fun R : Prod (Fin k) (Fin (8*s+1)) -> ZMod N -> Complex =>
    forall (xs : List (ZMod N)) (g : ZMod N),
      Finset.univ.sum (fun i => (xs.map (L i)).prod * R i g) = (votes A s xs g : Complex) := by
  exact Exists.intro (response A s) (votes_response A s)

/-- Saving one answer per selected test differs from saving the entire
response table. For positive length, a simultaneous response table for
any separating family determines each input. -/
theorem profile_injective {t : Nat} (A : Fin (8 * t) -> ZMod (2 ^ t))
    (s : Nat) (hs : 0 < s)
    (correct : forall xs : List (ZMod (2^t)), xs.length = s ->
      votes A s xs xs.sum = 8*t /\
      forall g, Not (xs.sum = g) -> votes A s xs g < 6*t) :
    Function.Injective (fun x => fun i => symbol s (A i) x) := by
  intro x y eq
  let tail := List.replicate (s-1) (0 : ZMod (2^t))
  have len (z : ZMod (2^t)) : (z :: tail).length = s := by
    simp [tail, Nat.sub_add_cancel hs]
  have v : votes A s (x :: tail) (x :: tail).sum =
      votes A s (y :: tail) (x :: tail).sum := by
    apply Finset.sum_congr rfl
    intro i _
    have e : symbol s (A i) x = symbol s (A i) y := congrFun eq i
    simp only [List.map_cons, List.sum_cons, e]
  by_contra ne
  have bad := (correct (y :: tail) (len y)).2 (x :: tail).sum (by
    rw [List.sum_cons, List.sum_cons]
    exact fun same => ne (add_right_cancel same.symm))
  rw [<- v, (correct (x :: tail) (len x)).1] at bad
  omega

end Dyadic
end
end FiniteChannel
