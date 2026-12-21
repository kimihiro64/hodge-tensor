/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.PolynomialTest.Rank
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Sparse character rank tests

On a cyclic group of order N, compress the exponents of a character sum
by taking a difference of two labels in the same boxes. A common shift
makes the exponents nonnegative without changing any rank. Even if this
difference does not generate the group, at least floor(N/2) distinct
arguments yield wrong inputs. Apply the polynomial rank bound at those
arguments. The result is independent of the dimensions of the maps.

For affine shifts of a tuple of residues we also compute the exact number
of shifts with all coordinates nonzero. When the weights sum to the
period, this count separates unused weight from overlaps.
-/

set_option autoImplicit false

open Module

namespace Module.End.PolynomialTest

variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype I] {d N : Nat}

/-- A matrix-valued sum of powers, evaluated on roots of unity. -/
def characterSum (A : I -> LinearMap (RingHom.id K) V W) (e : I -> Nat) (z : K) :
    LinearMap (RingHom.id K) V W :=
  Finset.univ.sum fun i => HSMul.hSMul (z ^ e i) (A i)

/-- The nonconstant part of a power after moving its center from one to zero. -/
def shiftRow (d n : Nat) : LinearMap (RingHom.id K) (Fin (d + 1) -> V) V :=
  -((Finset.range n).sum fun j =>
    HSMul.hSMul (n.choose (j + 1) : K)
      (if h : j < d + 1 then
        (LinearMap.proj (Fin.mk j h) : LinearMap (RingHom.id K) (Fin (d + 1) -> V) V)
      else 0))

/-- Expand the shifted power using the binomial theorem. -/
theorem shiftRow_eval {n : Nat} (hn : n <= d + 1) (a : K) (x : V) :
    x - HSMul.hSMul a (shiftRow (K := K) d n (column a x)) =
      HSMul.hSMul ((1 + a) ^ n) x := by
  have formula : (1 + a) ^ n = 1 + a *
      (Finset.range n).sum (fun j => (n.choose (j + 1) : K) * a ^ j) := by
    rw [add_comm 1 a, add_pow, Finset.sum_range_succ', Finset.mul_sum]
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_comm _ (1 : K)]
    apply congrArg (fun y => (1 : K) + y)
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [formula, add_smul, one_smul, mul_smul, Finset.sum_smul]
  simp only [shiftRow, LinearMap.neg_apply, LinearMap.sum_apply, smul_neg, sub_neg_eq_add]
  apply congrArg (fun y => x + HSMul.hSMul a y)
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := lt_of_lt_of_le (Finset.mem_range.mp hj) hn
  rw [LinearMap.smul_apply, dite_eq_left hlt, mul_smul]
  rfl

/-- Reduce a bounded exponent character sum to the polynomial test at zero. -/
theorem characterSum_family (A : I -> LinearMap (RingHom.id K) V W)
    (e : I -> Nat) (he : forall i, e i <= d + 1) :
    Exists fun L : LinearMap (RingHom.id K) (Fin (d + 1) -> V) W =>
      forall z : K, family (characterSum A e 1) L (z - 1) = characterSum A e z := by
  refine Exists.intro (Finset.univ.sum fun i => (A i).comp (shiftRow (K := K) d (e i))) ?_
  intro z
  apply LinearMap.ext
  intro x
  simp only [family, characterSum, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, Finset.smul_sum, <- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (A i) (shiftRow_eval (he i) (z - 1) x)
  rw [map_sub, map_smul, map_smul, add_sub_cancel] at h
  simpa using h

/-- Equal boxes give a difference whose exponents fit a short common interval. -/
theorem compress_exponents (e : I -> Nat) (Q B : Nat)
    (room : Q ^ Fintype.card I < N) (cover : N <= Q * (B + 1)) :
    Exists fun a : Fin N => Exists fun b : Fin N =>
      And (Not (a = b)) (Exists fun w : I -> Nat => forall i, And (w i <= 2 * B)
        (w i + (b.val * e i) % N = B + (a.val * e i) % N)) := by
  classical
  have hn : 0 < N := lt_of_le_of_lt (Nat.zero_le _) room
  let v (j : Fin N) (i : I) := (j.val * e i) % N
  let code (j : Fin N) (i : I) : Fin Q :=
    Fin.mk (v j i / (B + 1)) ((Nat.div_lt_iff_lt_mul (Nat.succ_pos B)).mpr
      (lt_of_lt_of_le (Nat.mod_lt _ hn) cover))
  have h : Fintype.card (I -> Fin Q) < Fintype.card (Fin N) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using room
  refine Exists.elim (Fintype.exists_ne_map_eq_of_card_lt code h) (fun a ha => ?_)
  refine Exists.elim ha (fun b hb => ?_)
  refine Exists.intro a (Exists.intro b (And.intro hb.1 ?_))
  refine Exists.intro (fun i => B + v a i - v b i) (fun i => ?_)
  have eq : v a i / (B + 1) = v b i / (B + 1) :=
    congrArg Fin.val (congrFun hb.2 i)
  have near (x y : Nat) (hxy : x / (B + 1) = y / (B + 1)) : x <= y + B := by
    have ra := Nat.mod_add_div x (B + 1)
    have rb := Nat.mod_add_div y (B + 1)
    rw [hxy] at ra
    have ma : x % (B + 1) < B + 1 := Nat.mod_lt _ (by omega)
    omega
  exact And.intro (Nat.sub_le_iff_le_add.mpr (by
    have ha' := near _ _ eq
    change B + v a i <= 2 * B + v b i
    omega)) (Nat.sub_add_cancel (by
      rw [Nat.add_comm]
      exact near _ _ eq.symm))

/-- Reduce powers modulo the given period. -/
theorem root_pow_mod {z : K} (hz : z ^ N = 1) (k : Nat) : z ^ (k % N) = z ^ k := by
  calc
    _ = z ^ (k % N + N * (k / N)) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

/-- A common scalar shift compares the two sets of exponents. -/
theorem shifted_character {z : K} (hz : z ^ N = 1) (nz : Not (z = 0))
    (a b w B k e : Nat) (eq : w + (b * e) % N = B + (a * e) % N) :
    (z ^ k) ^ w = (z ^ k) ^ B * ((z ^ a / z ^ b) ^ k) ^ e := by
  have lift (x : Nat) : (z ^ k) ^ ((x * e) % N) = ((z ^ x) ^ k) ^ e := by
    have h : (z ^ k) ^ N = 1 := by rw [<- pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
    rw [root_pow_mod h, pow_mul, <- pow_mul z k, Nat.mul_comm k, pow_mul]
  rw [div_pow, div_pow, <- mul_div_assoc, eq_div_iff (pow_ne_zero _ (pow_ne_zero _
    (pow_ne_zero b nz))), <- lift b, <- lift a, <- pow_add, <- pow_add, eq]

/-- In each adjacent pair of powers at least one differs from one. -/
theorem wrong_inputs {x : K} (hx : Not (x = 1)) (N : Nat) :
    Exists fun k : Fin (N / 2) -> Fin N =>
      And (Function.Injective k) (forall i, Not (x ^ (k i).val = 1)) := by
  classical
  have select (i : Fin (N / 2)) : Exists fun j : Fin N =>
      And (2 * i.val <= j.val) (And (j.val <= 2 * i.val + 1) (Not (x ^ j.val = 1))) := by
    have h := i.isLt
    by_cases p : x ^ (2 * i.val) = 1
    next =>
      refine Exists.intro (Fin.mk (2 * i.val + 1) (by omega))
        (And.intro (Nat.le_succ _) (And.intro le_rfl ?_))
      change Not (x ^ (2 * i.val + 1) = 1)
      rw [pow_succ, p, one_mul]
      exact hx
    next =>
      exact Exists.intro (Fin.mk (2 * i.val) (by omega))
        (And.intro le_rfl (And.intro (Nat.le_succ _) p))
  refine Exists.intro (fun i => (select i).choose) (And.intro ?_
    (fun i => (select i).choose_spec.2.2))
  intro i j he
  have hi := (select i).choose_spec
  have hj := (select j).choose_spec
  have eq : (select i).choose.val = (select j).choose.val := congrArg Fin.val he
  have hi1 := hi.1
  have hi2 := hi.2.1
  rw [eq] at hi1 hi2
  apply Fin.ext
  omega

/-- A rank loss at every wrong root forces many coefficient maps. -/
theorem sparse_character_cost [Module.Finite K V]
    (A : I -> LinearMap (RingHom.id K) V W) (e : I -> Nat) (z : K)
    (hz : z ^ N = 1) (nz : Not (z = 0))
    (primitive : Function.Injective (fun j : Fin N => z ^ j.val))
    (gap scale : Nat) (hr : 0 < finrank K (characterSum A e 1).range)
    (loss : forall u : K, u ^ N = 1 -> Not (u = 1) ->
      gap * finrank K (characterSum A e 1).range <=
        scale * (finrank K (characterSum A e 1).range - finrank K (characterSum A e u).range))
    (Q B : Nat) (cover : N <= Q * (B + 1))
    (margin : scale * (2 * B + 1) < (N / 2) * gap) :
    N <= Q ^ Fintype.card I := by
  by_contra fail
  have room := Nat.lt_of_not_ge fail
  refine Exists.elim (compress_exponents e Q B room cover) (fun a ha => ?_)
  refine Exists.elim ha (fun b hb => ?_)
  refine Exists.elim hb.2 (fun w hw => ?_)
  let u := z ^ a.val / z ^ b.val
  have hn : Not (u = 1) := by
    intro h
    exact hb.1 (primitive ((div_eq_one_iff_eq (pow_ne_zero b.val nz)).mp h))
  have per : u ^ N = 1 := by
    have one (m : Nat) : (z ^ m) ^ N = 1 := by
      rw [<- pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
    unfold u
    rw [div_pow, one, one, div_one]
  refine Exists.elim (wrong_inputs hn N) (fun k hk => ?_)
  let v := fun j => z ^ (k j).val - 1
  have inj : Function.Injective v := by
    intro i j eq
    exact hk.1 (primitive (sub_left_inj.mp eq))
  have wrong (i) : Not (v i = 0) := by
    intro h
    have e0 : z ^ (k i).val = 1 := sub_eq_zero.mp h
    have fix (m : Nat) : (z ^ m) ^ (k i).val = 1 := by
      rw [<- pow_mul, Nat.mul_comm, pow_mul, e0, one_pow]
    apply hk.2 i
    unfold u
    rw [div_pow, fix, fix, div_one]
  have hi : characterSum A w 1 = characterSum A e 1 := by
    simp only [characterSum, one_pow]
  have compare (j : Nat) :
      (characterSum A w (z ^ j)).range <= (characterSum A e (u ^ j)).range := by
    have eq : characterSum A w (z ^ j) =
        HSMul.hSMul ((z ^ j) ^ B) (characterSum A e (u ^ j)) := by
      unfold characterSum
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [shifted_character hz nz a.val b.val (w i) B j (e i) (hw i).2, mul_smul]
    rw [eq]
    intro y hy
    refine Exists.elim hy (fun x hx => ?_)
    exact Exists.intro (HSMul.hSMul ((z ^ j) ^ B) x) ((map_smul _ _ _).trans hx)
  refine Exists.elim (characterSum_family (d := 2 * B) A w
    (fun i => Nat.le_succ_of_le (hw i).1)) (fun L hL => ?_)
  rw [hi] at hL
  have cost : Fintype.card (Fin (N / 2)) * gap <= scale * (2 * B + 1) := by
    apply rank_gap_cost (characterSum A e 1) L v inj wrong gap scale hr
    intro i
    unfold v
    rw [hL]
    have per' : (u ^ (k i).val) ^ N = 1 := by
      rw [<- pow_mul, Nat.mul_comm, pow_mul, per, one_pow]
    refine (loss _ per' (hk.2 i)).trans (Nat.mul_le_mul_left scale ?_)
    exact Nat.sub_le_sub_left (Submodule.finrank_mono (compare _)) _
  rw [Fintype.card_fin] at cost
  exact (not_le.mpr margin) cost

/-- With 2^t labels and a fixed positive relative rank gap, the number of characters
must grow at least linearly with t. The displayed comparison is cross-multiplied. -/
theorem dyadic_character_cost [Module.Finite K V]
    (A : I -> LinearMap (RingHom.id K) V W) (e : I -> Nat) (z : K)
    (hz : z ^ N = 1) (nz : Not (z = 0))
    (primitive : Function.Injective (fun j : Fin N => z ^ j.val))
    (gap scale : Nat) (hr : 0 < finrank K (characterSum A e 1).range)
    (loss : forall u : K, u ^ N = 1 -> Not (u = 1) ->
      gap * finrank K (characterSum A e 1).range <=
        scale * (finrank K (characterSum A e 1).range - finrank K (characterSum A e u).range))
    (k t : Nat) (hN : N = 2 ^ t) (hk : k + 1 <= t) (hs : 0 < scale)
    (hc : 2 * scale <= gap * 2 ^ k) :
    t <= (k + 1) * Fintype.card I := by
  let m := 2 ^ (t - (k + 1))
  have pos : 0 < m := by unfold m; exact pow_pos (by decide) _
  have eq : N = 2 ^ (k + 1) * m := by
    unfold m
    rw [<- pow_add, Nat.add_sub_of_le hk, hN]
  have cover : N <= 2 ^ (k + 1) * (m - 1 + 1) := by rw [Nat.sub_add_cancel pos, <- eq]
  have half : N / 2 = 2 ^ k * m := by
    rw [eq, pow_succ, mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have margin : scale * (2 * (m - 1) + 1) < (N / 2) * gap := by
    rw [half]
    calc
      _ < scale * (2 * m) := Nat.mul_lt_mul_of_pos_left (by omega) hs
      _ = 2 * scale * m := by ring
      _ <= gap * 2 ^ k * m := Nat.mul_le_mul_right m hc
      _ = _ := by ring
  have bound := sparse_character_cost A e z hz nz primitive gap scale hr loss _ _ cover margin
  rw [hN, <- pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end Module.End.PolynomialTest

namespace ZMod

variable {N : Nat} [NeZero N]

/-- The parameters at which one affine coordinate vanishes. -/
def affineZeros (w : Nat) (b : ZMod N) : Finset (ZMod N) :=
  Finset.univ.filter fun x => b + x * (w : ZMod N) = 0

/-- A nonempty coordinate fiber consists of a translated progression. -/
theorem card_affineZeros_of_mem {w : Nat} {b a : ZMod N}
    (ha : b + a * (w : ZMod N) = 0) :
    (affineZeros w b).card = N.gcd w := by
  let m := N / N.gcd w
  have hn := NeZero.ne N
  have hm : m * N.gcd w = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N w)
  have pos : 0 < m :=
    Nat.div_pos (Nat.gcd_le_left w (Nat.pos_of_ne_zero hn))
      (Nat.gcd_pos_of_pos_left w (Nat.pos_of_ne_zero hn))
  have step (n : Nat) : (Dvd.dvd m n) <-> (n : ZMod N) * (w : ZMod N) = 0 := by
    rw [show m = addOrderOf (w : ZMod N) from (addOrderOf_coe w hn).symm,
      addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
  have small {i : Nat} (hi : Membership.mem (Finset.range (N.gcd w)) i) : m * i < N :=
    lt_of_lt_of_eq ((Nat.mul_lt_mul_left pos).mpr (Finset.mem_range.mp hi)) hm
  symm
  refine Eq.trans (Finset.card_range (N.gcd w)).symm ?_
  refine Finset.card_bij (fun i _ => a + ((m * i : Nat) : ZMod N)) ?_ ?_ ?_
  next =>
    intro i _
    refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
    rw [add_mul, <- add_assoc, ha, zero_add]
    exact (step _).mp (Nat.dvd_mul_right m i)
  next =>
    intro i hi j hj he
    have h := congrArg ZMod.val (add_left_cancel he)
    rw [val_natCast_of_lt (small hi), val_natCast_of_lt (small hj)] at h
    exact Nat.mul_left_cancel pos h
  next =>
    intro x hx
    have eq := (Finset.mem_filter.mp hx).2
    have dvd : Dvd.dvd m (x - a).val := by
      apply (step _).mpr
      rw [natCast_zmod_val, sub_mul, sub_eq_zero]
      exact add_left_cancel (eq.trans ha.symm)
    refine dvd.elim fun i hi => ?_
    have lt : m * i < m * N.gcd w := by
      rw [<- hi, hm]
      exact val_lt _
    refine Exists.intro i (Exists.intro (Finset.mem_range.mpr
      ((Nat.mul_lt_mul_left pos).mp lt)) ?_)
    rw [<- hi, natCast_zmod_val, add_sub_cancel]

/-- A row uses its entire positive weight exactly when the weight divides
both the period and the residue. -/
theorem card_affineZeros_bound {w : Nat} (pos : 0 < w) (b : ZMod N) :
    And ((affineZeros w b).card <= w)
      ((affineZeros w b).card = w <-> And (Dvd.dvd w N) (Dvd.dvd w b.val)) := by
  by_cases hit : (affineZeros w b).Nonempty
  case pos =>
    refine hit.elim fun a ha => ?_
    have root := (Finset.mem_filter.mp ha).2
    rw [card_affineZeros_of_mem root, Nat.gcd_eq_right_iff_dvd]
    refine And.intro (Nat.gcd_le_right N pos) (Iff.intro (fun hw => And.intro hw ?_) And.left)
    have h := congrArg (ZMod.castHom hw (ZMod w)) root
    rw [map_add, map_mul, map_natCast, natCast_self, mul_zero, add_zero, map_zero,
      castHom_apply, cast_eq_val] at h
    exact (natCast_eq_zero_iff _ _).mp h
  case neg =>
    have empty : (affineZeros w b).card = 0 := Nat.eq_zero_of_not_pos
      (fun h => hit (Finset.card_pos.mp h))
    rw [empty]
    refine And.intro (Nat.zero_le _) (Iff.intro (fun he => (pos.ne he).elim) ?_)
    intro hw
    refine hw.2.elim fun k hk => (hit (Exists.intro (-(k : ZMod N)) ?_)).elim
    refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
    have he : b = (w : ZMod N) * (k : ZMod N) := by
      rw [<- Nat.cast_mul, <- hk, natCast_zmod_val]
    rw [he, neg_mul, mul_comm (k : ZMod N), add_neg_cancel]

variable {I : Type*} [Fintype I]

/-- Number of affine coordinates vanishing at a common parameter. -/
def zeroMultiplicity (w : I -> Nat) (b : I -> ZMod N) (x : ZMod N) : Nat :=
  (Finset.univ.filter fun i => b i + x * (w i : ZMod N) = 0).card

/-- Count the parameters avoiding every coordinate hyperplane. -/
def survivingShifts (w : I -> Nat) (b : I -> ZMod N) : Nat :=
  (Finset.univ.filter fun x => zeroMultiplicity w b x = 0).card

/-- The surviving shifts are exactly those with no vanishing coordinate. -/
theorem survivingShifts_eq_card (w : I -> Nat) (b : I -> ZMod N) :
    survivingShifts w b =
      (Finset.univ.filter fun x => forall i, Not (b i + x * (w i : ZMod N) = 0)).card := by
  unfold survivingShifts zeroMultiplicity
  apply congrArg Finset.card
  exact Finset.filter_congr fun x _ => by simp

/-- With a total weight of one period, the number of surviving shifts
equals unused weight plus repeated hits, counted with multiplicity. -/
theorem survivingShifts_eq (w : I -> Nat) (b : I -> ZMod N)
    (pos : forall i, 0 < w i) (total : Finset.univ.sum w = N) :
    survivingShifts w b =
      (Finset.univ.sum fun i => w i - (affineZeros (w i) (b i)).card) +
      (Finset.univ.sum fun x => zeroMultiplicity w b x - 1) := by
  let c := fun i => (affineZeros (w i) (b i)).card
  let m := zeroMultiplicity w b
  have count : Finset.univ.sum c = Finset.univ.sum m := by
    simp only [c, m, affineZeros, zeroMultiplicity, Finset.card_filter]
    exact Finset.sum_comm
  have rows : (Finset.univ.sum fun i => w i - c i) + Finset.univ.sum c = N := by
    refine Eq.trans ?_ total
    rw [<- Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      Nat.sub_add_cancel (card_affineZeros_bound (pos i) (b i)).1
  have columns : (Finset.univ.sum fun x => m x - 1) + N =
      Finset.univ.sum m + survivingShifts w b := by
    have ones : (Finset.univ.sum fun _ : ZMod N => 1) = (N : Nat) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    unfold survivingShifts
    rw [Finset.card_filter]
    refine Eq.trans (congrArg (fun a => (Finset.univ.sum fun x => m x - 1) + a)
      ones.symm) ?_
    rw [<- Finset.sum_add_distrib, <- Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change m x - 1 + 1 = m x + if m x = 0 then 1 else 0
    split <;> omega
  change survivingShifts w b = (Finset.univ.sum fun i => w i - c i) +
    (Finset.univ.sum fun x => m x - 1)
  omega

/-- Exact coverage is equivalent to both divisibility conditions in every
row together with pairwise disjointness of the coordinate zero sets. -/
theorem survivingShifts_eq_zero_iff (w : I -> Nat) (b : I -> ZMod N)
    (pos : forall i, 0 < w i) (total : Finset.univ.sum w = N) :
    survivingShifts w b = 0 <->
      And (forall i, And (Dvd.dvd (w i) N) (Dvd.dvd (w i) (b i).val))
        (forall x i j, b i + x * (w i : ZMod N) = 0 ->
          b j + x * (w j : ZMod N) = 0 -> i = j) := by
  rw [survivingShifts_eq w b pos total, Nat.add_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  case mp =>
    intro h
    constructor
    case left =>
      intro i
      have bound := card_affineZeros_bound (pos i) (b i)
      exact bound.2.mp (le_antisymm bound.1 (Nat.sub_eq_zero_iff_le.mp
        (h.1 i (Finset.mem_univ _))))
    case right =>
      intro x i j hi hj
      have le := Nat.sub_eq_zero_iff_le.mp (h.2 x (Finset.mem_univ _))
      exact Finset.card_le_one.mp le i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hi))
        j (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hj))
  case mpr =>
    intro h
    constructor
    case left =>
      intro i _
      rw [(card_affineZeros_bound (pos i) (b i)).2.mpr (h.1 i), Nat.sub_self]
    case right =>
      intro x _
      apply Nat.sub_eq_zero_iff_le.mpr
      exact Finset.card_le_one.mpr fun i hi j hj =>
        h.2 x i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end ZMod
