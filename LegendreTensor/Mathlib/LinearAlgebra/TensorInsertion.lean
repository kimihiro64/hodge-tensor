/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.BaseLocusObstruction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring

/-!
# Inserting a vector into one of many slots

A large subspace cannot be isotropic for a pairing of large rank.
We quantify this on a sum of blocks indexed by the slots available
for insertion. The dimension in the next power bounds the combined
cost of all kernels, including the block with no available slot.
-/

set_option autoImplicit false

open Module

namespace TensorInsertion

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- The pairing need not be symmetric. Only the first argument
must separate points before applying the operator. -/
theorem isotropic_bound (A : Submodule K V) (D : Module.End K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair)
    (zero : forall a b : A, pair (D a) b = 0) :
    2 * finrank K A - finrank K V <= finrank K D.ker := by
  let R := D.domRestrict A
  have row : Function.Exact A.subtype A.mkQ :=
    LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
  have z : forall p : R.range, forall a : A, pair p.val a = 0 := by
    intro p a
    refine (LinearMap.mem_range.mp p.property).elim fun b hb => ?_
    rw [<- hb]
    exact zero b a
  have dim := BaseLocusObstruction.principal_bound A.subtype A.mkQ row
    (LinearMap.id : Module.End K V) Function.surjective_id
    (pair.comp R.range.subtype) (sep.comp R.range.subtype_injective) z
  have lower : finrank K R.ker <= finrank K D.ker := by
    rw [<- A.finrank_map_subtype_eq, LinearMap.ker_domRestrict]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  have total := R.finrank_range_add_finrank_ker
  have codim := A.mkQ.finrank_range_add_finrank_ker
  rw [Submodule.ker_mkQ] at codim
  omega

/-- A uniform square bound for the middle layer of an even cube. -/
theorem central_even (m : Nat) :
    (2 * m + 1) * m.centralBinom ^ 2 <= 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m + 1)^2 by positivity)
    calc
      _ = (2 * m + 3) * ((m + 1) * (m + 1).centralBinom) ^ 2 := by ring
      _ = 4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * m.centralBinom ^ 2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ <= 4 * (4 * (m + 1)^2) * 16 ^ m := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left 4 ?_) ih
        exact Nat.le.intro (k := 1) (by ring)
      _ = _ := by ring

/-- Middle layers, including odd lengths. -/
theorem central (j : Nat) :
    (j + 1) * (j.choose (j / 2)) ^ 2 <= (2 ^ j) ^ 2 := by
  let m := j / 2
  by_cases h : j = 2 * m
  next =>
    have l := central_even m
    rw [Nat.centralBinom_eq_two_mul_choose] at l
    change (j + 1) * (j.choose m) ^ 2 <= _
    rw [h]
    exact l.trans_eq (by rw [show (16 : Nat) = 2^4 by decide, <- pow_mul]; ring)
  next =>
    have o : j = 2 * m + 1 := by omega
    have l := central_even (m + 1)
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Nat.choose_succ_succ', Nat.choose_symm_half] at l
    change (j + 1) * (j.choose m) ^ 2 <= _
    rw [o]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = (2 * m + 1 + 1) * ((2 * m + 1).choose m + (2 * m + 1).choose m) ^ 2 := by ring
      _ <= _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ <= _ := l
      _ = _ := by rw [show (16 : Nat) = 2^4 by decide, <- pow_mul]; ring

/-- Add a slot for insertion and keep the same residual tensor. -/
theorem adjacent (n j t : Nat) :
    2 * (n + 1) * (n.choose j * j.choose (j / 2) * t) ^ 2 <=
      (n.choose j * 2 ^ j * t) * ((n + 1).choose (j + 1) * 2 ^ (j + 1) * t) := by
  calc
    _ = 2 * ((n + 1) * n.choose j) * (n.choose j * t ^ 2) * (j.choose (j / 2)) ^ 2 := by ring
    _ = (2 * (n + 1).choose (j + 1) * (n.choose j * t ^ 2)) *
        ((j + 1) * (j.choose (j / 2)) ^ 2) := by
      rw [Nat.add_one_mul_choose_eq]
      ring
    _ <= _ := Nat.mul_le_mul_left _ (central j)
    _ = _ := by ring

/-- The total dimension when a block with j distinguished slots
has two choices at each of them and a residual multiplicity w. -/
def mass (n : Nat) (w : Nat -> Nat) : Nat :=
  (Finset.range (n + 1)).sum fun j => n.choose j * 2 ^ j * w (n - j)

/-- A central layer from each block, including the empty one. -/
def loss (n : Nat) (w : Nat -> Nat) : Nat :=
  (Finset.range (n + 1)).sum fun j => n.choose j * j.choose (j / 2) * w (n - j)

/-- A single comparison at two consecutive tensor lengths controls
the whole kernel. No estimates on w or its growth are needed. -/
theorem square_bound (n : Nat) (w : Nat -> Nat) :
    2 * (n + 1) * loss n w ^ 2 <= mass n w * (mass (n + 1) w - w (n + 1)) := by
  let s := Finset.range (n + 1)
  let d := 2 * (n + 1)
  let r := fun j => n.choose j * Nat.choose j (j / 2) * w (n - j)
  let f := fun j => n.choose j * 2 ^ j * w (n - j)
  let g := fun j => (n + 1).choose (j + 1) * 2 ^ (j + 1) * w (n - j)
  have eq : mass (n + 1) w = s.sum g + w (n + 1) := by
    unfold mass
    rw [Finset.sum_range_succ']
    simp only [s, g, Nat.add_sub_add_right, Nat.choose_zero_right, pow_zero, one_mul,
      Nat.sub_zero]
  rw [eq, Nat.add_sub_cancel]
  have localSq (j : Nat) (_ : Membership.mem s j) :
      (d * r j) ^ 2 <= f j * (d * g j) := by
    calc
      _ = d * (d * (r j) ^ 2) := by ring
      _ <= d * (f j * g j) := Nat.mul_le_mul_left _ (adjacent n j (w (n - j)))
      _ = _ := by ring
  have bound := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun j => d * r j) (f := f) (g := fun j => d * g j)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) localSq
  rw [<- Finset.mul_sum, <- Finset.mul_sum] at bound
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d; omega)
  change d * (d * (s.sum r) ^ 2) <= d * (s.sum f * s.sum g)
  exact le_trans (le_of_eq (by ring : d * (d * (s.sum r) ^ 2) = (d * s.sum r) ^ 2))
    (bound.trans_eq (by ring))

/-- A finite obstruction to having a large isotropic subspace. -/
theorem threshold (A : Submodule K V) (D : Module.End K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair)
    (zero : forall a b : A, pair (D a) b = 0)
    (n : Nat) (w : Nat -> Nat) (dim : finrank K V = mass n w)
    (kernel : finrank K D.ker <= loss n w) :
    2 * (n + 1) * (2 * finrank K A - finrank K V) ^ 2 <=
      finrank K V * (mass (n + 1) w - w (n + 1)) := by
  have h := (isotropic_bound A D pair sep zero).trans kernel
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans
    ((square_bound n w).trans_eq (by rw [dim]))

/-- The upper bound for the kernel of the k-th power of the
insertion operator on j slots, starting from a single scalar. -/
def nullity : Nat -> Nat -> Nat
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | _ + 1, 0 => 0
  | j + 1, k + 1 => nullity j k + nullity j (k + 2)

/-- The increments are successive layers read outwards from the middle. -/
theorem nullity_step (j k : Nat) :
    nullity j (k + 1) = nullity j k + j.choose ((j + k + 1) / 2) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [nullity]
  | succ j ih =>
    cases k with
    | zero =>
      have flip : j.choose ((j + 0 + 1) / 2) = j.choose (j / 2) :=
        Nat.choose_symm_of_eq_add (by omega)
      have h0 : nullity j 0 = 0 := by cases j <;> rfl
      rw [nullity, nullity, ih 1, ih 0, flip, h0,
        show (j + 1 + 0 + 1) / 2 = j / 2 + 1 by omega,
        Nat.choose_succ_succ']
      omega
    | succ k =>
      rw [nullity, nullity, show k.succ + 2 = k + 2 + 1 by omega, ih k, ih (k + 2),
        show (j + 1 + (k + 1) + 1) / 2 = (j + k + 1) / 2 + 1 by omega,
        show (j + (k + 2) + 1) / 2 = (j + k + 1) / 2 + 1 by omega, Nat.choose_succ_succ']
      omega

/-- Only the middle layer is lost for the first power. -/
theorem nullity_one (j : Nat) : nullity j 1 = j.choose (j / 2) := by
  have h0 : nullity j 0 = 0 := by cases j <;> rfl
  exact (nullity_step j 0).trans (by
    rw [h0, zero_add]
    exact Nat.choose_symm_of_eq_add (by omega))

section Step

variable {U : Type*} [AddCommGroup U] [Module K U] [Module.Finite K U]
    (D : Module.End K V) (T : Module.End K U)
    (u v : LinearMap (RingHom.id K) V U)
    (left : forall x, u (D x) = T (u x))
    (right : forall x, v (D x) = u x + T (v x))

omit [Module.Finite K V] [Module.Finite K U] in
include left in
theorem left_power (x : V) (k : Nat) : u ((D ^ k) x) = (T ^ k) (u x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, left, ih, Module.End.mul_apply]

omit [Module.Finite K V] [Module.Finite K U] in
include left right in
theorem right_power (x : V) (k : Nat) :
    v ((D ^ (k + 1)) x) =
      HSMul.hSMul ((k + 1 : Nat) : K) ((T ^ k) (u x)) + (T ^ (k + 1)) (v x) := by
  induction k with
  | zero => simp [right]
  | succ k ih =>
    rw [pow_succ' D, Module.End.mul_apply, right, left_power D T u left, ih,
      map_add, map_smul, Nat.cast_succ, add_smul, one_smul]
    rw [pow_succ' T (k + 1), pow_succ' T k]
    simp only [Module.End.mul_apply, Nat.cast_succ, add_smul, one_smul]
    ac_rfl

omit [Module.Finite K V] in
include left right in
/-- Split the last slot. The triangular map to the two smaller
kernels is injective in characteristic zero. -/
theorem kernel_step [CharZero K] (joint : Function.Injective (u.prod v)) (k : Nat) :
    finrank K (D ^ (k + 1)).ker <=
      finrank K (T ^ k).ker + finrank K (T ^ (k + 2)).ker := by
  let S := (D ^ (k + 1)).ker
  let c := ((k + 1 : Nat) : K)
  let F := HSMul.hSMul c u + T.comp v
  have first (x : S) : Membership.mem (T ^ k).ker (F x) := by
    have hz : (D ^ (k + 1)) x = 0 := x.property
    apply LinearMap.mem_ker.mpr
    change (T ^ k) (HSMul.hSMul c (u x) + T (v x)) = 0
    rw [map_add, map_smul, <- Module.End.mul_apply, <- pow_succ]
    exact (right_power D T u v left right x k).symm.trans (by rw [hz, map_zero])
  have second (x : S) : Membership.mem (T ^ (k + 2)).ker (v x) := by
    have hz : (D ^ (k + 1)) x = 0 := x.property
    have h := right_power D T u v left right x k
    rw [hz, map_zero] at h
    have hh := congrArg T h
    rw [map_zero, map_add, map_smul, <- Module.End.mul_apply, <- pow_succ',
      <- left_power D T u left, hz, map_zero, smul_zero, zero_add] at hh
    apply LinearMap.mem_ker.mpr
    rw [pow_succ', Module.End.mul_apply]
    exact hh.symm
  let a := (F.domRestrict S).codRestrict (T ^ k).ker first
  let b := (v.domRestrict S).codRestrict (T ^ (k + 2)).ker second
  have hi : Function.Injective (a.prod b) := by
    intro x y h
    have h1 : HSMul.hSMul c (u x) + T (v x) = HSMul.hSMul c (u y) + T (v y) :=
      congrArg (fun z => z.1.val) h
    have h2 : v x = v y := congrArg (fun z => z.2.val) h
    rw [h2] at h1
    have nz : Not (c = 0) := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact Subtype.ext (joint (Prod.ext (smul_right_injective U nz (add_right_cancel h1)) h2))
  simpa only [finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

end Step

section Blocks

variable [CharZero K] {E : Nat -> Type*}
    [forall j, AddCommGroup (E j)] [forall j, Module K (E j)]
    [forall j, Module.Finite K (E j)] (T : forall j, Module.End K (E j))
    (base : finrank K (E 0) <= 1)
    (u v : forall j, LinearMap (RingHom.id K) (E (j + 1)) (E j))
    (joint : forall j, Function.Injective ((u j).prod (v j)))
    (left : forall j x, u j (T (j + 1) x) = T j (u j x))
    (right : forall j x, v j (T (j + 1) x) = u j x + T j (v j x))

include base joint left right in
/-- The last-slot rule bounds the kernel of every power, uniformly
in the number of slots. The coordinate maps need only be injective
together. -/
theorem block_bound (j k : Nat) :
    finrank K ((T j) ^ k).ker <= nullity j k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp [nullity, LinearMap.ker_eq_bot']
    | succ k => exact (Submodule.finrank_le _).trans base
  | succ j ih =>
    cases k with
    | zero =>
      simp [nullity, LinearMap.ker_eq_bot']
    | succ k =>
      exact (kernel_step _ _ _ _ (left j) (right j) (joint j) k).trans
        (Nat.add_le_add (ih k) (ih (k + 2)))

include base joint left right in
/-- The slot decomposition suffices for the dimension comparison.
The number of residual directions need not be bounded in advance. -/
theorem insertion_bound (A : Submodule K V) (D : Module.End K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair)
    (zero : forall a b : A, pair (D a) b = 0)
    (n : Nat) (w : Nat -> Nat) (dim : finrank K V = mass n w)
    (read : forall j : Fin (n + 1), Fin (n.choose j.val * w (n - j.val)) ->
      LinearMap (RingHom.id K) V (E j.val))
    (faithful : forall x y, (forall j i, read j i x = read j i y) -> x = y)
    (act : forall j i x, read j i (D x) = T j.val (read j i x)) :
    2 * (n + 1) * (2 * finrank K A - finrank K V) ^ 2 <=
      finrank K V * (mass (n + 1) w - w (n + 1)) := by
  apply threshold A D pair sep zero n w dim
  let R (j : Fin (n + 1)) (i : Fin (n.choose j.val * w (n - j.val))) :=
    ((read j i).domRestrict D.ker).codRestrict (T j.val).ker (by
      intro x
      apply LinearMap.mem_ker.mpr
      change T j.val (read j i x.val) = 0
      rw [<- act, LinearMap.mem_ker.mp x.property, map_zero])
  let F := LinearMap.pi fun j => LinearMap.pi (R j)
  have hi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply faithful
    intro j i
    exact congrArg Subtype.val (congrFun (congrFun h j) i)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  refine h.trans ?_
  unfold loss
  rw [<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro j _
  have step := block_bound T base u v joint left right j.val 1
  rw [pow_one, nullity_one] at step
  exact (Nat.mul_le_mul_left _ step).trans_eq (by ring)

end Blocks

/-- A finite sufficient test with integer margins. The lower
bound on the subspace and the growth bound on the next length
must refer to the same system. -/
theorem crossing (h a nextDim b r s n : Nat)
    (nonempty : 0 < h)
    (supply : (s + r) * h <= s * (2 * a))
    (growth : nextDim <= b * h)
    (length : s ^ 2 * b < 2 * (n + 1) * r ^ 2) :
    h * nextDim < 2 * (n + 1) * (2 * a - h) ^ 2 := by
  have diff : r * h <= s * (2 * a - h) := by
    rw [Nat.mul_sub]
    rw [add_mul] at supply
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := s ^ 2)
  calc
    _ <= s ^ 2 * (h * (b * h)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ growth)
    _ = s ^ 2 * b * h ^ 2 := by ring
    _ < 2 * (n + 1) * r ^ 2 * h ^ 2 :=
      Nat.mul_lt_mul_of_pos_right length (Nat.pow_pos nonempty)
    _ = 2 * (n + 1) * (r * h) ^ 2 := by ring
    _ <= 2 * (n + 1) * (s * (2 * a - h)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left diff 2)
    _ = _ := by ring

/-- A symmetric matrix with nonnegative entries is bounded on
squares by a weighted row estimate. For rational simple summands,
the weights t are dimensions over their endomorphism rings,
q are the dimensions of those rings and t times y are the
multiplicities. -/
theorem symmetric_growth {I : Type*} [Fintype I] (B : I -> I -> Rat)
    (t y q : I -> Rat) (b : Rat)
    (symm : forall i j, B i j = B j i)
    (pos : forall i j, 0 <= B i j)
    (wt : forall i, 0 <= t i)
    (rows : forall i, Finset.univ.sum (fun j => B i j * t j) <= b * (q i * t i)) :
    Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
      (t i * y i) * (t j * y j) * B i j)) <=
        b * Finset.univ.sum (fun i => q i * (t i * y i)^2) := by
  let a := fun i j => t i * y i ^ 2 * (B i j * t j)
  have upper : Finset.univ.sum (fun i => Finset.univ.sum (a i)) <=
      b * Finset.univ.sum (fun i => q i * (t i * y i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold a
    rw [<- Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (rows i) (mul_nonneg (wt i) (sq_nonneg _))).trans_eq
      (by ring)
  have pair (i j : I) :
      2 * (t i * y i * (t j * y j) * B i j) <= a i j + a j i := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg (wt i) (wt j)) (pos i j))
      (sq_nonneg (y i - y j))
    unfold a
    rw [symm j i]
    exact sub_nonneg.mp (le_trans h (le_of_eq (by ring)))
  apply le_of_mul_le_mul_left _ (show (0 : Rat) < 2 by decide)
  rw [Finset.mul_sum]
  refine le_trans (b := Finset.univ.sum fun i =>
    Finset.univ.sum (fun j => a i j + a j i)) ?_ ?_
  next =>
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => pair i j
  next =>
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => a j i), two_mul]
    exact add_le_add upper upper

/-- At twice the dimension of the original graded space, a
three-quarter supply suffices. -/
theorem three_quarters (h a nextDim b : Nat)
    (nonempty : 0 < h) (supply : 3 * h <= 4 * a) (growth : nextDim <= b * h) :
    h * nextDim < 2 * (2 * b + 1) * (2 * a - h) ^ 2 :=
  crossing h a nextDim b 1 2 (2 * b) nonempty (by omega) growth (by
    simp only [pow_two, mul_one]
    omega)

section Recovery

variable [CharZero K] {E : Nat -> Type*}
    [forall j, AddCommGroup (E j)] [forall j, Module K (E j)]
    [forall j, Module.Finite K (E j)] (T : forall j, Module.End K (E j))
    (base : finrank K (E 0) <= 1)
    (u v : forall j, LinearMap (RingHom.id K) (E (j + 1)) (E j))
    (joint : forall j, Function.Injective ((u j).prod (v j)))
    (left : forall j x, u j (T (j + 1) x) = T j (u j x))
    (right : forall j x, v j (T (j + 1) x) = u j x + T j (v j x))

variable {L : Type*} [AddCommGroup L] [Module K L]

include base joint left right in
/-- Recover the target span from the span of pair contractions
when a subspace of sufficient dimension is available. Each functional
that misses the anchors but detects the target must act by insertion
on the ambient space. The block coordinates may depend on that
functional. No rank or kernel hypothesis is imposed on the insertion. -/
theorem pair_span (H Z : Submodule K L) (A : Submodule K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V)) (sep : Function.Injective pair)
    (cut : A -> A -> L) (b : Nat)
    (nonempty : 0 < finrank K V)
    (supply : 3 * finrank K V <= 4 * finrank K A)
    (insertions : forall f : Module.Dual K L, Z <= LinearMap.ker f ->
      Not (H <= LinearMap.ker f) ->
      Exists fun D : Module.End K V => Exists fun w : Nat -> Nat =>
      Exists fun read : forall j : Fin (2 * b + 1),
        Fin ((2 * b).choose j.val * w (2 * b - j.val)) -> LinearMap (RingHom.id K) V (E j.val) =>
      finrank K V = mass (2 * b) w /\
      mass (2 * b + 1) w <= b * finrank K V /\
      (forall a c : A, pair (D a) c = f (cut a c)) /\
      (forall x y, (forall j i, read j i x = read j i y) -> x = y) /\
      (forall j i x, read j i (D x) = T j.val (read j i x))) :
    H <= Max.max Z (Submodule.span K (Set.range fun z : Prod A A => cut z.1 z.2)) := by
  let P := Submodule.span K (Set.range fun z : Prod A A => cut z.1 z.2)
  intro x hx
  by_contra miss
  refine (Submodule.exists_le_ker_of_notMem miss).elim fun f hf => ?_
  have kill : Z <= LinearMap.ker f := le_trans le_sup_left hf.2
  have live : Not (H <= LinearMap.ker f) := fun h => hf.1 (LinearMap.mem_ker.mp (h hx))
  refine (insertions f kill live).elim fun D hD => hD.elim fun w hw => hw.elim fun read h => ?_
  have zero (a c : A) : pair (D a) c = 0 := by
    rw [h.2.2.1]
    apply LinearMap.mem_ker.mp
    have sub : P <= LinearMap.ker f := le_trans le_sup_right hf.2
    exact sub (Submodule.subset_span (Exists.intro (Prod.mk a c) rfl))
  have upper := insertion_bound T base u v joint left right A D pair sep zero
    (2 * b) w h.1 read h.2.2.2.1 h.2.2.2.2
  have low := three_quarters _ _ _ _ nonempty supply h.2.1
  exact (not_lt_of_ge (upper.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) low

end Recovery

end TensorInsertion
