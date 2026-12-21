/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorInsertion

/-!
# Pair placements and signed insertions

Two placements of a pair with at least two independent coordinates
give disjoint copies of the same tensor space. Counting their slots
forces any subspace of relative dimension at least three quarters
to have a positive image outside the first four support layers.

Signed slot operators give a stronger obstruction for the rank of a
restricted pairing, including when that pairing has a radical.
-/

set_option autoImplicit false

open Module

namespace TensorInsertion

section Placement

variable {K V W I J : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [Nontrivial I] [DecidableEq I]

/-- Put the two ends of a full rank pair in slots 1 and 2,
or in slots 1 and 3. The first slot uses the dual basis.
The index J collects all remaining coordinates. -/
theorem two_placements (x y : LinearMap (RingHom.id K) V W)
    (coord : V -> I -> J -> K) (sep : Function.Injective coord)
    (read : LinearMap (RingHom.id K) W (I -> I -> I -> J -> K))
    (left : forall v i j k u, read (x v) i j k u = if i = j then coord v k u else 0)
    (right : forall v i j k u, read (y v) i j k u = if i = k then coord v j u else 0) :
    2 * finrank K V <= finrank K W := by
  have inj : Function.Injective (x.coprod y) := by
    intro a b eq
    have h := congrArg read eq
    simp only [LinearMap.coprod_apply, map_add] at h
    apply Prod.ext
    case fst =>
      apply sep
      funext k u
      refine (exists_ne k).elim fun i hi => ?_
      have r := congrArg (fun f : I -> I -> I -> J -> K => f i i k u) h
      simpa [left, right, hi] using r
    case snd =>
      apply sep
      funext k u
      refine (exists_ne k).elim fun i hi => ?_
      have r := congrArg (fun f : I -> I -> I -> J -> K => f i k i u) h
      simpa [left, right, hi] using r
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod, <- two_mul] at bound
  exact bound

end Placement

/-- There are j exceptional slots, with u independent labels
on those slots together and t free choices at each other slot. -/
def layer (s t j u : Nat) : Nat := s.choose j * t ^ (s - j) * u

/-- Count distinct pairs of added slots before and after placing them. -/
theorem layer_two (s t j u : Nat) (room : j + 2 <= s) :
    (s - j) * (s - (j + 1)) * layer s t j u =
      t ^ 2 * ((j + 1) * (j + 2) * layer s t (j + 2) u) := by
  unfold layer
  calc
    _ = s.choose j * (s - j) * (s - (j + 1)) * t ^ (s - j) * u := by ring
    _ = s.choose (j + 1) * (s - (j + 1)) * (j + 1) * t ^ (s - j) * u := by
      rw [<- Nat.choose_succ_right_eq]
      ring
    _ = _ := by
      rw [<- Nat.choose_succ_right_eq, show s - j = (s - (j + 2)) + 2 by omega, pow_add]
      ring

/-- When j is at most three, the number of choices of the two
new slots absorbs the loss of two free coordinates. -/
theorem layer_room (b t j u : Nat) (gap : t + 2 <= b) (small : j <= 3) :
    4 * layer (2 * b) t j u <= (j + 1) * (j + 2) * layer (2 * b) t (j + 2) u := by
  by_cases z : t = 0
  case pos =>
    have pos : 0 < 2 * b - j := by omega
    simp [layer, z, zero_pow pos.ne']
  case neg =>
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero z) 2)
    rw [<- layer_two _ _ _ _ (by omega), <- mul_assoc]
    have h : t ^ 2 * 4 = (2 * t) * (2 * t) := by ring
    rw [h]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))

/-- Compare the first layers with the full dimension. Only the
first two placement inequalities are needed. Higher layers can
have arbitrary nonnegative dimensions. -/
theorem low_layers (b t h u v w z : Nat)
    (gap : t + 2 <= b) (pos : 0 < t) (pair : 1 <= u)
    (four : 2 * u <= w) (five : 2 * v <= z)
    (space : layer (2 * b) t 0 1 + layer (2 * b) t 2 u + layer (2 * b) t 3 v +
      layer (2 * b) t 4 w + layer (2 * b) t 5 z <= h) :
    7 * (layer (2 * b) t 0 1 + layer (2 * b) t 2 u + layer (2 * b) t 3 v) < 5 * h := by
  have start : 0 < layer (2 * b) t 0 1 := by
    simpa [layer] using pow_pos pos (2 * b)
  have a := layer_room b t 0 1 gap (by decide)
  have c := layer_room b t 2 u gap (by decide)
  have d := layer_room b t 3 v gap (by decide)
  change 4 * layer (2 * b) t 0 1 <= 2 * layer (2 * b) t 2 1 at a
  change 4 * layer (2 * b) t 2 u <= 12 * layer (2 * b) t 4 u at c
  change 4 * layer (2 * b) t 3 v <= 20 * layer (2 * b) t 5 v at d
  have base : layer (2 * b) t 2 1 <= layer (2 * b) t 2 u := Nat.mul_le_mul_left _ pair
  have even : 2 * layer (2 * b) t 4 u <= layer (2 * b) t 4 w := by
    unfold layer
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ four
  have odd : 2 * layer (2 * b) t 5 v <= layer (2 * b) t 5 z := by
    unfold layer
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ five
  omega

/-- To achieve the three-quarter threshold, a subspace must
supply strictly more than one twenty-eighth of the total dimension
under any projection whose kernel lies in the first four layers. -/
theorem projected_supply {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W]
    (b t u v w z : Nat) (gap : t + 2 <= b) (pos : 0 < t) (pair : 1 <= u)
    (four : 2 * u <= w) (five : 2 * v <= z)
    (space : layer (2 * b) t 0 1 + layer (2 * b) t 2 u + layer (2 * b) t 3 v +
      layer (2 * b) t 4 w + layer (2 * b) t 5 z <= finrank K V)
    (A : Submodule K V) (supply : 3 * finrank K V <= 4 * finrank K A)
    (f : LinearMap (RingHom.id K) V W)
    (low : finrank K f.ker <=
      layer (2 * b) t 0 1 + layer (2 * b) t 2 u + layer (2 * b) t 3 v) :
    finrank K V < 28 * finrank K (A.map f) := by
  have bound := low_layers b t _ u v w z gap pos pair four five space
  have dim := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at dim
  have ker : finrank K (f.domRestrict A).ker <= finrank K f.ker := by
    rw [<- A.finrank_map_subtype_eq, LinearMap.ker_domRestrict]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  omega

/-- A single slot in the next power bounds the entire layer
having no distinguished slots at the current length. -/
theorem empty_layer_cost (n : Nat) (w : Nat -> Nat) :
    2 * (n + 1) * w n <= mass (n + 1) w := by
  unfold mass
  have take := Finset.single_le_sum (f := fun j =>
    (n + 1).choose j * 2 ^ j * w (n + 1 - j))
    (fun _ _ => Nat.zero_le _) (show Membership.mem (Finset.range (n + 1 + 1)) 1 from
      Finset.mem_range.mpr (by omega))
  simpa [Nat.choose_one_right, mul_comm] using take

section Signed

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Rank of a bilinear form restricted in both variables. -/
noncomputable def pairingRank (A : Submodule K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V)) : Nat :=
  finrank K (((A.subtype.dualMap.comp pair).domRestrict A).range)

/-- If D takes A to its radical, then the entire numerical rank
can fit in the kernel of D on the ambient space. -/
theorem rank_le_kernel (A : Submodule K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V)) (D : Module.End K V)
    (stable : forall a : A, Membership.mem A (D a))
    (kill : forall a b : A, pair (D a) b = 0) :
    pairingRank A pair <= finrank K D.ker := by
  let F := (A.subtype.dualMap.comp pair).domRestrict A
  let R := D.domRestrict A
  have sub : R.range <= Submodule.map A.subtype F.ker := by
    intro z hz
    refine (LinearMap.mem_range.mp hz).elim fun a ha => ?_
    let d : A := Subtype.mk (D a) (stable a)
    refine Submodule.mem_map.mpr (Exists.intro d (And.intro ?_ ha))
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    exact kill a
  have im := Submodule.finrank_mono sub
  rw [A.finrank_map_subtype_eq] at im
  have ker : finrank K R.ker <= finrank K D.ker := by
    rw [<- A.finrank_map_subtype_eq, LinearMap.ker_domRestrict]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  have dim := F.finrank_range_add_finrank_ker
  have rank := R.finrank_range_add_finrank_ker
  change finrank K F.range <= finrank K D.ker
  omega

/-- The anticommutator cannot have rank above twice the rank
of the insertion. This does not use a choice of inner product. -/
theorem anticommutator_rank (D Q : Module.End K V) :
    2 * finrank K D.ker <= finrank K V + finrank K (D * Q + Q * D).ker := by
  have left : finrank K (D * Q).range <= finrank K D.range :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range Q D)
  have right : finrank K (Q * D).range <= finrank K D.range := by
    change finrank K (Q.comp D).range <= _
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have cost := Submodule.finrank_mono (LinearMap.range_add_le (D * Q) (Q * D))
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (D * Q).range (Q * D).range
  have x := D.finrank_range_add_finrank_ker
  have y := (D * Q + Q * D).finrank_range_add_finrank_ker
  omega

/-- Either D preserves A and lands in its radical, or the reverse
operator also annihilates the restricted pairing. The pairing need
only be perfect on the ambient space. -/
theorem paired_alternative (A : Submodule K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair) (D Q : Module.End K V)
    (kill : forall a b : A, pair (D a) b = 0)
    (branch : (forall a : A, Membership.mem A (D a)) \/
      (forall a b : A, pair (Q a) b = 0))
    (d : D * D = 0) (q : Q * Q = 0) :
    2 * pairingRank A pair <= finrank K V + finrank K (D * Q + Q * D).ker := by
  cases branch with
  | inl stable =>
    exact (Nat.mul_le_mul_left 2 (rank_le_kernel A pair D stable kill)).trans
      (anticommutator_rank D Q)
  | inr rev =>
    have zero (a b : A) : pair ((D + Q) a) b = 0 := by
      rw [LinearMap.add_apply, map_add, LinearMap.add_apply, kill, rev, add_zero]
    have bound := isotropic_bound A (D + Q) pair sep zero
    have sub : (D + Q).ker <= (D * Q + Q * D).ker := by
      have eq : (D + Q) * (D + Q) = D * Q + Q * D := by
        rw [add_mul, mul_add, mul_add, d, q, zero_add, add_zero]
      rw [<- eq]
      exact LinearMap.ker_le_ker_comp (D + Q) (D + Q)
    have cmp := Submodule.finrank_mono sub
    have le : pairingRank A pair <= finrank K A :=
      LinearMap.finrank_range_le ((A.subtype.dualMap.comp pair).domRestrict A)
    omega

variable {n : Nat}

omit [Module.Finite K V] in
/-- Distinct slots have opposite signs when interchanged.
After summing, only the same-slot actions survive. -/
theorem sum_anticommutator (D Q : Fin n -> Module.End K V)
    (anti : forall i j, Not (i = j) -> D i * Q j + Q j * D i = 0) :
    Finset.univ.sum D * Finset.univ.sum Q + Finset.univ.sum Q * Finset.univ.sum D =
      Finset.univ.sum (fun i => D i * Q i + Q i * D i) := by
  rw [Finset.sum_mul, Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul, <- Finset.sum_add_distrib]
  apply Finset.sum_eq_single i
  next => exact fun j _ h => anti i j (Ne.symm h)
  next => exact fun h => False.elim (h (Finset.mem_univ i))

variable [CharZero K]

omit [Module.Finite K V] in
/-- Square-zero in each slot gives square-zero for the signed sum. -/
theorem sum_square_zero (D : Fin n -> Module.End K V)
    (square : forall i, D i * D i = 0)
    (anti : forall i j, Not (i = j) -> D i * D j + D j * D i = 0) :
    Finset.univ.sum D * Finset.univ.sum D = 0 := by
  have z := sum_anticommutator D D anti
  simp only [square, add_zero, Finset.sum_const_zero] at z
  have h : HSMul.hSMul (2 : K) (Finset.univ.sum D * Finset.univ.sum D) = 0 := by
    rw [two_smul]
    exact z
  exact (smul_eq_zero.mp h).resolve_left (OfNat.ofNat_ne_zero 2)

omit [Module.Finite K V] in
/-- Read every nonempty support and keep at most w independent
coordinates when neither of the distinguished labels occurs. -/
theorem active_kernel {J : Type*} (w : Nat) (D Q : Fin n -> Module.End K V)
    (anti : forall i j, Not (i = j) -> D i * Q j + Q j * D i = 0)
    (idle : LinearMap (RingHom.id K) V (Fin w -> K))
    (read : J -> Module.Dual K V) (slots : J -> Finset (Fin n))
    (used : forall j, (slots j).Nonempty)
    (joint : forall v, idle v = 0 -> (forall j, read j v = 0) -> v = 0)
    (action : forall i j v, read j ((D i * Q i + Q i * D i) v) =
      if Membership.mem (slots j) i then read j v else 0) :
    finrank K (Finset.univ.sum D * Finset.univ.sum Q +
      Finset.univ.sum Q * Finset.univ.sum D).ker <= w := by
  rw [sum_anticommutator D Q anti]
  let N := Finset.univ.sum fun i => D i * Q i + Q i * D i
  have inj : Function.Injective (idle.domRestrict N.ker) := by
    rw [<- LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply joint _ hx
    intro j
    have h : read j (N x.val) = 0 := by rw [LinearMap.mem_ker.mp x.property, map_zero]
    unfold N at h
    rw [LinearMap.sum_apply, map_sum] at h
    simp only [action, <- Finset.sum_filter] at h
    have eq : Finset.univ.filter (fun i => Membership.mem (slots j) i) = slots j := by
      ext i
      simp
    rw [eq, Finset.sum_const, nsmul_eq_mul] at h
    have sz := (Nat.cast_ne_zero (R := K)).mpr (Finset.card_pos.mpr (used j)).ne'
    exact (mul_eq_zero.mp h).resolve_left sz
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Fintype.card_fin] at dim
  exact dim

/-- Twisting by the earlier signs converts commuting slots to
anticommuting slots. Here p and q are the two prefix operators,
with the slot of d earlier than that of e. -/
theorem prefix_exchange {R : Type*} [Ring R] (p q d e : R)
    (pq : p * q = q * p) (de : d * e = e * d)
    (dq : d * q = -(q * d)) (ep : e * p = p * e) :
    p * d * (q * e) + q * e * (p * d) = 0 := by
  rw [<- mul_assoc (p * d), mul_assoc p d q, dq, mul_neg, neg_mul,
    <- mul_assoc (q * e), mul_assoc q e p, ep, <- mul_assoc q p,
    <- mul_assoc p q, pq, mul_assoc (q * p), de, mul_assoc (q * p), neg_add_cancel]

/-- On one slot the two prefix signs cancel. -/
theorem prefix_cancel {R : Type*} [Ring R] (p d e : R)
    (pp : p * p = 1) (dp : d * p = p * d) :
    p * d * (p * e) = d * e := by
  rw [<- mul_assoc, mul_assoc p d p, dp, <- mul_assoc p p, pp, one_mul]

/-- Joint numerical obstruction. The two families can use
different local maps. No nondegeneracy is needed on A. -/
theorem signed_bound {J : Type*} (A : Submodule K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair) (D Q : Fin n -> Module.End K V)
    (kill : forall i (a b : A), pair (D i a) b = 0)
    (branch : (forall i (a : A), Membership.mem A (D i a)) \/
      (forall i (a b : A), pair (Q i a) b = 0))
    (d : forall i, D i * D i = 0) (q : forall i, Q i * Q i = 0)
    (dd : forall i j, Not (i = j) -> D i * D j + D j * D i = 0)
    (qq : forall i j, Not (i = j) -> Q i * Q j + Q j * Q i = 0)
    (dq : forall i j, Not (i = j) -> D i * Q j + Q j * D i = 0)
    (w : Nat) (idle : LinearMap (RingHom.id K) V (Fin w -> K))
    (read : J -> Module.Dual K V) (slots : J -> Finset (Fin n))
    (used : forall j, (slots j).Nonempty)
    (joint : forall v, idle v = 0 -> (forall j, read j v = 0) -> v = 0)
    (action : forall i j v, read j ((D i * Q i + Q i * D i) v) =
      if Membership.mem (slots j) i then read j v else 0) :
    2 * pairingRank A pair <= finrank K V + w := by
  have evalSum (F : Fin n -> Module.End K V)
      (h : forall i (a b : A), pair (F i a) b = 0) (a b : A) :
      pair (Finset.univ.sum F a) b = 0 := by
    rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => h i a b
  have small := active_kernel w D Q dq idle read slots used joint action
  refine le_trans ?_ (Nat.add_le_add_left small (finrank K V))
  refine paired_alternative A pair sep _ _ (evalSum D kill) ?_
    (sum_square_zero D d dd) (sum_square_zero Q q qq)
  cases branch with
  | inl h =>
    apply Or.inl
    intro a
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ (fun i _ => h i a)
  | inr h => exact Or.inr (evalSum Q h)

end Signed

/-- At length n at least b, take p = 2 for a strict bound
below three quarters. At length 2b take p = 4 for five eighths. -/
theorem signed_threshold (n b p r : Nat) (w : Nat -> Nat)
    (pos : 0 < mass n w) (long : p * b < 2 * (n + 1))
    (growth : mass (n + 1) w <= b * mass n w)
    (bound : 2 * r <= mass n w + w n) :
    2 * p * r < (p + 1) * mass n w := by
  have cost := (empty_layer_cost n w).trans growth
  have gap : p * w n < mass n w := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * (n + 1))
    calc
      _ = p * (2 * (n + 1) * w n) := by ring
      _ <= p * (b * mass n w) := Nat.mul_le_mul_left _ cost
      _ = p * b * mass n w := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right long pos
  calc
    _ = p * (2 * r) := by ring
    _ <= p * (mass n w + w n) := Nat.mul_le_mul_left _ bound
    _ = p * mass n w + p * w n := by ring
    _ < p * mass n w + mass n w := Nat.add_lt_add_left gap _
    _ = _ := by ring

/-- Contribution from even numbers of occupied slots when the
remaining base has dimension B. -/
def evenCost (n B : Nat) : Nat :=
  (Finset.range (n + 1)).sum fun j =>
    if Even j then n.choose j * 2 ^ j * B ^ (n - j) else 0

/-- Compare even lengths by tensoring with two residual slots. -/
theorem even_steps (w : Nat -> Nat) (B : Nat)
    (growth : forall m, Even m -> w (m + 2) <= B ^ 2 * w m)
    (m j : Nat) (base : Even m) (step : Even j) :
    w (m + j) <= B ^ j * w m := by
  refine step.elim fun k hk => ?_
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h := growth (m + (k + k)) (base.add (Exists.intro k rfl))
    rw [show k + 1 + (k + 1) = k + k + 2 by omega, pow_add, <- Nat.add_assoc]
    exact h.trans ((Nat.mul_le_mul_left _ ih).trans_eq (by ring))

/-- A comparison on all even layers, before discarding positive
terms. The inequality also holds at B = 0 without division. -/
theorem even_cost_le (w : Nat -> Nat) (B n : Nat) (length : Even n)
    (growth : forall m, Even m -> w (m + 2) <= B ^ 2 * w m) :
    evenCost n B * w n <= B ^ n * mass n w := by
  unfold evenCost mass
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have room := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases step : Even j
  case neg => simp [step]
  case pos =>
    rw [ite_eq_left step]
    have rem : Even (n - j) := by
      refine length.elim fun x hx => step.elim fun y hy => ?_
      exact Exists.intro (x - y) (by omega)
    have bound := even_steps w B growth (n - j) j rem step
    rw [Nat.sub_add_cancel room] at bound
    refine le_trans (Nat.mul_le_mul_left _ bound) ?_
    have scale : B ^ (n - j) * B ^ j = B ^ n := by
      rw [<- pow_add, Nat.sub_add_cancel room]
    rw [<- scale]
    exact le_of_eq (by ring)

/-- A shorter power suffices when the even layers alone have
enough mass. The hypothesis is an integer comparison. -/
theorem even_threshold (n B p r : Nat) (w : Nat -> Nat) (length : Even n)
    (growth : forall m, Even m -> w (m + 2) <= B ^ 2 * w m)
    (pos : 0 < mass n w) (cost : p * B ^ n < evenCost n B)
    (bound : 2 * r <= mass n w + w n) :
    2 * p * r < (p + 1) * mass n w := by
  have gap : p * w n < mass n w := by
    apply Nat.lt_of_mul_lt_mul_left (a := evenCost n B)
    calc
      _ = p * (evenCost n B * w n) := by ring
      _ <= p * (B ^ n * mass n w) := Nat.mul_le_mul_left _ (even_cost_le w B n length growth)
      _ = p * B ^ n * mass n w := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right cost pos
  calc
    _ = p * (2 * r) := by ring
    _ <= p * (mass n w + w n) := Nat.mul_le_mul_left _ bound
    _ = p * mass n w + p * w n := by ring
    _ < p * mass n w + mass n w := Nat.add_lt_add_left gap _
    _ = _ := by ring

/-- Retaining just the terms of orders zero and two gives an
explicit sufficient length without computing the full sum. -/
theorem two_term_cost (n B : Nat) (length : 2 <= n) (pos : 0 < B)
    (gap : B ^ 2 < 2 * n * (n - 1)) : 2 * B ^ n < evenCost n B := by
  let f : Nat -> Nat := fun j =>
    if Even j then n.choose j * 2 ^ j * B ^ (n - j) else 0
  have h : ({0, 2} : Finset Nat).sum f <= evenCost n B := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    next =>
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Finset.mem_range.mpr (by omega)
    next => exact fun _ _ _ => Nat.zero_le _
  have zero : f 0 = B ^ n := by simp [f]
  have two : f 2 = 2 * n * (n - 1) * B ^ (n - 2) := by
    have eq := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right] at eq
    have ev : Even (2 : Nat) := Exists.intro 1 rfl
    unfold f
    rw [ite_eq_left ev]
    change n.choose 2 * 2 ^ 2 * B ^ (n - 2) = _
    rw [show n.choose 2 * 2 ^ 2 = 2 * n * (n - 1) from
      calc
        _ = 2 * (n.choose (1 + 1) * (1 + 1)) := by ring
        _ = _ := by rw [eq, mul_assoc]]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h
  change f 0 + f 2 <= evenCost n B at h
  rw [zero, two] at h
  have strong := Nat.mul_lt_mul_of_pos_right gap (pow_pos pos (n - 2))
  rw [<- pow_add, Nat.add_sub_of_le length] at strong
  omega

/-- Apply the sign obstruction and both growth comparisons on
the same space. The three alternatives give thresholds of five
eighths, three quarters, and three quarters respectively. -/
theorem signed_obstruction {K V J : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {n : Nat} (A : Submodule K V)
    (pair : LinearMap (RingHom.id K) V (Module.Dual K V))
    (sep : Function.Injective pair) (D Q : Fin n -> Module.End K V)
    (kill : forall i (a b : A), pair (D i a) b = 0)
    (branch : (forall i (a : A), Membership.mem A (D i a)) \/
      (forall i (a b : A), pair (Q i a) b = 0))
    (d : forall i, D i * D i = 0) (q : forall i, Q i * Q i = 0)
    (dd : forall i j, Not (i = j) -> D i * D j + D j * D i = 0)
    (qq : forall i j, Not (i = j) -> Q i * Q j + Q j * Q i = 0)
    (dq : forall i j, Not (i = j) -> D i * Q j + Q j * D i = 0)
    (w : Nat -> Nat) (idle : LinearMap (RingHom.id K) V (Fin (w n) -> K))
    (read : J -> Module.Dual K V) (slots : J -> Finset (Fin n))
    (used : forall j, (slots j).Nonempty)
    (joint : forall v, idle v = 0 -> (forall j, read j v = 0) -> v = 0)
    (action : forall i j v, read j ((D i * Q i + Q i * D i) v) =
      if Membership.mem (slots j) i then read j v else 0)
    (b : Nat) (dim : finrank K V = mass n w) (pos : 0 < finrank K V)
    (length : Even n) (base : 2 < b)
    (growth : mass (n + 1) w <= b * mass n w)
    (two : forall m, Even m -> w (m + 2) <= (b - 2) ^ 2 * w m) :
    (2 * b <= n -> 8 * pairingRank A pair < 5 * finrank K V) /\
    (b <= n -> 4 * pairingRank A pair < 3 * finrank K V) /\
    (2 <= n -> (b - 2) ^ 2 < 2 * n * (n - 1) ->
      4 * pairingRank A pair < 3 * finrank K V) := by
  have bound := signed_bound A pair sep D Q kill branch d q dd qq dq (w n)
    idle read slots used joint action
  rw [dim] at bound pos
  rw [dim]
  refine And.intro (fun h => ?_) (And.intro (fun h => ?_) (fun h gap => ?_))
  next => exact signed_threshold n b 4 _ w pos (by omega) growth bound
  next => exact signed_threshold n b 2 _ w pos (by omega) growth bound
  next =>
    have cost := two_term_cost n (b - 2) h (by omega) gap
    exact even_threshold n (b - 2) 2 _ w length two pos cost bound

end TensorInsertion
