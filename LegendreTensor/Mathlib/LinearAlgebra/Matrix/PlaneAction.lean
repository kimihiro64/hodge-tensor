/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.PlaneReadout
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.DisjointClosure

/-!
# A rank correction for exact addition from disjoint plane reads

Each expanded term acts once on every addressed cell and trivially on
the others. Charge one rank correction after composing the shifts.
-/

set_option autoImplicit false

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix Matrix.Joint

/-- Storage addresses for a line total or a negated point value. -/
abbrev Cell (t : Nat) (K : Type) := Sum (Prod (Fin (8 * t)) K) (Prod K K)
/-- A dyadic message on the points of the plane. -/
abbrev Msg (t : Nat) (K : Type) := Prod K K -> ZMod (2 ^ t)
/-- A shared multiplier index paired with a local Fourier frequency. -/
abbrev Letter (t : Nat) (K : Type) [Fintype K] :=
  Prod (Fin (8 * t)) (Fin (8 * Fintype.card K + 1))
/-- One proposed label and one frequency for each slope. -/
abbrev Choice (t : Nat) (K : Type) [Fintype K] :=
  Prod (ZMod (2 ^ t)) (Fin (8 * t) -> Fin (8 * Fintype.card K + 1))

variable {t m : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- One multiplier and one frequency per line, extended to all cells. -/
def readAt (a : Fin (8 * t) -> K) (v : Prod K K) (k : Choice t K) :
    Cell t K -> Option (Letter t K) :=
  Function.extend (fun p : Prod (Fin (8 * t)) K => address a v p.1 p.2)
    (fun p => some (p.1, k.2 p.1)) (fun _ => none)

/-- External action for a term. The guess shifts only the indicated coordinate. -/
def weight (R : Letter t K -> ZMod (2 ^ t) -> Complex) (v : Prod K K) (k : Choice t K) :
    Matrix (Msg t K) (Msg t K) Complex :=
  Matrix.of fun b z => (Finset.univ.prod fun i => R (i, k.2 i) k.1) *
    if b + Pi.single v k.1 = z then 1 else 0

/-- Exact scalar action on one local memory. -/
def scalar (m : Nat) (A : Fin (8 * t) -> ZMod (2 ^ t)) (z : ZMod (2 ^ t))
    (i : Letter t K) : Matrix (Fin m) (Fin m) Complex :=
  HSMul.hSMul (response A (Fintype.card K) i z) (1 : Matrix (Fin m) (Fin m) Complex)

private theorem coefficient (a : Fin (8 * t) -> K) (ha : Function.Injective a)
    (A : Fin (8 * t) -> ZMod (2 ^ t)) (y : Msg t K) (v : Prod K K) (k : Choice t K) :
    Finset.univ.prod (fun c => (readAt a v k c).elim 1
      (fun i => response A (Fintype.card K) i (memory a y c))) =
    Finset.univ.prod fun i =>
      ((row a y v i).map (response A (Fintype.card K) (i,k.2 i))).prod := by
  let f := fun p : Prod (Fin (8 * t)) K => response A (Fintype.card K)
    (p.1, k.2 p.1) (memory a y (address a v p.1 p.2))
  have inj := disjoint_reads a ha v
  refine Eq.trans (b := Finset.univ.prod f) ?_ ?_
  next =>
    symm
    refine Fintype.prod_of_injective _ inj f _ ?_ ?_
    next =>
      intro c hc
      unfold readAt
      rw [Function.extend_apply' _ _ _ hc]
      rfl
    next =>
      intro p
      unfold readAt
      rw [inj.extend_apply]
      rfl
  next =>
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    unfold row
    rw [List.map_map, <- List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    rfl

private theorem diagonal (a : Fin (8 * t) -> K) (ha : Function.Injective a)
    (A : Fin (8 * t) -> ZMod (2 ^ t)) (y : Msg t K) (v : Prod K K) (k : Choice t K)
    (p q : Cell t K -> Fin m) :
    (parallelMap fun c => (readAt a v k c).elim 1 (scalar m A (memory a y c))) p q =
      (Finset.univ.prod fun i =>
        ((row a y v i).map (response A (Fintype.card K) (i,k.2 i))).prod) *
        (1 : Matrix (Cell t K -> Fin m) (Cell t K -> Fin m) Complex) p q := by
  rw [<- coefficient a ha, <- parallel_id (P := fun _ : Cell t K => Fin m)]
  simp only [parallelMap, Matrix.of_apply, <- Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  cases readAt a v k c with
  | none => simp
  | some i => rfl

/-- Translation on the external register, preserving every memory coordinate. -/
def translation (m : Nat) (y : Msg t K) :
    Matrix (Prod (Msg t K) (Cell t K -> Fin m)) (Prod (Msg t K) (Cell t K -> Fin m)) Complex :=
  kronecker (Matrix.of fun b z => if b + y = z then 1 else 0) 1

set_option maxHeartbeats 1000000 in
-- Expanding the score compares the full matrix entries at all frequencies.
theorem layer_eq (a : Fin (8 * t) -> K) (ha : Function.Injective a)
    (A : Fin (8 * t) -> ZMod (2 ^ t)) (R : Letter t K -> ZMod (2 ^ t) -> Complex)
    (y : Msg t K) (v : Prod K K)
    (ok : forall g, score a A R y v g = if y v = g then 1 else 0) :
    layer (readAt a v) (weight R v) (fun c => scalar m A (memory a y c)) =
      translation m (Pi.single v (y v) : Msg t K) := by
  ext u z
  cases u
  cases z
  rename_i b p e q
  unfold layer translation kronecker
  rw [Matrix.sum_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.of_apply]
  let shift := fun g : ZMod (2 ^ t) => if b + Pi.single v g = e then (1 : Complex) else 0
  let entry := (1 : Matrix (Cell t K -> Fin m) (Cell t K -> Fin m) Complex) p q
  refine Eq.trans (b := Finset.univ.sum fun g => score a A R y v g * shift g * entry) ?_ ?_
  next =>
    apply Finset.sum_congr rfl
    intro g _
    rw [score_expansion, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [kronecker_apply, diagonal a ha, Finset.prod_mul_distrib]
    simp only [weight, Matrix.of_apply, shift, entry]
    ring
  next =>
    simp only [ok, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [shift, entry, ite_mul, one_mul, zero_mul]

omit [Field K] in
private theorem translation_mul (x y : Msg t K) :
    translation m x * translation m y = translation m (x+y) := by
  unfold translation kronecker
  rw [<- mul_kronecker_mul, Matrix.one_mul]
  congr 1
  ext b z
  simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_assoc]

omit [Field K] [DecidableEq K] in
private theorem translation_zero :
    translation m (0 : Msg t K) = 1 := by
  have e : (Matrix.of fun b z : Msg t K => if b + 0 = z then (1 : Complex) else 0) = 1 := by
    ext b z
    simp [Matrix.one_apply]
  unfold translation kronecker
  rw [e, one_kronecker_one]

theorem layers_eq (a : Fin (8 * t) -> K) (ha : Function.Injective a)
    (A : Fin (8 * t) -> ZMod (2 ^ t)) (R : Letter t K -> ZMod (2 ^ t) -> Complex)
    (y : Msg t K)
    (ok : forall v g, score a A R y v g = if y v = g then 1 else 0) :
    (Finset.univ.toList.map fun v => layer (readAt a v) (weight R v)
      (fun c => scalar m A (memory a y c))).prod = translation m y := by
  have h (vs : List (Prod K K)) :
      (vs.map fun v => layer (readAt a v) (weight R v)
        (fun c => scalar m A (memory a y c))).prod =
      translation m (t := t) (K := K) (vs.map fun v => Pi.single v (y v)).sum := by
    induction vs with
    | nil => simp [translation_zero]
    | cons v vs ih =>
      rw [List.map_cons, List.prod_cons, layer_eq a ha A R y v (ok v), ih,
        translation_mul, List.map_cons, List.sum_cons]
  rw [h, <- List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, Finset.univ_sum_single]

private theorem price {r u : Nat} (hr : u * r <= m) (c : Nat) :
    u * m^c <= u * (m-r)^c + c * m^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have a : u * m <= u * (m-r) + m := by
      have b : m <= m-r+r := by omega
      have e := Nat.mul_le_mul_left u b
      rw [Nat.mul_add] at e
      omega
    have h := Nat.mul_le_mul_right m ih
    have j := Nat.mul_le_mul_right ((m-r)^c) a
    have k := Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.sub_le m r) c)
    rw [pow_succ, pow_succ]
    nlinarith only [h, j, k]

/-- Whole-output rank allowed when the local error fraction is at most
one over u. The loss counts cells and centers, independently of guesses. -/
theorem loss_bound {r u : Nat} (hr : u * r <= m) (c v b : Nat) :
    u * (v * (b * m^c - b * (m-r)^c)) <= v * c * (b * m^c) := by
  have h := Nat.mul_le_mul_left (v*b) (price hr c)
  rw [<- Nat.mul_assoc, Nat.mul_sub]
  have e : u*v*(b*m^c) <= v*c*(b*m^c) + u*v*(b*(m-r)^c) := by
    nlinarith only [h]
  exact Nat.sub_le_iff_le_add.mpr e

/-- Matrix indices include the entire external register and one
independent memory register at each stored cell. -/
abbrev State (t m : Nat) (K : Type) := Prod (Msg t K) (Cell t K -> Fin m)

/-- Every polynomial identity valid on exact blocks with a bounded
output correction holds on the true translation. -/
def operatorPrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (R : Letter t K -> ZMod (2 ^ t) -> Complex) (budget : Nat) : Prop :=
  forall (J : Type) (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    forall (y : Msg t K) (p : MvPolynomial (Prod (State t m K) (State t m K)) Complex),
      (forall B : Cell t K -> Letter t K -> Matrix (Fin m) (Fin m) Complex,
        (forall c, approximant T 0 (S (memory a y c)) (B c)) ->
        forall E : Matrix (State t m K) (State t m K) Complex,
          t^10 * E.rank <= budget * Fintype.card (State t m K) ->
          MvPolynomial.eval (fun u =>
            ((Finset.univ.toList.map fun v => layer (readAt a v) (weight R v) B).prod +
              E) u.1 u.2) p = 0) ->
      MvPolynomial.eval (fun u => translation m y u.1 u.2) p = 0

set_option maxHeartbeats 1400000 in
-- Specializing the closure theorem elaborates the full product of memory registers.
theorem operator_price (a : Fin (8 * t) -> K) (ha : Function.Injective a)
    (A : Fin (8 * t) -> ZMod (2 ^ t)) (R : Letter t K -> ZMod (2 ^ t) -> Complex)
    (ok : forall (y : Msg t K) v g, score a A R y v g = if y v = g then 1 else 0)
    {budget : Nat} (bound : Fintype.card (Prod K K) * Fintype.card (Cell t K) <= budget) :
    operatorPrice a A R budget := by
  intro J d T S m r _ hr h y p vanish
  rw [<- layers_eq a ha A R y (ok y)]
  refine closure_error (readAt a) (weight R) Finset.univ.toList _
    (S := fun c => S (memory a y c)) (fun c => h (memory a y c)) p ?_
  intro B hb E he
  apply vanish B hb E
  rw [Finset.length_toList, Finset.card_univ] at he
  refine (Nat.mul_le_mul_left (t^10) he).trans ((loss_bound hr _ _ _).trans ?_)
  have card : Fintype.card (State t m K) =
      Fintype.card (Msg t K) * m ^ Fintype.card (Cell t K) := by
    simp only [State, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [card]
  exact Nat.mul_le_mul_right _ bound

end
end FiniteChannel.Dyadic.Plane
