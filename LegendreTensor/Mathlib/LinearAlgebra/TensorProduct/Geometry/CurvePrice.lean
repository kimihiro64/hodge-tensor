/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.MovingGrid
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RetainedPrice

/-!
# The shared polynomial construction for the plane responses

Interpolate the responses at the dyadic inputs. The grid for the
template is disjoint from these inputs. A polynomial in the letter
of frequency zero ensures no input is visible in a quotient of the
template. The whole response is nevertheless attained in closure.
-/

set_option autoImplicit false

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint TensorGeometry.Classes Polynomial

variable {t m r : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Arbitrary polynomial lists, with one total degree allowance
for each input and its permitted sum. -/
def curvePrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (S : ZMod (2^t) -> Selection J)
    (m r : Nat), 0 < m -> t^10 * r <= m ->
    curveCover (fun z => fun i : Letter t K => response A (Fintype.card K) i z) S d m r ->
    2^(Fintype.card K ^ 2 * t) <= tupleMass d (compatible a d m S)

theorem curve_price (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (dist : Function.Injective (fun z => fun i : Letter t K => response A (Fintype.card K) i z))
    (ht : 2 <= t) (size : Fintype.card K <= 16*t) : curvePrice a A := by
  intro J inst d S m r hm hr cover
  let B := ZMod (8 * Fintype.card K + 1)
  let f := fun i : Letter t K => fun b : B => ZMod.stdAddChar b ^ i.2.val
  have small : Fintype.card B <= t^10 := by
    have a : 129 <= t^9 :=
      le_trans (by decide : 129 <= 2^9) (Nat.pow_le_pow_left ht _)
    unfold B
    rw [ZMod.card, pow_succ]
    exact (by omega : 8 * Fintype.card K + 1 <= 129*t).trans (Nat.mul_le_mul_right _ a)
  have slots := curve_slots (fun z => fun i : Letter t K => response A (Fintype.card K) i z)
    dist f (fun z i => Exists.intro (symbol (Fintype.card K) (A i.1) z) rfl)
    S d hm ((Nat.mul_le_mul_right r small).trans hr) cover
  refine Exists.elim slots fun g hg => ?_
  have bound := retained_card a S id g hg.1 hg.2 (fun z => Exists.intro (g z) (hg.2 z))
  rw [ZMod.card, <- pow_mul, Nat.mul_comm t] at bound
  exact bound

/-- On a single type the compatible weight cannot be pruned, even
if the selection is restricted to a fixed support at each input. -/
theorem single_mass (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (T : Templates Complex (Letter t K) (fun _ : Unit => m))
    (S : ZMod (2^t) -> Selection Unit) (hm : 0 < m)
    (cl : forall z, inClosure T r (S z) (scalar m A z)) :
    tupleMass (fun _ => m) (compatible a (fun _ => m) m S) = m^Fintype.card (Cell t K) := by
  classical
  let d := fun _ : Unit => m
  let P := compatible a d m S
  have all (b : Cell t K -> Unit) : P b := by
    refine Exists.intro 0 fun c => ?_
    refine Exists.elim (any_slot T _ hm (cl (memory a 0 c))) fun x hx => ?_
    rw [Subsingleton.elim (b c) x.1]
    exact hx
  have zero : tupleMass d (fun b => Not (P b)) = 0 := by
    apply Finset.sum_eq_zero
    exact fun b _ => (b.property (all b.val)).elim
  have part := tupleMass_partition d P
  rw [zero, add_zero] at part
  simpa [d, P] using part

private theorem trial_small (ht : 64 <= t) : t ^ 10 <= 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have grow : 15*(t+1) <= 16*t := by omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 15^10)
    calc
      _ = (15*(t+1))^10 := (mul_pow _ _ _).symm
      _ <= (16*t)^10 := Nat.pow_le_pow_left grow _
      _ = 16^10 * t^10 := mul_pow _ _ _
      _ <= (15^10 * 2) * 2^t := Nat.mul_le_mul (by decide) ih
      _ = _ := by ring

/-- The tested rank and support costs, including the minimization
over all successful local supports in the joint comparison. -/
def gridBill (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (T : Templates Complex (Letter t K) (fun _ : Unit => t^10 * 2^t)) : Prop :=
  let M := Fintype.card K ^ 2 * t
  let C := Fintype.card (Cell t K)
  let m := t^10 * 2^t
  let n := Fintype.card (Prod (Cell t K -> Fin m) (Msg t K))
  (forall z, inClosure T (2^t) oneGrid (scalar m A z)) /\
  (forall S : ZMod (2^t) -> Selection Unit,
    (forall z, inClosure T (2^t) (S z) (scalar m A z)) ->
    tupleMass (fun _ => m) (compatible a (fun _ => m) m S) = m^C) /\
  2^M < m^C /\
  (2^36 <= t -> rankBill M n (t^10) (294912*t^4) <= 0) /\
  (21840 <= M -> exchangePlacement M ->
    Exists fun w : Real => 0 < w /\ w <= 21/10 /\
      forall h : Nat, 0 < h -> jointCost w (packedBill M h (m^C))
        (rankBill M n (t^10) (294912*t^4)))

set_option maxHeartbeats 1400000 in
-- Evaluate the selected support on the singleton family, before padding.
theorem grid_bill {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (ht : 2 <= t) (size : 8*t < Fintype.card K) (sel : selectedPrice a A)
    (T : Templates Complex (Letter t K) (fun _ : Unit => t^10 * 2^t))
    (cl : forall z, inClosure T (2^t) oneGrid (scalar (t^10 * 2^t) A z)) :
    gridBill a A T := by
  unfold gridBill
  intro M C m n
  have tp : 0 < t := by omega
  have mp : 0 < m := by unfold m; positivity
  have pos : 0 < M := by unfold M; positivity
  refine And.intro cl (And.intro (fun S h => single_mass a A T S mp h)
    (And.intro ?_ (And.intro ?_ ?_)))
  next =>
    have cells : C = 8*t*Fintype.card K + Fintype.card K^2 := by simp [C, sq]
    have more : Fintype.card K^2 < C := by rw [cells]; exact Nat.lt_add_of_pos_left (by positivity)
    have start : 2^t <= m := Nat.le_mul_of_pos_left _ (by positivity)
    calc
      2^M = (2^t)^(Fintype.card K^2) := by rw [<- pow_mul, Nat.mul_comm t]
      _ < (2^t)^C := Nat.pow_lt_pow_right
        (by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) tp) more
      _ <= m^C := Nat.pow_le_pow_left start _
  next =>
    intro high
    have small : m <= 2^(2*t) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (trial_small (by omega))
    let sample : Cell t K -> Fin m := fun _ => Fin.mk 0 mp
    have np : 0 < n := Fintype.card_pos_iff.mpr (Nonempty.intro (sample,0))
    exact paid_rank pos (memory_paid (k := 2) high np (controller_bits size small))
  next =>
    intro big placement
    refine Exists.elim (sel big placement) fun w hw => Exists.intro w
      (And.intro hw.1 (And.intro hw.2.1 ?_))
    have best := hw.2.2 Unit (fun _ => m) T (fun _ => oneGrid) m (2^t) mp le_rfl cl
    refine Exists.elim best fun u hu => ?_
    let S := fun z => fixed oneGrid (u z)
    have eq : tupleMass (fun _ => m) (compatible a (fun _ => m) m S) =
        tupleMass (fun _ => m) (fun b : Cell t K -> Unit =>
          Exists fun y => forall c, Membership.mem (u (memory a y c)) (b c)) := by
      congr 1
      funext b
      exact propext (exists_congr fun y => forall_congr' fun c =>
        (fixed_cost (hu.1 (memory a y c))).2 (b c))
    have cost := hu.2.2.2.1
    dsimp only at cost
    rw [<- eq, single_mass a A T S mp hu.1] at cost
    exact cost

/-- One chart for every input. The reference block has no left
eigenvector at any of the target words. -/
def gridTrial (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (x : ZMod (2^t) -> Complex) : Prop :=
  let m := t^10 * 2^t
  Exists fun b : Fin m -> Complex => Exists fun P : Letter t K -> Polynomial Complex =>
    Function.Injective b /\
    (forall i, (P i).natDegree <= 2^t) /\
    (forall z i, (P i).eval (x z) = response A (Fintype.card K) i z) /\
    gridBill a A (gridBlock b P) /\
    forall z (f : Module.Dual Complex (Fin m -> Complex)),
      (forall i v, f (gridBlock b P () i v) = response A (Fintype.card K) i z * f v) -> f = 0

set_option maxHeartbeats 1300000 in
-- All frequencies share the same moving nodes and error subspace.
theorem grid_trial {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (ht : 2 <= t) (size : 8*t < Fintype.card K) (sel : selectedPrice a A)
    (x : ZMod (2^t) -> Complex) (xi : Function.Injective x) :
    gridTrial a A x := by
  classical
  unfold gridTrial
  intro m
  let U := Set.range x
  have many : Set.Infinite {v | Not (Membership.mem U v)} := (Set.finite_range x).infinite_compl
  let Z := Subtype (fun v => Not (Membership.mem U v))
  have big : Infinite Z := many.to_subtype
  let b := fun j : Fin m => (Infinite.natEmbedding Z j.val).val
  have inj : Function.Injective b := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding Z).injective (Subtype.ext h))
  have away (j : Fin m) (z) : Not (b j = x z) :=
    fun e => (Infinite.natEmbedding Z j.val).property (Exists.intro z e.symm)
  let w := fun z => fun i : Letter t K => response A (Fintype.card K) i z
  let k : Letter t K := (Fin.mk 0 (by omega), Fin.mk 0 (by omega))
  have unit (z) : w z k = 1 := by simp [w, response, k]
  refine Exists.elim (excluded_grid x b xi away w k unit) fun P hp => ?_
  have low (i) : (P i).natDegree <= 2^t := by simpa only [ZMod.card] using hp.1 i
  refine Exists.intro b (Exists.intro P (And.intro inj (And.intro low (And.intro hp.2.1
    (And.intro (grid_bill ht size sel _ ?_) ?_)))))
  next =>
    intro z
    have cl := grid_closure inj P low (x z)
    simp only [hp.2.1] at cl
    exact cl
  next =>
    intro z
    exact grid_no_quotient b P (w z) k (by rw [unit]; exact hp.2.2)

end
end FiniteChannel.Dyadic.Plane
