/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.ResponseSlots
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SelectedPrice

/-!
# The cost of retaining responses in the plane

Use arbitrary slots at the line cells. At the point cells use slots
that distinguish the retained inputs, including their coordinate
inside the type. Count the resulting independent messages.
-/

set_option autoImplicit false

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint TensorGeometry.Classes

variable {t m r : Nat} {K G J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype G] [Fintype J]
    {d : J -> Nat}

/-- Independent slots suffice at the negated point cells. No
separation of the line totals is required. -/
theorem retained_card (a : Fin (8 * t) -> K) (S : ZMod (2 ^ t) -> Selection J)
    (e : G -> ZMod (2 ^ t)) (f : G -> Sigma (fun j => Fin (d j)))
    (inj : Function.Injective f) (ok : forall z, permits d m (S (e z)) (f z).1)
    (other : forall z, Exists fun u : Sigma (fun j => Fin (d j)) => permits d m (S z) u.1) :
    Fintype.card G ^ (Fintype.card K ^ 2) <= tupleMass d (compatible a d m S) := by
  classical
  choose g hg using other
  let Y := Prod K K -> G
  let msg := fun y : Y => fun w => -e (y w)
  let slot (y : Y) : Cell t K -> Sigma (fun j => Fin (d j)) :=
    Sum.elim (fun p => g (memory a (msg y) (Sum.inl p))) (fun p => f (y p))
  let P := compatible a d m S
  let b := fun y : Y => fun c => (slot y c).1
  have good (y : Y) : P (b y) := by
    refine Exists.intro (msg y) ?_
    intro c
    cases c with
    | inl l => exact hg _
    | inr w =>
      change permits d m (S (- -e (y w))) (f (y w)).1
      rw [neg_neg]
      exact ok _
  let L := Sigma (fun u : Subtype P => TupleSpace d u.val)
  let enc : Y -> L := fun y =>
    Sigma.mk (Subtype.mk (b y) (good y)) (fun c => (slot y c).2)
  let readPoint (p : Prod K K) (l : L) : Sigma (fun j => Fin (d j)) :=
    Sigma.mk (l.1.val (Sum.inr p)) (l.2 (Sum.inr p))
  have unique : Function.Injective enc := by
    intro x y he
    funext p
    exact inj (congrArg (readPoint p) he)
  have h := Fintype.card_le_of_injective enc unique
  unfold L Y at h
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sigma] at h
  rw [sq]
  exact h

/-- Retained words can live on either the original blocks or their duals. -/
theorem retained_cost (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (dist : Function.Injective (fun z => fun i : Letter t K => response A (Fintype.card K) i z))
    (T : Templates Complex (Letter t K) d) (S : ZMod (2^t) -> Selection J)
    (hm : 0 < m) (h : forall z, inClosure T r (S z) (scalar m A z))
    (V : J -> Type) [forall j, AddCommGroup (V j)] [forall j, Module Complex (V j)]
    [forall j, Module.Finite Complex (V j)]
    (dim : forall j, Module.finrank Complex (V j) = d j)
    (B : forall j, Letter t K -> Module.End Complex (V j))
    (e : G -> ZMod (2^t)) (inj : Function.Injective e)
    (keep : forall z, Exists fun j => permits d m (S (e z)) j /\
      Exists fun v : V j => Not (v = 0) /\ forall i,
        B j i v = HSMul.hSMul (response A (Fintype.card K) i (e z)) v) :
    let s := tupleMass d (compatible a d m S)
    Fintype.card G ^ (Fintype.card K ^ 2) <= s /\
      (s^28 <= 2^(Fintype.card K ^ 2 * t) -> Fintype.card G ^ 28 <= 2^t) := by
  classical
  intro s
  have slots := joint_slots (fun z i => response A (Fintype.card K) i (e z))
    (dist.comp inj) V dim B (fun z => S (e z)) keep
  refine Exists.elim slots fun f hf => ?_
  have lower := retained_card a S e f hf.1 hf.2 (fun z => any_slot T (S z) hm (h z))
  refine And.intro lower fun save => ?_
  have pay := (Nat.pow_le_pow_left lower 28).trans save
  apply (Nat.pow_le_pow_iff_left (by positivity : Not (Fintype.card K ^ 2 = 0))).mp
  rw [<- pow_mul, <- pow_mul, Nat.mul_comm 28, Nat.mul_comm t]
  rw [<- pow_mul] at pay
  exact pay

/-- The cost of literal agreement at positive rank allowance. -/
def actualPrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2^t) -> Selection J) (m r : Nat), r < m ->
    (forall z, approximant T r (S z) (scalar m A z)) ->
    2^(Fintype.card K ^ 2 * t) <= tupleMass d (compatible a d m S)

theorem actual_price (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (dist : Function.Injective (fun z => fun i : Letter t K => response A (Fintype.card K) i z)) :
    actualPrice a A := by
  intro J inst dim T S m r hr h
  have cl (z) : inClosure T r (S z) (scalar m A z) :=
    fun _ test => test _ (h z)
  have bound := retained_cost a A dist T S (by omega) cl
    (fun j => Fin (dim j) -> Complex) (fun j => by simp) T id Function.injective_id
    (fun z => actual_response T (S z) (fun i => response A (Fintype.card K) i z) hr (h z))
  have lower := bound.1
  rw [ZMod.card, <- pow_mul, Nat.mul_comm t] at lower
  exact lower

/-- Any response retained in a nonzero quotient counts, even when
the approximation itself only belongs to the closure. -/
theorem quotient_cost (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t))
    (dist : Function.Injective (fun z => fun i : Letter t K => response A (Fintype.card K) i z))
    (T : Templates Complex (Letter t K) d) (S : ZMod (2^t) -> Selection J)
    (hm : 0 < m) (h : forall z, inClosure T r (S z) (scalar m A z))
    (e : G -> ZMod (2^t)) (inj : Function.Injective e)
    (keep : forall z, Exists fun j => permits d m (S (e z)) j /\
      Exists fun f : Module.Dual Complex (Fin (d j) -> Complex) =>
        Not (f = 0) /\ forall i u,
          f (T j i u) = response A (Fintype.card K) i (e z) * f u) :
    let s := tupleMass d (compatible a d m S)
    Fintype.card G ^ (Fintype.card K ^ 2) <= s /\
      (s^28 <= 2^(Fintype.card K ^ 2 * t) -> Fintype.card G ^ 28 <= 2^t) := by
  refine retained_cost a A dist T S hm h
    (fun j => Module.Dual Complex (Fin (d j) -> Complex)) ?_
    (fun j i => (T j i).dualMap) e inj ?_
  next =>
    intro j
    simp [Module.Dual]
  next =>
    intro z
    refine Exists.elim (keep z) fun j hj => Exists.elim hj.2 fun f hf =>
      Exists.intro j (And.intro hj.1 (Exists.intro f (And.intro hf.1 ?_)))
    intro i
    exact LinearMap.ext (hf.2 i)

/-- Unit types repeated at the requested memory size attain the
lower bound for literal agreement at every proper error allowance. -/
def repeatedPrice (a : Fin (8 * t) -> K) (A : Fin (8 * t) -> ZMod (2 ^ t)) : Prop :=
  let M := Fintype.card K ^ 2 * t
  (forall m r : Nat, r < m ->
    Exists fun T : Templates Complex (Letter t K) (fun _ : ZMod (2^t) => 1) =>
    Exists fun S : ZMod (2^t) -> Selection (ZMod (2^t)) =>
      (forall z, approximant T r (S z) (scalar m A z)) /\
      tupleMass (fun _ => 1) (compatible a (fun _ => 1) m S) = 2^M) /\
  (8*t < Fintype.card K -> 2^23 <= t ->
    1 < t^10 /\ t^10 * 1 <= t^10 /\
    TensorGeometry.Classes.rankBill M
      (Fintype.card (Prod (Cell t K -> Fin (t^10)) (Msg t K))) (t^10) (294912*t^4) <= 0)

private theorem memory_small (ht : 64 <= t) : t ^ 10 <= 2 ^ t := by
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

set_option maxHeartbeats 1500000 in
-- Repeated dependent products identify the old memory with m unit copies.
theorem repeated_price {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    (floor : actualPrice a A) : repeatedPrice a A := by
  classical
  unfold repeatedPrice
  intro M
  constructor
  next =>
    intro m r hr
    let d := fun _ : ZMod (2^t) => 1
    let T : Templates Complex (Letter t K) d := fun z i =>
      HSMul.hSMul (response A (Fintype.card K) i z) (1 : Module.End Complex (Fin 1 -> Complex))
    let S : ZMod (2^t) -> Selection (ZMod (2^t)) := fun z _ b => forall k, b k = z
    have agree (z) : approximant T r (S z) (scalar m A z) := by
      let e : LinearEquiv (RingHom.id Complex) (Fin m -> Fin 1 -> Complex) (Fin m -> Complex) :=
        { toFun := fun v k => v k 0
          invFun := fun v k _ => v k
          left_inv := by intro v; funext k i; rw [Subsingleton.elim i (0 : Fin 1)]
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine Exists.intro m (Exists.intro (fun _ => z)
        (And.intro (fun _ => rfl) (Exists.intro e
          (Exists.intro (Top.top : Submodule Complex (Fin m -> Complex)) (And.intro ?_ ?_)))))
      next => simp
      next =>
        intro i v _
        rw [scalar, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
    refine Exists.intro T (Exists.intro S (And.intro agree
      (Nat.le_antisymm ?_ (floor _ d T S m r hr agree))))
    let P := compatible a d m S
    have same (b : Subtype P) : Exists fun y => memory a y = b.val := by
      refine Exists.elim b.property fun y hy => Exists.intro y ?_
      funext c
      refine Exists.elim (hy c) fun n hn => Exists.elim hn fun l hl =>
        Exists.elim hl.2.2 fun k hk => ?_
      exact (hl.1 k).symm.trans hk
    choose y hy using same
    have inj : Function.Injective y := fun b c e =>
      Subtype.ext ((hy b).symm.trans ((congrArg (memory a) e).trans (hy c)))
    have card := Fintype.card_le_of_injective y inj
    have size : Fintype.card (Msg t K) = 2^M := by
      change Fintype.card (Prod K K -> ZMod (2^t)) = 2^(Fintype.card K^2*t)
      rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, <- pow_mul, sq, Nat.mul_comm t]
    rw [size] at card
    change tupleMass d P <= _
    simpa [tupleMass, TupleSpace, d] using card
  next =>
    intro size high
    have tp : 2 <= t := by omega
    have large : 1 < t^10 :=
      lt_of_lt_of_le (by decide : 1 < 2^10) (Nat.pow_le_pow_left tp 10)
    have pos : 0 < M := by unfold M; positivity
    have sample : Cell t K -> Fin (t^10) := fun _ => Fin.mk 0 (by omega)
    have np : 0 < Fintype.card (Prod (Cell t K -> Fin (t^10)) (Msg t K)) :=
      Fintype.card_pos_iff.mpr (Nonempty.intro (sample,0))
    have one : t^10 <= 2^(1*t) := by rw [one_mul]; exact memory_small (by omega)
    exact And.intro large (And.intro (by simp)
      (paid_rank pos (memory_paid (k := 1) high np (controller_bits size one))))

end
end FiniteChannel.Dyadic.Plane
