/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BettiContraction

/-!
# One simultaneous rank comparison

Fix all tensor data before choosing a class. The homology directions
T separate the tested cohomology space. The smaller subspace K controls
the contractions which must be reinserted in the tested family.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular PiTensorProduct TensorInsertion Module
namespace LegendreTensor.Hodge
noncomputable section

section Comparison

variable {V B : Type} [AddCommGroup V] [Module Rat V] [AddCommGroup B] [Module Rat B]
    (H C : Submodule Rat V) (L : LinearMap (RingHom.id Rat) V (Dual Rat B))

/-- All operators act on the same embedded space. The two contraction
identities are tested on all pairs, including sums of pure tensors. -/
def uniformGap (T K : Submodule Rat B) : Prop :=
  Exists fun n : Nat =>
  Exists fun W : Type =>
  Exists fun add : AddCommGroup W =>
  Exists fun mod : Module Rat W =>
  Exists fun fin : Module.Finite Rat W =>
    letI := add
    letI := mod
    letI := fin
    Exists fun A : Submodule Rat W =>
    Exists fun e : LinearMap (RingHom.id Rat) W (bettiPower B V n) =>
    Exists fun read : LinearMap (RingHom.id Rat) (bettiPower B V n) (Dual Rat W) =>
    Exists fun F : T -> Fin n -> Module.End Rat W =>
    Exists fun G : V -> Fin n -> Module.End Rat W =>
      let pair := read.comp e
      let D := fun z => signedMap (bettiSign B V) (bettiInsert V z)
      let Q := fun h => signedMap (bettiSign B V) (bettiRemove L h)
      Function.Injective e /\ Function.Injective pair /\
      (forall y : T, forall i x, e (F y i x) = D y.val i (e x)) /\
      (forall v, Membership.mem (Max.max H C) v -> forall i x, e (G v i x) = Q v i (e x)) /\
      (forall i (a b : A), Exists fun c : C =>
        forall z : B, read (D z i (e a.val)) b.val = L c.val z) /\
      (forall i (a b : A), Exists fun k : K =>
        forall h : V, read (Q h i (e a.val)) b.val = L h k.val) /\
      (forall y : T, Membership.mem K y.val ->
        forall i (a : A), Membership.mem A (F y i a.val)) /\
      finrank Rat W + unitCost e < 2 * pairingRank A pair

/-- Specialization changes neither the tensors nor their cost. -/
theorem uniformGap_at {T K : Submodule Rat B}
    (data : uniformGap H C L T K) (y : B) (hy : Membership.mem T y)
    (v : V) (hv : Membership.mem (Max.max H C) v) :
    contractionGap C L K y v := by
  refine Exists.elim data (fun n data1 => ?_)
  refine Exists.elim data1 (fun W data2 => ?_)
  refine Exists.elim data2 (fun add data3 => ?_)
  refine Exists.elim data3 (fun mod data4 => ?_)
  refine Exists.elim data4 (fun fin data5 => ?_)
  refine Exists.elim data5 (fun A hA => ?_)
  refine Exists.elim hA (fun e he => ?_)
  refine Exists.elim he (fun read hr => ?_)
  refine Exists.elim hr (fun F hF => ?_)
  refine Exists.elim hF (fun G hG => ?_)
  let t : T := Subtype.mk y hy
  refine Exists.intro n (Exists.intro W (Exists.intro add
    (Exists.intro mod (Exists.intro fin ?_))))
  refine Exists.intro A (Exists.intro e (Exists.intro read
    (Exists.intro (F t) (Exists.intro (G v) ?_))))
  have cuts := hG.2.2.2.2
  exact And.intro hG.1 (And.intro hG.2.1 (And.intro (hG.2.2.1 t)
    (And.intro (hG.2.2.2.1 v hv) (And.intro cuts.1
      (And.intro cuts.2.1 (And.intro (cuts.2.2.1 t) cuts.2.2.2))))))

/-- A single comparison must cover every class. T may be smaller
than full homology but must distinguish H and C jointly. -/
def uniformRecovery : Prop :=
  Exists fun T : Submodule Rat B =>
  Exists fun K : Submodule Rat B =>
    K <= T /\
    (forall v, Membership.mem (Max.max H C) v -> (forall x : T, L v x.val = 0) -> v = 0) /\
    uniformGap H C L T K

/-- Restrict to T first. Correcting against K still leaves an observer
in T, so both alternatives use the already fixed comparison. -/
theorem uniformRecovery_le [Module.Finite Rat B] (data : uniformRecovery H C L) :
    H <= C := by
  refine Exists.elim data (fun T hT => ?_)
  refine Exists.elim hT (fun K hk => ?_)
  let R := T.subtype.dualMap.comp L
  let S := C.map R
  have eq : S.dualCoannihilator.dualAnnihilator = S :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  intro h hh
  have diff (c : C) : Membership.mem (Max.max H C) (h - c.val) :=
    (Max.max H C).sub_mem ((show H <= Max.max H C from le_sup_left) hh)
      ((show C <= Max.max H C from le_sup_right) c.property)
  have mem : Membership.mem S (R h) := by
    rw [<- eq, Submodule.mem_dualAnnihilator]
    intro x hx
    by_contra ne
    let r := Inv.inv (R h x)
    let b := HSMul.hSMul r x.val
    have norm : L h b = 1 := by
      unfold b
      rw [map_smul, smul_eq_mul]
      exact (isUnit_iff_ne_zero.mpr ne).inv_mul_cancel
    have kill (z : C) : L z.val b = 0 := by
      have e : L z.val x.val = 0 :=
        (Submodule.mem_dualCoannihilator _).mp hx (R z.val)
          (Submodule.mem_map.mpr (Exists.intro z.val (And.intro z.property rfl)))
      unfold b
      rw [map_smul, e, smul_zero]
    refine Exists.elim (correct_betti_pair C L h b norm kill K) (fun y hy => ?_)
    refine Exists.elim hy (fun c hc => ?_)
    have branch := hc.2.2.2
    have inside : Membership.mem T y := by
      cases branch with
      | inl yes => exact hk.1 yes.1
      | inr same =>
        rw [same.1]
        exact T.smul_mem r x.property
    exact no_contractionGap C L K y _ hc.2.2.1 hc.2.1 (branch.imp And.left And.right)
      (uniformGap_at H C L hk.2.2 y inside _ (diff c))
  refine Exists.elim (Submodule.mem_map.mp mem) (fun c hc => ?_)
  have zero : h - c = 0 := by
    apply hk.2.1 _ (diff (Subtype.mk c hc.1))
    intro x
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact (DFunLike.congr_fun hc.2 x).symm
  rw [sub_eq_zero.mp zero]
  exact hc.1

/-- Complementary homology directions make the pairing with C
nondegenerate on both sides. -/
theorem complementary_directions (inj : Function.Injective L) :
    Exists fun T : Submodule Rat B =>
      (forall v, Membership.mem C v -> (forall x : T, L v x.val = 0) -> v = 0) /\
      (forall b, Membership.mem T b -> (forall c : C, L c.val b = 0) -> b = 0) := by
  let Z := (C.map L).dualCoannihilator
  refine Exists.elim (Submodule.exists_isCompl Z) (fun T hT => ?_)
  refine Exists.intro T (And.intro ?_ ?_)
  next =>
    intro v hv kill
    apply inj
    rw [map_zero]
    apply LinearMap.ext
    intro b
    have mem : Membership.mem (Max.max Z T) b := by
      rw [hT.sup_eq_top]
      trivial
    refine Exists.elim (Submodule.mem_sup.mp mem) (fun x hx => ?_)
    refine Exists.elim hx.2 (fun t ht => ?_)
    have zero : L v x = 0 :=
      (Submodule.mem_dualCoannihilator x).mp hx.1 (L v)
        (Submodule.mem_map.mpr (Exists.intro v (And.intro hv rfl)))
    rw [<- ht.2, map_add, zero, zero_add]
    exact kill (Subtype.mk t ht.1)
  next =>
    intro b hb kill
    refine Submodule.disjoint_def.mp hT.disjoint b ?_ hb
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    refine Exists.elim (Submodule.mem_map.mp hf) (fun v hv => ?_)
    rw [<- hv.2]
    exact kill (Subtype.mk v hv.1)

/-- Use the period pairing on the two opposing summands. -/
def joinedSlot (T : Submodule Rat B) :
    LinearMap (RingHom.id Rat) (BettiSlot T C) (BettiSlot B V) :=
  ((1 : Module.End Rat Rat).prodMap T.subtype).prodMap C.subtype

theorem joinedSlot_injective (T : Submodule Rat B) :
    Function.Injective (joinedSlot C T) := by
  intro z w eq
  exact Prod.ext (Prod.ext (congrArg (fun t : BettiSlot B V => t.1.1) eq)
    (Subtype.ext (congrArg (fun t : BettiSlot B V => t.1.2) eq)))
    (Subtype.ext (congrArg Prod.snd eq))

theorem paired_slot_injective (T : Submodule Rat B)
    (left : forall v, Membership.mem C v -> (forall x : T, L v x.val = 0) -> v = 0)
    (right : forall b, Membership.mem T b -> (forall c : C, L c.val b = 0) -> b = 0) :
    let j := joinedSlot C T
    Function.Injective ((j.dualMap.comp (bettiPair L)).comp j) := by
  intro j
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  have test (w : BettiSlot T C) :
      z.1.1 * w.1.1 + L z.2.val w.1.2.val + L w.2.val z.1.2.val = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hz) w
  apply (Submodule.mem_bot Rat).mpr
  apply Prod.ext
  next =>
    apply Prod.ext
    next =>
      change z.1.1 = 0
      have eq := test ((1, 0), 0)
      change z.1.1 * 1 + L z.2.val 0 + L 0 z.1.2.val = 0 at eq
      simpa only [mul_one, map_zero, LinearMap.zero_apply, add_zero] using eq
    next =>
      apply Subtype.ext
      apply right _ z.1.2.property
      intro c
      have eq := test ((0, 0), c)
      change z.1.1 * 0 + L z.2.val 0 + L c.val z.1.2.val = 0 at eq
      simpa only [mul_zero, map_zero, zero_add] using eq
  next =>
    apply Subtype.ext
    apply left _ z.2.property
    intro x
    have eq := test ((0, x), 0)
    change z.1.1 * 0 + L z.2.val x.val + L 0 z.1.2.val = 0 at eq
    simpa only [mul_zero, map_zero, LinearMap.zero_apply, zero_add, add_zero] using eq

set_option maxHeartbeats 1100000 in
/-- For a known recovery all the tested classes use the same single
slot. Dropping the scalar costs at most the two other summands. -/
theorem one_uniformGap [Module.Finite Rat B] [Module.Finite Rat V]
    (T : Submodule Rat B)
    (left : forall v, Membership.mem C v -> (forall x : T, L v x.val = 0) -> v = 0)
    (right : forall b, Membership.mem T b -> (forall c : C, L c.val b = 0) -> b = 0) :
    uniformGap H C L T T := by
  let W := BettiSlot T C
  let A := (Top.top : Submodule Rat W)
  let j := joinedSlot C T
  let E := subsingletonEquiv (R := Rat) (s := fun _ : Fin 1 => BettiSlot B V) 0
  let e := E.symm.toLinearMap.comp j
  let get := j.dualMap.comp (bettiPair L)
  let read := get.comp E.toLinearMap
  let F := fun (y : T) (_ : Fin 1) => bettiInsert C y
  let R := (T.subtype.dualMap.comp L)
  let G := fun (h : V) (_ : Fin 1) =>
    ((((R h).comp (LinearMap.snd Rat Rat T)).prod
      (0 : LinearMap (RingHom.id Rat) (Prod Rat T) T)).prodMap (0 : Module.End Rat C))
  let pair := read.comp e
  have eq (z : W) : E (e z) = j z := E.apply_symm_apply _
  have inj : Function.Injective pair := by
    intro z w hp
    change get (E (e z)) = get (E (e w)) at hp
    rw [eq, eq] at hp
    exact paired_slot_injective C L T left right hp
  have act (d : Module.End Rat (BettiSlot B V)) (i : Fin 1) (z : W) :
      E (signedMap (bettiSign B V) d i (e z)) = d (j z) := by
    rw [Subsingleton.elim i 0]
    change E (PiTensorProduct.map _ (E.symm (j z))) = _
    rw [single_read]
    simp [signedFactors]
  refine Exists.intro 1 (Exists.intro W (Exists.intro inferInstance
    (Exists.intro inferInstance (Exists.intro inferInstance ?_))))
  refine Exists.intro A (Exists.intro e (Exists.intro read
    (Exists.intro F (Exists.intro G ?_))))
  refine And.intro (E.symm.injective.comp (joinedSlot_injective C T)) (And.intro inj
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro (fun _ _ _ _ => trivial) ?_))))))
  next =>
    intro y i x
    apply E.injective
    rw [eq, act]
    rfl
  next =>
    intro v _ i x
    apply E.injective
    rw [eq, act]
    rfl
  next =>
    intro i a b
    refine Exists.intro (Subtype.mk _ (C.smul_mem a.val.1.1 b.val.2.property)) ?_
    intro z
    change get (E (signedMap _ _ i (e a.val))) b.val = L
      (HSMul.hSMul a.val.1.1 b.val.2.val) z
    rw [act]
    change (0 : Rat) * b.val.1.1 + L 0 b.val.1.2.val +
      L b.val.2.val (HSMul.hSMul a.val.1.1 z) = _
    rw [zero_mul, map_zero, LinearMap.zero_apply, zero_add, zero_add, map_smul,
      map_smul, LinearMap.smul_apply]
  next =>
    intro i a b
    refine Exists.intro (Subtype.mk _ (T.smul_mem b.val.1.1 a.val.1.2.property)) ?_
    intro v
    change get (E (signedMap _ _ i (e a.val))) b.val =
      L v (HSMul.hSMul b.val.1.1 a.val.1.2.val)
    rw [act]
    change L v a.val.1.2.val * b.val.1.1 + L 0 b.val.1.2.val + L b.val.2.val 0 = _
    rw [map_zero, LinearMap.zero_apply, map_zero, add_zero, add_zero, map_smul,
      smul_eq_mul, mul_comm]
  next =>
    have full : pairingRank A pair = finrank Rat W := by
      have sep : Function.Injective ((A.subtype.dualMap.comp pair).domRestrict A) := by
        intro z w h
        apply Subtype.ext
        apply inj
        apply LinearMap.ext
        intro t
        exact DFunLike.congr_fun h (Subtype.mk t trivial)
      unfold pairingRank
      rw [LinearMap.finrank_range_of_inj sep]
      exact (Submodule.topEquiv (R := Rat) (M := W)).finrank_eq
    let J := PiTensorProduct.map (fun _ : Fin 1 => dropUnit B V)
    let cut := ((LinearMap.snd Rat Rat T).comp
      (LinearMap.fst Rat (Prod Rat T) C)).prod (LinearMap.snd Rat (Prod Rat T) C)
    let put := ((0 : Dual Rat (Prod T C)).prod (LinearMap.fst Rat T C)).prod
      (LinearMap.snd Rat T C)
    have fac : J.comp e = (e.comp put).comp cut := by
      apply LinearMap.ext
      intro z
      apply E.injective
      change E (J (E.symm (j z))) = E (e (put (cut z)))
      unfold J
      rw [single_read, eq]
      rfl
    have cost : unitCost e <= finrank Rat (Prod T C) := by
      change finrank Rat (LinearMap.range (J.comp e)) <= _
      have fdim := LinearMap.finiteDimensional_range (e.comp put)
      rw [fac]
      exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
        (LinearMap.finrank_range_le (e.comp put))
    change finrank Rat W + unitCost e < 2 * pairingRank A pair
    rw [full]
    unfold W BettiSlot
    rw [finrank_prod, finrank_prod, finrank_self]
    rw [finrank_prod] at cost
    omega

/-- A single comparison characterizes inclusion of the whole tested space in C. -/
theorem uniformRecovery_iff [Module.Finite Rat B] (inj : Function.Injective L) :
    uniformRecovery H C L <-> H <= C := by
  refine Iff.intro (uniformRecovery_le H C L) ?_
  intro le
  have fin : Module.Finite Rat V := Module.Finite.of_injective L inj
  refine Exists.elim (complementary_directions C L inj) (fun T sep => ?_)
  refine Exists.intro T (Exists.intro T (And.intro le_rfl (And.intro ?_ ?_)))
  next =>
    rw [sup_eq_right.mpr le]
    exact sep.1
  next => exact one_uniformGap H C L T sep.1 sep.2

end Comparison

set_option maxHeartbeats 1000000 in
/-- Apply the fixed comparison to every rational Hodge class in
a degree using the actual finite Betti space. -/
theorem hodgeSpace_iff_uniformRecovery (X : CycleBase) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (p : Nat) :
    hodgeClasses Rat X p <= algebraicCycleClassSpan X p <->
      uniformRecovery (hodgeClasses Rat X p) (algebraicCycleClassSpan X p)
        (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap := by
  let L := (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap
  have inj : Function.Injective L := (periodEquiv X (2*p)).injective
  have dim : Module.Finite Rat (Homology Rat (supportPair X Top.top).fst (2*p)) :=
    period_homology_finite X (2*p)
  exact (uniformRecovery_iff (hodgeClasses Rat X p) (algebraicCycleClassSpan X p) L inj).symm

set_option maxHeartbeats 1000000 in
/-- One tensor comparison per variety and codimension suffices.
The spaces, operators and cost precede the choice of any observer. -/
theorem hodge_iff_uniformRecovery :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (p : Nat), uniformRecovery (hodgeClasses Rat Y p) (algebraicCycleClassSpan Y p)
          (periodEquiv Y (2*p)).toAddMonoidHom.toRatLinearMap := by
  unfold HodgeConjecture
  constructor
  next =>
    intro hc Y _ _ _ p
    exact (hodgeSpace_iff_uniformRecovery Y p).mp (hc Y p)
  next =>
    intro proof Y _ _ _ p
    exact (hodgeSpace_iff_uniformRecovery Y p).mpr (proof Y p)
end
end LegendreTensor.Hodge
