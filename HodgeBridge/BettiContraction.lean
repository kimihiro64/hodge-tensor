/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BettiSlot

/-!
# Paired tensor contractions in the Betti comparison

The homology subspace used for reinsertion is arbitrary. For a fixed
class outside the cycle span, either it can be detected inside that
subspace or a cycle corrects its restriction there.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular PiTensorProduct TensorInsertion Module
namespace LegendreTensor.Hodge
noncomputable section

section Comparison

variable {V B : Type} [AddCommGroup V] [Module Rat V] [AddCommGroup B] [Module Rat B]
    (C : Submodule Rat V) (L : LinearMap (RingHom.id Rat) V (Dual Rat B))

/-- Keep h fixed. The correction can be zero in the first branch.
The original observer works without change in the second. -/
theorem correct_betti_pair [Module.Finite Rat B] (h : V) (b : B)
    (unit : L h b = 1) (zero : forall c : C, L c.val b = 0)
    (K : Submodule Rat B) :
    Exists fun y : B => Exists fun c : C =>
      L h y = 1 /\ (forall z : C, L z.val y = 0) /\ L (h - c.val) y = 1 /\
        ((Membership.mem K y /\ c = 0) \/
         (y = b /\ forall x : K, L (h - c.val) x.val = 0)) := by
  let R := K.subtype.dualMap.comp L
  let S := C.map R
  by_cases mem : Membership.mem S (R h)
  next =>
    refine Exists.elim (Submodule.mem_map.mp mem) (fun v hv => ?_)
    let c : C := Subtype.mk v hv.1
    refine Exists.intro b (Exists.intro c (And.intro unit (And.intro zero
      (And.intro ?_ (Or.inr (And.intro rfl ?_))))))
    next => rw [map_sub, LinearMap.sub_apply, zero c, sub_zero, unit]
    next =>
      intro x
      have e : L c.val x.val = L h x.val := DFunLike.congr_fun hv.2 x
      rw [map_sub, LinearMap.sub_apply, e, sub_self]
  next =>
    have eq : S.dualCoannihilator.dualAnnihilator = S :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    have witness : Exists fun x : K =>
        Membership.mem S.dualCoannihilator x /\ Not (R h x = 0) := by
      by_contra no
      apply mem
      rw [<- eq, Submodule.mem_dualAnnihilator]
      intro x hx
      by_contra ne
      exact no (Exists.intro x (And.intro hx ne))
    refine Exists.elim witness (fun x hx => ?_)
    let r := Inv.inv (R h x)
    let y := HSMul.hSMul r x.val
    have norm : L h y = 1 := by
      change L h (HSMul.hSMul r x.val) = 1
      rw [map_smul, smul_eq_mul]
      exact (isUnit_iff_ne_zero.mpr hx.2).inv_mul_cancel
    have kill (z : C) : L z.val y = 0 := by
      have e : L z.val x.val = 0 :=
        (Submodule.mem_dualCoannihilator _).mp hx.1 (R z.val)
          (Submodule.mem_map.mpr (Exists.intro z.val (And.intro z.property rfl)))
      unfold y
      rw [map_smul, e, smul_zero]
    refine Exists.intro y (Exists.intro 0 (And.intro norm (And.intro kill
      (And.intro ?_ (Or.inl (And.intro (K.smul_mem r x.property) rfl))))))
    change L (h - 0) y = 1
    rwa [sub_zero]

/-- Discard only the scalar coordinate, independently of the chosen observer. -/
def dropUnit (B V : Type) [AddCommGroup B] [Module Rat B] [AddCommGroup V] [Module Rat V] :
    Module.End Rat (BettiSlot B V) :=
  ((0 : Dual Rat (Prod Rat B)).prod (LinearMap.snd Rat Rat B)).prodMap 1

abbrev bettiPower (B V : Type) [AddCommGroup B] [Module Rat B] [AddCommGroup V] [Module Rat V]
    (n : Nat) := PiTensorProduct Rat (fun _ : Fin n => BettiSlot B V)

variable {W : Type} [AddCommGroup W] [Module Rat W] [Module.Finite Rat W] {n : Nat}

/-- Rank remaining after removing the unit in every factor. -/
def unitCost (e : LinearMap (RingHom.id Rat) W (bettiPower B V n)) : Nat :=
  finrank Rat (LinearMap.range ((PiTensorProduct.map
    (fun _ : Fin n => dropUnit B V)).comp e))

theorem empty_le_unitCost (e : LinearMap (RingHom.id Rat) W (bettiPower B V n))
    (y : B) (v : V) (unit : L v y = 1) :
    let d := bettiInsert V y
    let q := bettiRemove L v
    let P := d * q + q * d
    finrank Rat (LinearMap.range ((patternMap P Bot.bot).comp e)) <= unitCost e := by
  intro d q P
  let J : Module.End Rat (bettiPower B V n) :=
    PiTensorProduct.map (fun _ : Fin n => dropUnit B V)
  let E : Module.End Rat (bettiPower B V n) := patternMap P Bot.bot
  have factor : E.comp J = E := by
    unfold E J patternMap
    rw [<- PiTensorProduct.map_comp]
    congr 1
    funext i
    have bad : Not (Membership.mem (Bot.bot : Finset (Fin n)) i) := Finset.notMem_empty _
    simp only [bad, ite_false]
    apply LinearMap.ext
    intro z
    have proj := (betti_rules L y v unit).2.2.2.2.2.1
    change dropUnit B V z - P (dropUnit B V z) = z - P z
    rw [proj, proj]
    apply Prod.ext
    next =>
      apply Prod.ext
      next =>
        change (0 : Rat) - 0 = z.1.1 - z.1.1
        rw [sub_self, sub_self]
      next => rfl
    next => rfl
  change finrank Rat (LinearMap.range (E.comp e)) <=
    finrank Rat (LinearMap.range (J.comp e))
  have fin := LinearMap.finiteDimensional_range (J.comp e)
  have same : E.comp (J.comp e) = E.comp e := by rw [<- LinearMap.comp_assoc, factor]
  rw [<- same, LinearMap.range_comp]
  exact Submodule.finrank_map_le E _

/-- A proposed comparison supplies one tensor embedding and one reading
map. Contract a pair against a variable insertion or removal in a single
factor. The resulting periods must come from C and K respectively. -/
def contractionGap (K : Submodule Rat B) (y : B) (v : V) : Prop :=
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
    Exists fun F : Fin n -> Module.End Rat W =>
    Exists fun G : Fin n -> Module.End Rat W =>
      let pair := read.comp e
      let D := fun z => signedMap (bettiSign B V) (bettiInsert V z)
      let Q := fun h => signedMap (bettiSign B V) (bettiRemove L h)
      Function.Injective e /\ Function.Injective pair /\
      (forall i x, e (F i x) = D y i (e x)) /\
      (forall i x, e (G i x) = Q v i (e x)) /\
      (forall i (a b : A), Exists fun c : C =>
        forall z : B, read (D z i (e a.val)) b.val = L c.val z) /\
      (forall i (a b : A), Exists fun k : K =>
        forall h : V, read (Q h i (e a.val)) b.val = L h k.val) /\
      (Membership.mem K y -> forall i (a : A), Membership.mem A (F i a.val)) /\
      finrank Rat W + unitCost e < 2 * pairingRank A pair

/-- The tensor obstruction uses the two contractions before estimating
the rank. No conditions on independent tensor factors are used. -/
theorem no_contractionGap (K : Submodule Rat B) (y : B) (v : V)
    (norm : L v y = 1) (kill : forall c : C, L c.val y = 0)
    (branch : Membership.mem K y \/ (forall k : K, L v k.val = 0)) :
    Not (contractionGap C L K y v) := by
  intro data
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
  have rules := betti_rules L y v norm
  let pair := read.comp e
  have ins := hG.2.2.1
  have rem := hG.2.2.2.1
  have cuts := hG.2.2.2.2
  apply (not_le.mpr cuts.2.2.2)
  refine le_trans ?_ (Nat.add_le_add_left (empty_le_unitCost L e y v norm) _)
  refine signedMap_bound A pair hG.2.1 (bettiSign B V) (bettiInsert V y) (bettiRemove L v)
    rules.1 rules.2.1 rules.2.2.1 rules.2.2.2.1 rules.2.2.2.2.1 rules.2.2.2.2.2.2
    F G e hG.1 ins rem ?_ ?_
  next =>
    intro i a b
    refine Exists.elim (cuts.1 i a b) (fun c hc => ?_)
    change read (e (F i a.val)) b.val = 0
    rw [ins]
    exact (hc y).trans (kill c)
  next =>
    cases branch with
    | inl mem => exact Or.inl (cuts.2.2.1 mem)
    | inr zero =>
      right
      intro i a b
      refine Exists.elim (cuts.2.1 i a b) (fun k hk => ?_)
      change read (e (G i a.val)) b.val = 0
      rw [rem]
      exact (hk v).trans (zero k)

/-- Evaluate a one-factor tensor map on the marked slot. -/
theorem single_read {Z : Type} [AddCommGroup Z] [Module Rat Z]
    (f : Fin 1 -> Module.End Rat Z) (z : Z) :
    let E := subsingletonEquiv (R := Rat) (s := fun _ : Fin 1 => Z) 0
    E (PiTensorProduct.map f (E.symm z)) = f 0 z := by
  intro E
  unfold E
  rw [subsingletonEquiv_symm_apply', map_tprod, subsingletonEquiv_apply_tprod]

set_option maxHeartbeats 900000 in
/-- A recovered class gives an explicit comparison at length one.
The pairing on the two-dimensional space has full rank. -/
theorem single_contractionGap (y : B) (v : V) (mem : Membership.mem C v) (norm : L v y = 1) :
    contractionGap C L Top.top y v := by
  let W := Prod Rat Rat
  let A := (Top.top : Submodule Rat W)
  let f := LinearMap.fst Rat Rat Rat
  let g := LinearMap.snd Rat Rat Rat
  let E := subsingletonEquiv (R := Rat) (s := fun _ : Fin 1 => BettiSlot B V) 0
  let put : LinearMap (RingHom.id Rat) W (BettiSlot B V) := (f.prod (g.smulRight y)).prod 0
  let e := E.symm.toLinearMap.comp put
  let a := (LinearMap.fst Rat Rat B).comp (LinearMap.fst Rat (Prod Rat B) V)
  let x := (LinearMap.snd Rat Rat B).comp (LinearMap.fst Rat (Prod Rat B) V)
  let get := a.smulRight f + ((L v).comp x).smulRight g
  let read := get.comp E.toLinearMap
  let F := fun _ : Fin 1 => (0 : Dual Rat W).prod f
  let G := fun _ : Fin 1 => g.prod (0 : Dual Rat W)
  let pair := read.comp e
  have eq (z : W) : E (e z) = put z := E.apply_symm_apply (put z)
  have dot (z w : W) : pair z w = z.1 * w.1 + z.2 * w.2 := by
    change get (E (e z)) w = _
    rw [eq]
    change z.1 * w.1 + L v (HSMul.hSMul z.2 y) * w.2 = _
    rw [map_smul, norm, smul_eq_mul, mul_one]
  have inj : Function.Injective pair := by
    intro z w h
    apply Prod.ext
    next =>
      have t := DFunLike.congr_fun h ((1, 0) : W)
      simpa only [dot, mul_one, mul_zero, add_zero] using t
    next =>
      have t := DFunLike.congr_fun h ((0, 1) : W)
      simpa only [dot, mul_one, mul_zero, zero_add] using t
  have act (d : Module.End Rat (BettiSlot B V)) (i : Fin 1) (z : W) :
      E (signedMap (bettiSign B V) d i (e z)) = d (put z) := by
    rw [Subsingleton.elim i 0]
    change E (PiTensorProduct.map _ (E.symm (put z))) = _
    rw [single_read]
    simp [signedFactors]
  refine Exists.intro 1 (Exists.intro W (Exists.intro inferInstance
    (Exists.intro inferInstance (Exists.intro inferInstance ?_))))
  refine Exists.intro A (Exists.intro e (Exists.intro read
    (Exists.intro F (Exists.intro G ?_))))
  refine And.intro (fun _ _ h => inj (congrArg read h)) (And.intro inj
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro (fun _ _ _ => trivial) ?_))))))
  next =>
    intro i z
    apply E.injective
    rw [eq, act]
    rfl
  next =>
    intro i z
    apply E.injective
    rw [eq, act]
    change ((z.2, HSMul.hSMul (0 : Rat) y), (0 : V)) =
      ((L v (HSMul.hSMul z.2 y), 0), 0)
    rw [zero_smul, map_smul, norm, smul_eq_mul, mul_one]
  next =>
    intro i z w
    let r := z.val.1 * w.val.2
    refine Exists.intro (Subtype.mk _ (C.smul_mem r mem)) ?_
    intro t
    change get (E (signedMap _ _ i (e z.val))) w.val = L (HSMul.hSMul r v) t
    rw [act]
    change (0 : Rat) * w.val.1 + L v (HSMul.hSMul z.val.1 t) * w.val.2 = _
    rw [zero_mul, zero_add, map_smul, map_smul, LinearMap.smul_apply]
    unfold r
    simp only [smul_eq_mul]
    ac_rfl
  next =>
    intro i z w
    let r := z.val.2 * w.val.1
    refine Exists.intro (Subtype.mk (HSMul.hSMul r y) trivial) ?_
    intro t
    change get (E (signedMap _ _ i (e z.val))) w.val = L t (HSMul.hSMul r y)
    rw [act]
    change L t (HSMul.hSMul z.val.2 y) * w.val.1 + L v 0 * w.val.2 = _
    rw [map_zero, zero_mul, add_zero, map_smul, map_smul]
    unfold r
    simp only [smul_eq_mul]
    ac_rfl
  next =>
    have dim : finrank Rat W = 2 := by
      rw [finrank_prod, finrank_self]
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
    let j : LinearMap (RingHom.id Rat) Rat W := (0 : Dual Rat Rat).prod LinearMap.id
    have fact : J.comp e = (e.comp j).comp g := by
      apply LinearMap.ext
      intro z
      apply E.injective
      change E (J (E.symm (put z))) = E (e (j (g z)))
      unfold J
      rw [single_read, eq]
      rfl
    have small : unitCost e <= 1 := by
      change finrank Rat (LinearMap.range (J.comp e)) <= 1
      have fdim := LinearMap.finiteDimensional_range (e.comp j)
      rw [fact]
      exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
        ((LinearMap.finrank_range_le (e.comp j)).trans (le_of_eq (finrank_self Rat)))
    change finrank Rat W + unitCost e < 2 * pairingRank A pair
    rw [full, dim]
    omega

/-- Choose K before the observer. Every normalized test in K must
admit a strict comparison. Outside K this is only required when the
evaluation has been corrected to vanish on K by subtracting a cycle. -/
def contractionRecovery (h : V) : Prop :=
  Exists fun K : Submodule Rat B =>
    forall y : B, L h y = 1 -> forall c : C, L (h - c.val) y = 1 ->
      ((Membership.mem K y /\ c = 0) \/ (forall x : K, L (h - c.val) x.val = 0)) ->
        contractionGap C L K y (h - c.val)

theorem contractionRecovery_kills [Module.Finite Rat B] (h : V)
    (recover : contractionRecovery C L h)
    (b : B) (zero : forall z : C, L z.val b = 0) : L h b = 0 := by
  by_contra ne
  let r := Inv.inv (L h b)
  have norm : L h (HSMul.hSMul r b) = 1 := by
    rw [map_smul, smul_eq_mul]
    exact (isUnit_iff_ne_zero.mpr ne).inv_mul_cancel
  have kill (z : C) : L z.val (HSMul.hSMul r b) = 0 := by
    rw [map_smul, zero, smul_zero]
  refine Exists.elim recover (fun K test => ?_)
  refine Exists.elim (correct_betti_pair C L h _ norm kill K) (fun y hy => ?_)
  refine Exists.elim hy (fun c hc => ?_)
  have branch := hc.2.2.2
  have closed := test y hc.1 c hc.2.2.1 (branch.imp id And.right)
  exact no_contractionGap C L K y (h - c.val) hc.2.2.1 hc.2.1
    (branch.imp And.left And.right) closed

/-- The comparison criterion is exact, even class by class. -/
theorem contractionRecovery_iff [Module.Finite Rat B] (inj : Function.Injective L) (h : V) :
    contractionRecovery C L h <-> Membership.mem C h := by
  constructor
  next =>
    intro recover
    have eq : (C.map L).dualCoannihilator.dualAnnihilator = C.map L :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    have mem : Membership.mem (C.map L) (L h) := by
      rw [<- eq, Submodule.mem_dualAnnihilator]
      intro b hb
      apply contractionRecovery_kills C L h recover b
      intro z
      exact (Submodule.mem_dualCoannihilator _).mp hb (L z.val)
        (Submodule.mem_map.mpr (Exists.intro z.val (And.intro z.property rfl)))
    refine Exists.elim (Submodule.mem_map.mp mem) (fun c hc => ?_)
    rw [<- inj hc.2]
    exact hc.1
  next =>
    intro mem
    refine Exists.intro Top.top ?_
    intro y _ c norm _
    exact single_contractionGap C L y (h - c.val) (C.sub_mem mem c.property) norm

end Comparison

set_option maxHeartbeats 1000000 in
/-- No auxiliary finite-dimensionality or duality hypothesis is
needed for the actual period pairing on the variety. -/
theorem algebraic_iff_contractionRecovery (X : CycleBase) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (p : Nat) (h : AmbientClass X (2*p)) :
    Membership.mem (algebraicCycleClassSpan X p) h <->
      contractionRecovery (algebraicCycleClassSpan X p)
        (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap h := by
  let L := (periodEquiv X (2*p)).toAddMonoidHom.toRatLinearMap
  have inj : Function.Injective L := (periodEquiv X (2*p)).injective
  have dim : Module.Finite Rat (Homology Rat (supportPair X Top.top).fst (2*p)) :=
    period_homology_finite X (2*p)
  exact (contractionRecovery_iff (algebraicCycleClassSpan X p) L inj h).symm

set_option maxHeartbeats 1000000 in
/-- A strict comparison for each prescribed test is equivalent to
rational Hodge, including the implication from comparisons to cycles. -/
theorem hodge_iff_contractionRecovery :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (p : Nat) (h : hodgeClasses Rat Y p),
        contractionRecovery (algebraicCycleClassSpan Y p)
          (periodEquiv Y (2*p)).toAddMonoidHom.toRatLinearMap h.val := by
  constructor
  next =>
    intro hc Y _ _ _ p h
    exact (algebraic_iff_contractionRecovery Y p h.val).mp (hc Y p h.property)
  next =>
    intro proof Y _ _ _ p h hh
    exact (algebraic_iff_contractionRecovery Y p h).mpr (proof Y p (Subtype.mk h hh))

end
end LegendreTensor.Hodge
