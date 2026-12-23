/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CoupledLinks

/-!
# From an adelic measurement budget to finitely many local levels
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))


variable (x : V) {m r n : Nat} (s : Fin m -> lowSample X p V) (f : V -> Complex)

open scoped Classical

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem separate_table (u : Fin (n+1) -> V)
    (sep : Function.Injective (fun i => f (u i))) :
    levelTests X V f (u 0) (fun i : Fin n => u i.succ) (fun i => f (u i.succ)) = 1 := by
  apply Matrix.ext
  intro i j
  have off : Not (f (u 0) = f (u j.succ)) := fun h => Fin.succ_ne_zero j (sep h).symm
  have same : f (u i.succ) = f (u j.succ) <-> i = j :=
    Iff.intro (fun h => Fin.succ_injective n (sep h)) (fun h => by rw [h])
  simp only [levelTests, Matrix.of_apply, Matrix.one_apply, ite_eq_right off, sub_zero, same]

variable (maximal : maximalQuiet X p v A z U) (read : readsTransition X p v hp U V a)
    (gen : germGenerators X p V x s r) (fit : fitsCharges X p U V A a s f r n)

set_option maxHeartbeats 1800000 in
include maximal read gen fit in
/-- Choose the neighborhood first. Even the reference point can be
selected later and need not be the center of the germ comparison. -/
theorem no_separated_charges :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
      forall u : Fin (n+1) -> V,
        (forall i, Membership.mem W (u i).val) ->
        (forall i, Membership.mem (exceptionSet X A U) (u i).val) ->
        Not (Function.Injective (fun i => f (u i))) := by
  refine Exists.elim (germ_identity_price X p hp V s x gen) fun W hw =>
    Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  intro u loc mem sep
  have all (i : Fin (n+1)) := charge_at_exception X p v hp U V A z a maximal read _ (mem i)
  refine Exists.elim (fit (u 0) (fun i => u i.succ) (all 0) (fun i => all i.succ)
    (fun i => f (u i.succ))) fun F hf => Exists.elim hf fun E h => ?_
  have ok := h.2.2
  rw [separate_table X V f u sep] at ok
  exact hw.2.2 n (u 0) (fun i => u i.succ) (loc 0) (fun i => loc i.succ) F E h.1 h.2.1 ok

set_option maxHeartbeats 1600000 in
include maximal read gen fit in
theorem charged_levels :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W x.val /\ W <= V /\
      Exists fun K : Finset Complex => K.card <= n /\
        forall y : V, Membership.mem W y.val -> Membership.mem (exceptionSet X A U) y.val ->
          Membership.mem K (f y) := by
  refine Exists.elim (no_separated_charges X p v hp U V A z a x s f maximal read gen fit)
    fun W hw => Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  let S := Set.image f {y : V | Membership.mem W y.val /\
    Membership.mem (exceptionSet X A U) y.val}
  have no (d : Fin (n+1) -> Complex) (inj : Function.Injective d)
      (mem : forall i, Membership.mem S (d i)) : False := by
    have pick (i : Fin (n+1)) : Exists fun y : V =>
        (Membership.mem W y.val /\ Membership.mem (exceptionSet X A U) y.val) /\
          f y = d i := mem i
    let u := fun i => (pick i).choose
    apply hw.2.2 u (fun i => (pick i).choose_spec.1.1) (fun i => (pick i).choose_spec.1.2)
    intro i j eq
    exact inj ((pick i).choose_spec.2.symm.trans (eq.trans (pick j).choose_spec.2))
  have finite : S.Finite := by
    by_contra bad
    let e := Set.Infinite.natEmbedding S (Set.not_finite.mp bad)
    exact no (fun i => (e i.val).val)
      (fun _ _ h => Fin.val_injective (e.injective (Subtype.ext h)))
      (fun i => (e i.val).property)
  refine Exists.intro finite.toFinset (And.intro ?_ ?_)
  next =>
    by_contra! too
    have le : Fintype.card (Fin (n+1)) <= Fintype.card finite.toFinset := by
      rw [Fintype.card_fin]
      exact le_trans (Nat.succ_le_of_lt too) (Fintype.card_coe finite.toFinset).ge
    refine Nonempty.elim (Function.Embedding.nonempty_of_card_le le) fun e => ?_
    exact no (fun i => (e i).val) (fun _ _ h => e.injective (Subtype.ext h))
      (fun i => finite.mem_toFinset.mp (e i).property)
  next =>
    intro y hy mem
    exact finite.mem_toFinset.mpr (Exists.intro y (And.intro (And.intro hy mem) rfl))

set_option maxHeartbeats 1300000 in
include maximal read gen fit in
/-- Once the charge comparison has bounded the list of levels,
remove the ones not through the original center. This works even
when that center lies in the old omission. -/
theorem sole_level (levels : closedLevels X V f) :
    Exists fun P : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem P x.val /\ P <= V /\
        forall y : V, Membership.mem P y.val -> Membership.mem (exceptionSet X A U) y.val ->
          f y = f x := by
  refine Exists.elim (charged_levels X p v hp U V A z a x s f maximal read gen fit)
    fun W hw => Exists.elim hw.2.2 fun K hk => ?_
  let C (c : Complex) := (levels c).choose
  let S := K.erase (f x)
  let D := S.sup C
  have avoid (J : Finset Complex) (h : Not (Membership.mem J (f x))) :
      Not (Membership.mem ((J.sup C : Closeds X.left) : Set X.left)
        (Point.underlying (X := X) x.val)) := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun h => h
    | @insert c J _ ih =>
      rw [Finset.sup_insert]
      intro mem
      refine Or.elim mem (fun eq => h ?_) (fun e =>
        ih (fun t => h (Finset.mem_insert_of_mem t)) e)
      exact Finset.mem_insert.mpr (Or.inl (((levels c).choose_spec x).mp eq))
  have outsideD : Membership.mem (outside X D) x.val :=
    And.intro trivial (avoid S (Finset.notMem_erase _ _))
  refine Exists.intro (Min.min W (outside X D))
    (And.intro (And.intro hw.1 outsideD) (And.intro (inf_le_left.trans hw.2.1) ?_))
  intro y hy mem
  by_contra ne
  have haveLevel : Membership.mem S (f y) := Finset.mem_erase.mpr
    (And.intro ne (hk.2 y hy.1 mem))
  have le : C (f y) <= D := Finset.le_sup haveLevel
  exact hy.2.2 (le (((levels _).choose_spec y).mpr rfl))

/-- One coordinate records the original rational transition. -/
def transitionLine :
    LinearMap (RingHom.id Rat) (OpenGroup (2*p-1) (Min.min V U)) (Fin 1 -> Complex) :=
  LinearMap.pi (fun _ => (Algebra.linearMap Rat Complex).comp
    (linkDual X p (Min.min V U) a))

def lineMultiplier (c : Complex) : Module.End Complex (Fin 1 -> Complex) :=
  HSMul.hSMul c (1 : Module.End Complex (Fin 1 -> Complex))

set_option maxHeartbeats 1400000 in
/-- A single level on the actual exception gives exact multiplication
for every nonzero test. At a quiet point shrink inside the quiet open. -/
theorem line_action (c : Complex)
    (onE : forall y : V, Membership.mem (exceptionSet X A U) y.val -> f y = c) :
    actsOnLinks X p U V A a (transitionLine X p U V a) (lineMultiplier c) f := by
  intro y hy B _
  by_cases quiet : Membership.mem U y.val
  next =>
    let W := Min.min (Min.min V U) (outside X A)
    have le : W <= Min.min V U := inf_le_left
    refine Exists.intro W (And.intro (And.intro (And.intro y.property quiet) hy)
      (And.intro inf_le_right (Exists.intro (le.trans inf_le_left) ?_)))
    intro w left _ t nz
    have zero : t = 0 := by
      have e := DFunLike.congr_fun (openHomologyMap_comp (2*p-1)
        (show Min.min W U <= W from inf_le_left) le) w
      rw [LinearMap.comp_apply, left, map_zero] at e
      exact e
    exact False.elim (nz ((congrArg (linkDual X p (Min.min V U) a) zero).trans (map_zero _)))
  next =>
    let W := Min.min V (outside X A)
    refine Exists.intro W (And.intro (And.intro y.property hy)
      (And.intro inf_le_right (Exists.intro inf_le_left ?_)))
    intro w _ _ t nz
    have ne : Not (transitionLine X p U V a t = 0) := by
      intro h
      have zero : (linkDual X p (Min.min V U) a t : Complex) = 0 := congrFun h 0
      exact (Rat.cast_ne_zero.mpr nz) zero
    rw [onE y (And.intro hy quiet)]
    change B * Norm.norm (HSMul.hSMul c (transitionLine X p U V a t) -
      HSMul.hSMul c (transitionLine X p U V a t)) < _
    rw [sub_self, norm_zero, mul_zero]
    exact norm_pos_iff.mpr ne

end
end LegendreTensor.Hodge
