/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recovering observations at distinct sample points

A possible sample has a location and two vector entries. The first
entry models a constraint to cancel. The second is the observation.
Several samples may compete for the same location.

A linear functional that annihilates every available pair outside a
finite set of locations must annihilate every desired output pair.
Under this dual criterion one can choose a finite independent list,
using each location at most once, that recovers all those outputs.
For unrestricted outputs the size is exactly the rank of the chosen
constraints plus the output dimension.
-/

set_option autoImplicit false
open Module

namespace DistinctSamples

variable {K X I P U V : Type*} [Field K]
    [AddCommGroup X] [Module K X] [Module.Finite K X]

/-- A maximal independent list with distinct locations spans every
sample outside the locations already used. -/
theorem maximal_list (loc : I -> P) (f : I -> X) :
    exists n : Nat, exists g : Fin n -> I,
      Function.Injective (Function.comp loc g) /\ LinearIndependent K (Function.comp f g) /\
      forall i, Not (Membership.mem (Set.range (Function.comp loc g)) (loc i)) ->
        Membership.mem (Submodule.span K (Set.range (Function.comp f g))) (f i) := by
  classical
  let ok (n : Nat) := exists g : Fin n -> I,
    Function.Injective (Function.comp loc g) /\ LinearIndependent K (Function.comp f g)
  have hb (n : Nat) (hn : ok n) : n <= finrank K X := by
    refine hn.elim fun g hg => ?_
    simpa using hg.2.fintype_card_le_finrank
  have h0 : ok 0 := by
    refine Exists.intro Fin.elim0 (And.intro ?_ linearIndependent_empty_type)
    intro i
    exact Fin.elim0 i
  let n := Nat.findGreatest ok (finrank K X)
  have hn : ok n := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine hn.elim fun g hg => Exists.intro n (Exists.intro g
    (And.intro hg.1 (And.intro hg.2 ?_)))
  intro i fresh
  by_contra outside
  have locations : Function.comp loc (Fin.cons i g : Fin (n + 1) -> I) =
      Fin.cons (loc i) (Function.comp loc g) := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    next => rfl
    next => simp
  have samples : Function.comp f (Fin.cons i g : Fin (n + 1) -> I) =
      Fin.cons (f i) (Function.comp f g) := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    next => rfl
    next => simp
  have bigger : ok (n + 1) := by
    refine Exists.intro (Fin.cons i g) ?_
    rw [locations, samples]
    exact And.intro (Fin.cons_injective_iff.mpr (And.intro fresh hg.1))
      (hg.2.finCons outside)
  have le : n + 1 <= n := Nat.le_findGreatest (hb _ bigger) bigger
  exact Nat.not_succ_le_self n le

/-- The same finite list spans the entire requested subspace.
The dual test may throw out any finite set of locations. -/
theorem select (loc : I -> P) (f : I -> X) (target : Submodule K X)
    (test : forall (s : Finset P) (d : Module.Dual K X),
      (forall i, Not (Membership.mem s (loc i)) -> d (f i) = 0) ->
      forall x, Membership.mem target x -> d x = 0) :
    exists n : Nat, exists g : Fin n -> I, Function.Injective (Function.comp loc g) /\
      LinearIndependent K (Function.comp f g) /\
      target <= Submodule.span K (Set.range (Function.comp f g)) := by
  classical
  refine (maximal_list (K := K) loc f).elim fun n hn => hn.elim fun g hg => ?_
  refine Exists.intro n (Exists.intro g (And.intro hg.1 (And.intro hg.2.1 ?_)))
  intro x hx
  by_contra outside
  refine (Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance).elim
    fun d hd => hd.1 (test (Finset.univ.image (Function.comp loc g)) d ?_ x hx)
  intro i hi
  have fresh : Not (Membership.mem (Set.range (Function.comp loc g)) (loc i)) := by
    intro mem
    exact mem.elim fun k hk => hi (Finset.mem_image.mpr
      (Exists.intro k (And.intro (Finset.mem_univ k) hk)))
  have z : Membership.mem (Submodule.map d (Submodule.span K
      (Set.range (Function.comp f g)))) (d (f i)) := by
    exact Submodule.mem_map.mpr (Exists.intro (f i) (And.intro (hg.2.2 i fresh) rfl))
  rw [hd.2] at z
  exact z

variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The surviving rank counts exactly the additional independent
coordinates when the observation is appended to the constraint. -/
theorem rank_account (a : LinearMap (RingHom.id K) X U)
    (b : LinearMap (RingHom.id K) X V) :
    finrank K a.range + finrank K (b.domRestrict a.ker).range =
      finrank K (a.prod b).range := by
  have eq := (b.domRestrict a.ker).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, (a.ker.equivSubtypeMap
    (Submodule.comap a.ker.subtype b.ker)).finrank_eq, Submodule.map_comap_subtype] at eq
  have both := (a.prod b).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at both
  have first := a.finrank_range_add_finrank_ker
  omega

/-- Necessary dimension even if the list of samples is redundant. -/
theorem cost (a : LinearMap (RingHom.id K) X U)
    (b : LinearMap (RingHom.id K) X V) {J : Type*} [Fintype J] (v : J -> X)
    (kill : forall j, a (v j) = 0) (ind : LinearIndependent K (fun j => b (v j))) :
    finrank K a.range + Fintype.card J <= finrank K X := by
  let w (j : J) : a.ker := Subtype.mk (v j) (LinearMap.mem_ker.mpr (kill j))
  have iw : LinearIndependent K w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp ind c
    have h := congrArg (b.domRestrict a.ker) hc
    rw [map_sum, map_zero] at h
    simp only [map_smul] at h
    exact h
  rw [<- a.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left iw.fintype_card_le_finrank _

/-- A finite array of independent observations on relations pays
for the rank of the simultaneous constraints as well. -/
theorem sample_cost {L J : Type*} [Fintype L] [Fintype J]
    (a : L -> U) (b : L -> V) (c : J -> L -> K)
    (kill : forall j, Finset.univ.sum (fun i => HSMul.hSMul (c j i) (a i)) = 0)
    (ind : LinearIndependent K (fun j =>
      Finset.univ.sum fun i => HSMul.hSMul (c j i) (b i))) :
    finrank K (Submodule.span K (Set.range a)) + Fintype.card J <= Fintype.card L := by
  have h := cost (Fintype.linearCombination K a) (Fintype.linearCombination K b) c
    (by simpa only [Fintype.linearCombination_apply] using kill)
    (by simpa only [Fintype.linearCombination_apply] using ind)
  rw [Fintype.range_linearCombination, finrank_pi] at h
  exact h

/-- The dimension bound also applies after a common linear
projection of the constraints and nonzero rescaling at each point. -/
theorem projected_cost {L J W : Type*} [Fintype L] [Fintype J]
    [AddCommGroup W] [Module K W] (a : L -> U) (b : L -> V) (c : J -> L -> K)
    (kill : forall j, Finset.univ.sum (fun i => HSMul.hSMul (c j i) (a i)) = 0)
    (ind : LinearIndependent K (fun j =>
      Finset.univ.sum fun i => HSMul.hSMul (c j i) (b i)))
    (proj : LinearMap (RingHom.id K) U W) (z : L -> W) (w : L -> K)
    (nz : forall i, Not (w i = 0)) (same : forall i, proj (a i) = HSMul.hSMul (w i) (z i)) :
    finrank K (Submodule.span K (Set.range z)) + Fintype.card J <= Fintype.card L := by
  have van (j : J) :
      Finset.univ.sum (fun i => HSMul.hSMul (c j i * w i) (z i)) = 0 := by
    have h := congrArg proj (kill j)
    simp only [map_sum, map_smul, same, map_zero] at h
    simpa only [mul_smul] using h
  apply sample_cost z (fun i => HSMul.hSMul (Inv.inv (w i)) (b i))
    (fun j i => c j i * w i) van
  have inv (i : L) : w i * Inv.inv (w i) = 1 := by simp [nz i]
  simpa only [<- mul_smul, mul_assoc, inv, mul_one] using ind

/-- The output space when the constraints must cancel exactly. -/
noncomputable def recovered {L : Type*} [Fintype L] (K : Type*) [Field K]
    [Module K U] [Module K V] (a : L -> U) (b : L -> V) : Submodule K V :=
  ((Fintype.linearCombination K b).domRestrict (Fintype.linearCombination K a).ker).range

/-- Membership uses one coefficient list for both entries. -/
theorem mem_recovered {L : Type*} [Fintype L] (a : L -> U) (b : L -> V) (y : V) :
    Membership.mem (recovered K a b) y <->
      Membership.mem (Submodule.span K (Set.range fun i => (a i, b i))) (0, y) := by
  unfold recovered
  rw [LinearMap.range_domRestrict, Submodule.mem_map, Submodule.mem_span_range_iff_exists_fun]
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply,
    Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]

/-- For an independent list there is no missing dimension in the cost. -/
theorem exact_cost {L : Type*} [Fintype L] (a : L -> U) (b : L -> V)
    (ind : LinearIndependent K (fun i => (a i, b i))) :
    finrank K (Submodule.span K (Set.range a)) + finrank K (recovered K a b) =
      Fintype.card L := by
  have h : (Fintype.linearCombination K a).prod (Fintype.linearCombination K b) =
      Fintype.linearCombination K (fun i => (a i, b i)) := by
    apply LinearMap.ext
    intro c
    change (Fintype.linearCombination K a c, Fintype.linearCombination K b c) = _
    simp only [Fintype.linearCombination_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_fst, Prod.smul_snd, and_self]
  unfold recovered
  rw [<- Fintype.range_linearCombination, rank_account, h, Fintype.range_linearCombination]
  exact finrank_span_eq_card ind

variable [Module.Finite K U] [Module.Finite K V]

/-- A cofinite test on linear functionals suffices to recover all of
a target subspace using one list with distinct locations. -/
theorem recover_distinct (loc : I -> P) (a : I -> U) (b : I -> V) (target : Submodule K V)
    (test : forall (s : Finset P) (d : Module.Dual K (Prod U V)),
      (forall i, Not (Membership.mem s (loc i)) -> d (a i, b i) = 0) ->
      forall y, Membership.mem target y -> d (0, y) = 0) :
    exists n : Nat, exists g : Fin n -> I, Function.Injective (Function.comp loc g) /\
      target <= recovered K (Function.comp a g) (Function.comp b g) /\
      finrank K (Submodule.span K (Set.range (Function.comp a g))) +
        finrank K (recovered K (Function.comp a g) (Function.comp b g)) = n := by
  let t := Submodule.map (LinearMap.inr K U V) target
  have sep (s : Finset P) (d : Module.Dual K (Prod U V))
      (h : forall i, Not (Membership.mem s (loc i)) -> d (a i, b i) = 0)
      (x : Prod U V) (hx : Membership.mem t x) : d x = 0 := by
    refine (Submodule.mem_map.mp hx).elim fun y hy => ?_
    rw [<- hy.2]
    exact test s d h y hy.1
  refine (select loc (fun i => (a i, b i)) t sep).elim fun n hn => hn.elim fun g hg => ?_
  refine Exists.intro n (Exists.intro g (And.intro hg.1 (And.intro ?_ ?_)))
  next =>
    intro y hy
    rw [mem_recovered]
    exact hg.2.2 (Submodule.mem_map.mpr (Exists.intro y (And.intro hy rfl)))
  next =>
    exact (exact_cost _ _ hg.2.1).trans (Fintype.card_fin n)

end DistinctSamples
