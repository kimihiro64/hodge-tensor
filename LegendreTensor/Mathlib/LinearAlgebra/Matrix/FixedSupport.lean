/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.CompatibleBlocks
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TemplateDimension
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Picking one support before counting compatible tuples

A polynomial separating the target from each possible support would
give a single obstruction by multiplication. At zero rank allowance
the selected types also distinguish all distinct scalar tuples.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

open Module

variable {F I J X : Type} [Field F] {d : J -> Nat} {m r : Nat}

open Classical in
/-- Keep the full list of copies, with its set of distinct types fixed. -/
def fixed (S : Selection J) (u : Finset J) : Selection J :=
  fun n b => S n b /\ Finset.univ.image b = u

/-- Even when the list length is unbounded, a single set of types
suffices simultaneously for every polynomial test on the whole tuple. -/
theorem fixed_closure [Fintype J] {T : Templates F I d} {S : Selection J}
    {U : I -> Matrix (Fin m) (Fin m) F} (h : inClosure T r S U) :
    _root_.Exists fun u : Finset J => inClosure T r (fixed S u) U := by
  classical
  by_contra no
  have miss (u : Finset J) : Not (inClosure T r (fixed S u) U) :=
    fun e => no (_root_.Exists.intro u e)
  unfold inClosure at miss
  choose p hp using fun u => not_forall.mp (miss u)
  have bad := h (Finset.univ.prod p) (by
    intro A ha
    refine _root_.Exists.elim ha fun n hn => _root_.Exists.elim hn fun b hb => ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (Finset.univ.image b)) ?_
    exact (not_imp.mp (hp _)).1 A (_root_.Exists.intro n
      (_root_.Exists.intro b (And.intro (And.intro hb.1 rfl) hb.2))))
  rw [map_prod] at bad
  exact Finset.prod_ne_zero_iff.mpr (fun u _ => (not_imp.mp (hp u)).2) bad

/-- The set is realized by an allowed sum of the actual memory size.
Each of its members is paid at most once in the sum on the left. -/
theorem fixed_cost {T : Templates F I d} {S : Selection J} {u : Finset J}
    {U : I -> Matrix (Fin m) (Fin m) F} (h : inClosure T r (fixed S u) U) :
    u.sum d <= m /\ forall j, permits d m (fixed S u) j <-> Membership.mem u j := by
  classical
  have ex : _root_.Exists fun A : I -> Matrix (Fin m) (Fin m) F =>
      approximant T r (fixed S u) A := by
    by_contra no
    have bad := h 1 (fun A e => (no (_root_.Exists.intro A e)).elim)
    rw [map_one] at bad
    exact one_ne_zero bad
  refine _root_.Exists.elim ex fun A ha => _root_.Exists.elim ha fun n hn =>
    _root_.Exists.elim hn fun b hb => ?_
  have dim : (Finset.univ.sum fun k => d (b k)) = m := by
    refine _root_.Exists.elim hb.2 fun e _ => ?_
    have v := e.finrank_eq
    rw [Module.finrank_pi_fintype] at v
    simpa only [Module.finrank_pi, Fintype.card_fin] using v
  refine And.intro ?_ fun j => Iff.intro ?_ ?_
  next =>
    rw [<- hb.1.2, <- dim]
    exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  next =>
    intro q
    refine _root_.Exists.elim q fun l hl => _root_.Exists.elim hl fun c hc =>
      _root_.Exists.elim hc.2.2 fun i hi => ?_
    rw [<- hc.1.2]
    exact Finset.mem_image.mpr (_root_.Exists.intro i (And.intro (Finset.mem_univ _) hi))
  next =>
    intro hj
    rw [<- hb.1.2] at hj
    refine _root_.Exists.elim (Finset.mem_image.mp hj) fun i hi => ?_
    exact _root_.Exists.intro n (_root_.Exists.intro b
      (And.intro hb.1 (And.intro dim (_root_.Exists.intro i hi.2))))

set_option maxHeartbeats 1200000 in
-- Compare the two dependent function spaces in the one-block equivalence.
/-- Every scalar tuple is an exact one-dimensional block with its own label. -/
theorem unit_closure (w : J -> I -> F) (j : J) :
    inClosure (d := fun _ : J => 1) (fun k i => HSMul.hSMul (w k i) (1 : Module.End F (Fin 1 -> F)))
      0 (fun _ b => forall k, b k = j)
      (fun i => HSMul.hSMul (w j i) (1 : Matrix (Fin 1) (Fin 1) F)) := by
  intro p vanish
  refine vanish (fun i => HSMul.hSMul (w j i) (1 : Matrix (Fin 1) (Fin 1) F)) ?_
  let e : LinearEquiv (RingHom.id F) (Fin 1 -> Fin 1 -> F) (Fin 1 -> F) :=
    { toFun := fun v => v 0
      invFun := fun v _ => v
      left_inv := by intro v; funext i; rw [Subsingleton.elim i (0 : Fin 1)]
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine _root_.Exists.intro 1 (_root_.Exists.intro (fun _ => j)
    (And.intro (fun _ => rfl) (_root_.Exists.intro e
      (_root_.Exists.intro (Top.top : Submodule F (Fin 1 -> F)) (And.intro ?_ ?_)))))
  next => simp
  next =>
    intro i v _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

/-- Exact closure separates the labels by permitted types even if a type
is allowed for many different inputs. No diagonalizability is assumed. -/
theorem exact_types [IsAlgClosed F] [Fintype J] [Fintype I]
    (w : X -> I -> F) (inj : Function.Injective w)
    (T : Templates F I d) (S : X -> Selection J) (hm : 0 < m)
    (h : forall x, inClosure T 0 (S x) (fun i =>
      HSMul.hSMul (w x i) (1 : Matrix (Fin m) (Fin m) F))) :
    _root_.Exists fun f : X -> J => Function.Injective f /\
      forall x, 0 < d (f x) /\ permits d m (S x) (f x) := by
  classical
  have ev (j : J) (i : I) : _root_.Exists fun z : F =>
      0 < d j -> 0 < multiplicity T j i z := by
    by_cases pos : 0 < d j
    next =>
      have space : Nontrivial (Fin (d j) -> F) := by
        apply (Module.finrank_pos_iff (R := F)).mp
        simpa only [Module.finrank_pi, Fintype.card_fin] using pos
      refine _root_.Exists.elim ((T j i).exists_eigenvalue) fun z hz => _root_.Exists.intro z ?_
      exact fun _ => Module.finrank_pos_iff.mpr
        (Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hz))
    next => exact _root_.Exists.intro 0 (fun hpos => False.elim (pos hpos))
  choose z hz using ev
  have pick (x : X) : _root_.Exists fun j : J =>
      z j = w x /\ 0 < d j /\ permits d m (S x) j := by
    let pool : Sum I (Prod J I) -> F := Sum.elim (w x) (fun p => z p.1 p.2)
    let B := Set.range pool
    let fin : Fintype B := (Set.finite_range pool).fintype
    let a : I -> B := fun i => Subtype.mk (w x i) (_root_.Exists.intro (Sum.inl i) rfl)
    have one := simultaneous T 0 (fun y : B => y.val) Subtype.val_injective a (h x)
    refine _root_.Exists.elim one fun n hn => _root_.Exists.elim hn fun b hb => ?_
    have somePos : _root_.Exists fun k => 0 < d (b k) := by
      by_contra! all
      have zero := Finset.sum_eq_zero (s := Finset.univ)
        (fun k _ => Nat.eq_zero_of_le_zero (all k))
      exact hm.ne' (hb.2.1.symm.trans zero)
    refine _root_.Exists.elim somePos fun k pk => _root_.Exists.intro (b k)
      (And.intro ?_ (And.intro pk (_root_.Exists.intro n (_root_.Exists.intro b
        (And.intro hb.1 (And.intro hb.2.1 (_root_.Exists.intro k rfl)))))))
    funext i
    by_contra wrong
    let y : B := Subtype.mk (z (b k) i) (_root_.Exists.intro (Sum.inr (b k,i)) rfl)
    have ne : Not (y = a i) := fun e => wrong (congrArg Subtype.val e)
    have bound := hb.2.2 i y ne
    have small := Finset.single_le_sum (f := fun u => multiplicity T (b u) i y.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    exact (hz (b k) i pk).not_ge (small.trans bound)
  choose f hf using pick
  refine _root_.Exists.intro f (And.intro ?_ fun x => (hf x).2)
  exact fun x y e => inj ((hf x).1.symm.trans ((congrArg z e).trans (hf y).1))

end
end Matrix.Joint
