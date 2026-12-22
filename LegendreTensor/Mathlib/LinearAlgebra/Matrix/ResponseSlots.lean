/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FixedSupport

/-!
# Independent scalar responses inside a repeated block

One positive-dimensional type can carry several different response
words. Count the independent vectors inside the type before forming
the compatible product. The same argument applies on the dual.
-/

set_option autoImplicit false

open Module

namespace Matrix.Joint
noncomputable section

variable {F I X J : Type} [Field F] {m r : Nat} {d : J -> Nat}

/-- Project one word out of a finite set with products of affine
operators. These operators need not commute on the ambient space. -/
theorem joint_independent {V : Type} [AddCommGroup V] [Module F V]
    [Fintype X] (T : I -> Module.End F V) (w : X -> I -> F)
    (inj : Function.Injective w) (v : X -> V)
    (ne : forall x, Not (v x = 0)) (eig : forall x i, T i (v x) = HSMul.hSMul (w x i) (v x)) :
    LinearIndependent F v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g zero x
  have isolate (s : Finset X) : _root_.Exists fun B : Module.End F V =>
      B (v x) = v x /\ forall y, Membership.mem s y -> Not (y = x) -> B (v y) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact _root_.Exists.intro 1 (And.intro rfl (by simp))
    | @insert y s _ ih =>
      refine _root_.Exists.elim ih fun B hb => ?_
      by_cases same : y = x
      next =>
        refine _root_.Exists.intro B (And.intro hb.1 fun z hz nz => ?_)
        exact hb.2 z ((Finset.mem_insert.mp hz).resolve_left (fun e => nz (e.trans same))) nz
      next =>
        have diff : _root_.Exists fun i => Not (w x i = w y i) := by
          by_contra! eq
          exact same (inj (funext eq)).symm
        refine _root_.Exists.elim diff fun i e => ?_
        let a := w x i - w y i
        let L : Module.End F V := HSMul.hSMul (Inv.inv a)
          (T i - HSMul.hSMul (w y i) (1 : Module.End F V))
        have act (z : X) : L (v z) = HSMul.hSMul (Inv.inv a * (w z i - w y i)) (v z) := by
          unfold L
          rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            Module.End.one_apply, eig, <- sub_smul, smul_smul]
        refine _root_.Exists.intro (B.comp L) (And.intro ?_ fun z hz nz => ?_)
        next =>
          have pos : Not (a = 0) := sub_ne_zero.mpr e
          rw [LinearMap.comp_apply, act, show w x i - w y i = a from rfl, <- one_div,
            div_mul_cancel_of_imp (fun h => (pos h).elim),
            one_smul, hb.1]
        next =>
          rw [LinearMap.comp_apply, act, map_smul]
          rcases Finset.mem_insert.mp hz with h | h
          next => rw [h, sub_self, mul_zero, zero_smul]
          next => rw [hb.2 z h nz, smul_zero]
  refine _root_.Exists.elim (isolate Finset.univ) fun B hb => ?_
  have step := congrArg B zero
  rw [map_zero, map_sum, Finset.sum_eq_single x] at step
  next =>
    rw [map_smul, hb.1] at step
    exact (smul_eq_zero.mp step).resolve_right (ne x)
  next => exact fun b h diff => by rw [map_smul, hb.2 b h diff, smul_zero]
  next => simp

/-- A distinct slot for each observable word, even if different
words can use the same permitted type. -/
theorem joint_slots [Fintype X] (w : X -> I -> F) (inj : Function.Injective w)
    (V : J -> Type) [forall j, AddCommGroup (V j)] [forall j, Module F (V j)]
    [forall j, Module.Finite F (V j)] (dim : forall j, finrank F (V j) = d j)
    (T : forall j, I -> Module.End F (V j)) (S : X -> Selection J)
    (pick : forall x, _root_.Exists fun j => permits d m (S x) j /\
      _root_.Exists fun v : V j => Not (v = 0) /\
        forall i, T j i v = HSMul.hSMul (w x i) v) :
    _root_.Exists fun f : X -> Sigma (fun j => Fin (d j)) => Function.Injective f /\
      forall x, permits d m (S x) (f x).1 := by
  classical
  choose b data using pick
  let Y := fun j => {x : X // b x = j}
  have bound (j : J) : Fintype.card (Y j) <= d j := by
    have takeOne (x : Y j) : _root_.Exists fun v : V j => Not (v = 0) /\
        forall i, T j i v = HSMul.hSMul (w x.val i) v := by
      have e := (data x.val).2
      rw [x.property] at e
      exact e
    choose v hv using takeOne
    have lin := joint_independent (T j) (fun x : Y j => w x.val)
      (fun _ _ e => Subtype.ext (inj e)) v (fun x => (hv x).1) (fun x => (hv x).2)
    exact lin.fintype_card_le_finrank.trans_eq (dim j)
  let g (j : J) (x : Y j) := Fin.castLE (bound j) (Fintype.equivFin (Y j) x)
  let G : Sigma Y -> Sigma (fun j => Fin (d j)) := fun p => Sigma.mk p.1 (g p.1 p.2)
  have gi : Function.Injective G := by
    intro x y
    cases x with
    | mk i u =>
      cases y with
      | mk j v =>
        intro eq
        have e : i = j := congrArg Sigma.fst eq
        subst j
        have h : g i u = g i v := eq_of_heq (Sigma.mk.inj eq).2
        have same : u = v := (Fintype.equivFin (Y i)).injective
          (Fin.ext (congrArg (@Fin.val (d i)) h))
        rw [same]
  let emb : X -> Sigma Y := fun x => Sigma.mk (b x) (Subtype.mk x rfl)
  have ei : Function.Injective emb := fun _ _ e => congrArg (fun z : Sigma Y => z.2.val) e
  exact _root_.Exists.intro (fun x => G (emb x))
    (And.intro (gi.comp ei) fun x => (data x).1)

/-- Any actual approximation at the scalar target with even one
nonzero vector in its common agreement space retains a response. -/
theorem actual_response (T : Templates F I d) (S : Selection J) (w : I -> F) (hr : r < m)
    (h : approximant T r S (fun i => HSMul.hSMul (w i) (1 : Matrix (Fin m) (Fin m) F))) :
    _root_.Exists fun j => permits d m S j /\
      _root_.Exists fun v : Fin (d j) -> F => Not (v = 0) /\
        forall i, T j i v = HSMul.hSMul (w i) v := by
  refine _root_.Exists.elim h fun n hn => _root_.Exists.elim hn fun b hb =>
    _root_.Exists.elim hb.2 fun e he => _root_.Exists.elim he fun H hh => ?_
  have dim := e.finrank_eq
  rw [Module.finrank_pi_fintype] at dim
  simp only [Module.finrank_pi, Fintype.card_fin] at dim
  have pos : 0 < finrank F H := by have := hh.1; omega
  have nontriv : Nontrivial H := Module.finrank_pos_iff.mp pos
  refine _root_.Exists.elim (exists_ne (0 : H)) fun x hx => ?_
  let v := e.symm x.val
  have px : e v = x.val := e.apply_symm_apply _
  have someCopy : _root_.Exists fun k => Not (v k = 0) := by
    by_contra! all
    have z : v = 0 := funext all
    exact hx (Subtype.ext (px.symm.trans ((congrArg e z).trans (map_zero e))))
  refine _root_.Exists.elim someCopy fun k hk => _root_.Exists.intro (b k)
    (And.intro (_root_.Exists.intro n (_root_.Exists.intro b
      (And.intro hb.1 (And.intro dim (_root_.Exists.intro k rfl)))))
      (_root_.Exists.intro (v k) (And.intro hk ?_)))
  intro i
  have eq := hh.2 i v (by rw [px]; exact x.property)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, <- map_smul] at eq
  exact congrFun (e.injective eq.symm) k

/-- A target in the closure has at least one permitted nonempty type,
even when no simultaneous eigenvector survives. -/
theorem any_slot (T : Templates F I d) (S : Selection J) (hm : 0 < m)
    {U : I -> Matrix (Fin m) (Fin m) F} (h : inClosure T r S U) :
    _root_.Exists fun p : Sigma (fun j => Fin (d j)) => permits d m S p.1 := by
  have ex : _root_.Exists fun A : I -> Matrix (Fin m) (Fin m) F => approximant T r S A := by
    by_contra no
    have z := h 1 (fun A ha => (no (_root_.Exists.intro A ha)).elim)
    rw [map_one] at z
    exact one_ne_zero z
  refine _root_.Exists.elim ex fun A ha => _root_.Exists.elim ha fun n hn =>
    _root_.Exists.elim hn fun b hb => _root_.Exists.elim hb.2 fun e _ => ?_
  have dim := e.finrank_eq
  rw [Module.finrank_pi_fintype] at dim
  simp only [Module.finrank_pi, Fintype.card_fin] at dim
  have pos : _root_.Exists fun k => 0 < d (b k) := by
    by_contra! no
    have z := Finset.sum_eq_zero (s := Finset.univ) (fun k _ => Nat.eq_zero_of_le_zero (no k))
    exact hm.ne' (dim.symm.trans z)
  refine _root_.Exists.elim pos fun k hk => _root_.Exists.intro (Sigma.mk (b k) (Fin.mk 0 hk))
    (_root_.Exists.intro n (_root_.Exists.intro b
      (And.intro hb.1 (And.intro dim (_root_.Exists.intro k rfl)))))

end
end Matrix.Joint
