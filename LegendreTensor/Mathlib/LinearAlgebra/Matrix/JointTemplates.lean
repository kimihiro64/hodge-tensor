/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.PolynomialTest.Rank
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# One determinant test for a simultaneous tuple of operators

The perturbations vanish on one subspace of bounded codimension.
There is a single direct sum and a single identification of the memory
space, common to the whole tuple. A product of determinants extracts
one point of the approximating set for all excluded eigenvalues at once.
-/

set_option autoImplicit false

open Module

namespace Matrix.Joint

noncomputable section

variable {F I J B : Type} [Field F] {d : J -> Nat} {m : Nat}

/-- A list of operator tuples. A type may occur any number of times. -/
abbrev Templates (F I : Type) [Field F] {J : Type} (d : J -> Nat) :=
  (j : J) -> I -> Module.End F (Fin (d j) -> F)

/-- A constraint on allowed copies. Taking this to be true admits every sum. -/
abbrev Selection (J : Type) := (n : Nat) -> (Fin n -> J) -> Prop

/-- Actual direct sums with a common identification and errors vanishing
on a subspace of codimension at most r. The subspace need not be invariant. -/
def approximant (T : Templates F I d) (r : Nat) (S : Selection J)
    (A : I -> Matrix (Fin m) (Fin m) F) : Prop :=
  Exists fun n : Nat => Exists fun b : Fin n -> J =>
    S n b /\
    Exists fun e : LinearEquiv (RingHom.id F) ((k : Fin n) -> Fin (d (b k)) -> F) (Fin m -> F) =>
      Exists fun H : Submodule F (Fin m -> F) =>
        m <= finrank F H + r /\
        forall i v, Membership.mem H (e v) ->
          (A i).mulVec (e v) = e (fun k => T (b k) i (v k))

/-- Affine Zariski closure tested on the coordinates of the whole tuple. -/
def inClosure (T : Templates F I d) (r : Nat) (S : Selection J)
    (U : I -> Matrix (Fin m) (Fin m) F) : Prop :=
  forall p : MvPolynomial (Prod I (Prod (Fin m) (Fin m))) F,
    (forall A : I -> Matrix (Fin m) (Fin m) F, approximant T r S A ->
      MvPolynomial.eval (fun u => A u.1 u.2.1 u.2.2) p = 0) ->
    MvPolynomial.eval (fun u => U u.1 u.2.1 u.2.2) p = 0

theorem inClosure_select {P : Type} {S : Selection J} {T : Templates F I d} {r : Nat}
    {U : I -> Matrix (Fin m) (Fin m) F} (h : inClosure T r S U) (f : P -> I) :
    inClosure (fun j i => T j (f i)) r S (fun i => U (f i)) := by
  intro p hp
  let a := fun z : Prod P (Prod (Fin m) (Fin m)) => (f z.1, z.2)
  have q := h (MvPolynomial.rename a p) (by
    intro A ha
    rw [MvPolynomial.eval_rename]
    refine hp (fun i => A (f i)) ?_
    refine Exists.elim ha fun n hn => Exists.elim hn fun b hb => ?_
    refine Exists.elim hb.2 fun e he => Exists.elim he fun H hh => ?_
    refine Exists.intro n (Exists.intro b (And.intro hb.1 ?_))
    exact Exists.intro e (Exists.intro H
      (And.intro hh.1 (fun i => hh.2 (f i))))
  )
  rw [MvPolynomial.eval_rename] at q
  exact q

/-- Dimension of the indicated ordinary eigenspace of one letter. -/
def multiplicity (T : Templates F I d) (j : J) (i : I) (z : F) : Nat :=
  finrank F ((T j i).eigenspace z)

private def detPoly (F : Type) [Field F] (m : Nat) {I : Type} (i : I) (z : F) :
    MvPolynomial (Prod I (Prod (Fin m) (Fin m))) F :=
  (Matrix.of fun a b : Fin m =>
    MvPolynomial.X (i, a, b) - MvPolynomial.C (z * (1 : Matrix (Fin m) (Fin m) F) a b)).det

private theorem eval_det (A : I -> Matrix (Fin m) (Fin m) F) (i : I) (z : F) :
    MvPolynomial.eval (fun u => A u.1 u.2.1 u.2.2) (detPoly F m i z) =
      (A i - HSMul.hSMul z (1 : Matrix (Fin m) (Fin m) F)).det := by
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [Matrix.map_apply]

variable [Finite I] [Finite B]

set_option maxHeartbeats 650000 in
-- A single product over the dependent set of excluded pairs is evaluated twice.
private theorem avoids {S : Selection J} (T : Templates F I d) (r : Nat)
    (c : B -> F) (inj : Function.Injective c) (w : I -> B)
    (h : inClosure T r S (fun i => HSMul.hSMul (c (w i)) (1 : Matrix (Fin m) (Fin m) F))) :
    Exists fun A : I -> Matrix (Fin m) (Fin m) F =>
      approximant T r S A /\ forall i b, Not (b = w i) ->
        Not ((A i - HSMul.hSMul (c b) (1 : Matrix (Fin m) (Fin m) F)).det = 0) := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite B
  let pairs := Finset.univ.filter (fun p : Prod I B => Not (p.2 = w p.1))
  let P := pairs.prod (fun p => detPoly F m p.1 (c p.2))
  have pick (A : I -> Matrix (Fin m) (Fin m) F) :
      Not (MvPolynomial.eval (fun u => A u.1 u.2.1 u.2.2) P = 0) <->
      forall i b, Not (b = w i) ->
        Not ((A i - HSMul.hSMul (c b) (1 : Matrix (Fin m) (Fin m) F)).det = 0) := by
    unfold P
    rw [map_prod]
    simp only [eval_det]
    constructor
    next =>
      intro hn i b hb
      exact Finset.prod_ne_zero_iff.mp hn (i,b) (Finset.mem_filter.mpr
        (And.intro (Finset.mem_univ _) hb))
    next =>
      intro hn
      exact Finset.prod_ne_zero_iff.mpr fun p hp => hn p.1 p.2 (Finset.mem_filter.mp hp).2
  by_contra no
  have z := h P (by
    intro A ha
    by_contra hn
    exact no (Exists.intro A (And.intro ha ((pick A).mp hn))))
  refine (pick (fun i => HSMul.hSMul (c (w i)) (1 : Matrix (Fin m) (Fin m) F))).mpr ?_ z
  intro i b hb
  rw [<- sub_smul, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => hb (inj e.symm)))

omit [Finite I] in
private theorem survives (T : Templates F I d) {r n : Nat} (A : I -> Matrix (Fin m) (Fin m) F)
    (b : Fin n -> J)
    (e : LinearEquiv (RingHom.id F) ((k : Fin n) -> Fin (d (b k)) -> F) (Fin m -> F))
    (H : Submodule F (Fin m -> F)) (hr : m <= finrank F H + r)
    (ok : forall i v, Membership.mem H (e v) ->
      (A i).mulVec (e v) = e (fun k => T (b k) i (v k)))
    (i : I) (z : F) (hs : Not ((A i - HSMul.hSMul z (1 : Matrix (Fin m) (Fin m) F)).det = 0)) :
    Finset.univ.sum (fun k => multiplicity T (b k) i z) <= r := by
  let E := fun k => (T (b k) i).eigenspace z
  let f : LinearMap (RingHom.id F) ((k : Fin n) -> E k) ((k : Fin n) -> Fin (d (b k)) -> F) :=
    { toFun := fun v k => (v k).val
      map_add' := by intro x y; rfl
      map_smul' := by intro x y; rfl }
  let g := H.mkQ.comp (e.toLinearMap.comp f)
  have inj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have mem : Membership.mem H (e (f v)) := (Submodule.Quotient.mk_eq_zero H).mp hv
    have act : (fun k => T (b k) i (f v k)) = HSMul.hSMul z (f v) := by
      funext k
      exact Module.End.mem_eigenspace_iff.mp (v k).property
    have eq : e (f v) = 0 := by
      apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hs))
      rw [Matrix.mulVec_zero, Matrix.sub_mulVec, ok i _ mem, act, map_smul,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    have eq' : f v = 0 := e.injective (eq.trans (map_zero e).symm)
    funext k
    exact Subtype.ext (congrFun eq' k)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h
  have q := H.finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at q
  exact h.trans (by omega)

/-- One selection of templates serves every wrong value simultaneously.
The conclusion counts copies, including all repetitions of each type. -/
theorem simultaneous {S : Selection J} (T : Templates F I d) (r : Nat)
    (c : B -> F) (inj : Function.Injective c) (w : I -> B)
    (h : inClosure T r S (fun i => HSMul.hSMul (c (w i)) (1 : Matrix (Fin m) (Fin m) F))) :
    Exists fun n : Nat => Exists fun b : Fin n -> J =>
      S n b /\ Finset.univ.sum (fun k => d (b k)) = m /\
      forall i y, Not (y = w i) ->
        Finset.univ.sum (fun k => multiplicity T (b k) i (c y)) <= r := by
  refine Exists.elim (avoids T r c inj w h) fun A ha => ?_
  refine Exists.elim ha.1 fun n hn => Exists.elim hn fun b hb => ?_
  refine Exists.elim hb.2 fun e he => Exists.elim he fun H hh => ?_
  refine Exists.intro n (Exists.intro b (And.intro hb.1 (And.intro ?_ ?_)))
  next =>
    have q := e.finrank_eq
    rw [Module.finrank_pi_fintype] at q
    simpa only [Module.finrank_pi, Fintype.card_fin] using q
  next =>
    intro i y hy
    exact survives T A b e H hh.1 hh.2 i (c y) (ha.2 i y hy)

end
end Matrix.Joint
