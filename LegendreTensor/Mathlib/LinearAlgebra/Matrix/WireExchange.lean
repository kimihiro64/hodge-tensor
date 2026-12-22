/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.WirePass

/-!
# Exact powers of exchange from corrected wire networks

Test the whole family before passing to a power. The points and
coefficients are common to every entry of the power. The number
of points is polynomial in the power for each fixed format.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F W : Type} [Field F] [Fintype W]

/-- A single linear combination works for every entry of the tensor
power. Each term uses the same permitted point at all positions. -/
def powerWitness (P : Matrix W W F -> Prop) (M : Matrix W W F) : Prop :=
  forall k : Nat, _root_.Exists fun J : Type => _root_.Exists fun f : Fintype J =>
    letI := f
    _root_.Exists fun A : J -> Matrix W W F => _root_.Exists fun c : J -> F =>
      Fintype.card J <= (k+1) ^ (Fintype.card W ^ 2) /\
      (forall j, P (A j)) /\
      forall u v : Fin k -> W,
        Finset.univ.prod (fun i => M (u i) (v i)) =
          Finset.univ.sum fun j => c j * Finset.univ.prod (fun i => A j (u i) (v i))

private def moments (k : Nat) (M : Matrix W W F)
    (e : Prod W W -> Fin (k+1)) : F :=
  Finset.univ.prod fun i => M i.1 i.2 ^ (e i).val

private theorem moment_word {k : Nat} (u v : Fin k -> W) :
    _root_.Exists fun e : Prod W W -> Fin (k+1) =>
      forall M : Matrix W W F, moments k M e = Finset.univ.prod fun i => M (u i) (v i) := by
  classical
  let a := fun i => (u i,v i)
  let count (j : Prod W W) := (Finset.univ.filter fun i => a i = j).card
  have small (j) : count j < k+1 := by
    have b := Finset.card_filter_le Finset.univ (fun i => a i = j)
    exact Nat.lt_succ_of_le (by simpa [count] using b)
  refine _root_.Exists.intro (fun j => Fin.mk (count j) (small j)) ?_
  intro M
  simpa only [Finset.prod_const, moments, count, a] using
    Finset.prod_fiberwise' Finset.univ a (fun j => M j.1 j.2)

private theorem moment_test (k : Nat)
    (f : LinearMap (RingHom.id F) ((Prod W W -> Fin (k+1)) -> F) F) :
    _root_.Exists fun p : MvPolynomial (Prod W W) F =>
      forall M : Matrix W W F, MvPolynomial.eval (fun i => M i.1 i.2) p = f (moments k M) := by
  classical
  let V := Prod W W -> Fin (k+1)
  let b : V -> V -> F := fun e => Pi.single e 1
  have expand (x : V -> F) : Finset.univ.sum (fun e => HSMul.hSMul (x e) (b e)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    next => simp [b]
    next =>
      intro i _ ne
      simp [b, Ne.symm ne]
    next => simp
  let p (e : V) : MvPolynomial (Prod W W) F :=
    (Finset.univ.prod fun j => MvPolynomial.X j ^ (e j).val) * MvPolynomial.C (f (b e))
  refine _root_.Exists.intro (Finset.univ.sum p) ?_
  intro M
  have key := congrArg f (expand (moments k M))
  rw [<- key]
  simp [p, moments, map_sum, map_smul]

set_option maxHeartbeats 800000 in
-- The interpolation uses a dependent basis of evaluations on the whole coordinate box.
/-- Polynomial closure suffices for exact interpolation at every power.
The coordinate box includes the constant monomial even at power zero. -/
theorem power_witness {P : Matrix W W F -> Prop} {M : Matrix W W F}
    (closed : forall p : MvPolynomial (Prod W W) F,
      (forall A, P A -> MvPolynomial.eval (fun i => A i.1 i.2) p = 0) ->
      MvPolynomial.eval (fun i => M i.1 i.2) p = 0) :
    powerWitness P M := by
  classical
  intro k
  let V := Prod W W -> Fin (k+1)
  let rows : Set (V -> F) := fun x => _root_.Exists fun A => P A /\ moments k A = x
  have mem : Membership.mem (Submodule.span F rows) (moments k M) := by
    by_contra outside
    refine _root_.Exists.elim (Submodule.exists_le_ker_of_notMem outside) fun f hf => ?_
    refine _root_.Exists.elim (moment_test k f) fun p hp => ?_
    apply hf.1
    rw [<- hp]
    apply closed
    intro A ha
    rw [hp]
    exact LinearMap.mem_ker.mp (hf.2 (Submodule.subset_span
      (show Membership.mem rows (moments k A) from _root_.Exists.intro A (And.intro ha rfl))))
  refine _root_.Exists.elim (exists_linearIndependent F rows) fun B hb => ?_
  let _ : Finite B := hb.2.2.finite
  let _ : Fintype B := Fintype.ofFinite B
  have sel (j : B) : _root_.Exists fun A => P A /\ moments k A = j.val := hb.1 j.property
  choose A ha using sel
  have sp : Membership.mem (Submodule.span F (Set.range fun j : B => j.val)) (moments k M) := by
    rw [Subtype.range_coe, hb.2.1]
    exact mem
  refine _root_.Exists.elim ((Submodule.mem_span_range_iff_exists_fun F).mp sp) fun c hc => ?_
  refine _root_.Exists.intro B (_root_.Exists.intro (inferInstance : Fintype B)
    (_root_.Exists.intro A (_root_.Exists.intro c (And.intro ?_ (And.intro
      (fun j => (ha j).1) ?_)))))
  next =>
    have bound := hb.2.2.fintype_card_le_finrank
    simpa only [V, Module.finrank_pi, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      sq] using bound
  next =>
    intro u v
    refine _root_.Exists.elim (moment_word (F := F) u v) fun e he => ?_
    have eq := congrFun hc.symm e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
    rw [<- he, eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [<- (ha j).2, he]

variable {I Y J : Type} [Fintype I] [DecidableEq I] {N : Nat} [NeZero N]
    [Fintype Y] [DecidableEq Y] {P : J -> Type}
    [forall j, Fintype (P j)] [forall j, DecidableEq (P j)]

/-- A point of the family. The product reuses one table three times.
A separate correction gathers all inputs and splits all outputs at
a single middle index. Its dimension can be zero. -/
def wireSum (I : Type) (N : Nat) (Y : Type) [Fintype I] [DecidableEq I] [NeZero N]
    [Fintype Y] [DecidableEq Y] (u budget s h r : Nat) :
    Matrix (Prod (I -> ZMod N) (Prod Y (I -> ZMod N)))
      (Prod (I -> ZMod N) (Prod Y (I -> ZMod N))) Complex -> Prop :=
  let X := I -> ZMod N
  let A := Prod Y X
  let a := Fintype.card A
  let b := Fintype.card X
  fun M =>
    _root_.Exists fun Z : Type => _root_.Exists fun f : Fintype Z =>
      letI := f
      let w := Fintype.card Z
      _root_.Exists fun L : Matrix A (Prod Z (Fin r)) Complex =>
      _root_.Exists fun U : Matrix (Prod Z (Fin r)) A Complex =>
      _root_.Exists fun G : X -> X -> Matrix Z Z Complex =>
      _root_.Exists fun d : Nat =>
      _root_.Exists fun H : Matrix (Prod X A) (Fin d) Complex =>
      _root_.Exists fun K : Matrix (Fin d) (Prod X A) Complex =>
        a <= r*w /\ w < (h+1)*s /\ h*(r*w) < (h+1)*a /\
        u*d <= budget * (a*b) /\ L * U = 1 /\
        M = wireProduct (wireStep L U G) + H * K

/-- The row count is fixed before interpolation, even before choosing
the tensor power. -/
def wireComparison (I : Type) (N : Nat) (Y : Type) [Fintype I] [DecidableEq I] [NeZero N]
    [Fintype Y] [DecidableEq Y] (u budget s : Nat) : Prop :=
  0 < s /\ forall h : Nat, 0 < h -> _root_.Exists fun r : Nat => 0 < r /\
    powerWitness (wireSum I N Y u budget s h r) (crossing (I -> ZMod N) Y)

set_option maxHeartbeats 1100000 in
-- The packed table and the two correction matrices have dependent index types.
private theorem wire_sum_of_pass
    {B : forall j, Matrix (Prod (I -> ZMod N) (P j)) (Prod (I -> ZMod N) (P j)) Complex}
    {D : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex}
    {u budget s h r : Nat}
    (limit : let a := Fintype.card (Prod Y (I -> ZMod N))
      forall w : Nat, r*w <= a + (r-1)*s -> w < (h+1)*s /\ h*(r*w) < (h+1)*a)
    (pass : packedPass P B r s D)
    (E : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex)
    (bound : u * E.rank <= budget * Fintype.card (Active (I -> ZMod N) Y)) :
    wireSum I N Y u budget s h r (regroup (D + E)) := by
  refine _root_.Exists.elim pass fun M hm => ?_
  refine _root_.Exists.elim hm.2.1 fun Z hz => _root_.Exists.elim hz fun f hL => ?_
  let _ : Fintype Z := f
  refine _root_.Exists.elim hL fun L hU => _root_.Exists.elim hU fun U hG => ?_
  refine _root_.Exists.elim hG fun G hg => ?_
  refine _root_.Exists.elim (regroup_error E) fun H hk => _root_.Exists.elim hk fun K he => ?_
  have price := limit _ hg.2.1
  refine _root_.Exists.intro Z (_root_.Exists.intro f (_root_.Exists.intro L
    (_root_.Exists.intro U (_root_.Exists.intro G (_root_.Exists.intro E.rank
      (_root_.Exists.intro H (_root_.Exists.intro K (And.intro hg.1
        (And.intro price.1 (And.intro price.2 (And.intro ?_ (And.intro hg.2.2.1 ?_))))))))))))
  next =>
    simpa only [Active, Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using bound
  next =>
    change regroup D + regroup E = _
    rw [hm.2.2, wireProduct_eq, he, wireStep_eq (regroup M) L U G hg.2.2.2]

set_option maxHeartbeats 1100000 in
-- The renamed polynomial has one variable for every pair of complete register states.
theorem wire_comparison [Fintype J]
    {B : forall j, Matrix (Prod (I -> ZMod N) (P j)) (Prod (I -> ZMod N) (P j)) Complex}
    {u budget s : Nat} (near : packedComparison P B u budget s Y) :
    wireComparison I N Y u budget s := by
  refine And.intro near.2.1 ?_
  intro h hh
  refine _root_.Exists.elim (near.2.2 h hh) fun r hr => ?_
  refine _root_.Exists.intro r (And.intro hr.1 (power_witness ?_))
  intro p hp
  let a := (Equiv.prodAssoc (I -> ZMod N) Y (I -> ZMod N)).symm
  let D := Prod (I -> ZMod N) (Prod Y (I -> ZMod N))
  let q := MvPolynomial.rename (fun i : Prod D D => (a i.1, a i.2)) p
  have ev (M : Matrix (Active (I -> ZMod N) Y) (Active (I -> ZMod N) Y) Complex) :
      MvPolynomial.eval (fun i => M i.1 i.2) q =
      MvPolynomial.eval (fun i => regroup M i.1 i.2) p := by
    unfold q
    rw [MvPolynomial.eval_rename]
    rfl
  have z := hr.2.2 q (by
    intro D hd E he
    rw [ev]
    exact hp _ (wire_sum_of_pass hr.2.1 hd E he))
  rw [ev, crossing_eq] at z
  exact z

end
end Matrix.Joint

namespace FiniteChannel.Dyadic.Plane
noncomputable section

open Matrix.Joint

variable {t : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The exact tensor powers of the exchange have a common finite expansion
in powers of corrected wire computations under the local template test. -/
def wirePrice (A : Fin (8 * t) -> ZMod (2 ^ t)) (budget : Nat) (K : Type)
    [Fintype K] [DecidableEq K] : Prop :=
  forall (J : Type) [Fintype J] (d : J -> Nat) (T : Templates Complex (Letter t K) d)
    (S : ZMod (2 ^ t) -> Selection J) (m r : Nat),
    0 < m -> t^10 * r <= m ->
    (forall z, inClosure T r (S z) (scalar m A z)) ->
    wireComparison (Prod K K) (2^t) (Cell t K -> Fin m)
      (t^10) budget ((Finset.univ.sum d) ^ Fintype.card (Cell t K))

theorem wire_price {a : Fin (8 * t) -> K} {A : Fin (8 * t) -> ZMod (2 ^ t)}
    {R : Letter t K -> ZMod (2 ^ t) -> Complex} {budget : Nat}
    (h : blockPrice a A R budget) : wirePrice A budget K := by
  intro J _ d T S m r hm hr hT
  exact wire_comparison (P := TupleSpace (C := Cell t K) d) (h J d T S m r hm hr hT)

end
end FiniteChannel.Dyadic.Plane
