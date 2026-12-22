/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FixedSupport
import Mathlib.LinearAlgebra.Lagrange

/-!
# Simultaneous polynomial degeneration on a moving grid

Identify a length m register with polynomials of degree less than m
by evaluation. Changing the nodes preserves every product with a
response of degree at most r on the same subspace of dimension m-r.
All nodes may then collide in the polynomial closure.
-/

set_option autoImplicit false

open Module Polynomial

namespace Matrix.Joint
noncomputable section

variable {F I : Type} [Field F] {m n r : Nat}

private def sample (a : Fin m -> F) (b : Fin n -> F) :
    LinearMap (RingHom.id F) (Fin m -> F) (Fin n -> F) where
  toFun x i := (Lagrange.interpolate Finset.univ a x).eval (b i)
  map_add' := by intro x y; funext i; simp only [map_add, eval_add, Pi.add_apply]
  map_smul' := by intro c x; funext i; simp

private theorem sample_eval {a : Fin m -> F} (ha : Function.Injective a)
    (b : Fin n -> F) (p : Polynomial F) (hp : p.degree < (m : WithBot Nat)) :
    sample a b (fun i => p.eval (a i)) = fun j => p.eval (b j) := by
  have q := Lagrange.eq_interpolate (s := Finset.univ) ha.injOn
    (by simpa using hp : p.degree < ((Finset.univ : Finset (Fin m)).card : WithBot Nat))
  funext j
  change Polynomial.eval _ (Lagrange.interpolate _ a _) = _
  rw [<- q]

private theorem sample_cancel {a b : Fin m -> F} (ha : Function.Injective a)
    (hb : Function.Injective b) (x : Fin m -> F) : sample b a (sample a b x) = x := by
  let p := Lagrange.interpolate Finset.univ a x
  have low : p.degree < (m : WithBot Nat) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) x ha.injOn
  change sample b a (fun i => p.eval (b i)) = x
  rw [sample_eval hb a p low]
  exact funext fun i => Lagrange.eval_interpolate_at_node x ha.injOn (Finset.mem_univ i)

private def move {a b : Fin m -> F} (ha : Function.Injective a) (hb : Function.Injective b) :
    LinearEquiv (RingHom.id F) (Fin m -> F) (Fin m -> F) :=
  { sample a b with
    invFun := sample b a
    left_inv := sample_cancel ha hb
    right_inv := sample_cancel hb ha }

/-- The type is fixed before the target parameter is chosen. -/
def gridBlock (a : Fin m -> F) (P : I -> Polynomial F) :
    Templates F I (fun _ : Unit => m) :=
  fun _ i =>
    { toFun := fun x k => (P i).eval (a k) * x k
      map_add' := by intro x y; funext j; simp [mul_add]
      map_smul' := by intro c x; funext j; simp [mul_left_comm] }

/-- The comparison uses just one copy of the template. -/
def oneGrid : Selection Unit := fun n _ => n = 1

set_option maxHeartbeats 1300000 in
-- One identification is used for every dependent matrix letter.
theorem grid_approx {a b : Fin m -> F} (ha : Function.Injective a) (hb : Function.Injective b)
    (P : I -> Polynomial F) (low : forall i, (P i).natDegree <= r) :
    approximant (gridBlock a P) r oneGrid
      (fun i => Matrix.diagonal (fun j => (P i).eval (b j))) := by
  let e := (LinearEquiv.piUnique F (fun _ : Fin 1 => Fin m -> F)).trans (move ha hb)
  let h : m - r <= m := Nat.sub_le _ _
  let c := fun j : Fin (m-r) => b (Fin.castLE h j)
  have hc : Function.Injective c := fun x y g =>
    Fin.ext (congrArg (@Fin.val m) (hb g))
  let L := sample c b
  have inj : Function.Injective L := by
    have left : Function.LeftInverse (fun y : Fin m -> F => fun k => y (Fin.castLE h k)) L := by
      intro x
      funext k
      exact Lagrange.eval_interpolate_at_node x hc.injOn (Finset.mem_univ k)
    exact left.injective
  refine _root_.Exists.intro 1 (_root_.Exists.intro (fun _ => ())
    (And.intro rfl (_root_.Exists.intro e (_root_.Exists.intro L.range (And.intro ?_ ?_)))))
  next =>
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_fin]
    omega
  next =>
    intro i v hv
    refine _root_.Exists.elim hv fun x eq => ?_
    let p := Lagrange.interpolate Finset.univ c x
    have hp : p.degree < ((m-r : Nat) : WithBot Nat) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := Finset.univ) x hc.injOn
    have hp' : p.degree < (m : WithBot Nat) := hp.trans_le (by exact_mod_cast h)
    have prod : (P i * p).degree < (m : WithBot Nat) := by
      by_cases z : p = 0
      next => simp [z]
      have k := (natDegree_lt_iff_degree_lt z).mpr hp
      refine degree_le_natDegree.trans_lt ?_
      have de := (natDegree_mul_le (p := P i) (q := p)).trans (Nat.add_le_add_right (low i) _)
      have small : (P i * p).natDegree < m := by omega
      exact_mod_cast small
    have vx : v default = fun j => p.eval (a j) := by
      apply (move ha hb).injective
      exact eq.symm.trans (sample_eval ha b p hp').symm
    have q : (gridBlock a P () i) (v default) = fun j => (P i * p).eval (a j) := by
      rw [vx]
      funext j
      rw [eval_mul]
      rfl
    change Matrix.mulVec _ (e v) = sample a b ((gridBlock a P () i) (v default))
    rw [q, sample_eval ha b _ prod, <- eq]
    funext j
    change Matrix.mulVec (Matrix.diagonal _) (fun k => p.eval (b k)) j = _
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private theorem eval_substitute {B : Type} (p : MvPolynomial B F) (u : B -> Polynomial F) :
    _root_.Exists fun q : Polynomial F => forall z,
      q.eval z = MvPolynomial.eval (fun b => (u b).eval z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact _root_.Exists.intro (Polynomial.C a) (fun x => by simp)
  | add p q hp hq =>
    refine _root_.Exists.elim hp fun f hf => _root_.Exists.elim hq fun g hg =>
      _root_.Exists.intro (f + g) fun x => ?_
    rw [eval_add, hf, hg, map_add]
  | mul_X p j hp =>
    refine _root_.Exists.elim hp fun f hf => _root_.Exists.intro (f * u j) fun x => ?_
    rw [eval_mul, hf, map_mul, MvPolynomial.eval_X]

set_option maxHeartbeats 1000000 in
-- Test all coordinates in the same one-parameter family.
theorem grid_closure [Infinite F] {a : Fin m -> F} (ha : Function.Injective a)
    (P : I -> Polynomial F) (low : forall i, (P i).natDegree <= r) (x : F) :
    inClosure (gridBlock a P) r oneGrid
      (fun i => HSMul.hSMul ((P i).eval x) (1 : Matrix (Fin m) (Fin m) F)) := by
  intro p vanish
  let b := fun z j => x + z * a j
  let A := fun z i => Matrix.diagonal (fun j => (P i).eval (b z j))
  let u := fun j : Prod I (Prod (Fin m) (Fin m)) =>
    if j.2.1 = j.2.2 then
      (P j.1).comp (Polynomial.C x + Polynomial.X * Polynomial.C (a j.2.1)) else 0
  have ev (z : F) : (fun j => (u j).eval z) = fun j => A z j.1 j.2.1 j.2.2 := by
    funext j
    simp only [u, A, Matrix.diagonal_apply]
    split
    next => rw [eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C]
    next => rw [eval_zero]
  refine _root_.Exists.elim (eval_substitute p u) fun q hq => ?_
  have zq : q = 0 := by
    apply q.eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (0 : F)).infinite_compl.mono ?_
    intro z hz
    have ne : Not (z = 0) := hz
    change q.eval z = 0
    rw [hq, ev]
    have inj : Function.Injective (b z) :=
      fun j k e => ha (sub_eq_zero.mp ((mul_eq_zero.mp
        (show z * (a j - a k) = 0 by rw [mul_sub, add_left_cancel e, sub_self])).resolve_left ne))
    exact vanish (A z) (grid_approx ha inj P low)
  have val := hq 0
  rw [ev, zq, eval_zero] at val
  simpa only [A, b, zero_mul, add_zero, Matrix.smul_one_eq_diagonal] using val.symm

/-- A coordinate off the target on the entire reference grid
prevents even a nonzero simultaneous quotient at that target. -/
theorem grid_no_quotient (a : Fin m -> F) (P : I -> Polynomial F) (w : I -> F)
    (i : I) (miss : forall j, Not ((P i).eval (a j) = w i))
    (f : Module.Dual F (Fin m -> F))
    (read : forall l v, f (gridBlock a P () l v) = w l * f v) : f = 0 := by
  apply LinearMap.ext
  intro v
  let u := fun j => v j / ((P i).eval (a j) - w i)
  have eq : gridBlock a P () i u - HSMul.hSMul (w i) u = v := by
    funext j
    change (P i).eval (a j) * u j - w i * u j = v j
    rw [<- sub_mul, mul_comm]
    exact div_mul_cancel_of_imp (fun h => ((sub_ne_zero.mpr (miss j)) h).elim)
  rw [<- eq, map_sub, read, map_smul, smul_eq_mul, sub_self]
  rfl

/-- Bound the number of distinct words one polynomial tuple can reach
in a product of finite alphabets. Each coordinate may have its own alphabet. -/
theorem curve_capacity {Y B : Type} [Fintype Y] [Fintype B]
    (w : Y -> I -> F) (inj : Function.Injective w)
    (alphabet : I -> B -> F) (hits : forall y i, _root_.Exists fun b => w y i = alphabet i b)
    (x : Y -> F) (P : I -> Polynomial F) (low : forall i, (P i).natDegree <= r)
    (atPoint : forall y i, (P i).eval (x y) = w y i) :
    Fintype.card Y <= max 1 (Fintype.card B * r) := by
  classical
  by_contra! big
  have xi : Function.Injective x := by
    intro y z e
    apply inj
    funext i
    rw [<- atPoint, <- atPoint, e]
  have constant (i : I) : _root_.Exists fun b => P i = Polynomial.C (alphabet i b) := by
    let Q := fun b => P i - Polynomial.C (alphabet i b)
    have bound : (Finset.univ.prod Q).natDegree <= Fintype.card B * r := by
      apply (Polynomial.natDegree_prod_le _ _).trans
      have one (b) : (Q b).natDegree <= r := by
        apply (Polynomial.natDegree_sub_le _ _).trans
        exact max_le (low i) (by simp)
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun b _ => one b)
    have deg : (Finset.univ.prod Q).degree < ((Finset.univ : Finset Y).card : WithBot Nat) := by
      apply degree_le_natDegree.trans_lt
      rw [Finset.card_univ]
      exact_mod_cast lt_of_le_of_lt bound (lt_of_le_of_lt (le_max_right _ _) big)
    have z : Finset.univ.prod Q = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero _ xi.injOn deg ?_
      intro y _
      rw [eval_prod]
      refine _root_.Exists.elim (hits y i) fun b hb => Finset.prod_eq_zero (Finset.mem_univ b) ?_
      rw [eval_sub, atPoint, hb, eval_C, sub_self]
    refine _root_.Exists.elim (Finset.prod_eq_zero_iff.mp z) fun b hb =>
      _root_.Exists.intro b (sub_eq_zero.mp hb.2)
  have subs : Subsingleton Y := by
    constructor
    intro y z
    apply inj
    funext i
    refine _root_.Exists.elim (constant i) fun b hb => ?_
    rw [<- atPoint, <- atPoint, hb, eval_C, eval_C]
  have atMost := Fintype.card_le_of_injective (fun _ : Y => ())
    (fun _ _ _ => Subsingleton.elim _ _)
  exact (lt_of_le_of_lt (le_max_left _ _) big).not_ge (by simpa using atMost)

/-- Use the coordinate which is one at all targets to exclude
the reference nodes. The added nodal polynomial vanishes at every
target and accounts for one extra degree. -/
theorem excluded_grid {Y : Type} [Fintype Y] [Nonempty Y] (x : Y -> F)
    (a : Fin m -> F) (xi : Function.Injective x) (away : forall j y, Not (a j = x y))
    (w : Y -> I -> F) (i : I) (unit : forall y, w y i = 1) :
    _root_.Exists fun P : I -> Polynomial F =>
      (forall l, (P l).natDegree <= Fintype.card Y) /\
      (forall y l, (P l).eval (x y) = w y l) /\
      forall j, Not ((P i).eval (a j) = 1) := by
  classical
  let D := Lagrange.nodal Finset.univ x
  let p := fun l => Lagrange.interpolate Finset.univ x (fun y => w y l)
  refine _root_.Exists.intro (fun l => p l + D) (And.intro ?_ (And.intro ?_ ?_))
  next =>
    intro l
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    next =>
      have deg : (p l).degree < (Fintype.card Y : WithBot Nat) := by
        simpa only [Finset.card_univ] using
          Lagrange.degree_interpolate_lt (s := Finset.univ) (fun y => w y l) xi.injOn
      by_cases z : p l = 0
      next => simp [z]
      next => exact ((natDegree_lt_iff_degree_lt z).mpr deg).le
    next => simp [D, Lagrange.natDegree_nodal]
  next =>
    intro y l
    unfold D p
    rw [eval_add, Lagrange.eval_interpolate_at_node _ xi.injOn (Finset.mem_univ y),
      Lagrange.eval_nodal_at_node (Finset.mem_univ y), add_zero]
  next =>
    intro j eq
    have one : p i = 1 := by
      have e : (fun y => w y i) = 1 := funext unit
      unfold p
      rw [e]
      exact Lagrange.interpolate_one xi.injOn Finset.univ_nonempty
    rw [eval_add, one, eval_one] at eq
    have z : D.eval (a j) = 0 := add_left_cancel (eq.trans (add_zero _).symm)
    exact Lagrange.eval_nodal_not_at_node (s := Finset.univ) (v := x)
      (fun y _ => away j y) z

/-- A sum of polynomial blocks may distribute its degree budget
arbitrarily between copies. Charge only the total budget. -/
def curveCover {Y J : Type} (w : Y -> I -> F) (S : Y -> Selection J)
    (d : J -> Nat) (m r : Nat) : Prop :=
  _root_.Exists fun P : J -> I -> Polynomial F =>
  _root_.Exists fun h : J -> Nat =>
    (forall j i, (P j i).natDegree <= h j) /\
    forall y, _root_.Exists fun n : Nat => _root_.Exists fun b : Fin n -> J =>
      S y n b /\ (Finset.univ.sum fun k => d (b k)) = m /\
      (Finset.univ.sum fun k => h (b k)) <= r /\
      forall k, _root_.Exists fun x => forall i, (P (b k) i).eval x = w y i

/-- Count distinct inputs using a block whose capacity fits its
dimension. Both the degree and dimension include all repetitions. -/
theorem curve_slots {Y B J : Type} [Fintype Y] [Fintype B]
    (w : Y -> I -> F) (inj : Function.Injective w)
    (alphabet : I -> B -> F) (hits : forall y i, _root_.Exists fun b => w y i = alphabet i b)
    (S : Y -> Selection J) (d : J -> Nat) (hm : 0 < m) (hr : Fintype.card B * r <= m)
    (cover : curveCover w S d m r) :
    _root_.Exists fun f : Y -> Sigma (fun j => Fin (d j)) => Function.Injective f /\
      forall x, permits d m (S x) (f x).1 := by
  classical
  refine _root_.Exists.elim cover fun P hp => _root_.Exists.elim hp fun h data => ?_
  have pick (y : Y) : _root_.Exists fun j => permits d m (S y) j /\
      max 1 (Fintype.card B * h j) <= d j /\
      _root_.Exists fun x => forall i, (P j i).eval x = w y i := by
    refine _root_.Exists.elim (data.2 y) fun l hl => _root_.Exists.elim hl fun b hb => ?_
    let big (k : Fin l) := Fintype.card B * h (b k)
    have total : Finset.univ.sum big <= Finset.univ.sum (fun k => d (b k)) := by
      unfold big
      rw [<- Finset.mul_sum, hb.2.1]
      exact (Nat.mul_le_mul_left _ hb.2.2.1).trans hr
    have someIndex : _root_.Exists fun k => max 1 (big k) <= d (b k) := by
      by_contra! no
      have positive : _root_.Exists fun k => 0 < d (b k) := by
        by_contra! nz
        have z := Finset.sum_eq_zero (s := Finset.univ)
          (fun k _ => Nat.eq_zero_of_le_zero (nz k))
        exact hm.ne' (hb.2.1.symm.trans z)
      refine _root_.Exists.elim positive fun k hk => total.not_gt ?_
      refine Finset.sum_lt_sum (fun j _ => ?_)
        (_root_.Exists.intro k (And.intro (Finset.mem_univ k) ?_))
      next => have := no j; unfold big at *; omega
      next => have := no k; unfold big at *; omega
    refine _root_.Exists.elim someIndex fun k hk => _root_.Exists.intro (b k)
      (And.intro (_root_.Exists.intro l (_root_.Exists.intro b (And.intro hb.1
        (And.intro hb.2.1 (_root_.Exists.intro k rfl))))) (And.intro hk (hb.2.2.2 k)))
  choose b hb using pick
  let Fiber := fun j => {y : Y // b y = j}
  have bound (j : J) : Fintype.card (Fiber j) <= d j := by
    by_cases empty : IsEmpty (Fiber j)
    next => simp
    next =>
      have elem := not_isEmpty_iff.mp empty
      let a := Classical.choice elem
      have cap := (hb a.val).2.1
      rw [a.property] at cap
      have nodes (y : Fiber j) : _root_.Exists fun x => forall i, (P j i).eval x = w y.val i := by
        have e := (hb y.val).2.2
        rw [y.property] at e
        exact e
      choose x eq using nodes
      exact (curve_capacity (fun y : Fiber j => w y.val) (fun _ _ e => Subtype.ext (inj e))
        alphabet (fun y => hits y.val) x (P j) (data.1 j) eq).trans cap
  let g (j : J) (x : Fiber j) := Fin.castLE (bound j) (Fintype.equivFin (Fiber j) x)
  let G : Sigma Fiber -> Sigma (fun j => Fin (d j)) := fun p => Sigma.mk p.1 (g p.1 p.2)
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
        have same : u = v := (Fintype.equivFin (Fiber i)).injective
          (Fin.ext (congrArg (@Fin.val (d i)) h))
        rw [same]
  let emb : Y -> Sigma Fiber := fun x => Sigma.mk (b x) (Subtype.mk x rfl)
  have ei : Function.Injective emb := fun _ _ e => congrArg (fun z : Sigma Fiber => z.2.val) e
  exact _root_.Exists.intro (fun x => G (emb x))
    (And.intro (gi.comp ei) fun x => (hb x).1)

end
end Matrix.Joint
