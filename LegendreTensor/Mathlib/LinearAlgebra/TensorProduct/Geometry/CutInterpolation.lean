/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.WordPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedProduct

/-!
# Simultaneous upper prices between two cuts

Use the same two output sites separated by both cuts. Restrict to a
matrix on these sites. Its rank is controlled by both cuts and is
subadditive across mixed sums. This allows one common spectral point
to meet weighted geometric upper bounds on an arbitrary family.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {F : Type w} [Fintype S] [Field F]

variable {J : Type v} [Fintype J]

open Classical in
private def coord (l r : S) (z i j : J) (s : S) : J :=
  if s = l then i else if s = r then j else z

private def sample (l r : S) (z : J) (T : Tensor F (fun _ : S => J)) : Matrix J J F :=
  Matrix.of fun i j => T (coord l r z i j)

open Classical in
private theorem sample_le (l r : S) (z : J) (T : Tensor F (fun _ : S => J))
    (p : S -> Prop) (hl : p l) (hr : Not (p r)) :
    (sample l r z T).rank <= (flatten p T).rank := by
  let a (i : J) : Side p (fun _ => J) := fun s => coord l r z i z s.val
  let b (j : J) : Side (fun s => Not (p s)) (fun _ => J) := fun s => coord l r z z j s.val
  have eq : sample l r z T = (flatten p T).submatrix a b := by
    apply Matrix.ext
    intro i j
    have left : a i = fun s : Subtype p => coord l r z i j s.val := by
      funext s
      have ne : Not (s.val = r) := fun h => hr (by rw [<- h]; exact s.property)
      simp [a, coord, ne]
    have right : b j = fun s : Subtype (fun s => Not (p s)) => coord l r z i j s.val := by
      funext s
      have ne : Not (s.val = l) := fun h => s.property (by rw [h]; exact hl)
      simp [b, coord, ne]
    rw [Matrix.submatrix_apply, left, right, flatten_split]
    rfl
  rw [eq]
  exact Matrix.rank_submatrix_le _ _ _

private theorem sample_add (M N : Matrix J J F) : (M+N).rank <= M.rank + N.rank := by
  classical
  have fact : Matrix.FactorsThrough (M+N) (Matrix.fromBlocks M 0 0 N) := by
    refine Exists.intro (Matrix.fromCols 1 1) (Exists.intro (Matrix.fromRows 1 1) ?_)
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.one_mul,
      Matrix.one_mul, add_zero, zero_add, Matrix.fromCols_mul_fromRows,
      Matrix.mul_one, Matrix.mul_one]
  exact fact.rank_le.trans_eq (Matrix.rank_fromBlocks_zero_zero M N)

namespace Classes

private def Seen (l r : S) (a : Classes.{u, v, w} S F) (x : Real) : Prop :=
  forall (J : Type v) [Fintype J] (z : J) (T : Tensor F (fun _ : S => J)),
    ofTensor T <= a -> ((sample l r z T).rank : Real) <= x

private theorem seen_cut (l r : S) (p : S -> Prop) (hl : p l) (hr : Not (p r))
    (a : Classes.{u, v, w} S F) : Seen l r a (cutRank p a : Real) := by
  intro J _ z T t
  exact Nat.cast_le.mpr ((sample_le l r z T p hl hr).trans (cutRank_mono p t))

private theorem seen_reverse {l r : S} {a : Classes.{u, v, w} S F} {w : Real}
    (ne : Not (r = l)) (h : Seen r l a w) : Seen l r a w := by
  intro J _ z T le
  have eq : (sample l r z T).transpose = sample r l z T := by
    apply Matrix.ext
    intro i j
    rw [Matrix.transpose_apply, sample, sample, Matrix.of_apply, Matrix.of_apply]
    apply congrArg T
    funext s
    by_cases e : s = r
    case pos =>
      subst s
      simp [coord, ne]
    case neg => simp [coord, e]
  rw [<- Matrix.rank_transpose, eq]
  exact h J z T le

private theorem seen_add {l r : S} (a b : Classes.{u, v, w} S F) {x y : Real}
    (ha : Seen l r a x) (hb : Seen l r b y) : Seen l r (a+b) (x+y) := by
  revert ha hb
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B ha hb J _ z T ex
  change Restricts T (direct A.coeff B.coeff) at ex
  let f := ex.choose
  let U := act (fun s j k => f s j (Sum.inl k)) A.coeff
  let V := act (fun s j k => f s j (Sum.inr k)) B.coeff
  have h : U + V = T := (actDirect f A.coeff B.coeff).symm.trans ex.choose_spec
  have h1 := ha J z U (Exists.intro (fun s j k => f s j (Sum.inl k)) rfl)
  have h2 := hb J z V (Exists.intro (fun s j k => f s j (Sum.inr k)) rfl)
  rw [<- h]
  apply le_trans _ (add_le_add h1 h2)
  rw [<- Nat.cast_add]
  exact Nat.cast_le.mpr (sample_add _ _)

private theorem seen_nat {l r : S} (ne : Not (r = l)) (n : Nat) {x : Real}
    (hx : 0 <= x) (s : Seen l r (n : Classes.{u, v, w} S F) x) : (n : Real) <= x := by
  classical
  by_cases h : n = 0
  case pos => rwa [h, Nat.cast_zero]
  case neg =>
    let K := ULift.{v} (Fin n)
    let z : K := ULift.up (Fin.mk 0 (Nat.pos_of_ne_zero h))
    let e (s : S) (k : K) := coord l r z k k s
    let U := push e (diagonal S F K)
    have t : ofTensor U <= (n : Classes.{u, v, w} S F) := by
      have eq := labelCard S F K
      rw [show Fintype.card K = n by simp [K]] at eq
      rw [<- eq]
      exact Exists.intro (send F e) rfl
    have eq : sample l r z U = 1 := by
      apply Matrix.ext
      intro i j
      rw [Matrix.one_apply, sample, Matrix.of_apply]
      unfold U
      rw [pushDiagonal, Finset.sum_eq_single i (fun k _ hk => by
        apply ite_eq_right
        intro he
        exact hk (by simpa [e, coord] using congrFun he l)) (by simp)]
      have test : (fun s => e s i) = coord l r z i j <-> i = j := by
        constructor
        case mp =>
          intro he
          simpa [e, coord, ne] using congrFun he r
        case mpr =>
          intro he
          subst j
          rfl
      simp only [test]
    have res := s K z U t
    rwa [eq, Matrix.rank_one, show Fintype.card K = n by simp [K]] at res

private theorem pow_le_pow_left {a b : Real} (ha : 0 <= a) (h : a <= b) (m : Nat) :
    a^m <= b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih h ha (pow_nonneg (ha.trans h) _)

private theorem price_side {x y z : Real} {m n : Nat} (pos : 0 < m + n)
    (hz : 0 <= z) (h : x^m * y^n <= z^(m + n)) : Or (x <= z) (y <= z) := by
  by_cases l : x <= z
  case pos => exact Or.inl l
  case neg =>
    apply Or.inr
    apply le_of_not_gt
    intro r
    let u := min x y
    have lt : z < u := lt_min (lt_of_not_ge l) r
    have hu := hz.trans_lt lt
    have up (k : Nat) : 0 < k -> z ^ k < u ^ k := by
      cases k
      case zero => exact fun e => (Nat.lt_irrefl 0 e).elim
      case succ k =>
        intro _
        rw [pow_succ, pow_succ]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left hz lt.le k) hz).trans_lt
          (mul_lt_mul_of_pos_left lt (pow_pos hu k))
    have low := up _ pos
    rw [pow_add u] at low
    exact low.not_ge ((mul_le_mul (pow_le_pow_left hu.le (min_le_left x y) m)
      (pow_le_pow_left hu.le (min_le_right x y) n)
      (pow_nonneg hu.le _) (pow_nonneg (hu.le.trans (min_le_left x y)) _)).trans h)

private inductive Mix (f g : RingHom (Classes.{u, v, w} S F) Real) (m n : Nat) :
    Classes.{u, v, w} S F -> Real -> Prop
  | atom {a w} : 0 <= w -> f a ^ m * g a ^ n <= w ^ (m + n) -> Mix f g m n a w
  | add {a b x y} : Mix f g m n a x -> Mix f g m n b y -> Mix f g m n (a+b) (x+y)

variable {f g : RingHom (Classes.{u, v, w} S F) Real} {m n : Nat}

private theorem mix_mul (hf : forall a, 0 <= f a) (hg : forall a, 0 <= g a)
    {a b x y} (u : Mix f g m n a x) (v : Mix f g m n b y) : Mix f g m n (a*b) (x*y) := by
  induction u with
  | add _ _ i j =>
    rw [add_mul, add_mul]
    exact .add i j
  | atom hx k =>
    induction v with
    | add _ _ i j =>
      rw [mul_add, mul_add]
      exact .add i j
    | atom hy l =>
      refine .atom (mul_nonneg hx hy) ?_
      rw [map_mul, map_mul, mul_pow, mul_pow, mul_pow, mul_mul_mul_comm]
      exact mul_le_mul k l (mul_nonneg (pow_nonneg (hf _) _) (pow_nonneg (hg _) _))
        (pow_nonneg hx _)

private theorem mix_seen {l r : S} (pos : 0 < m + n)
    (hf : forall a, Seen l r a (f a)) (hg : forall a, Seen l r a (g a))
    {a w} (e : Mix f g m n a w) : Seen l r a w := by
  induction e with
  | add _ _ i j => exact seen_add _ _ i j
  | @atom a w hw k =>
    intro J _ z T t
    rcases price_side pos hw k with u | u
    case inl => exact (hf a J z T t).trans u
    case inr => exact (hg a J z T t).trans u

variable {I : Type*}

private theorem joint_point {l r : S} (ne : Not (r = l)) (pos : 0 < m + n)
    (hf : forall a, Seen l r a (f a)) (hg : forall a, Seen l r a (g a))
    (pf : forall a, 0 <= f a) (pg : forall a, 0 <= g a)
    (X : I -> Classes.{u, v, w} S F) (p : I -> Real) (hp : forall i, 0 <= p i)
    (pay : forall i, f (X i) ^ m * g (X i) ^ n <= p i ^ (m + n)) :
    Exists fun t : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone t) (forall i, (t (X i) : Real) <= p i) := by
  let : Nonempty S := Nonempty.intro l
  let R : Set (Prod (Classes.{u, v, w} S F) (Classes.{u, v, w} S F)) :=
    fun z => z.1 <= z.2
  have good {a v} (e : SemiringComparison.Priced X p a v) : Mix f g m n a v := by
    induction e with
    | nat k =>
      refine .atom (Nat.cast_nonneg _) ?_
      rw [map_natCast, map_natCast, pow_add]
    | input i => exact .atom (hp i) (pay i)
    | add _ _ i j => exact .add i j
    | mul _ _ i j => exact mix_mul pf pg i j
  have e := (SemiringComparison.exists_prices_iff_polynomials (r := R) (X := X)
    (fun _ => le_rfl) (fun a b => le_trans a b) zero_le_class
    (fun a _ => addMono a le_rfl) (fun a _ => mulMono a le_rfl) exists_nat_ge hp).mpr
    (by
      intro a w e d le
      have h := mix_seen pos hf hg (good e)
      exact seen_nat (F := F) ne d (e.nonneg hp) (fun J _ z T t => h J z T (le_trans t le)))
  let t : RingHom (Classes.{u, v, w} S F) NNReal :=
    { toFun := fun a => NNReal.mk (e.choose a) (e.choose_spec.1 a)
      map_zero' := NNReal.eq (map_zero e.choose)
      map_one' := NNReal.eq (map_one e.choose)
      map_add' := fun a b => NNReal.eq (map_add e.choose a b)
      map_mul' := fun a b => NNReal.eq (map_mul e.choose a b) }
  exact Exists.intro t (And.intro (fun _ _ h => NNReal.coe_le_coe.mp (e.choose_spec.2.1 _ _ h))
    e.choose_spec.2.2)

/-- All upper prices with the specified rational weights are attained or
    improved by a single spectral point. Both cuts separate the same two
    sites. Orient each cut toward a different one of those sites. -/
theorem exists_cut_interpolation (l r : S) (P Q : S -> Prop)
    (pl : P l) (pr : Not (P r)) (qr : Q r) (ql : Not (Q l))
    (m n : Nat) (pos : 0 < m + n) (X : I -> Classes.{u, v, w} S F)
    (p : I -> Real) (hp : forall i, 0 <= p i)
    (pay : forall i, (cutRank P (X i) : Real) ^ m * (cutRank Q (X i) : Real) ^ n
      <= p i ^ (m + n)) :
    Exists fun t : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone t) (forall i, (t (X i) : Real) <= p i) := by
  let u : RingHom (Classes.{u, v, w} S F) NNReal :=
    cutPoint P (Nonempty.intro (Subtype.mk l pl)) (Nonempty.intro (Subtype.mk r pr))
  let v : RingHom (Classes.{u, v, w} S F) NNReal :=
    cutPoint Q (Nonempty.intro (Subtype.mk r qr)) (Nonempty.intro (Subtype.mk l ql))
  have ne : Not (r = l) := fun e => pr (by rw [e]; exact pl)
  have a (x) : NNReal.toRealHom.comp u x = (cutRank P x : Real) :=
    NNReal.coe_natCast _
  have b (x) : NNReal.toRealHom.comp v x = (cutRank Q x : Real) :=
    NNReal.coe_natCast _
  refine joint_point (f := NNReal.toRealHom.comp u) (g := NNReal.toRealHom.comp v) ne pos
    (fun t => ?_) (fun t => ?_) (fun t => NNReal.coe_nonneg (u t))
    (fun t => NNReal.coe_nonneg (v t)) X p hp ?_
  case refine_1 =>
    rw [a]
    exact seen_cut l r P pl pr t
  case refine_2 =>
    rw [b]
    exact seen_reverse ne (seen_cut r l Q qr ql t)
  case refine_3 =>
    intro i
    rw [a, b]
    exact pay i

variable {K : Type v} [Fintype K]

private theorem isolated (P Q : S -> Prop) (z : J) (w : K) (l r : S)
    (ne : Not (r = l)) (h : Not (Q l)) (a b : Nat) :
    (cutRank (fun s => s = l)
      (ofTensor (shared F P z) ^ a * ofTensor (shared F Q w) ^ b) : Real)
        <= (Fintype.card J : Real) ^ a := by
  let c := fun s => s = l
  have hl : Nonempty (Subtype c) := Nonempty.intro (Subtype.mk l rfl)
  have hr : Nonempty (Subtype (fun s => Not (c s))) := Nonempty.intro (Subtype.mk r ne)
  let f : RingHom (Classes.{u, v, w} S F) NNReal := cutPoint c hl hr
  have rank (x) : (cutRank c x : Real) = (f x : Real) := (NNReal.coe_natCast _).symm
  have hx := cutPoint_mono c hl hr (shared_le_card (F := F) P z)
  rw [map_natCast] at hx
  have hy : f (ofTensor (shared F Q w)) <= 1 :=
    Nat.cast_le_one.mpr (shared_cut_le_one Q c w (fun s e => by rw [e]; exact h))
  rw [rank, map_mul, map_pow, map_pow, <- NNReal.coe_natCast, <- NNReal.coe_pow]
  apply NNReal.coe_le_coe.mpr
  have u : f (ofTensor (shared F P z)) <= (Fintype.card J : NNReal) := hx
  have t := mul_le_mul' (pow_le_pow_left' u a) (pow_le_pow_left' hy b)
  rwa [one_pow, mul_one] at t

/-- For two shared labels, rational site weights meeting every budget
    yield one functional meeting them all. The two omitted sites must
    be distinct. A common reader is only needed for the matching lower bound. -/
theorem exists_shared_prices (F : Type w) [Field F] (P Q : S -> Prop) (z : J) (w : K)
    (l r : S) (ne : Not (r = l)) (hl : Not (Q l)) (hr : Not (P r))
    (m n : Nat) (pos : 0 < m + n) (a b : I -> Nat) (p : I -> Real)
    (hp : forall i, 0 <= p i)
    (pay : forall i, (Fintype.card J : Real) ^ (a i * m) *
      (Fintype.card K : Real) ^ (b i * n) <= p i ^ (m + n)) :
    Exists fun t : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone t) (forall i, (t (ofTensor (shared F P z)) : Real) ^ a i *
        (t (ofTensor (shared F Q w)) : Real) ^ b i <= p i) := by
  let X (i : I) := ofTensor (shared F P z) ^ a i * ofTensor (shared F Q w) ^ b i
  have h (i) : (cutRank (fun s => s = l) (X i) : Real) ^ m *
      (cutRank (fun s => s = r) (X i) : Real) ^ n <= p i ^ (m + n) := by
    have u := isolated (F := F) P Q z w l r ne hl (a i) (b i)
    have v := isolated (F := F) Q P w z r l (Ne.symm ne) hr (b i) (a i)
    rw [mul_comm] at v
    have k := pay i
    rw [pow_mul, pow_mul] at k
    refine le_trans ?_ k
    exact mul_le_mul (pow_le_pow_left (Nat.cast_nonneg _) u m)
      (pow_le_pow_left (Nat.cast_nonneg _) v n)
      (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
  have e := exists_cut_interpolation l r (fun s => s = l) (fun s => s = r) rfl ne
    rfl (Ne.symm ne) m n pos X p hp h
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  intro i
  have t := e.choose_spec.2 i
  dsimp only [X] at t
  rwa [map_mul, map_pow, map_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow] at t

/-- Sharp common budget for the two opposing tests. Each separate minimum
    equals the alphabet size. The joint minimum has square its cube. -/
theorem opposing_budget_iff (F : Type w) [Field F] (P Q : S -> Prop) (z : J)
    (o : S) (ho : P o) (ko : Q o) (cover : forall s, Or (P s) (Q s))
    (l r : S) (hl : Not (Q l)) (hr : Not (P r)) (c : NNReal) :
    (Exists fun t : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone t) (And
        (t (ofTensor (shared F P z)) ^ 2 * t (ofTensor (shared F Q z)) <= c)
        (t (ofTensor (shared F P z)) * t (ofTensor (shared F Q z)) ^ 2 <= c))) <->
        (Fintype.card J : NNReal) ^ 3 <= c ^ 2 := by
  constructor
  case mp =>
    intro e
    have k := shared_product_lower P Q z o ho ko cover e.choose e.choose_spec.1
    refine (pow_le_pow_left' k 3).trans ?_
    have a := mul_le_mul' e.choose_spec.2.1 e.choose_spec.2.2
    rw [pow_two c]
    refine le_trans (le_of_eq ?_) a
    rw [mul_pow, pow_succ, pow_succ _ 2]
    ac_rfl
  case mpr =>
    intro k
    have ne : Not (r = l) := by
      intro he
      rw [he] at hr
      exact (cover l).elim hr hl
    let a : Bool -> Nat := fun i => if i then 2 else 1
    let b : Bool -> Nat := fun i => if i then 1 else 2
    have lt := NNReal.coe_le_coe.mpr k
    rw [NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_pow] at lt
    have pay (i) : (Fintype.card J : Real) ^ (a i * 1) *
        (Fintype.card J : Real) ^ (b i * 1) <= (c : Real) ^ (1+1 : Nat) := by
      rw [<- pow_add]
      cases i <;> exact lt
    have e := exists_shared_prices F P Q z z l r ne hl hr 1 1 (by decide)
      a b (fun _ => (c : Real)) (fun _ => NNReal.coe_nonneg c) pay
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (And.intro ?_ ?_))
    case refine_1 =>
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_mul, NNReal.coe_pow]
      simpa only [a, b, ite_true, pow_one] using e.choose_spec.2 true
    case refine_2 =>
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_mul, NNReal.coe_pow]
      simpa [a, b] using e.choose_spec.2 false

end Classes

end TensorGeometry

end
