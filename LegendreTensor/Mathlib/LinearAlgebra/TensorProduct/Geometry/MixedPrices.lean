/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.WordPrices
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointTargets

/-!
# A simultaneous test for exact values and upper prices

Prescribe upper prices on arbitrary tensor classes and insist on equality
at selected inputs. One common spectral point exists precisely when every
restriction from a priced polynomial to a monomial in the exact inputs
respects the quoted values. This includes infinite lists of constraints.

A violation gives an open set of points, separated by a strict comparison.
Combine two tests by clearing their exact factors and raising both branches
to one common power. The two new prices then sum to less than the price
of the single new monomial. Compactness makes finitely many merges suffice.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes

open SemiringComparison

universe u v w t

variable {I : Type t}

section Words

variable {A : Type*} [CommSemiring A] {X : I -> A} {p : I -> Real} {E : I -> Prop}

/-- A natural multiple of a product of inputs designated for equality.
    There is deliberately no rule for sums of such products. -/
inductive ExactWord (X : I -> A) (p : I -> Real) (E : I -> Prop) : A -> Real -> Prop
  | nat (n : Nat) : ExactWord X p E (n : A) (n : Real)
  | input (i : I) : E i -> ExactWord X p E (X i) (p i)
  | mul {a b x y} : ExactWord X p E a x -> ExactWord X p E b y -> ExactWord X p E (a*b) (x*y)

/-- An exact product can also occur in an upper price expression. -/
theorem ExactWord.priced {a : A} {x : Real} (e : ExactWord X p E a x) : Priced X p a x := by
  induction e with
  | nat n => exact .nat n
  | input i _ => exact .input i
  | mul _ _ l r => exact l.mul r

/-- Repetition preserves the exact form of the left side. -/
theorem ExactWord.pow {a : A} {x : Real} (e : ExactWord X p E a x) (k : Nat) :
    ExactWord X p E (a ^ k) (x ^ k) := by
  induction k with
  | zero => simpa using (ExactWord.nat (X := X) (p := p) (E := E) 1)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul e

/-- Every point matching the specified inputs matches the full word. -/
theorem ExactWord.eval {a : A} {x : Real} (e : ExactWord X p E a x) (g : RingHom A Real)
    (eq : forall i, E i -> g (X i) = p i) : g a = x := by
  induction e with
  | nat n => exact map_natCast _ _
  | input i h => exact eq i h
  | mul _ _ l r => rw [map_mul, l, r]

end Words

private theorem amplifyGap {x y : Real} (hy : 0 <= y) (lt : y < x)
    (c : Real) (hc : 0 <= c) :
    Exists fun k : Nat => And (0 < k) (c * y ^ k < x ^ k) := by
  have hx := hy.trans_lt lt
  have pos := add_pos_of_nonneg_of_pos hc zero_lt_one
  have e := exists_pow_lt_of_lt_one (div_pos zero_lt_one pos) ((div_lt_one hx).mpr lt)
  let k := e.choose
  have h : (y/x)^k * (c+1) < 1 := by
    have r := mul_lt_mul_of_pos_right e.choose_spec pos
    have q : (1 : Real) = 1 / (c+1) * (c+1) := (div_eq_iff pos.ne').mp rfl
    exact r.trans_eq q.symm
  have nk : Not (k = 0) := by
    intro hz
    rw [hz, pow_zero, one_mul] at h
    exact h.not_ge (le_add_of_nonneg_left hc)
  have l := mul_lt_mul_of_pos_right h (pow_pos hx k)
  have m : y = y/x*x := (div_eq_iff hx.ne').mp rfl
  rw [mul_right_comm, <- mul_pow, <- m, one_mul, mul_comm] at l
  exact Exists.intro k (And.intro (Nat.pos_of_ne_zero nk)
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg hy k)).trans_lt l))

private theorem raiseLe {x y : Real} (hx : 0 <= x) (h : x <= y) (k : Nat) :
    x ^ k <= y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih h hx (pow_nonneg (hx.trans h) _)

private theorem raiseLt {x y : Real} (hx : 0 <= x) (h : x < y) {k : Nat} (hk : 0 < k) :
    x ^ k < y ^ k := by
  cases k with
  | zero => exact False.elim ((lt_irrefl _) hk)
  | succ k =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right (raiseLe hx h.le k) hx).trans_lt
      (mul_lt_mul_of_pos_left h (pow_pos (hx.trans_lt h) k))

private theorem twoTerms {x y z : Real} (hy : 0 <= y) (hz : 0 <= z)
    (ly : y < x) (lz : z < x) :
    Exists fun k : Nat => And (0 < k) (y^k + z^k < x^k) := by
  have e := amplifyGap (hy.trans (le_max_left y z)) (max_lt ly lz) 2 (by linarith)
  refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
  have h := e.choose_spec.2
  rw [two_mul] at h
  exact (add_le_add (raiseLe hy (le_max_left _ _) _)
    (raiseLe hz (le_max_right _ _) _)).trans_lt h

private theorem betweenPrices {x y : Real} (hx : 0 <= x) (h : x < y) :
    Exists fun n : Nat => Exists fun m : Nat =>
      And (0 < n) (And (0 < m) (And (n*x < m) ((m : Real) < n*y))) := by
  have e := Archimedean.arch 2 (sub_pos.mpr h)
  let n := e.choose
  have g : (2 : Real) <= n * (y-x) := by
    rw [<- nsmul_eq_mul]
    exact e.choose_spec
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero, zero_mul] at g
    linarith
  have l := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx)
  refine Exists.intro n (Exists.intro ((Nat.floor (n*x)).succ)
    (And.intro hn (And.intro (Nat.succ_pos _) ?_)))
  rw [Nat.cast_succ]
  exact And.intro (Nat.lt_floor_add_one _) (by linarith)

variable {S : Type u} {F : Type w} [Fintype S] [Field F] [Nonempty S]
  {X : I -> Classes.{u, v, w} S F} {p : I -> Real} {E : I -> Prop}
  {a b c d : Classes.{u, v, w} S F}

private theorem survives (h : 1 <= a) : Not (a = 0) := by
  intro e
  rw [e] at h
  exact unit_ne_zero (le_antisymm h (zero_le_class _))

private theorem natSurvives {n : Nat} (hn : 0 < n) :
    Not ((n : Classes.{u, v, w} S F) = 0) := by
  cases n with
  | zero => exact False.elim ((lt_irrefl _) hn)
  | succ n =>
    apply survives
    rw [Nat.cast_succ]
    simpa only [zero_add] using addMono (zero_le_class (n : Classes.{u, v, w} S F))
      (le_refl (1 : Classes.{u, v, w} S F))

private theorem mulSurvives (h : Not (a = 0)) (k : Not (b = 0)) : Not (a*b = 0) := by
  apply survives
  simpa only [one_mul] using mulMono (one_le_of_ne_zero h) (one_le_of_ne_zero k)

private theorem powSurvives (h : Not (a = 0)) (n : Nat) : Not (a^n = 0) := by
  induction n with
  | zero => rw [pow_zero]; exact unit_ne_zero
  | succ n ih => rw [pow_succ]; exact mulSurvives ih h

private theorem sumSurvives (h : Not (a = 0)) (b : Classes.{u, v, w} S F) :
    Not (a+b = 0) := by
  apply survives
  simpa only [add_zero] using addMono (one_le_of_ne_zero h) (zero_le_class b)

private def Test (X : I -> Classes.{u, v, w} S F) (p : I -> Real) (E : I -> Prop)
    (a b : Classes.{u, v, w} S F) : Prop :=
  And (Not (a = 0)) (And (Not (b = 0)) (Exists fun x => Exists fun y =>
    And (ExactWord X p E a x) (And (Priced X p b y) (y < x))))

private theorem productPrices (hp : forall i, 0 <= p i)
    (l : Test X p E a b) (r : Test X p E c d) :
    Exists fun k : Nat => And (0 < k)
      (Test X p E ((a*c)^k) ((b*c)^k + (a*d)^k)) := by
  have q := l.2.2
  have t := r.2.2
  have u := q.choose_spec.choose_spec
  have v := t.choose_spec.choose_spec
  have h1 := u.2.1.nonneg hp
  have h2 := v.2.1.nonneg hp
  have s1 := h1.trans_lt u.2.2
  have s2 := h2.trans_lt v.2.2
  have e := twoTerms (mul_nonneg h1 s2.le) (mul_nonneg s1.le h2)
    (mul_lt_mul_of_pos_right u.2.2 s2) (mul_lt_mul_of_pos_left v.2.2 s1)
  let k := e.choose
  refine Exists.intro k (And.intro e.choose_spec.1 ?_)
  refine And.intro (powSurvives (mulSurvives l.1 r.1) k)
    (And.intro (sumSurvives (powSurvives (mulSurvives l.2.1 r.1) k) _) ?_)
  exact Exists.intro _ (Exists.intro _
    (And.intro ((u.1.mul v.1).pow k)
      (And.intro (((u.2.1.mul v.1.priced).pow k).add ((u.1.priced.mul v.2.1).pow k))
        e.choose_spec.2)))

private theorem productCover (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (ha : Not (a = 0)) (hc : Not (c = 0)) {k : Nat} (hk : 0 < k)
    (bad : Or (f a < f b) (f c < f d)) :
    f ((a*c)^k) < f ((b*c)^k + (a*d)^k) := by
  let g := NNReal.toRealHom.comp f
  have pos (x) (h : Not (x = 0)) : 0 < g x := by
    have e := hf (one_le_of_ne_zero h)
    rw [map_one] at e
    exact NNReal.coe_lt_coe.mpr (zero_lt_one.trans_le e)
  have nn (x) : 0 <= g x := (f x).2
  apply NNReal.coe_lt_coe.mp
  change g ((a*c)^k) < g ((b*c)^k + (a*d)^k)
  simp only [map_add, map_pow, map_mul]
  rcases bad with l | r
  case inl =>
    have h : g a < g b := NNReal.coe_lt_coe.mpr l
    exact (raiseLt (mul_nonneg (nn a) (nn c))
      (mul_lt_mul_of_pos_right h (pos c hc)) hk).trans_le
        (le_add_of_nonneg_right (pow_nonneg (mul_nonneg (nn a) (nn d)) _))
  case inr =>
    have h : g c < g d := NNReal.coe_lt_coe.mpr r
    exact (raiseLt (mul_nonneg (nn a) (nn c))
      (mul_lt_mul_of_pos_left h (pos a ha)) hk).trans_le
        (le_add_of_nonneg_left (pow_nonneg (mul_nonneg (nn b) (nn c)) _))

/-- The required upper values, with equality at each marked index. -/
def FitsPrices (X : I -> Classes.{u, v, w} S F) (p : I -> Real) (E : I -> Prop)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) : Prop :=
  And (forall i, (f (X i) : Real) <= p i)
    (forall i, E i -> (f (X i) : Real) = p i)

/-- Compare in the original restriction order. The left uses a single
    monomial of exact generators, while the right can use every input. -/
def MixedComparison (X : I -> Classes.{u, v, w} S F) (p : I -> Real) (E : I -> Prop) : Prop :=
  forall a b x y, ExactWord X p E a x -> Priced X p b y -> a <= b -> x <= y

private theorem fitsOfNoTest (hp : forall i, 0 <= p i)
    (h0 : forall i, E i -> X i = 0 -> p i = 0)
    (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (h : forall a b, Test X p E a b -> Not (f a < f b)) : FitsPrices X p E f := by
  have up (i : I) : (f (X i) : Real) <= p i := by
    apply le_of_not_gt
    intro l
    have nz : Not (X i = 0) := by
      intro e
      rw [e, map_zero, NNReal.coe_zero] at l
      exact l.not_ge (hp i)
    have t := betweenPrices (hp i) l
    let n := t.choose
    let m := t.choose_spec.choose
    have u := t.choose_spec.choose_spec
    refine h m (n * X i) (And.intro (natSurvives u.2.1)
      (And.intro (mulSurvives (natSurvives u.1) nz)
        (Exists.intro _ (Exists.intro _ (And.intro (.nat m)
          (And.intro ((Priced.nat n).mul (.input i)) u.2.2.1)))))) ?_
    apply NNReal.coe_lt_coe.mp
    rw [map_natCast, map_mul, map_natCast, NNReal.coe_natCast, NNReal.coe_mul,
      NNReal.coe_natCast]
    exact u.2.2.2
  refine And.intro up ?_
  intro i hi
  apply le_antisymm (up i)
  apply le_of_not_gt
  intro l
  have nz : Not (X i = 0) := by
    intro e
    rw [h0 i hi e] at l
    exact l.not_ge (f (X i)).2
  have t := betweenPrices (f (X i)).2 l
  let n := t.choose
  let m := t.choose_spec.choose
  have u := t.choose_spec.choose_spec
  refine h (n * X i) m (And.intro (mulSurvives (natSurvives u.1) nz)
    (And.intro (natSurvives u.2.1)
      (Exists.intro _ (Exists.intro _ (And.intro ((ExactWord.nat n).mul (.input i hi))
        (And.intro (.nat m) u.2.2.2)))))) ?_
  apply NNReal.coe_lt_coe.mp
  rw [map_mul, map_natCast, map_natCast, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_natCast]
  exact u.2.2.1

private theorem finiteCover {J : Type*} (hp : forall i, 0 <= p i)
    (L R : J -> Classes.{u, v, w} S F) (tests : forall j, Test X p E (L j) (R j))
    (s : Finset J) :
    Exists fun a => Exists fun b => And (Test X p E a b)
      (forall f : RingHom (Classes.{u, v, w} S F) NNReal, Monotone f ->
        forall j, Membership.mem s j -> f (L j) < f (R j) -> f a < f b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : Test X p E (Nat.cast 2) (Nat.cast 1) := by
      refine And.intro (natSurvives (by decide : 0 < 2))
        (And.intro (natSurvives (by decide : 0 < 1))
          (Exists.intro _ (Exists.intro _ (And.intro (.nat 2) (And.intro (.nat 1) ?_)))))
      simp
    exact Exists.intro _ (Exists.intro _ (And.intro h
      (fun _ _ j hj => False.elim (Finset.notMem_empty j hj))))
  | insert j s _ ih =>
    have g := ih.choose_spec.choose_spec
    have e := productPrices hp (tests j) g.1
    refine Exists.intro _ (Exists.intro _ (And.intro e.choose_spec.2 ?_))
    intro f hf i hi l
    apply productCover f hf (tests j).1 g.1.1 e.choose_spec.1
    rcases Finset.mem_insert.mp hi with hj | hs
    case inl =>
      subst i
      exact Or.inl l
    case inr => exact Or.inr (g.2 f hf i hs l)

private theorem separatePrices (hp : forall i, 0 <= p i)
    (h0 : forall i, E i -> X i = 0 -> p i = 0)
    (bad : Not (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (FitsPrices X p E f))) :
    Exists fun a => Exists fun b => And (Test X p E a b)
      (forall f : RingHom (Classes.{u, v, w} S F) NNReal, Monotone f -> f a < f b) := by
  let A := Classes.{u, v, w} S F
  let J := Subtype (fun z : Prod A A => Test X p E z.1 z.2)
  let L := fun j : J => j.val.1
  let R := fun j : J => j.val.2
  let U : J -> Set (A -> NNReal) := fun j g => g (L j) < g (R j)
  have ho (j : J) : IsOpen (U j) :=
    isOpen_lt (continuous_apply (L j)) (continuous_apply (R j))
  have cover : Set.Subset (spectralPoints.{u, v, w} S F) (Set.iUnion U) := by
    intro g hg
    rw [hg.choose_spec.2]
    apply Classical.byContradiction
    intro missed
    refine bad (Exists.intro hg.choose (And.intro hg.choose_spec.1
      (fitsOfNoTest hp h0 hg.choose ?_)))
    intro a b t l
    let j : J := Subtype.mk (a,b) t
    exact missed (Set.mem_iUnion.mpr (Exists.intro j l))
  have e := isCompact_spectralPoints.elim_finite_subcover U ho cover
  have p1 := finiteCover hp L R (fun j => j.property) e.choose
  refine Exists.intro _ (Exists.intro _ (And.intro p1.choose_spec.choose_spec.1 ?_))
  intro f hf
  have t := Set.mem_iUnion.mp (e.choose_spec (Exists.intro f (And.intro hf rfl)))
  have l := Set.mem_iUnion.mp t.choose_spec
  exact p1.choose_spec.choose_spec.2 f hf t.choose l.choose l.choose_spec

/-- A single point works for all the constraints if and only if all
    monomial versus polynomial comparisons hold. No nonzero or strict
    positivity condition on the input classes or quoted prices is needed.
    Empty lists, one site and infinitely many marked inputs are allowed. -/
theorem exists_mixed_iff (X : I -> Classes.{u, v, w} S F) (p : I -> Real) (E : I -> Prop)
    (hp : forall i, 0 <= p i) :
    (Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (FitsPrices X p E f)) <-> MixedComparison X p E := by
  constructor
  case mp =>
    intro h a b x y l r e
    let f := h.choose
    let g := NNReal.toRealHom.comp f
    have k : g a <= g b := NNReal.coe_le_coe.mpr (h.choose_spec.1 e)
    rw [l.eval g h.choose_spec.2.2] at k
    exact k.trans (r.sound g (fun z => (f z).2) h.choose_spec.2.1)
  case mpr =>
    intro cmp
    have h0 (i : I) (hi : E i) (hz : X i = 0) : p i = 0 := by
      have h := cmp _ _ _ _ (.input i hi) (.nat 0) (by rw [Nat.cast_zero, hz])
      rw [Nat.cast_zero] at h
      exact le_antisymm h (hp i)
    apply Classical.byContradiction
    intro bad
    have e := separatePrices hp h0 bad
    have t := e.choose_spec.choose_spec
    have c := spectral_comparison t.1.2.1 t.2
    have a := t.1.2.2
    have q := a.choose_spec.choose_spec
    have m := amplifyGap (q.2.1.nonneg hp) q.2.2 (c.choose : Real) (Nat.cast_nonneg _)
    exact m.choose_spec.2.not_ge
      (cmp _ _ _ _ (q.1.pow m.choose) ((Priced.nat c.choose).mul (q.2.1.pow m.choose))
        (c.choose_spec m.choose))

end TensorGeometry.Classes
