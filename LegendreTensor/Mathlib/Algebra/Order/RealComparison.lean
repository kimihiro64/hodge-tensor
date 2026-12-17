/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Algebra.Order.TotalComparison
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring.Basic

/-!
# Real values of bounded semiring comparisons

A commutative semiring with a compatible preorder between zero and
natural bounds has a monotone real point precisely when no element
absorbs an extra unit. The proof extends the stabilized relation to
a total preorder and constructs the real values using rational cuts.
-/

set_option autoImplicit false

noncomputable section

namespace SemiringComparison

variable {A : Type*} [CommSemiring A] {r : Set (Prod A A)}

/-- Lower and upper rational comparisons, encoded without division. -/
private def cut (r : Set (Prod A A)) (a : A) : Set Real :=
  fun x => Exists fun n : Nat => Exists fun m : Nat =>
    And (0 < n) (And (r ((m : A), a * n)) (x * n <= m))

private theorem cut_nonempty (h : IsProper r) (a : A) : (cut r a).Nonempty := by
  refine Exists.intro 0 (Exists.intro 1 (Exists.intro 0 (And.intro Nat.zero_lt_one ?_)))
  simp only [Nat.cast_zero, Nat.cast_one, mul_one]
  exact And.intro (h.nonneg a) le_rfl

private theorem cut_bound (h : IsProper r) {a : A} {m n : Nat}
    (hn : 0 < n) (e : r (a * n, (m : A))) {x : Real} (hx : cut r a x) :
    x <= (m : Real) / n := by
  let k := Exists.choose hx
  have h1 := Exists.choose_spec hx
  let l := h1.choose
  have t := h1.choose_spec
  have left : r ((l : A) * n, a * k * n) := h.mul t.2.1 n
  have right := h.mul e (k : A)
  rw [mul_right_comm a] at right
  have z := h.trans left right
  rw [<- Nat.cast_mul, <- Nat.cast_mul, h.nat_iff] at z
  have kn : 0 < (k : Real) := Nat.cast_pos.mpr t.1
  have nn : 0 < (n : Real) := Nat.cast_pos.mpr hn
  have eq : (m : Real) = (m : Real) / n * n := (div_eq_iff nn.ne').mp rfl
  apply le_of_mul_le_mul_right _ (mul_pos kn nn)
  calc
    x * (k * (n : Real)) = x * k * n := (mul_assoc _ _ _).symm
    _ <= (l : Real) * n := mul_le_mul_of_nonneg_right t.2.2 nn.le
    _ <= (m : Real) * k := by exact_mod_cast z
    _ = (m : Real) / n * (k * (n : Real)) := by
      rw [mul_comm (k : Real), <- mul_assoc, <- eq]

private def value (r : Set (Prod A A)) (a : A) : Real := sSup (cut r a)

variable (h : IsProper r) (bd : forall a, Exists fun k : Nat => r (a, (k : A)))
    (total : forall a b, Or (r (a, b)) (r (b, a)))

include h in
private theorem upper {a : A} {m n : Nat} (hn : 0 < n) (e : r (a * n, (m : A))) :
    value r a * n <= m := by
  have nn : 0 < (n : Real) := Nat.cast_pos.mpr hn
  have le : value r a <= (m : Real) / n :=
    csSup_le (cut_nonempty h a) (fun _ hx => cut_bound h hn e hx)
  have eq : (m : Real) = (m : Real) / n * n := (div_eq_iff nn.ne').mp rfl
  exact (mul_le_mul_of_nonneg_right le nn.le).trans_eq eq.symm

include h bd in
private theorem lower {a : A} {m n : Nat} (hn : 0 < n) (e : r ((m : A), a * n)) :
    (m : Real) <= value r a * n := by
  have nn : 0 < (n : Real) := Nat.cast_pos.mpr hn
  have eq : (m : Real) = (m : Real) / n * n := (div_eq_iff nn.ne').mp rfl
  have bound : BddAbove (cut r a) := by
    have b := bd a
    have u : r (a * (1 : Nat), (b.choose : A)) := by
      rw [Nat.cast_one, mul_one]
      exact b.choose_spec
    exact Exists.intro _ (fun _ hx => cut_bound h Nat.zero_lt_one u hx)
  have le : (m : Real) / n <= value r a :=
    le_csSup bound (Exists.intro n (Exists.intro m (And.intro hn (And.intro e eq.ge))))
  exact eq.le.trans (mul_le_mul_of_nonneg_right le nn.le)

include h bd total in
private theorem bracket (a : A) (n : Nat) :
    Exists fun m : Nat =>
      And (r ((m : A), a * n)) (r (a * n, ((m + 1 : Nat) : A))) := by
  classical
  have b := bd (a * n)
  have ex : Exists fun i : Nat => Not (r (((i+1 : Nat) : A), a * n)) := by
    refine Exists.intro b.choose ?_
    intro bad
    exact (Nat.not_succ_le_self _) ((h.nat_iff _ _).mp (h.trans bad b.choose_spec))
  let m := Nat.find ex
  refine Exists.intro m (And.intro ?_ ((total _ _).resolve_right (Nat.find_spec ex)))
  by_cases hm : m = 0
  case pos =>
    rw [hm, Nat.cast_zero]
    exact h.nonneg _
  case neg =>
    have k := Nat.exists_eq_succ_of_ne_zero hm
    have lt : k.choose < Nat.find ex := (Nat.lt_succ_self _).trans_eq k.choose_spec.symm
    have ge := not_not.mp (Nat.find_min ex lt)
    rw [k.choose_spec]
    exact ge

include h bd in
private theorem value_mono {a b : A} (hab : r (a, b)) : value r a <= value r b := by
  have bound (c : A) : BddAbove (cut r c) := by
    have u : r (c * (1 : Nat), ((bd c).choose : A)) := by
      rw [Nat.cast_one, mul_one]
      exact (bd c).choose_spec
    exact Exists.intro _ (fun _ hx => cut_bound h Nat.zero_lt_one u hx)
  refine csSup_le (cut_nonempty h a) ?_
  intro x hx
  have k := Exists.choose_spec hx
  have j := k.choose_spec
  refine le_csSup (bound b) (Exists.intro (Exists.choose hx) (Exists.intro k.choose ?_))
  exact And.intro j.1 (And.intro (h.trans j.2.1 (h.mul hab _)) j.2.2)

include h bd in
private theorem value_nat (m : Nat) : value r (m : A) = m := by
  have e : r ((m : A) * (1 : Nat), (m : A)) := by
    rw [Nat.cast_one, mul_one]
    exact h.refl _
  have d : r ((m : A), (m : A) * (1 : Nat)) := by
    rw [Nat.cast_one, mul_one]
    exact h.refl _
  have t := le_antisymm (upper h Nat.zero_lt_one e) (lower h bd Nat.zero_lt_one d)
  rwa [Nat.cast_one, mul_one] at t

private theorem squeeze_le {x y c : Real} (hc : 0 < c)
    (est : forall n : Nat, 0 < n -> x * n <= y * n + c) : x <= y := by
  apply le_of_not_gt
  intro gt
  have pos := sub_pos.mpr gt
  have e := exists_nat_gt (c / (x - y))
  have hn : 0 < e.choose :=
    Nat.cast_pos.mp ((div_pos hc pos).trans e.choose_spec)
  have lt := mul_lt_mul_of_pos_right e.choose_spec pos
  have eq : c = c / (x - y) * (x - y) := (div_eq_iff pos.ne').mp rfl
  rw [<- eq, mul_comm, sub_mul] at lt
  exact (not_lt_of_ge (est e.choose hn)) (by rw [add_comm]; exact lt_sub_iff_add_lt.mp lt)

private theorem squeeze_eq {x y c : Real} (hc : 0 < c)
    (est : forall n : Nat, 0 < n -> Exists fun t : Real =>
      And (And (t <= x * n) (x * n <= t + c)) (And (t <= y * n) (y * n <= t + c))) :
    x = y := by
  refine le_antisymm (squeeze_le hc ?_) (squeeze_le hc ?_)
  case refine_1 =>
    intro n hn
    have z := (est n hn).choose_spec
    exact z.1.2.trans (add_le_add_left z.2.1 _)
  case refine_2 =>
    intro n hn
    have z := (est n hn).choose_spec
    exact z.2.2.trans (add_le_add_left z.1.1 _)

include h bd total in
private theorem value_add (a b : A) :
    value r (a + b) = value r a + value r b := by
  refine squeeze_eq zero_lt_two ?_
  intro n hn
  cases bracket h bd total a n
  rename_i i l
  cases bracket h bd total b n
  rename_i j t
  have lo := h.sum l.1 t.1
  have hi := h.sum l.2 t.2
  rw [<- Nat.cast_add, <- add_mul] at lo
  rw [<- Nat.cast_add, <- add_mul] at hi
  have f := lower h bd hn lo
  have g := upper h hn hi
  have u := add_le_add (lower h bd hn l.1) (lower h bd hn t.1)
  have v := add_le_add (upper h hn l.2) (upper h hn t.2)
  rw [Nat.cast_add] at f
  simp only [Nat.cast_add, Nat.cast_one] at g v
  rw [<- add_mul] at u v
  have eq : (i : Real) + 1 + (j + 1) = (i : Real) + j + 2 := by
    ring
  exact Exists.intro _ (And.intro (And.intro f (g.trans_eq eq)) (And.intro u (v.trans_eq eq)))

include h bd in
private theorem value_nonneg (a : A) : 0 <= value r a := by
  have g := value_mono h bd (h.nonneg a)
  have f := value_nat h bd 0
  rw [Nat.cast_zero, Nat.cast_zero] at f
  rwa [f] at g

private theorem mul_squeeze {n i j x y z : Real}
    (hn : 1 <= n) (li : i <= x * n) (lj : j <= y * n)
    (lo : i * j <= z * (n * n)) (hi : z * (n * n) <= (i+1) * (j+1)) :
    And (i * j / n <= z * n) (z * n <= i * j / n + (x + y + 1)) := by
  have pos := zero_lt_one.trans_le hn
  have eq : i * j = i * j / n * n := (div_eq_iff pos.ne').mp rfl
  constructor
  case left =>
    apply le_of_mul_le_mul_right _ pos
    rw [<- eq, mul_assoc]
    exact lo
  case right =>
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc, add_mul, <- eq]
    apply hi.trans
    rw [show (i+1)*(j+1) = i*j + (i+j+1) by ring, add_mul, add_mul, one_mul]
    exact add_le_add le_rfl (add_le_add (add_le_add li lj) hn)

include h bd total in
private theorem value_mul (a b : A) :
    value r (a * b) = value r a * value r b := by
  have pa := value_nonneg h bd a
  have pb := value_nonneg h bd b
  have pos := add_pos_of_nonneg_of_pos (add_nonneg pa pb) zero_lt_one
  refine squeeze_eq pos ?_
  intro n hn
  have nn : (1 : Real) <= n := by exact_mod_cast hn
  cases bracket h bd total a n
  rename_i i l
  cases bracket h bd total b n
  rename_i j t
  have mul {x y z w : A} (p : r (x, y)) (q : r (z, w)) : r (x*z, y*w) := by
    apply h.trans (h.mul p z)
    rw [mul_comm y z, mul_comm y w]
    exact h.mul q y
  have lo := mul l.1 t.1
  have hi := mul l.2 t.2
  have eq : a * n * (b * n) = a * b * ((n * n : Nat) : A) := by
    rw [Nat.cast_mul]
    ac_rfl
  rw [eq, <- Nat.cast_mul] at lo hi
  have f := lower h bd (Nat.mul_pos hn hn) lo
  have g := upper h (Nat.mul_pos hn hn) hi
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at f g
  have li := lower h bd hn l.1
  have lj := lower h bd hn t.1
  have si := upper h hn l.2
  have sj := upper h hn t.2
  simp only [Nat.cast_add, Nat.cast_one] at si sj
  have u := mul_le_mul li lj (Nat.cast_nonneg _) (mul_nonneg pa (Nat.cast_nonneg _))
  have v := mul_le_mul si sj (mul_nonneg pb (Nat.cast_nonneg _))
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have swap : value r a * n * (value r b * n) = value r a * value r b * (n * (n : Real)) := by
    ac_rfl
  rw [swap] at u v
  exact Exists.intro _ (And.intro (mul_squeeze nn li lj f g) (mul_squeeze nn li lj u v))

/-- A proper, naturally bounded comparison has one common real point. -/
theorem IsProper.exists_real (hr : IsProper r)
    (bound : forall a, Exists fun k : Nat => r (a, (k : A))) :
    Exists fun f : RingHom A Real =>
      And (forall a, 0 <= f a) (forall a b, r (a, b) -> f a <= f b) := by
  have e := hr.exists_total
  let s := e.choose
  have hs : IsProper s := e.choose_spec.2.1
  have hb : forall a, Exists fun k : Nat => s (a, (k : A)) :=
    fun a => Exists.intro (bound a).choose (e.choose_spec.1 (bound a).choose_spec)
  have ht : forall a b, Or (s (a,b)) (s (b,a)) := e.choose_spec.2.2
  let f : RingHom A Real :=
    { toFun := value s
      map_zero' := by simpa only [Nat.cast_zero] using value_nat hs hb 0
      map_one' := by simpa only [Nat.cast_one] using value_nat hs hb 1
      map_add' := value_add hs hb ht
      map_mul' := value_mul hs hb ht }
  exact Exists.intro f (And.intro (value_nonneg hs hb)
    fun _ _ p => value_mono hs hb (e.choose_spec.1 p))

/-- Exact existence test in the original preorder. No additive cancellation
    or lower bound on nonzero objects is required. -/
theorem exists_real_iff (refl : forall a, r (a, a))
    (trans : forall {a b c}, r (a, b) -> r (b, c) -> r (a, c))
    (nonneg : forall a, r (0, a))
    (add : forall {a b}, r (a, b) -> forall c, r (a + c, b + c))
    (mul : forall {a b}, r (a, b) -> forall c, r (a * c, b * c))
    (bound : forall a, Exists fun k : Nat => r (a, (k : A))) :
    (Exists fun f : RingHom A Real =>
      And (forall a, 0 <= f a) (forall a b, r (a, b) -> f a <= f b)) <->
        forall z, Not (r (1 + z, z)) := by
  constructor
  case mp =>
    intro e z bad
    have l := e.choose_spec.2 _ _ bad
    rw [map_add, map_one] at l
    exact (lt_add_of_pos_left _ zero_lt_one).not_ge l
  case mpr =>
    intro ok
    have hs := (stabilize_iff refl trans nonneg add mul).mpr ok
    have lift {a b : A} (p : r (a, b)) : stabilize r (a, b) := by
      refine Exists.intro 0 ?_
      rwa [add_zero, add_zero]
    have e := hs.exists_real fun a =>
      Exists.intro (bound a).choose (lift (bound a).choose_spec)
    exact Exists.intro e.choose (And.intro e.choose_spec.1
      fun a b p => e.choose_spec.2 a b (lift p))

/-- It suffices to test consecutive natural scalars. A unit-absorbing
    element would absorb every natural number, including one beyond its bound. -/
theorem exists_real_iff_nat (refl : forall a, r (a, a))
    (trans : forall {a b c}, r (a, b) -> r (b, c) -> r (a, c))
    (nonneg : forall a, r (0, a))
    (add : forall {a b}, r (a, b) -> forall c, r (a + c, b + c))
    (mul : forall {a b}, r (a, b) -> forall c, r (a * c, b * c))
    (bound : forall a, Exists fun k : Nat => r (a, (k : A))) :
    (Exists fun f : RingHom A Real =>
      And (forall a, 0 <= f a) (forall a b, r (a, b) -> f a <= f b)) <->
        forall n : Nat, Not (r (((n+1 : Nat) : A), (n : A))) := by
  rw [exists_real_iff refl trans nonneg add mul bound]
  constructor
  case mp =>
    intro h n
    rw [Nat.cast_succ, add_comm]
    exact h _
  case mpr =>
    intro h z bad
    have absorb (n : Nat) : r ((n : A) + z, z) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_add]
        exact refl z
      | succ n ih =>
        rw [Nat.cast_succ, add_right_comm]
        have e := add ih 1
        rw [add_comm z] at e
        exact trans e bad
    have k := bound z
    apply h k.choose
    have l := add (nonneg z) ((k.choose + 1 : Nat) : A)
    rw [zero_add, add_comm z] at l
    exact trans (trans l (absorb _)) k.choose_spec

end SemiringComparison

end
