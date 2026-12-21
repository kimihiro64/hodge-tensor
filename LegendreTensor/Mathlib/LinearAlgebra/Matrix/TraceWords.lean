/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring.Basic

/-!
# Tests by traces of short words

The length required to test trace orthogonality is bounded independently of
the number of generators. An empty word is allowed. The distinguished
factor can then be placed between two arbitrary words. Trace tests on
positive powers detect nilpotence in characteristic zero.
-/

set_option autoImplicit false

noncomputable section

namespace Matrix

variable {K R i : Type*} [Field K] [Ring R] [Algebra K R]

private def wordSpace (K : Type*) [Field K] [Algebra K R] (f : i -> R) (k : Nat) :
    Submodule K R :=
  Submodule.span K {x | Exists fun w : List i => And (w.length < k) ((w.map f).prod = x)}

private theorem wordSpace_mono (f : i -> R) {j k : Nat} (h : j <= k) :
    wordSpace K f j <= wordSpace K f k := by
  apply Submodule.span_mono
  intro x hx
  exact Exists.elim hx fun w hw => Exists.intro w (And.intro (lt_of_lt_of_le hw.1 h) hw.2)

private theorem wordSpace_stable (f : i -> R) (k : Nat)
    (h : wordSpace K f k = wordSpace K f (k + 1)) (w : List i) :
    Membership.mem (wordSpace K f k) (w.map f).prod := by
  induction w with
  | nil =>
    rw [h]
    apply Submodule.subset_span
    exact Exists.intro [] (And.intro (Nat.succ_pos _) rfl)
  | cons a w ih =>
    rw [h, List.map_cons, List.prod_cons]
    refine Submodule.span_induction
      (p := fun x _ => Membership.mem (wordSpace K f (k + 1)) (f a * x))
      ?_ ?_ ?_ ?_ ih
    next =>
      intro x hx
      refine Exists.elim hx (fun t ht => ?_)
      apply Submodule.subset_span
      refine Exists.intro (a :: t) (And.intro (Nat.succ_lt_succ ht.1) ?_)
      rw [List.map_cons, List.prod_cons, ht.2]
    next =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    next =>
      intro x y _ _ hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    next =>
      intro c x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hx

private theorem wordSpace_full_or_le [Module.Finite K R] (f : i -> R) (k : Nat) :
    Or (forall w : List i, Membership.mem (wordSpace K f k) (w.map f).prod)
      (k <= Module.finrank K (wordSpace K f k)) := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    have mono : wordSpace K f k <= wordSpace K f (k + 1) :=
      wordSpace_mono f (Nat.le_succ k)
    rcases ih with hall | hr
    next => exact Or.inl fun w => mono (hall w)
    next =>
      by_cases h : Module.finrank K (wordSpace K f (k + 1)) <=
          Module.finrank K (wordSpace K f k)
      next =>
        have he := Submodule.eq_of_le_of_finrank_le mono h
        exact Or.inl fun w => mono (wordSpace_stable f k he w)
      next => exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt hr (lt_of_not_ge h)))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every word in a family of square matrices is in the span of the words
of length strictly below the dimension of the matrix algebra. -/
theorem word_mem_span_short (f : i -> Matrix n n K) (w : List i) :
    Membership.mem (Submodule.span K {x | Exists fun v : List i =>
      And (v.length < Fintype.card n ^ 2) ((v.map f).prod = x)}) (w.map f).prod := by
  let d := Fintype.card n ^ 2
  change Membership.mem (wordSpace K f d) _
  rcases wordSpace_full_or_le (K := K) f d with h | h
  next => exact h w
  next =>
    have he : Module.finrank K (Matrix n n K) = d := by
      unfold d
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, pow_two]
    rw [Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (le_trans he.le h))]
    exact Submodule.mem_top

/-- Vanishing against short words implies vanishing against all words. -/
theorem trace_mul_word_eq_zero (f : i -> Matrix n n K) (D : Matrix n n K)
    (h : forall v : List i, v.length < Fintype.card n ^ 2 ->
      (D * (v.map f).prod).trace = 0) (w : List i) :
    (D * (w.map f).prod).trace = 0 := by
  refine Submodule.span_induction (p := fun x _ => (D * x).trace = 0)
    ?_ ?_ ?_ ?_ (word_mem_span_short f w)
  next =>
    intro x hx
    refine Exists.elim hx (fun v hv => ?_)
    rw [<- hv.2]
    exact h v hv.1
  next => rw [mul_zero, trace_zero]
  next =>
    intro x y _ _ hx hy
    rw [mul_add, trace_add, hx, hy, add_zero]
  next =>
    intro c x _ hx
    rw [mul_smul_comm, trace_smul, hx, smul_zero]

/-- The short tests account for both sides of a distinguished insertion. -/
theorem trace_word_mul_word_eq_zero (f : i -> Matrix n n K) (D : Matrix n n K)
    (h : forall v : List i, v.length < Fintype.card n ^ 2 ->
      (D * (v.map f).prod).trace = 0) (u v : List i) :
    ((u.map f).prod * D * (v.map f).prod).trace = 0 := by
  have ht := trace_mul_word_eq_zero f D h (v ++ u)
  rw [List.map_append, List.prod_append, <- mul_assoc] at ht
  rw [mul_assoc, trace_mul_comm]
  exact ht

private def powerTail (D : Matrix n n K) (m : Nat) : Submodule K (Matrix n n K) :=
  Submodule.span K {x | Exists fun j : Nat => And (m <= j) (D ^ j = x)}

private theorem tail_factor (D : Matrix n n K) (m : Nat) {x : Matrix n n K}
    (hx : Membership.mem (powerTail D (m + m)) x) :
    Exists fun E => And (Membership.mem (powerTail D m) E) (E * D ^ m = x) := by
  refine Submodule.span_induction (p := fun y _ =>
    Exists fun E => And (Membership.mem (powerTail D m) E) (E * D ^ m = y))
    ?_ ?_ ?_ ?_ hx
  next =>
    intro y hy
    refine Exists.elim hy (fun j hj => ?_)
    refine Exists.intro (D ^ (j - m)) (And.intro ?_ ?_)
    next =>
      apply Submodule.subset_span
      exact Exists.intro (j - m) (And.intro (Nat.le_sub_of_add_le hj.1) rfl)
    next =>
      have ge := le_trans (Nat.le_add_right m m) hj.1
      rw [<- pow_add, Nat.sub_add_cancel ge, hj.2]
  next => exact Exists.intro 0 (And.intro (Submodule.zero_mem _) (zero_mul _))
  next =>
    intro a b _ _ ha hb
    refine Exists.elim ha (fun u hu => Exists.elim hb (fun v hv => ?_))
    refine Exists.intro (u + v) (And.intro (Submodule.add_mem _ hu.1 hv.1) ?_)
    rw [add_mul, hu.2, hv.2]
  next =>
    intro c a _ ha
    refine Exists.elim ha (fun u hu => ?_)
    refine Exists.intro (HSMul.hSMul c u) (And.intro (Submodule.smul_mem _ c hu.1) ?_)
    rw [smul_mul_assoc, hu.2]

private theorem tail_fixed (D E : Matrix n n K) (m : Nat) (h : E * D ^ m = D ^ m)
    {x : Matrix n n K} (hx : Membership.mem (powerTail D m) x) : E * x = x := by
  refine Submodule.span_induction (p := fun y _ => E * y = y) ?_ (mul_zero _) ?_ ?_ hx
  next =>
    intro y hy
    refine Exists.elim hy (fun j hj => ?_)
    rw [<- hj.2, <- Nat.add_sub_of_le hj.1, pow_add, <- mul_assoc, h]
  next =>
    intro a b _ _ ha hb
    rw [mul_add, ha, hb]
  next =>
    intro c a _ ha
    rw [mul_smul_comm, ha]

/-- In characteristic zero a matrix whose positive powers have zero trace
is nilpotent. A stabilized tail of powers contains an idempotent acting as
the identity on that tail. Its trace forces the idempotent to vanish. -/
theorem isNilpotent_of_trace_pow_eq_zero [CharZero K] (D : Matrix n n K)
    (h : forall j : Nat, 0 < j -> (D ^ j).trace = 0) : IsNilpotent D := by
  classical
  have ex : Exists fun r : Nat =>
      Exists fun m : Nat => And (0 < m) (Module.finrank K (powerTail D m) = r) :=
    Exists.intro _ (Exists.intro 1 (And.intro Nat.one_pos rfl))
  refine Exists.elim (Nat.find_spec ex) (fun m hm => ?_)
  have le : powerTail D (m + m) <= powerTail D m := by
    apply Submodule.span_mono
    intro y hy
    exact Exists.elim hy fun j hj =>
      Exists.intro j (And.intro (le_trans (Nat.le_add_right m m) hj.1) hj.2)
  have eq : powerTail D (m + m) = powerTail D m := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [hm.2]
    exact Nat.find_min' ex (Exists.intro _ (And.intro (Nat.add_pos_left hm.1 m) rfl))
  have mem : Membership.mem (powerTail D (m + m)) (D ^ m) := by
    rw [eq]
    apply Submodule.subset_span
    exact Exists.intro m (And.intro (le_refl _) rfl)
  refine Exists.elim (tail_factor D m mem) (fun E he => ?_)
  have ht : E.trace = 0 := by
    refine Submodule.span_induction (p := fun y _ => y.trace = 0)
      ?_ (trace_zero _ _) ?_ ?_ he.1
    next =>
      intro y hy
      refine Exists.elim hy (fun j hj => ?_)
      rw [<- hj.2]
      exact h j (lt_of_lt_of_le hm.1 hj.1)
    next =>
      intro a b _ _ ha hb
      rw [trace_add, ha, hb, add_zero]
    next =>
      intro c a _ ha
      rw [trace_smul, ha, smul_zero]
  have hi : IsIdempotentElem (Matrix.toLin' E) := by
    change LinearMap.comp (Matrix.toLin' E) (Matrix.toLin' E) = _
    rw [<- toLin'_mul, tail_fixed D E m he.2 he.1]
  have hz : E = 0 := by
    apply Matrix.toLin'.injective
    rw [map_zero]
    apply (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).mp
    rw [trace_toLin'_eq, ht]
  refine Exists.intro m ?_
  simpa only [hz, zero_mul] using he.2.symm

/-- A member of the algebra generated by a family is nilpotent if all its
short trace tests vanish. No bound on the size of the family is needed. -/
theorem isNilpotent_of_trace_mul_word_eq_zero [CharZero K]
    (f : i -> Matrix n n K) (D : Matrix n n K)
    (hmem : Membership.mem (Submodule.span K
      (Set.range (fun w : List i => (w.map f).prod))) D)
    (h : forall w : List i, w.length < Fintype.card n ^ 2 ->
      (D * (w.map f).prod).trace = 0) : IsNilpotent D := by
  have aux (j : Nat) (w : List i) : (D ^ (j + 1) * (w.map f).prod).trace = 0 := by
    induction j generalizing w with
    | zero =>
      rw [pow_one]
      exact trace_mul_word_eq_zero f D h w
    | succ j ih =>
      rw [pow_succ D (j + 1)]
      refine Submodule.span_induction
        (p := fun x _ => (D ^ (j + 1) * x * (w.map f).prod).trace = 0)
        ?_ ?_ ?_ ?_ hmem
      next =>
        intro x hx
        refine Exists.elim hx (fun v hv => ?_)
        rw [<- hv, mul_assoc, <- List.prod_append, <- List.map_append]
        exact ih _
      next => rw [mul_zero, zero_mul, trace_zero]
      next =>
        intro x y _ _ hx hy
        rw [mul_add, add_mul, trace_add, hx, hy, add_zero]
      next =>
        intro c x _ hx
        rw [mul_smul_comm, smul_mul_assoc, trace_smul, hx, smul_zero]
  apply isNilpotent_of_trace_pow_eq_zero
  intro j hj
  cases j with
  | zero => exact False.elim (Nat.lt_irrefl _ hj)
  | succ j => simpa using aux j []

private def flattenPairs {i : Type*} : List (Prod i i) -> List i
  | [] => []
  | (a, b) :: w => a :: b :: flattenPairs w

private theorem prod_flattenPairs (f : i -> Matrix n n K) (w : List (Prod i i)) :
    And ((flattenPairs w).length = 2 * w.length)
      (((flattenPairs w).map f).prod =
        (w.map (fun p => f p.1 * f p.2)).prod) := by
  induction w with
  | nil => exact And.intro rfl rfl
  | cons p w ih =>
    constructor
    next => simp only [flattenPairs, List.length_cons, ih.1, Nat.mul_succ]
    next => simp only [flattenPairs, List.map_cons, List.prod_cons, ih.2, mul_assoc]

private theorem exists_flattenPairs (w : List i) (h : w.length % 2 = 0) :
    Exists fun v => flattenPairs v = w := by
  match w with
  | [] => exact Exists.intro [] rfl
  | [_] => simp at h
  | a :: b :: t =>
    have ht : t.length % 2 = 0 := by
      simp only [List.length_cons] at h
      omega
    refine Exists.elim (exists_flattenPairs t ht) (fun v hv => ?_)
    exact Exists.intro ((a, b) :: v) (by rw [flattenPairs, hv])

/-- Even words of length less than twice the matrix algebra dimension
suffice to test a distinguished factor against every even word. This
accounts for all odd total lengths without assuming the even tests for
the total product. -/
theorem trace_mul_even_word_eq_zero (f : i -> Matrix n n K) (D : Matrix n n K)
    (h : forall v : List i, v.length % 2 = 0 ->
      v.length < 2 * Fintype.card n ^ 2 -> (D * (v.map f).prod).trace = 0)
    (w : List i) (hw : w.length % 2 = 0) : (D * (w.map f).prod).trace = 0 := by
  refine Exists.elim (exists_flattenPairs w hw) (fun v hv => ?_)
  rw [<- hv, (prod_flattenPairs f v).2]
  apply trace_mul_word_eq_zero
  intro u hu
  rw [<- (prod_flattenPairs f u).2]
  apply h
  next =>
    rw [(prod_flattenPairs f u).1]
    omega
  next =>
    rw [(prod_flattenPairs f u).1]
    omega

/-- A polynomial family of traceless involutions has a three-letter
trace equal to a scalar multiple of a Vandermonde product. -/
theorem trace_three_involutions {A : Type*} [CommRing A] (a b c : A) :
    let S : A -> Matrix (Fin 2) (Fin 2) A := fun t =>
      !![1 - 2 * t, 2; 2 * t * (1 - t), 2 * t - 1]
    And (S a * S a = 1)
      ((S a * S b * S c).trace = -8 * (b - a) * (c - a) * (c - b)) := by
  dsimp only
  constructor
  next =>
    rw [mul_fin_two, one_fin_two]
    congr 3 <;> ring_nf
  next =>
    rw [mul_fin_two, mul_fin_two, trace_fin_two_of]
    ring

omit [DecidableEq n] in
private theorem sub_frame_eq_zero [CharZero K] {j : Type*} [Fintype j] [DecidableEq j]
    (L : Matrix n n K) (T : Matrix n j K) (B : Matrix j n K)
    (hL : L * L = L) (hT : L * T = T) (hB : B * L = B)
    (hBT : B * T = 1) (ht : L.trace = (Fintype.card j : K)) :
    T * B = L := by
  classical
  have he : (L - T * B) * (L - T * B) = L - T * B := by
    rw [sub_mul, mul_sub, mul_sub, hL, <- Matrix.mul_assoc L T B, hT,
      Matrix.mul_assoc T B L, hB,
      <- Matrix.mul_assoc (T * B) T B,
      Matrix.mul_assoc T B T, hBT, Matrix.mul_one, sub_self, sub_zero]
  have hi : IsIdempotentElem (Matrix.toLin' (L - T * B)) := by
    change LinearMap.comp _ _ = _
    rw [<- toLin'_mul, he]
  symm
  apply sub_eq_zero.mp
  apply Matrix.toLin'.injective
  rw [map_zero]
  apply (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).mp
  rw [trace_toLin'_eq, trace_sub, trace_mul_comm, hBT, trace_one, ht, sub_self]

/-- A square trace pairing at the exact dimension of a projected matrix
space recovers that projection. The two probe families may differ. The
explicit inverse uses only the inverse pairing and the original matrices. -/
theorem trace_frame_retraction [CharZero K] {j : Type*} [Fintype j] [DecidableEq j]
    (P : Matrix n n K) (W V : j -> Matrix n n K) (D : Matrix j j K)
    (hp : P * P = P)
    (ht : P.trace * (Fintype.card n : K) = (Fintype.card j : K))
    (hinv : D * Matrix.of (fun a b => (W a * P * V b).trace) = 1) :
    let L : Matrix (Prod n n) (Prod n n) K :=
      Matrix.of (fun a b => if a.2 = b.2 then P a.1 b.1 else 0)
    let T : Matrix (Prod n n) j K := Matrix.of (fun a b => (P * V b) a.1 a.2)
    let U : Matrix j (Prod n n) K := Matrix.of (fun a b => W a b.2 b.1)
    And ((D * U * L) * T = 1) (T * (D * U * L) = L) := by
  intro L T U
  have hl : L * L = L := by
    ext a b
    by_cases h : a.2 = b.2
    next =>
      have hs := congrArg (fun A : Matrix n n K => A a.1 b.1) hp
      simpa [L, mul_apply, Fintype.sum_prod_type, h] using hs
    next => simp [L, mul_apply, Fintype.sum_prod_type, h]
  have hT : L * T = T := by
    ext a b
    have hs := congrArg (fun A : Matrix n n K => A a.1 a.2)
      (show P * (P * V b) = P * V b by rw [<- Matrix.mul_assoc, hp])
    simpa [L, T, mul_apply, Fintype.sum_prod_type] using hs
  have hU : U * T = Matrix.of (fun a b => (W a * P * V b).trace) := by
    ext a b
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_comm, of_apply, Matrix.mul_assoc]
    simp only [U, T, of_apply, trace, diag_apply, mul_apply]
  have htL : L.trace = (Fintype.card j : K) := by
    rw [<- ht]
    simp [L, trace, Fintype.sum_prod_type, Finset.mul_sum, mul_comm]
  have hi : D * U * L * T = 1 := by
    rw [Matrix.mul_assoc, hT, Matrix.mul_assoc, hU, hinv]
  exact And.intro hi (sub_frame_eq_zero L T (D * U * L) hl hT
    (by rw [Matrix.mul_assoc, hl]) hi htL)

section Kronecker

variable {m A : Type*} [Fintype m] [DecidableEq m] [CommSemiring A] [Fintype i]

private theorem sum_pow_words {S : Type*} [Semiring S] (f : i -> S) (k : Nat) :
    (Finset.univ.sum f) ^ k =
      Finset.univ.sum (fun w : Fin k -> i => ((List.ofFn w).map f).prod) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : Equiv (Prod i (Fin k -> i)) (Fin (k + 1) -> i) :=
      Fin.consEquiv (fun _ => i)
    rw [pow_succ', ih, Finset.sum_mul]
    conv => rhs; rw [<- Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [e, Fin.consEquiv, List.ofFn_succ]

omit [Fintype i] in
private theorem kronecker_prod_words (f : i -> Matrix m m A) (g : i -> Matrix n n A)
    (w : List i) :
    (w.map (fun a => kronecker (f a) (g a))).prod =
      kronecker (w.map f).prod (w.map g).prod := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact one_kronecker_one.symm
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    exact (mul_kronecker_mul _ _ _ _).symm

/-- A power trace of the sum of Kronecker products charges the same
ordered word in the two factors, even for different matrix sizes. -/
theorem trace_sum_kronecker_pow (f : i -> Matrix m m A) (g : i -> Matrix n n A) (k : Nat) :
    ((Finset.univ.sum fun a => kronecker (f a) (g a)) ^ k).trace =
      Finset.univ.sum (fun w : Fin k -> i =>
        ((List.ofFn w).map f).prod.trace * ((List.ofFn w).map g).prod.trace) := by
  rw [sum_pow_words, trace_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [kronecker_prod_words]
  exact trace_kronecker _ _

/-- With complex conjugation as the endomorphism, each word contributes
its squared trace modulus. Cancellation occurs inside the trace. -/
theorem trace_sum_kronecker_map_pow (f : i -> Matrix m m A) (s : RingHom A A) (k : Nat) :
    ((Finset.univ.sum fun a => kronecker (f a) (s.mapMatrix (f a))) ^ k).trace =
      Finset.univ.sum (fun w : Fin k -> i =>
        ((List.ofFn w).map f).prod.trace * s ((List.ofFn w).map f).prod.trace) := by
  rw [trace_sum_kronecker_pow f (fun a => s.mapMatrix (f a))]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  have hm (l : List i) : (l.map (fun a => s.mapMatrix (f a))).prod =
      s.mapMatrix (l.map f).prod := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, map_mul]
  rw [hm]
  simp [trace, map_sum]

end Kronecker

end Matrix

end
