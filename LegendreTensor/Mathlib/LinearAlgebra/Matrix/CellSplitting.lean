/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.DisjointLayers
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Splitting a simultaneous template into actual copies

Use a pair of rectangular matrices per copy, so that the inclusions
can be tensored before forming the external controlled operator.
All local letters act through the same inclusions.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F K Y : Type} [Field F] [Fintype K] [Fintype Y] [DecidableEq Y]
    {P : K -> Type} [forall k, Fintype (P k)] [forall k, DecidableEq (P k)]

/-- The inclusions and projections give a direct sum on the entire memory. -/
def splits (L : forall k, Matrix Y (P k) F) (U : forall k, Matrix (P k) Y F) : Prop :=
  Finset.univ.sum (fun k => L k * U k) = 1 /\
  (forall k, U k * L k = 1) /\
  forall i j, Not (i = j) -> U i * L j = 0

/-- The dimension with all copies counted equals the memory dimension. -/
theorem splits_card [CharZero F] {L : forall k, Matrix Y (P k) F}
    {U : forall k, Matrix (P k) Y F} (s : splits L U) :
    Finset.univ.sum (fun k => Fintype.card (P k)) = Fintype.card Y := by
  have h := congrArg Matrix.trace s.1
  rw [trace_sum, trace_one] at h
  have e (k : K) : (L k * U k).trace = (Fintype.card (P k) : F) := by
    rw [trace_mul_comm, s.2.1, trace_one]
  simp only [e, <- Nat.cast_sum] at h
  exact Nat.cast_injective (R := F) h

variable {I J : Type} {d : J -> Nat} {m : Nat}

/-- Matrix of one letter of one listed type. -/
def entryMatrix (T : Templates F I d) (j : J) (i : I) :
    Matrix (Fin (d j)) (Fin (d j)) F :=
  LinearMap.toMatrix' (T j i)

/-- Zero joint error gives a single splitting, allowing repetitions
and zero dimensions. The selection is the one in the approximation. -/
theorem exact_splits {T : Templates F I d} {S : Selection J}
    {A : I -> Matrix (Fin m) (Fin m) F} (h : approximant T 0 S A) :
    _root_.Exists fun n : Nat => _root_.Exists fun b : Fin n -> J =>
    _root_.Exists fun L : forall k, Matrix (Fin m) (Fin (d (b k))) F =>
    _root_.Exists fun U : forall k, Matrix (Fin (d (b k))) (Fin m) F =>
      S n b /\ splits L U /\ forall k i, A i * L k = L k * entryMatrix T (b k) i := by
  refine _root_.Exists.elim h fun n hn => _root_.Exists.elim hn fun b hb => ?_
  refine _root_.Exists.elim hb.2 fun e he => _root_.Exists.elim he fun H hh => ?_
  have top := Submodule.eq_top_of_finrank_eq (S := H) (le_antisymm H.finrank_le (by
    rw [Module.finrank_pi, Fintype.card_fin]
    simpa using hh.1))
  let D := fun k => Fin (d (b k)) -> F
  let L := fun k => LinearMap.toMatrix' (e.toLinearMap.comp (LinearMap.single F D k))
  let U := fun k => LinearMap.toMatrix' ((LinearMap.proj k).comp e.symm.toLinearMap)
  have inc (k : Fin n) (v : D k) : (L k).mulVec v = e (Pi.single k v) := by
    simp only [L, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.single_apply]
    rfl
  have proj (k : Fin n) (v : Fin m -> F) : (U k).mulVec v = e.symm v k := by
    simp only [U, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  refine _root_.Exists.intro n (_root_.Exists.intro b (_root_.Exists.intro L
    (_root_.Exists.intro U (And.intro hb.1 (And.intro ?_ ?_)))))
  next =>
    refine And.intro ?_ (And.intro ?_ ?_)
    next =>
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [Matrix.sum_mulVec, Matrix.one_mulVec]
      simp only [<- Matrix.mulVec_mulVec, inc, proj, <- map_sum,
        Finset.univ_sum_single, e.apply_symm_apply]
    next =>
      intro k
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [<- Matrix.mulVec_mulVec, inc, proj, e.symm_apply_apply, Pi.single_eq_same,
        Matrix.one_mulVec]
    next =>
      intro k j ne
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [<- Matrix.mulVec_mulVec, inc, proj, e.symm_apply_apply, Pi.single_eq_of_ne ne,
        Matrix.zero_mulVec]
  next =>
    intro k i
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [<- Matrix.mulVec_mulVec, <- Matrix.mulVec_mulVec, inc, inc,
      entryMatrix, LinearMap.toMatrix'_mulVec, hh.2 i _ (by rw [top]; exact Submodule.mem_top)]
    apply congrArg e
    funext l
    by_cases eq : l = k
    next => subst l; simp
    next => simp [Pi.single_eq_of_ne eq]

section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Multiplication of rectangular products with dependent local indices. -/
theorem parallelMap_mul {A B D : C -> Type} [forall c, Fintype (B c)]
    (M : forall c, Matrix (A c) (B c) F) (N : forall c, Matrix (B c) (D c) F) :
    parallelMap M * parallelMap N = parallelMap (fun c => M c * N c) := by
  ext u v
  simp only [parallelMap, Matrix.mul_apply, Matrix.of_apply, <- Finset.prod_mul_distrib,
    Fintype.prod_sum]

/-- Tensor the inclusions and projections for each combination of actual
copies. Distinct combinations differ at a cell with zero cross product. -/
theorem parallel_splits {n : C -> Nat} {Q : forall c, Fin (n c) -> Type}
    [forall c i, Fintype (Q c i)] [forall c i, DecidableEq (Q c i)]
    (L : forall c i, Matrix (Fin m) (Q c i) F) (U : forall c i, Matrix (Q c i) (Fin m) F)
    (h : forall c, splits (L c) (U c)) :
    splits (P := fun k : (c : C) -> Fin (n c) => (c : C) -> Q c (k c))
      (fun k => parallelMap fun c => L c (k c)) (fun k => parallelMap fun c => U c (k c)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    simp only [parallelMap_mul]
    rw [<- parallel_id (P := fun _ : C => Fin m)]
    ext u v
    simp only [Matrix.sum_apply, parallelMap, Matrix.of_apply]
    have eq (c : C) : (1 : Matrix (Fin m) (Fin m) F) (u c) (v c) =
        Finset.univ.sum fun i => (L c i * U c i) (u c) (v c) := by
      rw [<- (h c).1, Matrix.sum_apply]
    simp only [eq, Fintype.prod_sum]
  next =>
    intro k
    rw [parallelMap_mul]
    simp only [fun c => (h c).2.1 (k c), parallel_id]
  next =>
    intro i j ne
    have diff : _root_.Exists fun c => Not (i c = j c) := by
      by_contra! eq
      exact ne (funext eq)
    refine _root_.Exists.elim diff fun c hc => ?_
    rw [parallelMap_mul]
    ext u v
    simp only [parallelMap, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [(h c).2.2 _ _ hc, Matrix.zero_apply])

end

end
end Matrix.Joint
