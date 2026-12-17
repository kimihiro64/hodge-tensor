/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Tensor restrictions at a finite set of sites

This is the coordinate model of restrictions in Section 3 of OpenAI,
Arithmetic tensor geometry (December 11, 2026). Each site has its own finite
alphabet. Several legs at one site are grouped into a single alphabet.
Local matrices are indexed by output first. Coefficients may lie in any
commutative semiring, including the integers for integral restrictions.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {X Y Z : S -> Type v} {R : Type w}

/-- A coefficient array on a product of coordinate alphabets. -/
abbrev Tensor (R : Type w) (X : S -> Type v) := ((s : S) -> X s) -> R

/-- A separate matrix at each site. Entries have no access to other sites. -/
abbrev LocalMap (R : Type w) (X Y : S -> Type v) :=
  (s : S) -> Y s -> X s -> R

variable [CommSemiring R]

open Classical in
/-- Identity matrices in the chosen local bases. -/
def identity (R : Type w) [CommSemiring R] (X : S -> Type v) : LocalMap R X X :=
  fun _ y x => if x = y then 1 else 0

/-- Compose the matrices at each site, summing out its private index. -/
def compose [forall s, Fintype (Y s)] (g : LocalMap R Y Z) (f : LocalMap R X Y) :
    LocalMap R X Z :=
  fun s z x => Finset.univ.sum fun y => g s z y * f s y x

variable [Fintype S]

/-- The coefficient of one input assignment in one output assignment. -/
def kernel (f : LocalMap R X Y) (y : (s : S) -> Y s) (x : (s : S) -> X s) : R :=
  Finset.univ.prod fun s => f s (y s) (x s)

open Classical in
/-- Sum the contributions of all input assignments. -/
def act [forall s, Fintype (X s)] (f : LocalMap R X Y) (T : Tensor R X) : Tensor R Y :=
  fun y => Finset.univ.sum fun x => kernel f y x * T x

/-- Restriction order with the output as the smaller tensor. -/
def Restricts [forall s, Fintype (X s)] (U : Tensor R Y) (T : Tensor R X) : Prop :=
  Exists fun f : LocalMap R X Y => act f T = U

open Classical in
/-- Only the matching assignment survives the identity kernel. -/
theorem kernelIdentity (R : Type w) [CommSemiring R] (y x : (s : S) -> X s) :
    kernel (identity R X) y x = if x = y then 1 else 0 := by
  by_cases h : x = y
  case pos =>
    subst x
    simp [kernel, identity]
  case neg =>
    have he : Exists fun s => Not (x s = y s) := by
      apply Classical.byContradiction
      intro ht
      exact h (funext fun s => Classical.byContradiction fun hn => ht (Exists.intro s hn))
    have hs := he.choose_spec
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ he.choose)
    simp [identity, hs]

variable [forall s, Fintype (X s)]

/-- The identity restriction preserves every coefficient. -/
theorem actIdentity (T : Tensor R X) : act (identity R X) T = T := by
  classical
  funext x
  simp [act, kernelIdentity]

/-- Every tensor is a restriction of itself. -/
theorem Restricts.refl (T : Tensor R X) : Restricts T T :=
  Exists.intro (identity R X) (actIdentity T)

variable [forall s, Fintype (Y s)]

open Classical in
omit [forall s, Fintype (X s)] in
/-- Expand all intermediate labels at once using distributivity. -/
theorem kernelCompose (g : LocalMap R Y Z) (f : LocalMap R X Y)
    (z : (s : S) -> Z s) (x : (s : S) -> X s) :
    kernel (compose g f) z x =
      Finset.univ.sum fun y => kernel g z y * kernel f y x := by
  unfold kernel compose
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib]

/-- Applying two local maps successively gives their sitewise composition. -/
theorem actCompose (g : LocalMap R Y Z) (f : LocalMap R X Y) (T : Tensor R X) :
    act (compose g f) T = act g (act f T) := by
  classical
  funext z
  simp only [act, kernelCompose, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The restriction relation is transitive for arbitrary finite site alphabets. -/
theorem Restricts.trans {T : Tensor R X} {U : Tensor R Y} {V : Tensor R Z}
    (h : Restricts V U) (k : Restricts U T) : Restricts V T := by
  refine Exists.intro (compose h.choose k.choose) ?_
  rw [actCompose, k.choose_spec, h.choose_spec]

/-- Tensor product, grouping the two coordinates at each site. -/
def tensor (T : Tensor R X) (U : Tensor R Y) :
    Tensor R (fun s => Prod (X s) (Y s)) :=
  fun p => T (fun s => (p s).1) * U (fun s => (p s).2)

variable {D : S -> Type v}

/-- Apply two independent local maps on the grouped indices. -/
def tensorMap (f : LocalMap R X Z) (g : LocalMap R Y D) :
    LocalMap R (fun s => Prod (X s) (Y s)) (fun s => Prod (Z s) (D s)) :=
  fun s p q => f s p.1 q.1 * g s p.2 q.2

/-- The tensor of two restrictions uses a single legal map at each site. -/
theorem actTensor (f : LocalMap R X Z) (g : LocalMap R Y D)
    (T : Tensor R X) (U : Tensor R Y) :
    act (tensorMap f g) (tensor T U) = tensor (act f T) (act g U) := by
  classical
  funext p
  let z := fun s => (p s).1
  let d := fun s => (p s).2
  let A := fun x => kernel f z x * T x
  let B := fun y => kernel g d y * U y
  calc
    _ = Finset.univ.sum (fun q : Prod ((s : S) -> X s) ((s : S) -> Y s) =>
          A q.1 * B q.2) := by
        refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S X Y) _ _ ?_
        intro q
        unfold tensorMap kernel tensor
        rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
        rfl
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [tensor, act, A, B, z, d, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]

/-- Restriction is compatible with grouped tensor products. -/
theorem Restricts.tensorProd {T : Tensor R X} {U : Tensor R Y}
    {V : Tensor R Z} {W : Tensor R D} (f : Restricts V T) (g : Restricts W U) :
    Restricts (tensor V W) (tensor T U) := by
  refine Exists.intro (tensorMap f.choose g.choose) ?_
  rw [actTensor, f.choose_spec, g.choose_spec]

section Blocks

variable {J : Type v} [Fintype J] {A : J -> S -> Type v}
    [forall j s, Fintype (A j s)]

open Classical in
/-- Direct sum with a separate summand label at every site. -/
def blocks (T : (j : J) -> Tensor R (A j)) :
    Tensor R (fun s => Sigma (fun j => A j s)) :=
  fun y => Finset.univ.sum fun j => Finset.univ.sum fun x =>
    if (fun s => Sigma.mk j (x s)) = y then T j x else 0

/-- One local matrix whose columns are the local matrices of the summands. -/
def foldMap (f : (j : J) -> LocalMap R (A j) Z) :
    LocalMap R (fun s => Sigma (fun j => A j s)) Z :=
  fun s z p => f p.1 s z p.2

/-- Folding the summand blocks gives precisely the ordinary sum, including
    all overlaps and cancellations in the coefficient semiring. -/
theorem actBlocks (f : (j : J) -> LocalMap R (A j) Z) (T : (j : J) -> Tensor R (A j)) :
    act (foldMap f) (blocks T) = fun z => Finset.univ.sum fun j => act (f j) (T j) z := by
  classical
  funext z
  unfold act blocks
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_ite, kernel, foldMap]

/-- Sums of restrictions are restrictions of direct sums. -/
theorem Restricts.sum {T : (j : J) -> Tensor R (A j)} {U : J -> Tensor R Z}
    (h : forall j, Restricts (U j) (T j)) :
    Restricts (fun z => Finset.univ.sum fun j => U j z) (blocks T) := by
  refine Exists.intro (foldMap fun j => (h j).choose) ?_
  rw [actBlocks]
  funext z
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (h j).choose_spec z

open Classical in
/-- A deterministic local relabelling, including maps that merge symbols. -/
def send (R : Type w) [CommSemiring R] (e : (s : S) -> X s -> Y s) :
    LocalMap R X Y :=
  fun s y x => if e s x = y then 1 else 0

open Classical in
omit [forall s, Fintype (X s)] [forall s, Fintype (Y s)] in
/-- The simultaneous test for a tuple of local relabellings. -/
theorem kernelSend (R : Type w) [CommSemiring R] (e : (s : S) -> X s -> Y s)
    (x : (s : S) -> X s) (y : (s : S) -> Y s) :
    kernel (send R e) y x = if (fun s => e s (x s)) = y then 1 else 0 :=
  kernelIdentity R y (fun s => e s (x s))

variable {B : J -> S -> Type v} [forall j s, Fintype (B j s)]

open Classical in
omit [Fintype J] in
/-- Coordinate inclusions of the summands are integral restrictions. -/
theorem blockInclusion (U : (j : J) -> Tensor R (B j)) (j : J) :
    Restricts (fun y : (s : S) -> Sigma (fun j => B j s) =>
      Finset.univ.sum fun x => if (fun s => Sigma.mk j (x s)) = y then U j x else 0)
      (U j) := by
  let e : (s : S) -> B j s -> Sigma (fun i => B i s) := fun _ x => Sigma.mk j x
  refine Exists.intro (send R e) ?_
  funext y
  simp [act, kernelSend, e, ite_mul]

/-- Restrictions of the individual summands induce a restriction of the blocks. -/
theorem Restricts.blockSum {T : (j : J) -> Tensor R (A j)} {U : (j : J) -> Tensor R (B j)}
    (h : forall j, Restricts (U j) (T j)) :
    Restricts (blocks U) (blocks T) :=
  Restricts.sum (fun j => (blockInclusion U j).trans (h j))

end Blocks

end TensorGeometry

end
