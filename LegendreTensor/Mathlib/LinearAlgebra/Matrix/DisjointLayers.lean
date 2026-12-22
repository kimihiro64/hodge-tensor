/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.JointTemplates
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankProduct

/-!
# Joint rank loss for products of disjoint reads

A layer is a linear combination of parallel local operators. All terms
use at most one operator per cell. The external register may be acted
on arbitrarily. The error is charged on the product of the local good
subspaces, before summing the terms and composing the layers.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {C W I D V : Type} [Fintype C] [DecidableEq C]
  [Fintype W] [DecidableEq W] [Fintype D] {m r : Nat}

section
variable {F : Type} [CommSemiring F]

/-- Entrywise formula for applying one rectangular matrix per cell. -/
def parallelMap {P Q : C -> Type} (B : forall c, Matrix (P c) (Q c) F) :
    Matrix ((c : C) -> P c) ((c : C) -> Q c) F :=
  Matrix.of fun u v => Finset.univ.prod fun c => B c (u c) (v c)

private theorem parallel_mul {P Q R : C -> Type} [forall c, Fintype (Q c)]
    (B : forall c, Matrix (P c) (Q c) F) (L : forall c, Matrix (Q c) (R c) F) :
    parallelMap B * parallelMap L = parallelMap (fun c => B c * L c) := by
  ext u v
  simp only [parallelMap, Matrix.mul_apply, Matrix.of_apply, <- Finset.prod_mul_distrib,
    Fintype.prod_sum]

omit [DecidableEq C] in
theorem parallel_id {P : C -> Type} [forall c, DecidableEq (P c)] :
    parallelMap (fun c => (1 : Matrix (P c) (P c) F)) = 1 := by
  ext u v
  simp only [parallelMap, Matrix.of_apply, Matrix.one_apply, Finset.prod_ite_zero,
    Finset.mem_univ, forall_const, Finset.prod_const_one, funext_iff]

/-- Each term chooses one local letter at a cell or leaves it untouched. -/
def layer (w : D -> C -> Option I) (R : D -> Matrix W W F)
    (A : C -> I -> Matrix (Fin m) (Fin m) F) :
    Matrix (Prod W (C -> Fin m)) (Prod W (C -> Fin m)) F :=
  Finset.univ.sum fun k => kronecker (R k) (parallelMap fun c =>
    (w k c).elim 1 (A c))

end

variable {F : Type} [Field F]

private theorem restrict_layer {P : C -> Type} (w : D -> C -> Option I)
    (R : D -> Matrix W W F) (A B : C -> I -> Matrix (Fin m) (Fin m) F)
    (L : forall c, Matrix (Fin m) (P c) F)
    (same : forall c i, A c i * L c = B c i * L c) :
    (layer w R A - layer w R B) * kronecker (1 : Matrix W W F) (parallelMap L) = 0 := by
  rw [Matrix.sub_mul, sub_eq_zero]
  unfold layer
  rw [Matrix.sum_mul, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  unfold kronecker
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, parallel_mul, parallel_mul]
  congr 2
  funext c
  cases w k c with
  | none => rfl
  | some i => exact same c i

/-- Every term shares the same right kernel for the error. -/
theorem layer_error (w : D -> C -> Option I) (R : D -> Matrix W W F)
    (A B : C -> I -> Matrix (Fin m) (Fin m) F) {d : C -> Nat}
    (L : forall c, Matrix (Fin m) (Fin (d c)) F)
    (U : forall c, Matrix (Fin (d c)) (Fin m) F) (inv : forall c, U c * L c = 1)
    (size : forall c, m <= d c + r)
    (same : forall c i, A c i * L c = B c i * L c) :
    (layer w R A - layer w R B).rank <=
      Fintype.card W * m ^ Fintype.card C - Fintype.card W * (m-r) ^ Fintype.card C := by
  have lo := rank_mul_le_right (parallelMap U) (parallelMap L)
  rw [parallel_mul] at lo
  simp only [inv, parallel_id, rank_one, Fintype.card_pi, Fintype.card_fin] at lo
  have a : (m-r) ^ Fintype.card C <= (parallelMap L).rank := by
    refine le_trans ?_ lo
    simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod (s := Finset.univ) (f := fun _ : C => m-r) (g := d)
        (fun c _ => Nat.sub_le_iff_le_add.mpr (size c))
  have h := rank_add_rank_le_card_of_mul_eq_zero (restrict_layer w R A B L same)
  rw [rank_kronecker, rank_one, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  have b := Nat.mul_le_mul_left (Fintype.card W) a
  omega

omit [DecidableEq W] in
private theorem plus_rank (A B : Matrix W W F) :
    (A+B).rank <= A.rank + B.rank := by
  let P := LinearMap.range A.mulVecLin
  let Q := LinearMap.range B.mulVecLin
  have h : LinearMap.range (A+B).mulVecLin <= P + Q := by
    rintro _ h
    refine Exists.elim h fun x e => ?_
    rw [<- e]
    exact Submodule.mem_sup.mpr (Exists.intro (A.mulVec x) (And.intro (Exists.intro x rfl)
      (Exists.intro (B.mulVec x) (And.intro (Exists.intro x rfl) (Matrix.add_mulVec A B x).symm))))
  exact (Submodule.finrank_mono h).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq P Q))

/-- A fresh charge per layer allows reuse of cells with no invariance assumption. -/
theorem ordered_error (a b : V -> Matrix W W F) (vs : List V)
    {n : Nat} (h : forall v, (a v - b v).rank <= n) :
    ((vs.map a).prod - (vs.map b).prod).rank <= vs.length * n := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    let x := (vs.map a).prod
    let y := (vs.map b).prod
    have e : a v * x - b v * y = (a v - b v)*x + b v*(x-y) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
    rw [e, Nat.add_comm]
    exact (plus_rank _ _).trans (Nat.add_le_add
      ((rank_mul_le_left _ _).trans (h v)) ((rank_mul_le_right _ _).trans ih))

/-- A genuine block tuple and an approximant agree on a single split
column space. The same inclusion works for every letter. -/
theorem split_columns {J : Type} {d : J -> Nat} {T : Templates F I d}
    {S : Selection J} {A : I -> Matrix (Fin m) (Fin m) F}
    (h : approximant T r S A) :
    Exists fun B : I -> Matrix (Fin m) (Fin m) F =>
    Exists fun k : Nat =>
    Exists fun L : Matrix (Fin m) (Fin k) F =>
    Exists fun U : Matrix (Fin k) (Fin m) F =>
      approximant T 0 S B /\ U * L = 1 /\ m <= k + r /\
      forall i, A i * L = B i * L := by
  refine Exists.elim h fun n hn => Exists.elim hn fun b hb => ?_
  refine Exists.elim hb.2 fun e he => Exists.elim he fun H hh => ?_
  let E : I -> Module.End F (Fin m -> F) := fun i =>
    { toFun := fun v => e (fun j => T (b j) i (e.symm v j))
      map_add' := by
        intro x y
        simp only [map_add, Pi.add_apply]
        rw [<- map_add]
        rfl
      map_smul' := by
        intro c x
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        rw [<- map_smul]
        rfl }
  let B := fun i => LinearMap.toMatrix' (E i)
  have act (i : I) (v : (j : Fin n) -> Fin (d (b j)) -> F) :
      (B i).mulVec (e v) = e (fun j => T (b j) i (v j)) := by
    simp [B, E, LinearMap.toMatrix'_mulVec]
  let u := (Module.finBasis F H).equivFun.symm
  let f := H.subtype.comp u.toLinearMap
  have inj : Function.Injective f := H.subtype_injective.comp u.injective
  refine Exists.elim (LinearMap.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.mpr inj)) fun g hg => ?_
  refine Exists.intro B (Exists.intro (Module.finrank F H) (Exists.intro (LinearMap.toMatrix' f)
    (Exists.intro (LinearMap.toMatrix' g) (And.intro ?_ (And.intro ?_ (And.intro hh.1 ?_))))))
  next =>
    refine Exists.intro n (Exists.intro b (And.intro hb.1 (Exists.intro e
      (Exists.intro (Submodule.span F Set.univ) (And.intro ?_ (fun i v _ => act i v))))))
    rw [Submodule.span_univ]
    open Module in
      rw [finrank_top, finrank_pi, Fintype.card_fin, add_zero]
  next => rw [<- LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  next =>
    intro i
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [<- Matrix.mulVec_mulVec, <- Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    let y := f (Pi.single j 1)
    have hy : Membership.mem H (e (e.symm y)) := by
      rw [e.apply_symm_apply]
      exact (u (Pi.single j 1)).property
    have eq := (hh.2 i _ hy).trans (act i (e.symm y)).symm
    rw [e.apply_symm_apply] at eq
    exact eq

/-- Composing layers reuses the same exact templates, charging a new
rank loss per layer. There is no factor for the number of terms. -/
theorem block_product {J : Type} {d : J -> Nat} {T : Templates F I d}
    {S : C -> Selection J} {A : C -> I -> Matrix (Fin m) (Fin m) F}
    (w : V -> D -> C -> Option I) (R : V -> D -> Matrix W W F) (vs : List V)
    (h : forall c, approximant T r (S c) (A c)) :
    Exists fun B : C -> I -> Matrix (Fin m) (Fin m) F =>
      (forall c, approximant T 0 (S c) (B c)) /\
      ((vs.map fun v => layer (w v) (R v) A).prod -
        (vs.map fun v => layer (w v) (R v) B).prod).rank <=
      vs.length * (Fintype.card W * m ^ Fintype.card C -
        Fintype.card W * (m-r) ^ Fintype.card C) := by
  choose B k L U hB using fun c => split_columns (h c)
  refine Exists.intro B (And.intro (fun c => (hB c).1) ?_)
  refine ordered_error _ _ vs (fun v => ?_)
  exact layer_error (w v) (R v) A B L U (fun c => (hB c).2.1)
    (fun c => (hB c).2.2.1) (fun c => (hB c).2.2.2)

end
end Matrix.Joint
