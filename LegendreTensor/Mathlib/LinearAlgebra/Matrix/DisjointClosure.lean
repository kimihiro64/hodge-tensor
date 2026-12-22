/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.DisjointLayers

/-!
# Passing a disjoint memory computation through simultaneous closure

Freeze all but one cell and substitute the variable tuple for that
cell. Entrywise polynomiality allows replacement in every occurrence,
including repeated reads at different times.
-/

set_option autoImplicit false

namespace Matrix.Joint
noncomputable section

variable {F G C W I D V J : Type} [Fintype C] [DecidableEq C]
  [Fintype W] [DecidableEq W] [Fintype D] {m r : Nat}

private theorem map_layer [CommSemiring F] [CommSemiring G] (f : RingHom F G)
    (w : D -> C -> Option I) (R : D -> Matrix W W F)
    (A : C -> I -> Matrix (Fin m) (Fin m) F) :
    f.mapMatrix (layer w R A) =
      layer w (fun k => f.mapMatrix (R k)) (fun c i => f.mapMatrix (A c i)) := by
  unfold layer
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  ext u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, kronecker, kroneckerMap_apply,
    parallelMap, Matrix.of_apply, map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro c _
  cases w k c with
  | none => simp [Matrix.one_apply, apply_ite f]
  | some i => rfl

variable [Field F] {d : J -> Nat} {T : Templates F I d} {S : C -> Selection J}

private theorem subst_test {P Q : Type} (a : P -> F)
    (b : Q -> MvPolynomial P F) (p : MvPolynomial Q F) :
    MvPolynomial.eval a (MvPolynomial.aeval b p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (b i)) p := by
  have e : (MvPolynomial.eval a).comp (MvPolynomial.aeval b).toRingHom =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (b i)) := by
    ext i <;> simp
  exact DFunLike.congr_fun e p

/-- Vanishing on all simultaneous choices propagates to the product
of the individual closures. No topology on a function space is used. -/
theorem closure_layers (w : V -> D -> C -> Option I) (R : V -> D -> Matrix W W F)
    (vs : List V) (A : C -> I -> Matrix (Fin m) (Fin m) F)
    (h : forall c, inClosure T r (S c) (A c))
    (p : MvPolynomial (Prod (Prod W (C -> Fin m)) (Prod W (C -> Fin m))) F)
    (vanish : forall B : C -> I -> Matrix (Fin m) (Fin m) F,
      (forall c, approximant T r (S c) (B c)) ->
      MvPolynomial.eval (fun u => (vs.map fun v => layer (w v) (R v) B).prod u.1 u.2) p = 0) :
    MvPolynomial.eval (fun u => (vs.map fun v => layer (w v) (R v) A).prod u.1 u.2) p = 0 := by
  suffices aux : forall s : Finset C, forall B : C -> I -> Matrix (Fin m) (Fin m) F,
      (forall c, Membership.mem s c -> B c = A c) ->
      (forall c, Not (Membership.mem s c) -> approximant T r (S c) (B c)) ->
      MvPolynomial.eval (fun u => (vs.map fun v => layer (w v) (R v) B).prod u.1 u.2) p = 0 by
    exact aux Finset.univ A (fun _ _ => rfl) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B _ hb
    exact vanish B (fun c => hb c (Finset.notMem_empty c))
  | @insert c s hc ih =>
    intro B ha hb
    let P := MvPolynomial (Prod I (Prod (Fin m) (Fin m))) F
    let L : C -> I -> Matrix (Fin m) (Fin m) P := fun z i =>
      if z = c then Matrix.of (fun a b => MvPolynomial.X (i,a,b))
      else (B z i).map MvPolynomial.C
    let N := (vs.map fun v => layer (w v) (fun k => (R v k).map MvPolynomial.C) L).prod
    let q := MvPolynomial.aeval (fun u : Prod (Prod W (C -> Fin m)) (Prod W (C -> Fin m)) =>
      N u.1 u.2) p
    have subst (Y : I -> Matrix (Fin m) (Fin m) F) :
        MvPolynomial.eval (fun u : Prod I (Prod (Fin m) (Fin m)) => Y u.1 u.2.1 u.2.2) q =
          MvPolynomial.eval (fun u => (vs.map fun v =>
            layer (w v) (R v) (Function.update B c Y)).prod u.1 u.2) p := by
      let f := MvPolynomial.eval (fun u : Prod I (Prod (Fin m) (Fin m)) => Y u.1 u.2.1 u.2.2)
      have left (v : V) (k : D) : f.mapMatrix ((R v k).map MvPolynomial.C) = R v k := by
        ext a b
        simp [f]
      have right (z : C) (i : I) : f.mapMatrix (L z i) = Function.update B c Y z i := by
        ext a b
        by_cases eq : z = c <;> simp [L, f, eq, Function.update]
      have eq : f.mapMatrix N =
          (vs.map fun v => layer (w v) (R v) (Function.update B c Y)).prod := by
        simp only [N, map_list_prod, List.map_map, Function.comp_def, map_layer, left, right]
      unfold q
      rw [subst_test, <- eq]
      rfl
    have result := h c q (by
      intro Y hy
      rw [subst]
      apply ih
      next =>
        intro z hz
        rw [Function.update_of_ne (by rintro rfl; contradiction)]
        exact ha z (Finset.mem_insert_of_mem hz)
      next =>
        intro z hz
        by_cases e : z = c
        next => subst z; rw [Function.update_self]; exact hy
        next => rw [Function.update_of_ne e]; exact hb z (by simp [e, hz]))
    rw [subst, <- ha c (Finset.mem_insert_self c s), Function.update_eq_self] at result
    exact result

/-- The actual computation is in the closure of computations with
zero local error and a single rank correction on their output. -/
theorem closure_error (w : V -> D -> C -> Option I) (R : V -> D -> Matrix W W F)
    (vs : List V) (A : C -> I -> Matrix (Fin m) (Fin m) F)
    (h : forall c, inClosure T r (S c) (A c))
    (p : MvPolynomial (Prod (Prod W (C -> Fin m)) (Prod W (C -> Fin m))) F)
    (vanish : forall B : C -> I -> Matrix (Fin m) (Fin m) F,
      (forall c, approximant T 0 (S c) (B c)) ->
      forall E : Matrix (Prod W (C -> Fin m)) (Prod W (C -> Fin m)) F,
        E.rank <= vs.length * (Fintype.card W * m ^ Fintype.card C -
          Fintype.card W * (m-r) ^ Fintype.card C) ->
        MvPolynomial.eval (fun u =>
          ((vs.map fun v => layer (w v) (R v) B).prod + E) u.1 u.2) p = 0) :
    MvPolynomial.eval (fun u => (vs.map fun v => layer (w v) (R v) A).prod u.1 u.2) p = 0 := by
  refine closure_layers w R vs A h p ?_
  intro B hb
  refine Exists.elim (block_product w R vs hb) fun L hl => ?_
  have e := vanish L hl.1 _ hl.2
  rw [add_sub_cancel] at e
  exact e

end
end Matrix.Joint
