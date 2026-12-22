/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TopChart

/-!
# Algebraic detection of every nonzero top-degree observer
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

section Detection

variable {T : TopCat.{0}} [CompactSpace T] [T2Space T] {d : Nat}

private theorem empty_group (Y : TopCat.{0}) [IsEmpty Y] (n : Nat) :
    Subsingleton (Homology Rat Y n) := by
  have hz : Limits.IsZero (SingularChainComplex Rat Y) := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro i
    apply SSet.chainComplex_hom_ext
    intro a
    exact isEmptyElim ((Y.toSSetObjEquiv _) a Convexity.StdSimplex.barycenter)
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((HomologicalComplex.homologyFunctor _ _ n).map_isZero hz)

/-- A nonzero observer in top degree must miss the complement of
one closed chart neighborhood. No exceptional set is supplied. -/
theorem missed_chart
    (charts : forall a : T, Exists fun e : OpenPartialHomeomorph (Fin d -> Real) T =>
      e.source = Set.univ /\ Membership.mem e.target a)
    (n : Nat) (pos : 0 < n) (high : d <= n)
    (x : OpenGroup n (Top.top : Opens T)) (nz : Not (x = 0)) :
    Exists fun U : Opens T =>
      Not (representedIn n U Top.top x) /\
      Exists fun e : OpenPartialHomeomorph (Fin d -> Real) T =>
        e.source = Set.univ /\ Set.compl (U : Set T) <= e.target := by
  classical
  have shrink (a : T) : Exists fun U : Opens T =>
      Membership.mem (interior (Set.compl (U : Set T))) a /\
      Exists fun e : OpenPartialHomeomorph (Fin d -> Real) T =>
        e.source = Set.univ /\ Set.compl (U : Set T) <= e.target := by
    refine Exists.elim (charts a) fun e he => ?_
    refine Exists.elim (exists_mem_nhds_isClosed_subset
      (e.open_target.mem_nhds he.2)) fun K hK => ?_
    let U := Opens.mk (Set.compl K) hK.2.1.isOpen_compl
    have eq : Set.compl (U : Set T) = K := compl_compl K
    refine Exists.intro U ?_
    rw [eq]
    exact And.intro (mem_interior_iff_mem_nhds.mpr hK.1) (Exists.intro e
      (And.intro he.1 hK.2.2))
  refine Exists.elim (Classical.axiomOfChoice shrink) fun U hu => ?_
  by_contra fail
  have all (a : T) : representedIn n (U a) Top.top x := by
    by_contra h
    exact fail (Exists.intro (U a) (And.intro h (hu a).2))
  let V (a : T) := interior (Set.compl (U a : Set T))
  have cover : Set.univ <= Set.iUnion V := fun a _ =>
    Set.mem_iUnion.mpr (Exists.intro a (hu a).1)
  refine Exists.elim (isCompact_univ.elim_finite_subcover V (fun _ => isOpen_interior)
    cover) fun s hs => ?_
  have glue (t : Finset T) : representedIn n (t.inf U) Top.top x := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      exact representedIn_self _ _ _
    | @insert a t _ ih =>
      rw [Finset.inf_insert]
      apply representedIn_inf n (all a) ih
      intro _
      refine Exists.elim (hu a).2 fun e he => ?_
      apply chart_injective e he.1 _ _ n pos high
      exact fun z hz => he.2 (fun h => hz (Or.inl h))
  have empty : IsEmpty ((Opens.toTopCat T).obj (s.inf U)) := by
    constructor
    intro z
    refine Exists.elim (Set.mem_iUnion.mp (hs (show Membership.mem Set.univ z.val from trivial)))
      fun a ha => Exists.elim (Set.mem_iUnion.mp ha) fun mem hit => ?_
    exact (interior_subset hit) ((show s.inf U <= U a from Finset.inf_le mem) z.property)
  refine Exists.elim (glue s) fun _ hy => Exists.elim hy fun y eq => ?_
  apply nz
  rw [<- eq, (empty_group _ n).elim y 0, map_zero]

end Detection

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

omit [IsProjective X.hom] in
/-- The real charts used for the finite cover come from the given
smooth complex scheme. The real dimension is twice its dimension. -/
private theorem real_charts (a : ComplexPoint X) :
    Exists fun e : OpenPartialHomeomorph (Fin (dim X.left * 2) -> Real) (ComplexPoint X) =>
      e.source = Set.univ /\ Membership.mem e.target a := by
  let d := dim X.left
  let c := localChart X d a
  have h := mem_localChart_source X d a
  let e := chartModelEmbedding d c a h
  have full : e.source = Set.univ := chartModelEmbedding_source d c a h
  refine Exists.intro ((complexRealHomeomorph d).symm.transOpenPartialHomeomorph e) ?_
  rw [Homeomorph.transOpenPartialHomeomorph_source, full, Set.preimage_univ,
    Homeomorph.transOpenPartialHomeomorph_target]
  refine And.intro rfl ?_
  have mem := e.map_source (show Membership.mem e.source 0 by rw [full]; trivial)
  have eq : e 0 = a := chartModelEmbedding_zero d c a h
  rw [eq] at mem
  exact mem

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1500000 in
/-- Every nonzero observer in top positive degree is detected by a
point of the variety. Its component has exact scalar cost one. -/
theorem top_repair (p : Nat) (pos : 0 < p) (top : p = dim X.left)
    (x : PeriodDomain X p) (nz : Not (x = 0)) :
    Exists fun y : ComplexPoint X => centralRepair X p (CategoryStruct.id X) y x := by
  have high : dim X.left * 2 <= 2*p := by omega
  refine Exists.elim (missed_chart (T := TopCat.of (ComplexPoint X))
    (real_charts X) (2*p) (by omega) high x nz) fun U hu =>
      Exists.elim hu.2 fun e he => ?_
  let c := (Homeomorph.uniqueProd Unit (Fin (dim X.left * 2) -> Real)).transOpenPartialHomeomorph e
  have full : c.source = Set.univ := by
    rw [Homeomorph.transOpenPartialHomeomorph_source, he.1, Set.preimage_univ]
  let t := c (Unit.unit, 0)
  let i := CategoryStruct.id X
  have fix (a : Unit) : Point.map i (c (a, 0)) = t := by cases a; rfl
  exact Exists.intro t (repair_missed X p i U c full t fix he.2 top.le x hu.1)

/-- The local arithmetic comparison has positive margin for every
normalized reduced transition in top degree, without a chart hypothesis. -/
theorem top_transition (p : Nat) (pos : 0 < p) (top : p = dim X.left)
    (e : Hypercohomology X (reducedForms X p) ((2*p : Nat) - (1 : Int)))
    (x : PeriodDomain X p) (one : rationalPeriod X p (reducedBetti X p pos e) x = 1) :
    scalarRepair X p x /\ patchSaving X p x := by
  have nz : Not (x = 0) := by
    intro eq
    rw [eq] at one
    exact one_ne_zero (one.symm.trans (map_zero _))
  refine Exists.elim (top_repair X p pos top x nz) fun _ h => ?_
  exact h.2.2.2

/-- In fact all rational Betti classes in degree twice the dimension
are in the span of point classes for positive dimension. -/
theorem top_span (p : Nat) (pos : 0 < p) (top : p = dim X.left) (v : AmbientClass X (2*p)) :
    Membership.mem (algebraicCycleClassSpan X p) v := by
  apply (algebraic_iff_lift_tests X p v).mpr
  intro x lift
  by_cases eq : x = 0
  next => rw [eq]; exact map_zero _
  next =>
    refine Exists.elim (top_repair X p pos top x eq) fun _ h => ?_
    exact False.elim ((patchSaving_iff X p x).mp h.2.2.2.2 lift)

theorem top_inclusion (p : Nat) (pos : 0 < p) (top : p = dim X.left) :
    hodgeClasses Rat X p <= algebraicCycleClassSpan X p :=
  fun v _ => top_span X p pos top v


private theorem above_moves {T : TopCat.{0}} [CompactSpace T]
    (p d : Nat) (pos : 0 < p) (above : d < 2*p)
    (U : Opens T) (e : OpenPartialHomeomorph (Fin d -> Real) T)
    (full : e.source = Set.univ) (cover : Set.compl (U : Set T) <= e.target)
    (x : OpenGroup (2*p) (Top.top : Opens T)) : representedIn (2*p) U Top.top x := by
  let V := Opens.mk e.target e.open_target
  have all : Max.max V U = Top.top := by
    apply top_unique
    intro a _
    by_cases h : Membership.mem U a
    next => exact Or.inr h
    next => exact Or.inl (cover h)
  have sub : Subsingleton (OpenGroup (2*p-1) (Min.min V U)) := by
    rw [inf_comm]
    exact chart_intersection_zero e full U cover _ (by omega) (by omega)
  have image : Set.image e Set.univ = (V : Set T) := by
    rw [<- full]
    exact e.image_source_eq_target
  let equiv := e.homeomorphOfImageSubsetSource (show Set.univ <= e.source from full.ge) image
  let h := (Homeomorph.Set.univ (Fin d -> Real)).symm.trans equiv
  letI cv : ContractibleSpace V := h.symm.contractibleSpace
  have ct : ContractibleSpace (cutPair V U).fst := inferInstanceAs (ContractibleSpace V)
  have lift (y : OpenGroup (2*p) (Max.max V U)) : representedIn (2*p) U (Max.max V U) y := by
    refine Exists.elim (match_from_union p pos U V y) fun z hz =>
      Exists.elim hz fun a ha => ?_
    have zero : a = 0 := boundary_one_to_one (cutPair V U) p pos (sub.elim _ _)
    rw [zero] at ha
    have vanish := ha.2.symm.trans (map_zero _)
    exact Exists.intro le_sup_right ((relativeProjection_eq_zero_iff
      (nestedPair (show U <= Max.max V U from le_sup_right)) (2*p) y).mp vanish)
  rw [all] at lift
  exact lift x

theorem high_observer_zero (p : Nat) (pos : 0 < p) (above : dim X.left < p)
    (x : PeriodDomain X p) : x = 0 := by
  by_contra nz
  refine Exists.elim (missed_chart (T := TopCat.of (ComplexPoint X))
    (real_charts X) (2*p) (by omega) (by omega) x nz) fun U hu =>
      Exists.elim hu.2 fun e he => hu.1 (above_moves p (dim X.left * 2) pos (by omega) U e he.1 he.2 x)

theorem upper_span (p : Nat) (pos : 0 < p) (high : dim X.left <= p)
    (v : AmbientClass X (2*p)) : Membership.mem (algebraicCycleClassSpan X p) v := by
  rcases high.eq_or_lt with eq | above
  next => exact top_span X p pos eq.symm v
  next =>
    apply (algebraic_iff_lift_tests X p v).mpr
    intro x _
    rw [high_observer_zero X p pos above x]
    exact map_zero _

/-- In and above the top positive degree the signed gap is zero. -/
theorem upper_gap (p : Nat) (pos : 0 < p) (high : dim X.left <= p)
    (g : FiltrationForm X p) (good : detectsFiltration X p g) :
    jointRank X p g = scalarRank X p g := by
  have full : capturedHodge X p = hodgeClasses Rat X p :=
    inf_eq_left.mpr (fun v _ => upper_span X p pos high v)
  have eq := detector_gap X p g good
  rw [full] at eq
  exact Nat.cast_injective (R := Int) (sub_eq_zero.mp (eq.trans (sub_self _)))

/-- Apply the actual top-degree savings in the full Hodge criterion.
Only normalized observers in strictly intermediate codimension remain. -/
theorem hodge_iff_interior :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (pos : 0 < q), q < dim Y.left ->
        forall (e : Hypercohomology Y (reducedForms Y q) ((2*q : Nat) - (1 : Int)))
          (x : PeriodDomain Y q),
          rationalPeriod Y q (reducedBetti Y q pos e) x = 1 -> patchSaving Y q x := by
  rw [hodge_iff_reduced]
  constructor
  next => intro all Y _ _ _ q pos _; exact all Y q pos
  next =>
    intro inner Y _ _ _ q pos e x one
    rcases lt_trichotomy q (dim Y.left) with lt | eq | gt
    next => exact inner Y q pos lt e x one
    next => exact (top_transition Y q pos eq e x one).2
    next =>
      rw [high_observer_zero Y q pos gt x] at one
      exact False.elim (one_ne_zero (one.symm.trans (map_zero _)))

end
end LegendreTensor.Hodge
