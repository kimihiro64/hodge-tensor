/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LevelTests

/-!
# Coordinates of the actual analytic charts as algebraic level probes
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "sectionsSpec" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme "\u0393SpecIso")

local macro "imageOfOpen" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.Opens "\u03b9_image_top")

variable (X : CycleBase) (O : X.left.Opens)

abbrev LocalSection := X.left.presheaf.obj (Opposite.op O)

private def constSection (a : Complex) : LocalSection X O :=
  let s := X.hom.appTop ((sectionsSpec (CommRingCat.of Complex)).inv a)
  X.left.presheaf.map (homOfLE (show O <= Top.top from le_top)).op s

private theorem const_value (a : Complex) (z : ComplexPoint X)
    (hz : Membership.mem (Point.overOpen (X := X) O) z) :
    Point.evaluate O (constSection X O a) z = a := by
  let e := sectionsSpec (CommRingCat.of Complex)
  unfold constSection
  rw [<- Point.evaluate_res (show O <= Top.top from le_top) _ z hz,
    evaluate_top_eq_appTop]
  change e.hom ((CategoryStruct.comp X.hom.appTop z.left.appTop) (e.inv a)) = a
  have triangle : CategoryStruct.comp z.left X.hom =
      CategoryStruct.id (Spec (CommRingCat.of Complex)) := Over.w z
  rw [<- Scheme.Hom.comp_appTop, triangle, Scheme.Hom.id_appTop]
  simp

variable (V : Opens (TopCat.of (ComplexPoint X)))
    (inside : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)

include inside in
theorem section_levels (s : LocalSection X O) :
    closedLevels X V (fun y => Point.evaluate O s y.val) := by
  intro a
  let b := s - constSection X O a
  let D := X.left.basicOpen b
  refine Exists.intro (Closeds.mk (Set.compl (D : Set X.left)) D.isOpen.isClosed_compl) ?_
  intro y
  change Not (Membership.mem (Point.overOpen (X := X) D) y.val) <-> _
  rw [Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero b y.val (inside y), not_not]
  let w : Point.OverOpen (X := X) O := Subtype.mk y.val (inside y)
  have eq : Point.evaluate O b y.val =
      Point.evaluate O s y.val - Point.evaluate O (constSection X O a) y.val := by
    change Point.evaluate O b w.val =
      Point.evaluate O s w.val - Point.evaluate O (constSection X O a) w.val
    rw [<- Point.evaluationHom_apply O w, <- Point.evaluationHom_apply O w,
      <- Point.evaluationHom_apply O w]
    exact map_sub (Point.evaluationHom O w).hom s (constSection X O a)
  rw [eq, const_value X O a y.val (inside y), sub_eq_zero]

include inside in
private theorem continuous_value (s : LocalSection X O) :
    Continuous (fun y : V => Point.evaluate O s y.val) := by
  rw [continuous_def]
  intro W hw
  have op := Point.isOpen_overOpen_inter_preimage (X := X) O s W hw
  have eq : Set.preimage (fun y : V => Point.evaluate O s y.val) W =
      Set.preimage (fun y : V => y.val)
        (Inter.inter (Point.overOpen (X := X) O) (Set.preimage (Point.evaluate O s) W)) := by
    ext z
    exact Iff.intro (fun h => And.intro (inside z) h) (fun h => h.2)
  rw [eq]
  exact op.preimage continuous_subtype_val

variable (p : Nat)

/-- A tuple of regular functions on a Zariski neighborhood, restricted
to an arbitrary analytic patch. -/
def sectionTuple (sub : forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val)
    (s : Fin p -> LocalSection X O) : ContinuousMap V (ProbeSpace p) :=
  ContinuousMap.mk (fun y i => Point.evaluate O (s i) y.val)
    (continuous_pi (fun i => continuous_value X O V sub (s i)))

/-- Allow arbitrary sections, including restrictions of the coordinate
functions from the pinned analytic atlas. -/
def fromSections (q : ContinuousMap V (ProbeSpace p)) : Prop :=
  Exists fun D : X.left.Opens =>
  Exists fun sub : forall y : V, Membership.mem (Point.overOpen (X := X) D) y.val =>
  Exists fun s : Fin p -> LocalSection X D => q = sectionTuple X D V p sub s

theorem sectionTuple_levels (q : ContinuousMap V (ProbeSpace p)) (hq : fromSections X V p q) :
    forall i, closedLevels X V (fun y => q y i) := by
  refine Exists.elim hq fun D hd => Exists.elim hd fun sub hs => Exists.elim hs fun s eq => ?_
  subst q
  exact fun i => section_levels X D V sub (s i)

variable (d : Nat) [SmoothOfRelativeDimension d X.hom] (a : ComplexPoint X)

theorem chart_sections (h : forall y : V, Membership.mem (localChart X d a).source y.val)
    (i : Fin p -> Fin d) :
    Exists fun q : ContinuousMap V (ProbeSpace p) =>
      fromSections X V p q /\ forall y j, q y j = localChart X d a y.val (i j) := by
  let D := localEtaleCoordinates X d a
  have sub (y : V) : Membership.mem (Point.overOpen (X := X) D.ambientCoordinateOpen) y.val := by
    simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen, imageOfOpen] using
      mem_coordinateNeighborhood_of_mem_localChart_source X d a y.val (h y)
  let s := fun j => D.ambientCoordinateSection (i j)
  refine Exists.intro (sectionTuple X D.ambientCoordinateOpen V p sub s) (And.intro ?_ ?_)
  next => exact Exists.intro D.ambientCoordinateOpen (Exists.intro sub (Exists.intro s rfl))
  next =>
    intro y j
    exact (localChart_apply_component_eq_evaluate X d a y.val (h y) (i j)).symm

/-- These tuples exist on the pinned charts themselves, with any
selection of the ambient coordinates. -/
theorem chart_tests [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (pos : 0 < p) (h : forall y : V, Membership.mem (localChart X d a).source y.val)
    (i : Fin p -> Fin d) (U : Opens (TopCat.of (ComplexPoint X))) :
    Exists fun q : ContinuousMap V (ProbeSpace p) =>
      (forall y j, q y j = localChart X d a y.val (i j)) /\ fromSections X V p q /\
      forall K : Set (ProbeSpace p), IsCompact K ->
        forall gap : forall b, Membership.mem K b ->
          Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) b),
        Exists fun s : Finset (ProbeSpace p) =>
          codimAtLeast X p (levelFamily X p V q s) /\
          forall W : Opens (TopCat.of (ComplexPoint X)), forall le : W <= Max.max V U,
            W <= outside X (levelFamily X p V q s) -> forall w : OpenGroup (2*p) W,
            Exists fun z => matched p pos U V z (openHomologyMap (2*p) le w) /\
              exteriorReading X p V q U K gap z = 0 := by
  refine Exists.elim (chart_sections X V p d a h i) fun q hq =>
    Exists.intro q (And.intro hq.2 (And.intro hq.1 ?_))
  intro K hk gap
  exact level_tests X p V q U K gap pos (sectionTuple_levels X V p q hq.1) hk

end
end LegendreTensor.Hodge
