/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ReducedPeriods

/-!
# From analytic transitions to closed algebraic supports
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat)

variable {Y : CycleBase} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

omit [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] in
theorem underlying_closed (y : ComplexPoint Y) :
    IsClosed ({Point.underlying (X := Y) y} : Set Y.left) := by
  have := isClosedImmersion_of_comp_eq_id Y.hom y.left (Over.w y)
  let g : Quiver.Hom (Spec (CommRingCat.of Complex)) Y.left := y.left
  have inst : IsClosedImmersion g := this
  have h := g.isClosedEmbedding.isClosed_range
  change IsClosed ({y.left (IsLocalRing.closedPoint Complex)} : Set Y.left)
  rw [Set.range_eq_singleton] at h
  exact h
  exact fun z => congrArg g (Subsingleton.elim _ _)

variable (f : Quiver.Hom X Y) (U : Opens (TopCat.of (ComplexPoint X)))

def omitted : Set (ComplexPoint Y) :=
  Set.image (Point.map f) (Set.compl (U : Set (ComplexPoint X)))

omit [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  [IsProjective Y.hom] in
theorem omitted_finite (isolated : _root_.IsDiscrete (omitted X f U)) :
    (omitted X f U).Finite := by
  exact (U.isOpen.isClosed_compl.isCompact.image (Point.continuous_map f)).finite isolated

omit [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  [IsProjective Y.hom] in
theorem base_closed (isolated : _root_.IsDiscrete (omitted X f U)) :
    IsClosed (Set.image (Point.underlying (X := Y)) (omitted X f U)) := by
  have fin := omitted_finite X f U isolated
  rw [Set.image_eq_iUnion]
  exact fin.isClosed_biUnion (fun y _ => underlying_closed y)

def basePoints (isolated : _root_.IsDiscrete (omitted X f U)) : Closeds Y.left :=
  Closeds.mk _ (base_closed X f U isolated)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective Y.hom] in
theorem base_depth (isolated : _root_.IsDiscrete (omitted X f U)) :
    codimAtLeast Y (dim Y.left) (basePoints X f U isolated) := by
  intro z hz
  refine Exists.elim hz fun y hy => ?_
  rw [<- hy.2]
  exact (SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
    (f := Y.hom) (d := dim Y.left) _ (underlying_closed y)).ge

def defectFibers (isolated : _root_.IsDiscrete (omitted X f U)) : Closeds X.left :=
  inverseSupport f (basePoints X f U isolated)

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective Y.hom] in
theorem defect_depth [Flat f.left] (isolated : _root_.IsDiscrete (omitted X f U)) :
    codimAtLeast X (dim Y.left) (defectFibers X f U isolated) :=
  inverseSupport_codim f _ _ (base_depth X f U isolated)

omit [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] in
theorem away_fibers (isolated : _root_.IsDiscrete (omitted X f U)) :
    outside X (defectFibers X f U isolated) <= U := by
  intro z hz
  by_contra no
  apply hz.2
  change Membership.mem (Set.image (Point.underlying (X := Y)) (omitted X f U))
    (f.left (Point.underlying (X := X) z))
  exact Exists.intro (Point.map f z)
    (And.intro (Exists.intro z (And.intro no rfl)) (Point.underlying_map f z))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
/-- If a normalized observer cannot be moved off the constructed locus,
one of its own codimension-p points detects that observer. -/
theorem detect_inside (Z : Closeds X.left) (hz : codimAtLeast X p Z)
    (x : PeriodDomain X p)
    (blocked : Not (representedIn (2*p) (outside X Z) Top.top x)) :
    Exists fun z : X.left => Membership.mem (Z : Set X.left) z /\
      Exists fun h : Order.coheight z = p => Not (componentPeriod X p z h x = 0) := by
  let := isNoetherian_of_isProjective X
  let depth := fun (q : Nat) (y : X.left) =>
    Membership.mem (Z : Set X.left) y /\ (q : ENat) <= Order.coheight y
  have step (q : Nat) (u v : X.left) (hu : depth q u)
      (mem : Membership.mem (closure ({u} : Set X.left)) v)
      (ne : Not (v = u)) : depth (q+1) v := by
    have sub : closure ({u} : Set X.left) <= (Z : Set X.left) :=
      closure_minimal (Set.singleton_subset_iff.mpr hu.1) Z.isClosed
    have less : v < u := by
      refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
        (specializes_iff_mem_closure.mpr mem)) ?_
      intro eq
      exact ne ((Scheme.le_iff_specializes.mp eq).antisymm
        (specializes_iff_mem_closure.mpr mem)).eq
    refine And.intro (sub mem) ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left hu.2 1).trans (Order.coheight_add_one_le less)
  have bot : outside X Bot.bot = Top.top := by
    ext y
    change (True /\ Not False) <-> True
    simp
  have un (A B : Closeds X.left) :
      outside X (Max.max A B) = Min.min (outside X A) (outside X B) := by
    ext y
    let a := Point.underlying (X := X) y
    change (True /\ Not (Membership.mem (A : Set X.left) a \/ Membership.mem (B : Set X.left) a))
      <-> (True /\ Not (Membership.mem (A : Set X.left) a)) /\
        (True /\ Not (Membership.mem (B : Set X.left) a))
    simp
  have inter (A B : Closeds X.left) :
      outside X (Min.min A B) = Max.max (outside X A) (outside X B) := by
    ext y
    let a := Point.underlying (X := X) y
    change (True /\ Not (Membership.mem (A : Set X.left) a /\ Membership.mem (B : Set X.left) a))
      <-> (True /\ Not (Membership.mem (A : Set X.left) a)) \/
        (True /\ Not (Membership.mem (B : Set X.left) a))
    tauto
  by_contra no
  apply blocked
  refine simultaneous_lift (X := TopCat.of (ComplexPoint X)) depth step
    (outside X) bot un inter p x ?_ Z (fun y hy => And.intro hy (hz y hy))
  intro A z q gen h
  have lower (m : Nat) (hm : (m : ENat) <= Order.coheight z) : codimAtLeast X m A := by
    intro y hy
    rw [<- gen.def] at hy
    exact hm.trans (Order.coheight_anti (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hy)))
  refine And.intro (outside_homology_range X A q (lower q h.2)) ?_
  intro le
  have reach := (ENat.natCast_le_natCast.mpr le).trans h.2
  rcases eq_or_lt_of_le reach with eq | lt
  next =>
    have ev : componentPeriod X p z eq.symm x = 0 := by
      by_contra hn
      exact no (Exists.intro z (And.intro h.1 (Exists.intro eq.symm hn)))
    have id : analyticSupport X A = cycleComponentAnalyticClosedSupport X z := by
      apply Closeds.ext
      change Set.preimage (Point.underlying (X := X)) (A : Set X.left) =
        Set.preimage (Point.underlying (X := X)) (closure ({z} : Set X.left))
      rw [gen.def]
    unfold outside
    rw [id]
    exact Exists.intro le_top ((componentPeriod_zero_iff X p z eq.symm x).mp ev)
  next =>
    have nextDepth : ((p+1 : Nat) : ENat) <= Order.coheight z := by
      rw [Nat.cast_succ]
      exact Order.add_one_le_of_lt lt
    have sur := (outside_homology_range X A (p+1) (lower _ nextDepth)).1
      (2*p) (by omega)
    exact Exists.intro le_top (sur x)

variable (V : Opens (TopCat.of (ComplexPoint X)))

/-- The measurement of an ambient class on the union of the two patches. -/
def onUnion (v : AmbientClass X (2*p)) :=
  (rationalPeriod X p v).comp
    (openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top))

/-- A reading on the overlap kills any input coming from the first patch.
Use the zero relative chain as the representative in the matching test. -/
theorem from_first_zero (hp : 0 < p) (v : AmbientClass X (2*p))
    (b : Module.Dual Rat (OpenGroup (2*p-1) (Min.min V U)))
    (read : overlapReading p hp U V (onUnion X p U V v) b)
    (x : PeriodDomain X p) (inside : representedIn (2*p) U Top.top x) :
    rationalPeriod X p v x = 0 := by
  refine Exists.elim inside fun _ hi => Exists.elim hi fun u hu => ?_
  have i : U <= Max.max V U := le_sup_right
  have j : Max.max V U <= Top.top := le_top
  let d := openHomologyMap (2*p) i u
  have lift : openHomologyMap (2*p) j d = x :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) i j) u).symm.trans hu
  have match0 : matched p hp U V 0 d := by
    refine Exists.intro 0 (And.intro (map_zero _) ?_)
    rw [map_zero]
    exact ((relativeProjection_eq_zero_iff (nestedPair i) (2*p) d).mpr
      (Exists.intro u rfl)).symm
  rw [<- lift]
  exact (read 0 d match0).symm.trans (map_zero _)

omit [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] in
theorem fibers_carry (isolated : _root_.IsDiscrete (omitted X f U))
    (v : AmbientClass X (2*p))
    (quiet : forall x : PeriodDomain X p, representedIn (2*p) U Top.top x ->
      rationalPeriod X p v x = 0) :
    Exists fun c : SupportedClass X (analyticSupport X (defectFibers X f U isolated)) (2*p) =>
      AlgebraicGeometry.ComplexPoint.forgetSupport Rat X
        (analyticSupport X (defectFibers X f U isolated)) (2*p) c = v := by
  apply (supported_iff_off_periods X p _ _).mpr
  intro y out
  apply quiet y
  refine Exists.elim out fun _ hi => Exists.elim hi fun u hu => ?_
  let i := away_fibers X f U isolated
  refine Exists.intro le_top (Exists.intro (openHomologyMap (2*p) i u) ?_)
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) i
    (show U <= Top.top from le_top)) u).symm.trans hu

omit [IsProjective Y.hom] in
/-- The same transition with a nonzero reading forces a sharp bound
on the dimension of any flat target isolating the missed values. -/
theorem fiber_witness [Flat f.left] (large : p <= dim Y.left)
    (isolated : _root_.IsDiscrete (omitted X f U))
    (v : AmbientClass X (2*p))
    (quiet : forall y : PeriodDomain X p, representedIn (2*p) U Top.top y ->
      rationalPeriod X p v y = 0)
    (x : PeriodDomain X p) (one : rationalPeriod X p v x = 1) :
    dim Y.left = p /\
    Exists fun z : X.left => Membership.mem ((defectFibers X f U isolated) : Set X.left) z /\
      Exists fun h : Order.coheight z = p => Not (componentPeriod X p z h x = 0) := by
  let Z := defectFibers X f U isolated
  have depth := defect_depth X f U isolated
  have hz : codimAtLeast X p Z := fun y hy =>
    (ENat.natCast_le_natCast.mpr large).trans (depth y hy)
  have c := fibers_carry X p f U isolated v quiet
  have blocked : Not (representedIn (2*p) (outside X Z) Top.top x) := by
    intro out
    exact one_ne_zero (one.symm.trans ((supported_iff_off_periods X p Z v).mp c x out))
  have det := detect_inside X p Z hz x blocked
  refine And.intro (le_antisymm ?_ large) det
  refine Exists.elim det fun z h => Exists.elim h.2 fun hz _ => ?_
  exact ENat.natCast_le_natCast.mp ((depth z h.1).trans hz.le)

end
end LegendreTensor.Hodge
