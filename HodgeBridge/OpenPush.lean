/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import OpenFiber

/-!
# Detecting observers by one fiber of a map on an open subscheme
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

section Motion

variable (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

def omitPoint (t : ComplexPoint Y) :=
  outside Y (centralFiber Y (CategoryStruct.id Y) t)

private theorem only_point (a t : ComplexPoint Y) :
    Membership.mem (omitPoint Y t) a <-> Not (a = t) := by
  change (True /\ Not (Point.underlying (X := Y) a = Point.underlying (X := Y) t)) <-> _
  refine Iff.intro (fun h eq => h.2 (congrArg (Point.underlying (X := Y)) eq))
    (fun h => And.intro trivial (fun e => h ?_))
  exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq Y.hom (Over.w a) (Over.w t) e)

private theorem move_point {d : Nat}
    (c : OpenPartialHomeomorph (Fin d -> Complex) (ComplexPoint Y))
    (full : c.source = Set.univ) (a b : ComplexPoint Y)
    (ha : Membership.mem c.target a) (hb : Membership.mem c.target b)
    (p : Nat) (x : PeriodDomain Y p)
    (out : representedIn (2*p) (omitPoint Y a) Top.top x) :
    representedIn (2*p) (omitPoint Y b) Top.top x := by
  let shift := (Homeomorph.uniqueProd Unit (Fin d -> Complex)).trans
    (Homeomorph.addLeft (c.symm a))
  let e := shift.transOpenPartialHomeomorph c
  have source : e.source = Set.univ := by
    rw [Homeomorph.transOpenPartialHomeomorph_source, full, Set.preimage_univ]
  have center (w : Unit) : e (w, 0) = a := by
    change c (c.symm a + 0) = a
    rw [add_zero, c.right_inv ha]
  apply chart_move e source _ _ _ _ _ _ out
  next => exact fun w h => (only_point Y _ _).mp h (center w)
  next =>
    intro t ht
    have eq : t = b := by
      by_contra ne
      exact ht ((only_point Y _ _).mpr ne)
    rw [eq]
    exact hb

/-- For one fixed ambient observer, being movable off a point is
constant on the smooth integral complex target. -/
theorem move_to_every_point (p : Nat) (x : PeriodDomain Y p)
    (a b : ComplexPoint Y) (off : representedIn (2*p) (omitPoint Y a) Top.top x) :
    representedIn (2*p) (omitPoint Y b) Top.top x := by
  let := isNoetherian_of_isProjective Y
  have : ConnectedSpace (ComplexPoint Y) := AlgebraicGeometry.ComplexPoint.connectedSpace Y
  let S : Set (ComplexPoint Y) := {z | representedIn (2*p) (omitPoint Y z) Top.top x}
  have local_eq (z : ComplexPoint Y) :
      Exists fun V : Set (ComplexPoint Y) => IsOpen V /\ Membership.mem V z /\
        forall t, Membership.mem V t -> (Membership.mem S z <-> Membership.mem S t) := by
    let d := dim Y.left
    let e := localChart Y d z
    have h := mem_localChart_source Y d z
    let c := chartModelEmbedding d e z h
    have full : c.source = Set.univ := chartModelEmbedding_source d e z h
    have hz := c.map_source (show Membership.mem c.source 0 by rw [full]; trivial)
    have eq : c 0 = z := chartModelEmbedding_zero d e z h
    rw [eq] at hz
    refine Exists.intro c.target (And.intro c.open_target (And.intro hz ?_))
    intro t ht
    exact Iff.intro (move_point Y c full z t hz ht p x)
      (move_point Y c full t z ht hz p x)
  have both : IsClopen S := by
    constructor
    next =>
      apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro z hz
      refine Exists.elim (local_eq z) fun V h =>
        Exists.intro V (And.intro ?_ (And.intro h.1 h.2.1))
      exact fun t ht yes => hz ((h.2.2 t ht).mpr yes)
    next =>
      apply isOpen_iff_forall_mem_open.mpr
      intro z hz
      refine Exists.elim (local_eq z) fun V h =>
        Exists.intro V (And.intro ?_ (And.intro h.1 h.2.1))
      exact fun t ht => (h.2.2 t ht).mp hz
  have all := both.eq_univ (Exists.intro a off)
  change Membership.mem S b
  rw [all]
  trivial

variable (X : CycleBase) [IsProjective X.hom] (A : Closeds X.left)
    (f : Quiver.Hom (mapDomain X A) Y)

local macro "openSubschemeInclusion" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.Opens "\u03b9")

private theorem noetherian_domain : AlgebraicGeometry.IsNoetherian (mapDomain X A).left := by
  let := isNoetherian_of_isProjective X
  let j := (openInclusion X A.compl).left
  have ji : IsOpenImmersion j := by
    change IsOpenImmersion (openSubschemeInclusion (show X.left.Opens from A.compl))
    infer_instance
  have h : NoetherianSpace (mapDomain X A).left :=
    j.isOpenEmbedding.isInducing.noetherianSpace
  exact (isNoetherian_iff _).mpr (And.intro (isLocallyNoetherian_of_isOpenImmersion j)
    (by infer_instance))

/-- A suitable target point exists for every morphism, even when
some other fibers have excess dimension. -/
theorem full_depth_point (p : Nat) (top : p = dim Y.left) :
    Exists fun t : ComplexPoint Y =>
      codimAtLeast (mapDomain X A) p
        (inverseSupport f (centralFiber Y (CategoryStruct.id Y) t)) := by
  have := noetherian_domain X A
  have depth : codimAtLeast (mapDomain X A) 0 Top.top := by
    intro z _
    rw [Nat.cast_zero]
    exact bot_le
  refine Exists.elim (fiber_depth Y (d := dim Y.left) _ f 0 _ depth Set.univ
    isOpen_univ Set.univ_nonempty) fun b hb => ?_
  let t : ComplexPoint Y := Over.homMk (pointOfClosedPoint Y.hom b hb.2.1)
    (pointOfClosedPoint_comp Y.hom b hb.2.1)
  have id : Point.underlying (X := Y) t = b :=
    pointOfClosedPoint_apply Y.hom b hb.2.1 _
  refine Exists.intro t ?_
  intro z hz
  have eq : f.left z = Point.underlying (X := Y) t := hz
  simpa only [Nat.zero_add, top] using hb.2.2 z trivial (eq.trans id)

end Motion

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (A : Closeds X.left)
    {Y : CycleBase} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : Quiver.Hom (mapDomain X A) Y)

private def onDomain : ContinuousMap (outside X A) (ComplexPoint (mapDomain X A)) :=
  (ContinuousMap.mk _ (openHomeomorph X A.compl).symm.continuous).comp
    (ContinuousMap.mk (fun z : outside X A => Subtype.mk z.val z.property.2)
      (continuous_subtype_val.subtype_mk _))

private theorem onDomain_spec (a : outside X A) :
    Point.map (openInclusion X A.compl) (onDomain X A a) = a.val :=
  congrArg Subtype.val ((openHomeomorph X A.compl).apply_symm_apply
    (Subtype.mk a.val a.property.2))

private def onTarget : ContinuousMap (outside X A) (ComplexPoint Y) :=
  (Point.continuousMap f).comp (onDomain X A)

private def toTarget : Quiver.Hom
    ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (outside X A))
    ((Opens.toTopCat (TopCat.of (ComplexPoint Y))).obj Top.top) :=
  TopCat.ofHom (ContinuousMap.mk
    (fun z => Subtype.mk (onTarget X A f z) trivial)
    ((onTarget X A f).continuous.subtype_mk _))

/-- Evaluate the prescribed lift on the open where f is defined. -/
def openPush : LinearMap (RingHom.id Rat) (PatchCycles X p A) (PeriodDomain Y p) :=
  homologyMap Rat (2*p) (toTarget X A f)

variable (T : Closeds Y.left)

private theorem maps_off (a : outside X A)
    (off : Not (Membership.mem (closeOnX X A (inverseSupport f T) : Set X.left)
      (Point.underlying (X := X) a.val))) :
    Membership.mem (outside Y T) (onTarget X A f a) := by
  refine And.intro trivial ?_
  intro hit
  let b := onDomain X A a
  change Membership.mem (T : Set Y.left) (Point.underlying (X := Y) (Point.map f b)) at hit
  rw [Point.underlying_map] at hit
  apply off
  apply subset_closure
  refine Exists.intro (Point.underlying (X := mapDomain X A) b) (And.intro hit ?_)
  rw [<- Point.underlying_map, onDomain_spec]

set_option maxHeartbeats 900000 in
/-- If the ambient observer avoids the closed inverse image, its
specified lift pushes to a class avoiding the target support. -/
theorem openPush_avoids (u : PatchCycles X p A)
    (depth : codimAtLeast (mapDomain X A) p (inverseSupport f T))
    (off : representedIn (2*p) (outside X (closeOnX X A (inverseSupport f T))) Top.top
      (patchPush X p A u)) :
    representedIn (2*p) (outside Y T) Top.top (openPush X p A f u) := by
  let Z := closeOnX X A (inverseSupport f T)
  have hz := close_depth X A (inverseSupport f T) p depth
  have more := (refine_iff_image X p A Z hz u).mpr off.choose_spec
  refine Exists.elim more fun i lift => Exists.elim lift fun v hv => ?_
  let D := outside X (Max.max A Z)
  let a : D -> outside X A := fun z => Subtype.mk z.val (i z.property)
  let r : Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj D)
      ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (outside X A)) :=
    (Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE i)
  have safe (z : D) : Membership.mem (outside Y T) (onTarget X A f (a z)) :=
    maps_off X A f T (a z) (fun hit => z.property.2 (Or.inr hit))
  let s : Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj D)
      ((Opens.toTopCat (TopCat.of (ComplexPoint Y))).obj (outside Y T)) :=
    TopCat.ofHom (ContinuousMap.mk (fun z : D => Subtype.mk _ (safe z))
      (((onTarget X A f).continuous.comp
        (show Continuous a from continuous_subtype_val.subtype_mk _)).subtype_mk _))
  have j : outside Y T <= Top.top := le_top
  let k := (Opens.toTopCat (TopCat.of (ComplexPoint Y))).map (homOfLE j)
  have comm : CategoryStruct.comp s k = CategoryStruct.comp r (toTarget X A f) :=
    TopCat.ext (fun _ => rfl)
  have eq := congrArg (homologyMap Rat (2*p)) comm
  rw [homologyMap_comp, homologyMap_comp] at eq
  refine Exists.intro j (Exists.intro (homologyMap Rat (2*p) s v) ?_)
  exact (DFunLike.congr_fun eq v).trans (congrArg (openPush X p A f) hv)

/-- A component meeting the actual domain. Its normalized period uses
one scalar, even for a map undefined on a divisor. -/
def openRepairAt (t : ComplexPoint Y) (x : PeriodDomain X p) : Prop :=
  let T := centralFiber Y (CategoryStruct.id Y) t
  let Z := closeOnX X A (inverseSupport f T)
  codimAtLeast X p Z /\
  (Exists fun z : (mapDomain X A).left =>
    f.left z = Point.underlying (X := Y) t /\
    Exists fun h : Order.coheight ((openInclusion X A.compl).left z) = p =>
      Not (componentPeriod X p _ h x = 0) /\
      rationalPeriod X p (HSMul.hSMul (Inv.inv (componentPeriod X p _ h x))
        (cycleComponentSheafClass X _ h)) x = 1) /\
  scalarRepair X p x /\ patchSaving X p x

def openRepair (x : PeriodDomain X p) : Prop :=
  Exists fun t : ComplexPoint Y => openRepairAt X p A f t x

private theorem blocked_point (t : ComplexPoint Y) (x : PeriodDomain Y p)
    (rc : centralRepair Y p (CategoryStruct.id Y) t x) :
    Not (representedIn (2*p) (outside Y (centralFiber Y (CategoryStruct.id Y) t))
      Top.top x) := by
  let B := centralFiber Y (CategoryStruct.id Y) t
  intro out
  refine Exists.elim rc.2.2.1 fun z hz => Exists.elim hz.2 fun h hit => ?_
  have eq : z = Point.underlying (X := Y) t := hz.1
  have cl : (B : Set Y.left) = closure ({z} : Set Y.left) := by
    rw [eq, (underlying_closed t).closure_eq]
    rfl
  have id : analyticSupport Y B = cycleComponentAnalyticClosedSupport Y z := by
    apply Closeds.ext
    change Set.preimage (Point.underlying (X := Y)) (B : Set Y.left) =
      Set.preimage (Point.underlying (X := Y)) (closure ({z} : Set Y.left))
    rw [cl]
  apply hit.1
  apply (componentPeriod_zero_iff Y p z h x).mpr
  change representedIn (2*p) (outside Y B) Top.top x at out
  unfold outside at out
  rw [id] at out
  exact out.choose_spec

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- Choose the fiber before the lift. No flatness or dimension bound on
the base locus is needed. A component can depend on the observer. -/
theorem shared_open_fiber (pos : 0 < p) (top : p = dim Y.left) :
    Exists fun t : ComplexPoint Y => forall u : PatchCycles X p A,
      Not (openPush X p A f u = 0) -> openRepairAt X p A f t (patchPush X p A u) := by
  refine Exists.elim (full_depth_point Y X A f p top) fun t dt => Exists.intro t ?_
  intro u nz
  let x := patchPush X p A u
  refine Exists.elim (top_repair Y p pos top _ nz) fun b hb => ?_
  let T := centralFiber Y (CategoryStruct.id Y) t
  let Z := closeOnX X A (inverseSupport f T)
  have dz := close_depth X A _ p dt
  have no : Not (representedIn (2*p) (outside Y T) Top.top (openPush X p A f u)) := by
    intro lift
    exact blocked_point p b _ hb (move_to_every_point Y p _ t b lift)
  have miss := mt (openPush_avoids X p A f T u dt) no
  refine Exists.elim (detect_inside X p Z dz x miss) fun w hw =>
    Exists.elim hw.2 fun h hit => ?_
  refine Exists.elim (exact_in_domain X A _ p dt w hw.1 h) fun z hz => ?_
  have val : f.left z = Point.underlying (X := Y) t := hz.1
  have ez := hz.2
  subst w
  have pay := price_component X p x _ h hit
  refine And.intro dz (And.intro ?_ (And.intro pay.2 (scalarRepair.saving X p x pay.2)))
  exact Exists.intro z (And.intro val (Exists.intro h (And.intro hit pay.1)))

theorem open_push_repair (pos : 0 < p) (top : p = dim Y.left)
    (u : PatchCycles X p A) (nz : Not (openPush X p A f u = 0)) :
    openRepair X p A f (patchPush X p A u) := by
  refine Exists.elim (shared_open_fiber X p A f pos top) fun t ht =>
    Exists.intro t (ht u nz)

/-- In particular no change of representative in the open can create
a spurious nonzero reading of the ambient zero class. -/
theorem open_push_zero (pos : 0 < p) (top : p = dim Y.left)
    (u : PatchCycles X p A) (zero : patchPush X p A u = 0) :
    openPush X p A f u = 0 := by
  by_contra nz
  refine Exists.elim (open_push_repair X p A f pos top u nz) fun t h => ?_
  have saving := h.2.2.2
  rw [zero] at saving
  apply (patchSaving_iff X p 0).mp saving
  intro z hz
  exact Exists.intro 0 (map_zero _)

theorem open_push_unique (pos : 0 < p) (top : p = dim Y.left)
    (u v : PatchCycles X p A) (eq : patchPush X p A u = patchPush X p A v) :
    openPush X p A f u = openPush X p A f v := by
  have zero : patchPush X p A (u - v) = 0 := by rw [map_sub, eq, sub_self]
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (open_push_zero X p A f pos top _ zero))

end
end LegendreTensor.Hodge
