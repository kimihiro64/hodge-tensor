/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import UniformSupport

/-!
# Preserving a prescribed lift when excluding further supports

In degree twice the codimension, any lift on the first complement
can be kept as soon as its ambient image lifts off the second support.
The key intersection has one more unit of codimension when the new
irreducible component is not already covered.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

private theorem off_empty : outside X Bot.bot = Top.top := by
  ext z
  change (True /\ Not False) <-> True
  simp

private theorem off_join (A B : Closeds X.left) :
    outside X (Max.max A B) = Min.min (outside X A) (outside X B) := by
  ext z
  let x := Point.underlying (X := X) z
  change (True /\ Not (Membership.mem (A : Set X.left) x \/ Membership.mem (B : Set X.left) x))
    <-> (True /\ Not (Membership.mem (A : Set X.left) x)) /\
      (True /\ Not (Membership.mem (B : Set X.left) x))
  simp

private theorem off_meet (A B : Closeds X.left) :
    outside X (Min.min A B) = Max.max (outside X A) (outside X B) := by
  ext z
  let x := Point.underlying (X := X) z
  change (True /\ Not (Membership.mem (A : Set X.left) x /\ Membership.mem (B : Set X.left) x))
    <-> (True /\ Not (Membership.mem (A : Set X.left) x)) \/
      (True /\ Not (Membership.mem (B : Set X.left) x))
  tauto

omit [IsProjective X.hom] in
private theorem depth_finite (x : X.left) :
    Exists fun p : Nat => Order.coheight x = p := by
  refine Exists.elim (Smooth.exists_smoothOfRelativeDimension X.hom) (fun d hd => ?_)
  have h := SmoothOfRelativeDimension.coheight_le_complex (f := X.hom) (d := d) x
  have fin : Not (Order.coheight x = Top.top) :=
    ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top d)))
  exact Exists.intro _ (ENat.natCast_toNat fin).symm

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem strict_depth (q : Nat) (x y : X.left) (hx : (q : ENat) <= Order.coheight x)
    (hy : Membership.mem (closure ({x} : Set X.left)) y) (ne : Not (y = x)) :
    ((q+1 : Nat) : ENat) <= Order.coheight y := by
  have h : y < x := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hy)) ?_
    intro eq
    have same := (Scheme.le_iff_specializes.mp eq).antisymm (specializes_iff_mem_closure.mpr hy)
    exact ne same.eq
  rw [Nat.cast_add, Nat.cast_one]
  exact (add_le_add_left hx 1).trans (Order.coheight_add_one_le h)

private theorem component_bound (x : X.left) {m : Nat} (hx : Order.coheight x = m)
    (q : Nat) (le : q <= m) :
    homologyRange (X := TopCat.of (ComplexPoint X)) (2*q)
      (Min.min Top.top (cycleComponentAnalyticClosedSupport X x).compl) := by
  apply homologyRange_of_relative
  intro n hn
  exact component_relative_vanishing X x hx n (by omega)

set_option maxHeartbeats 1600000 in
-- Propagate the relative vanishing range through every closed intersection.
theorem outside_homology_range (Z : Closeds X.left) (q : Nat)
    (hz : codimAtLeast X q Z) : homologyRange (2*q) (outside X Z) := by
  let := isNoetherian_of_isProjective X
  let P := fun A n => homologyRange (2*n) (outside X A)
  refine support_induction (fun n x => (n : ENat) <= Order.coheight x)
    (strict_depth X) P ?_ ?_ ?_ Z q hz
  next =>
    intro n
    unfold P
    rw [off_empty]
    exact homologyRange_top _
  next =>
    intro A x n hx depth
    refine Exists.elim (depth_finite X x) fun m hm => ?_
    have le : n <= m := ENat.natCast_le_natCast.mp (depth.trans hm.le)
    have eq : analyticSupport X A = cycleComponentAnalyticClosedSupport X x := by
      apply Closeds.ext
      change Set.preimage (Point.underlying (X := X)) (A : Set X.left) =
        Set.preimage (Point.underlying (X := X)) (closure ({x} : Set X.left))
      rw [hx.def]
    unfold P outside
    rw [eq]
    exact component_bound X x hm n le
  next =>
    intro A B n ha hb hi
    unfold P at *
    rw [off_meet] at hi
    rw [off_join]
    exact homologyRange_inf ha hb fun k hk => hi.2 k (by omega)

variable (p : Nat)

/-- Homology on the complement of a closed support in the tested degree. -/
abbrev PatchCycles (A : Closeds X.left) :=
  Homology Rat ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (outside X A)) (2*p)

/-- Inclusion of one complement into the full variety. -/
def patchPush (A : Closeds X.left) :
    LinearMap (RingHom.id Rat) (PatchCycles X p A) (PeriodDomain X p) :=
  openHomologyMap (2*p) (show outside X A <= Top.top from le_top)

theorem outside_le {A B : Closeds X.left} (le : A <= B) :
    outside X B <= outside X A :=
  fun _ h => And.intro trivial fun mem => h.2 (le mem)

/-- A refinement remembers the full class in the earlier complement. -/
def refinePush {A B : Closeds X.left} (le : A <= B) :
    LinearMap (RingHom.id Rat) (PatchCycles X p B) (PatchCycles X p A) :=
  openHomologyMap (2*p) (outside_le X le)

theorem patchPush_refine {A B : Closeds X.left} (le : A <= B)
    (z : PatchCycles X p B) :
    patchPush X p A (refinePush X p le z) = patchPush X p B z :=
  (DFunLike.congr_fun (openHomologyMap_comp (2*p) (outside_le X le)
    (show outside X A <= Top.top from le_top)) z).symm

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3800 in
-- Glue the prescribed lift using the extra codimension on the intersection.
private theorem add_component (A B : Closeds X.left) (x : X.left)
    (hx : IsGenericPoint x (B : Set X.left)) (dx : (p : ENat) <= Order.coheight x)
    (u : PatchCycles X p A) (v : PatchCycles X p B)
    (same : patchPush X p A u = patchPush X p B v) :
    representedIn (2*p) (outside X (Max.max A B)) (outside X A) u := by
  by_cases mem : Membership.mem (A : Set X.left) x
  next =>
    have ba : B <= A := (hx.mem_closed_set_iff A.isClosed).mp mem
    rw [sup_eq_left.mpr ba]
    exact representedIn_self _ _ u
  have deep : codimAtLeast X (p+1) (Min.min A B) := by
    intro y hy
    apply strict_depth X p x y dx
    next => rw [hx.def]; exact hy.2
    next =>
      intro e
      subst y
      exact mem hy.1
  have bound := outside_homology_range X _ _ deep
  rw [off_meet] at bound
  let a : outside X A <= Max.max (outside X A) (outside X B) := le_sup_left
  let b : outside X B <= Max.max (outside X A) (outside X B) := le_sup_right
  have agree : openHomologyMap (2*p) a u = openHomologyMap (2*p) b v := by
    apply bound.2 _ (by omega)
    rw [<- LinearMap.comp_apply, <- openHomologyMap_comp, <- LinearMap.comp_apply,
      <- openHomologyMap_comp]
    exact same
  rw [off_join]
  refine Exists.elim (common_open_lift (2*p) _ _ u v agree) fun w hw => ?_
  exact Exists.intro inf_le_left (Exists.intro w hw.1)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3800 in
/-- Exact obstruction to retaining a prescribed local lift. The first
support need not itself have any codimension bound. -/
theorem refine_iff_image (A B : Closeds X.left) (hb : codimAtLeast X p B)
    (u : PatchCycles X p A) :
    representedIn (2*p) (outside X (Max.max A B)) (outside X A) u <->
      Membership.mem (outsideImage X p B) (patchPush X p A u) := by
  constructor
  next =>
    intro h
    refine Exists.elim h fun _ hh => Exists.elim hh fun v hv => ?_
    exact outsideImage_anti X p (show B <= Max.max A B from le_sup_right)
      (Exists.intro v ((patchPush_refine X p le_sup_left v).symm.trans
        (congrArg (patchPush X p A) hv)))
  let := isNoetherian_of_isProjective X
  let P := fun (T : Closeds X.left) (n : Nat) =>
    p <= n -> forall (W : Closeds X.left) (w : PatchCycles X p W),
      Membership.mem (outsideImage X p T) (patchPush X p W w) ->
      representedIn (2*p) (outside X (Max.max W T)) (outside X W) w
  suffices h : P B p from h le_rfl A u
  refine support_induction (fun n x => (n : ENat) <= Order.coheight x)
    (strict_depth X) P ?_ ?_ ?_ B p hb
  next =>
    intro n _ W w _
    rw [sup_bot_eq]
    exact representedIn_self _ _ w
  next =>
    intro T x n hx dx pn W w mem
    refine Exists.elim (LinearMap.mem_range.mp mem) fun v hv => ?_
    exact add_component X p W T x hx ((ENat.natCast_le_natCast.mpr pn).trans dx)
      w v hv.symm
  next =>
    intro D E n left right _ pn W w mem
    have first := left pn W w (outsideImage_anti X p le_sup_left mem)
    refine Exists.elim first fun h1 a => Exists.elim a fun u1 eu1 => ?_
    have eq : patchPush X p (Max.max W D) u1 = patchPush X p W w :=
      (patchPush_refine X p le_sup_left u1).symm.trans (congrArg (patchPush X p W) eu1)
    have second := right pn (Max.max W D) u1 (by
      rw [eq]
      exact outsideImage_anti X p le_sup_right mem)
    refine Exists.elim second fun h2 b => Exists.elim b fun u2 eu2 => ?_
    rw [<- sup_assoc]
    refine Exists.intro (h2.trans h1) (Exists.intro u2 ?_)
    rw [openHomologyMap_comp (2*p) h2 h1, LinearMap.comp_apply, eu2, eu1]

/-- A stable complement is chosen before all classes and further tests. -/
def stablePatch (A : Closeds X.left) : Prop :=
  codimAtLeast X p A /\
  forall B, codimAtLeast X p B -> outsideImage X p A <= outsideImage X p B

/-- Each further admissible exclusion admits a single linear section
on the entire homology of the earlier open. -/
theorem stable_section {A B : Closeds X.left} (ha : stablePatch X p A)
    (le : A <= B) (hb : codimAtLeast X p B) :
    Exists fun s : LinearMap (RingHom.id Rat) (PatchCycles X p A) (PatchCycles X p B) =>
      (refinePush X p le).comp s = LinearMap.id := by
  apply LinearMap.exists_rightInverse_of_surjective
  apply LinearMap.range_eq_top.mpr
  intro u
  have good := (refine_iff_image X p A B hb u).mpr
    (ha.2 B hb (Exists.intro u rfl))
  rw [sup_eq_right.mpr le] at good
  exact good.choose_spec

/-- Even a cohomology class intrinsic to this open, which may have no
extension to X, is detected by its restriction to each refinement. -/
theorem stable_restriction {A B : Closeds X.left} (ha : stablePatch X p A)
    (le : A <= B) (hb : codimAtLeast X p B) :
    Function.Injective (cohomologyMap Rat (2*p)
      ((Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE (outside_le X le)))) := by
  refine Exists.elim (stable_section X p ha le hb) fun s hs => ?_
  intro a b eq
  apply (cohomologyEquivDualHomology Rat _ _).injective
  apply LinearMap.ext
  intro u
  let f := (Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE (outside_le X le))
  have step (v) := cohomologyEquivDualHomology_cohomologyMap Rat (2*p) f v (s u)
  have h : homologyMap Rat (2*p) f (s u) = u := DFunLike.congr_fun hs u
  have ea := step a
  have eb := step b
  rw [h] at ea eb
  exact ea.symm.trans
    ((congrArg (fun v => cohomologyEquivDualHomology Rat _ _ v (s u)) eq).trans eb)

/-- Once the ambient image stabilizes, the whole open cohomology in
degree twice p embeds into every further admissible complement. -/
theorem stable_open :
    Exists fun A => stablePatch X p A /\
      forall B, forall le : A <= B, codimAtLeast X p B ->
        stablePatch X p B /\
        Function.Injective (cohomologyMap Rat (2*p)
          ((Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE (outside_le X le)))) := by
  refine Exists.elim (least_outside_image X p) fun A ha =>
    Exists.intro A (And.intro ha ?_)
  intro B le hb
  exact And.intro (And.intro hb (fun C hc =>
    (outsideImage_anti X p le).trans (ha.2 C hc))) (stable_restriction X p ha le hb)

end
end LegendreTensor.Hodge
