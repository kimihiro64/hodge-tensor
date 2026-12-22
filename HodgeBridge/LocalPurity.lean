/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import CleanBoundary
import RelativeCut

/-!
# Local purity on the cut pair of opens
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

private theorem cut_congr {T : TopCat.{0}} (V U W : Opens T)
    (h : Min.min V U = Min.min V W) : cutPair V U = cutPair V W := by
  unfold cutPair
  congr 1

private theorem local_zero {T : TopCat.{0}} (S : Closeds T) (V : Opens T)
    (n : Nat)
    (hz : IsZero (ModuleCat.of Rat (RelativeCohomology Rat
      (neighborhoodSupportComplementPair (V : Set T) (S : Set T)) n))) :
    Subsingleton (RelativeCohomology Rat (cutPair V S.compl) n) := by
  let e := ((HomologicalComplex.homologyFunctor (ModuleCat Rat) (ComplexShape.up Nat) n).mapIso
    (HomologicalComplex.linearDualIso ((relativeChainFunctor Rat).mapIso
      (openIntersectionPairIsoSupportComplement T (S : Set T) S.isClosed V).symm))).toLinearEquiv
  have sub : Subsingleton (RelativeCohomology Rat
      (neighborhoodSupportComplementPair (V : Set T) (S : Set T)) n) := by
    constructor
    intro x y
    have eq := hz.eq_of_src (CategoryStruct.id _) 0
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) x).trans
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) y).symm
  constructor
  intro a b
  exact e.injective (@Subsingleton.elim _ sub (e a) (e b))

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

variable (p k : Nat)

/-- The portion of the complement off the isolated component. -/
abbrev away (A : Closeds X.left) (z : X.left) := outside X (Max.max A (pointClosed X z))

private theorem cut_eq {A : Closeds X.left} {V : Opens (TopCat.of (ComplexPoint X))}
    (le : V <= outside X A) (z : X.left) :
    cutPair V (away X A z) = cutPair V (cycleComponentAnalyticClosedSupport X z).compl := by
  apply cut_congr
  apply le_antisymm
  next => exact fun _ h => And.intro h.1 (fun mem => h.2.2 (Or.inr mem))
  next =>
    intro y hy
    refine And.intro hy.1 (And.intro trivial ?_)
    exact fun h => Or.elim h (le hy.1).2 hy.2

private theorem smooth_at {z : X.left} (A : Closeds X.left)
    (le : cycleComponentSingularAmbientClosedFiltration X z 0 <= A)
    (y : ComplexPoint X) (hy : Membership.mem (outside X A) y) :
    Membership.mem (cycleComponentSmoothSupportAmbientOpen X z) y := by
  intro mem
  apply hy.2
  apply le
  exact mem

private theorem pure_neighborhood (z : X.left) (lt : k < p) (depth : Order.coheight z = k)
    (y : ComplexPoint X) (hz : Membership.mem (cycleComponentSupport X z) y)
    (hy : Membership.mem (cycleComponentSmoothSupportAmbientOpen X z) y)
    (V : Opens (ComplexPoint X)) (hyV : Membership.mem V y) :
    Exists fun W : Opens (ComplexPoint X) =>
      W <= V /\ Membership.mem W y /\
      IsZero (ModuleCat.of Rat (RelativeCohomology Rat
        (neighborhoodSupportComplementPair (W : Set (ComplexPoint X))
          (cycleComponentSupport X z)) (2*p))) := by
  refine Exists.elim (cycleComponentSmoothSupport_exists_relativeCohomology_vanishing X z
    depth y hz hy V hyV) fun W hw => Exists.intro W (And.intro hw.1 (And.intro hw.2.1 ?_))
  exact hw.2.2 (2*p) (ne_of_gt (Nat.mul_lt_mul_of_pos_left lt (by decide)))

private theorem cut_zero_of_pure {T : TopCat.{0}}
    (S : Closeds T) (V U : Opens T) (n : Nat)
    (h : cutPair V U = cutPair V S.compl)
    (hz : IsZero (ModuleCat.of Rat (RelativeCohomology Rat
      (neighborhoodSupportComplementPair (V : Set T) (S : Set T)) n))) :
    Subsingleton (RelativeCohomology Rat (cutPair V U) n) :=
  Eq.mp (congrArg (fun P => Subsingleton (RelativeCohomology Rat P n)) h.symm)
    (local_zero S V n hz)

set_option maxRecDepth 3400 in
set_option maxHeartbeats 1900000 in
theorem small_cut_zero (v : AmbientClass X (2*p)) {A : Closeds X.left} {z : X.left}
    (lt : k < p) (clean : cleanComponent X p k v A z)
    (y : ComplexPoint X) (hy : Membership.mem (outside X A) y)
    (hz : Membership.mem (cycleComponentSupport X z) y)
    (V : Opens (TopCat.of (ComplexPoint X))) (hyV : Membership.mem V y) :
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      W <= V /\ W <= outside X A /\ Membership.mem W y /\
      Subsingleton (RelativeCohomology Rat (cutPair W (away X A z)) (2*p)) := by
  have smooth := smooth_at X A clean.2.2.2.1 y hy
  refine Exists.elim (pure_neighborhood X p k z lt clean.2.1 y hz smooth
    (Min.min V (outside X A)) (And.intro hyV hy)) fun W hw => ?_
  have incl : W <= outside X A := hw.1.trans inf_le_right
  refine Exists.intro W (And.intro (hw.1.trans inf_le_left) (And.intro incl
    (And.intro hw.2.1 ?_)))
  exact cut_zero_of_pure (T := TopCat.of (ComplexPoint X))
    (cycleComponentAnalyticClosedSupport X z) W (away X A z) (2*p) (cut_eq X incl z) hw.2.2

/-- The smaller open pair, after adding any excluded set. -/
def stratumMap {A B : Closeds X.left} (le : A <= B) (z : X.left) :
    Quiver.Hom (stratumPair X B z) (stratumPair X A z) :=
  openInclusionPairMap (TopCat.of (ComplexPoint X))
    (homOfLE (outside_le X (show A <= Max.max A (pointClosed X z) from le_sup_left)))
    (homOfLE (outside_le X (show B <= Max.max B (pointClosed X z) from le_sup_left)))
    (homOfLE (outside_le X le))
    (homOfLE (outside_le X (sup_le_sup le (le_refl (pointClosed X z)))))

set_option maxHeartbeats 1400000 in
theorem stratum_refine (v : AmbientClass X (2*p)) {A B : Closeds X.left}
    (le : A <= B) {z : X.left}
    {c : RelativeCohomology Rat (stratumPair X A z) (2*p)}
    (read : stratumReading X p v A z c) :
    stratumReading X p v B z (relativeCohomologyMap Rat (2*p) (stratumMap X le z) c) := by
  intro d
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  refine (congrArg (relativeCohomologyEquivDualHomology Rat (stratumPair X A z) (2*p) c)
    (relativeProjection_natural (stratumMap X le z) (2*p) d)).trans ?_
  exact (read (refinePush X p le d)).trans
    (congrArg (rationalPeriod X p v) (patchPush_refine X p le d))

theorem clean_deeper (v : AmbientClass X (2*p)) {A : Closeds X.left} {z : X.left}
    (clean : cleanComponent X p k v A z) {D : Closeds X.left}
    (deep : codimAtLeast X (k+1) D) :
    cleanComponent X p k v (Max.max A D) z := by
  refine And.intro (depth_union X clean.1 (weaken_depth X (Nat.le_succ k) deep))
    (And.intro clean.2.1 (And.intro ?_ (And.intro (clean.2.2.2.1.trans le_sup_left) ?_)))
  next =>
    intro mem
    refine Or.elim mem clean.2.2.1 fun hz => ?_
    exact Nat.not_succ_le_self k (ENat.natCast_le_natCast.mp ((deep z hz).trans clean.2.1.le))
  next =>
    intro x hx
    exact clean.2.2.2.2 x (outsideImage_anti X p (sup_le_sup le_sup_left le_rfl) hx)

theorem away_le (A : Closeds X.left) (z : X.left) : away X A z <= outside X A :=
  outside_le X le_sup_left

/-- Every point in the smooth piece has arbitrarily small neighborhoods
where the restriction is zero, even after an arbitrary deeper deletion. -/
def localZeros (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) : Prop :=
  forall y : ComplexPoint X, Membership.mem (outside X A) y ->
    Membership.mem (cycleComponentSupport X z) y ->
    forall V : Opens (TopCat.of (ComplexPoint X)), Membership.mem V y ->
      Exists fun W : Opens (TopCat.of (ComplexPoint X)) => W <= V /\ Membership.mem W y /\
        Exists fun hw : W <= outside X A =>
          relativeCohomologyMap Rat (2*p) (cutMap (away_le X A z) hw) c = 0

theorem local_zeros (v : AmbientClass X (2*p)) {A : Closeds X.left} {z : X.left}
    (lt : k < p) (clean : cleanComponent X p k v A z)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p)) :
    localZeros X p A z c := by
  intro y hy hz V hyV
  refine Exists.elim (small_cut_zero X p k v lt clean y hy hz V hyV) fun W hw => ?_
  exact Exists.intro W (And.intro hw.1 (And.intro hw.2.2.1
    (Exists.intro hw.2.1 (@Subsingleton.elim _ hw.2.2.2 _ _))))

end
end LegendreTensor.Hodge
