/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ExteriorTests

/-!
# Measuring transitions with finitely many closed levels
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) (p : Nat) (V : Opens (TopCat.of (ComplexPoint X)))
    (q : ContinuousMap V (ProbeSpace p))

/-- Close only the points of this scalar tuple level lying in V. -/
def levelClosure (a : ProbeSpace p) : Closeds X.left :=
  Closeds.mk (closure (Set.image (fun y : V => Point.underlying (X := X) y.val)
    {y | q y = a})) isClosed_closure

private theorem on_level (y : V) :
    Membership.mem (levelClosure X p V q (q y) : Set X.left)
      (Point.underlying (X := X) y.val) :=
  subset_closure (Exists.intro y (And.intro rfl rfl))

theorem dense_levels [IsProjective X.hom]
    (levels : forall i, closedLevels X V (fun y => q y i)) (a : ProbeSpace p)
    (r : Real) (hr : 0 < r) : Exists fun b =>
      codimAtLeast X p (levelClosure X p V q b) /\ Membership.mem (Metric.ball a r) b := by
  let S := fun i => Metric.ball (a i) r
  have inf (i) : (S i).Infinite := infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)
  refine Exists.elim (select_levels X V p q levels S inf) fun b hb =>
    Exists.elim hb.2 fun Z hz => Exists.intro b (And.intro ?_ ?_)
  next =>
    have sub : levelClosure X p V q b <= Z := by
      apply closure_minimal _ Z.isClosed
      intro z h
      refine Exists.elim h fun y hy => ?_
      rw [<- hy.2]
      exact hz.2 y hy.1
    exact fun y hy => hz.1 y (sub hy)
  next =>
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    exact fun i => Metric.mem_ball.mp (hb.1 i)

def levelFamily (s : Finset (ProbeSpace p)) : Closeds X.left :=
  s.sup (levelClosure X p V q)

private theorem family_depth (s : Finset (ProbeSpace p))
    (good : forall b, Membership.mem s b -> codimAtLeast X p (levelClosure X p V q b)) :
    codimAtLeast X p (levelFamily X p V q s) := by
  classical
  unfold levelFamily
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact fun _ h => False.elim h
  | @insert b s _ ih =>
    rw [Finset.sup_insert]
    have db := good b (Finset.mem_insert_self _ _)
    have ds := ih (fun a ha => good a (Finset.mem_insert_of_mem ha))
    exact fun z hz => Or.elim hz (db z) (ds z)

section Cut

variable {Y : TopCat.{0}} (n : Nat) (pos : 0 < n) (A B : Opens Y)

local macro "pointExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

set_option maxHeartbeats 1000000 in
/-- The same matched cycle dies under every measurement that extends
to this smaller patch. Pick the cycle before the measurement. -/
theorem simultaneous_match (D W : Opens Y) (db : D <= B) (h : W <= Max.max D A)
    (d : OpenGroup (2*n) W) :
    Exists fun z : OpenGroup (2*n-1) (Min.min B A) =>
      matched n pos A B z (openHomologyMap (2*n) (h.trans (sup_le_sup db le_rfl)) d) /\
      forall (R : TopCat.{0}) (f : Quiver.Hom ((Opens.toTopCat Y).obj (Min.min B A)) R)
        (g : Quiver.Hom ((Opens.toTopCat Y).obj D) R),
        CategoryStruct.comp ((Opens.toTopCat Y).map
          (homOfLE (show Min.min D A <= Min.min B A from inf_le_inf db le_rfl))) f =
          CategoryStruct.comp ((Opens.toTopCat Y).map
            (homOfLE (show Min.min D A <= D from inf_le_left))) g ->
        homologyMap Rat (2*n-1) f z = 0 := by
  let i : A <= Max.max B A := le_sup_right
  let j : B <= Max.max B A := le_sup_left
  let k : Min.min D A <= Min.min B A := inf_le_inf db le_rfl
  let m : Quiver.Hom (cutPair D A) (cutPair B A) :=
    openInclusionPairMap Y (homOfLE inf_le_left) (homOfLE inf_le_left)
      (homOfLE db) (homOfLE k)
  refine Exists.elim (project_cut i (db.trans j) h (2*n) d) fun a ha => ?_
  let y : OpenGroup (2*n-1) (Min.min D A) := lowerBoundary (cutPair D A) n pos a
  refine Exists.intro (openHomologyMap (2*n-1) k y) (And.intro ?_ ?_)
  next =>
    refine Exists.intro (relativeHomologyMap Rat (2*n) m a)
      (And.intro (boundary_map m n pos a).symm ?_)
    have eq : CategoryStruct.comp m (cutMap i j) = cutMap i (db.trans j) := rfl
    rw [<- eq, relativeHomologyMap_comp, LinearMap.comp_apply] at ha
    exact ha
  next =>
    intro R f g agree
    let l := (Opens.toTopCat Y).map (homOfLE (show Min.min D A <= D from inf_le_left))
    have die : homologyMap Rat (2*n-1) l y = 0 := by
      let P := cutPair D A
      have ex := pointExact (relativeChainShortComplex_shortExact Rat P) (2*n) (2*n-1)
        (by change 2*n-1+1 = 2*n; omega)
      have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
      exact (he _).mpr (Exists.intro a rfl)
    have eq := congrArg (homologyMap Rat (2*n-1)) agree
    rw [homologyMap_comp, homologyMap_comp] at eq
    exact (DFunLike.congr_fun eq y).trans
      ((congrArg (homologyMap Rat (2*n-1) g) die).trans (map_zero _))

end Cut

variable (U : Opens (TopCat.of (ComplexPoint X)))

def overlapTuple : ContinuousMap
    ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj (Min.min V U)) (ProbeSpace p) :=
  q.comp (ContinuousMap.mk (fun y => Subtype.mk y.val y.property.1)
    (continuous_subtype_val.subtype_mk _))

variable (K : Set (ProbeSpace p))
    (gap : forall a, Membership.mem K a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a))

def exteriorReading
    (sep : forall a, Membership.mem K a ->
      Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a)) :=
  homologyMap Rat (2*p-1) (exteriorMap (overlapTuple X p V q U) K
    (fun y h => sep _ h (subset_closure (Set.mem_range_self y))))

set_option maxHeartbeats 1600000 in
/-- One union of level closures works on every smaller domain. A cycle
carried off it has a matched boundary whose exterior reading vanishes. -/
theorem level_tests [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (pos : 0 < p)
    (levels : forall i, closedLevels X V (fun y => q y i)) (compact : IsCompact K) :
    Exists fun s : Finset (ProbeSpace p) =>
      codimAtLeast X p (levelFamily X p V q s) /\
      forall W : Opens (TopCat.of (ComplexPoint X)), forall le : W <= Max.max V U,
        W <= outside X (levelFamily X p V q s) -> forall d : OpenGroup (2*p) W,
        Exists fun z => matched p pos U V z (openHomologyMap (2*p) le d) /\
          exteriorReading X p V q U K gap z = 0 := by
  classical
  let t := overlapTuple X p V q U
  refine Exists.elim (exterior_tests t pos K compact gap _
    (dense_levels X p V q levels)) fun s hs =>
    Exists.elim hs fun safe tests =>
    Exists.intro s (And.intro (family_depth X p V q s tests.1) ?_)
  intro W le avoid d
  let Z := levelFamily X p V q s
  let B := Min.min V (outside X Z)
  have bv : B <= V := inf_le_left
  have take : W <= Max.max B U := by
    intro y hy
    exact Or.elim (le hy) (fun mem => Or.inl (And.intro mem (avoid hy))) Or.inr
  refine Exists.elim (simultaneous_match p pos U V B W bv take d) fun z hz =>
    Exists.intro z (And.intro hz.1 (tests.2 z ?_))
  intro a ha
  let j : B -> V := fun y => Subtype.mk y.val y.property.1
  have c : Continuous j := continuous_subtype_val.subtype_mk _
  have off (y : B) : Not (q (j y) = a) := by
    intro eq
    apply y.property.2.2
    have sub : levelClosure X p V q a <= Z := Finset.le_sup ha
    apply sub
    rw [<- eq]
    exact on_level X p V q (j y)
  let map : Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj B)
      (TopCat.of (Set.compl ({a} : Set (ProbeSpace p)))) :=
    TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk (q (j y)) (off y))
      ((q.continuous.comp c).subtype_mk off))
  exact hz.2 _ (exteriorMap t {a} (safe a ha)) map (TopCat.ext (fun _ => rfl))

end
end LegendreTensor.Hodge
