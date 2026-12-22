/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LinkSupport

/-!
# Finite point tests in the coordinate space of a transition
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

abbrev ProbeSpace (p : Nat) := Fin p -> Complex

variable {T : TopCat.{0}} {p : Nat} (q : ContinuousMap T (ProbeSpace p))

/-- Push a cycle through its actual coordinate tuple into the exterior. -/
def exteriorMap (K : Set (ProbeSpace p)) (miss : forall y, Not (Membership.mem K (q y))) :
    Quiver.Hom T (TopCat.of (Set.compl K)) :=
  TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk (q y) (miss y))
    (q.continuous.subtype_mk miss))

private def extOpen (K : Set (ProbeSpace p)) (hk : IsCompact K) :
    Opens (TopCat.of (ProbeSpace p)) := Opens.mk _ hk.isClosed.isOpen_compl

private theorem top_zero (K : Set (ProbeSpace p)) (hk : IsCompact K)
    (n : Nat) (pos : 0 < n) (hn : 2*p <= n) :
    Subsingleton (OpenGroup n (extOpen K hk)) := by
  let e := complexRealHomeomorph p
  let W := Set.image e K
  have home : Homeomorph (Set.compl K) (Set.compl W) := by
    apply e.subtype
    intro z
    exact not_congr (e.injective.mem_set_image.symm)
  let j := TopCat.isoOfHomeo (X := TopCat.of (Set.compl K)) (Y := TopCat.of (Set.compl W)) home
  have iso := Functor.mapIso ((singularHomologyFunctor.{0,0,1} (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat)) j
  have ss := compact_exterior_zero W (hk.image e.continuous) n pos (by omega)
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((ModuleCat.isZero_iff_subsingleton.mpr ss).of_iso iso)

private theorem smaller {A B : Set (ProbeSpace p)} (sub : A <= B)
    (miss : forall y, Not (Membership.mem B (q y)))
    (n : Nat) (x : Homology Rat T n)
    (zero : homologyMap Rat n (exteriorMap q B miss) x = 0) :
    homologyMap Rat n (exteriorMap q A (fun y h => miss y (sub h))) x = 0 := by
  let j : Quiver.Hom (TopCat.of (Set.compl B)) (TopCat.of (Set.compl A)) :=
    TopCat.ofHom (ContinuousMap.mk (fun z => Subtype.mk z.val (fun h => z.property (sub h)))
      (continuous_subtype_val.subtype_mk _))
  have eq := homologyMap_comp Rat n (exteriorMap q B miss) j
  exact (DFunLike.congr_fun eq x).trans ((congrArg (homologyMap Rat n j) zero).trans (map_zero _))

set_option maxHeartbeats 1000000 in
private theorem merge_exterior {A B : Set (ProbeSpace p)}
    (ha : IsCompact A) (hb : IsCompact B)
    (ma : forall y, Not (Membership.mem A (q y)))
    (mb : forall y, Not (Membership.mem B (q y))) (x : Homology Rat T (2*p-1))
    (za : homologyMap Rat (2*p-1) (exteriorMap q A ma) x = 0)
    (zb : homologyMap Rat (2*p-1) (exteriorMap q B mb) x = 0) :
    homologyMap Rat (2*p-1)
      (exteriorMap q (Union.union A B) (fun y h => Or.elim h (ma y) (mb y))) x = 0 := by
  let Y := TopCat.of (ProbeSpace p)
  let U := extOpen A ha
  let V := extOpen B hb
  let D := Min.min U V
  let a : D <= U := inf_le_left
  let b : D <= V := inf_le_right
  let g : Quiver.Hom T ((Opens.toTopCat Y).obj D) :=
    TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk (q y) (And.intro (ma y) (mb y)))
      (q.continuous.subtype_mk _))
  let n := 2*p-1
  have ss : Subsingleton (OpenGroup (n+1) (Max.max U V)) := by
    have eq : Max.max U V = extOpen (Inter.inter A B) (ha.inter hb) := by
      ext z
      change Not (Membership.mem A z) \/ Not (Membership.mem B z) <->
        Not (Membership.mem A z /\ Membership.mem B z)
      tauto
    rw [eq]
    exact top_zero _ _ _ (by omega) (by unfold n; omega)
  have zero : homologyMap Rat n g x = 0 := by
    apply detect_intersection n U V (fun _ => Exists.intro 0 (ss.elim _ _))
    next =>
      let i := (Opens.toTopCat Y).map (homOfLE a)
      exact (DFunLike.congr_fun (homologyMap_comp Rat n g i) x).symm.trans za
    next =>
      let i := (Opens.toTopCat Y).map (homOfLE b)
      exact (DFunLike.congr_fun (homologyMap_comp Rat n g i) x).symm.trans zb
  let j : Quiver.Hom ((Opens.toTopCat Y).obj D)
      (TopCat.of (Set.compl (Union.union A B))) :=
    TopCat.ofHom (ContinuousMap.mk
      (fun z => Subtype.mk z.val (fun h => Or.elim h z.property.1 z.property.2))
      (continuous_subtype_val.subtype_mk _))
  exact (DFunLike.congr_fun (homologyMap_comp Rat n g j) x).trans
    ((congrArg (homologyMap Rat n j) zero).trans (map_zero _))

local macro "pushCancel" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

private def grow (a : ProbeSpace p) (r : Real) (t : unitInterval) (z : ProbeSpace p) :=
  a + HSMul.hSMul (Max.max (1 : Real) (t.val * (r+1) / Norm.norm (z-a))) (z-a)

private theorem grow_cont (a : ProbeSpace p) (r : Real) {D : Type} [TopologicalSpace D]
    (t : D -> unitInterval) (v : D -> ProbeSpace p) (ht : Continuous t) (hv : Continuous v)
    (nz : forall z, Not (v z = a)) : Continuous (fun z => grow a r (t z) (v z)) := by
  have c := hv.sub (continuous_const (y := a))
  exact continuous_const.add ((continuous_const.max
    (((continuous_subtype_val.comp ht).mul continuous_const).div c.norm
      (fun z => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (nz z))))).smul c)

private theorem grow_le (a : ProbeSpace p) (r : Real) (t : unitInterval) (z : ProbeSpace p) :
    dist z a <= dist (grow a r t z) a := by
  rw [dist_eq_norm, dist_eq_norm, grow, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)

private theorem grow_out (a : ProbeSpace p) (r : Real) (z : ProbeSpace p) (nz : Not (z = a)) :
    Not (Membership.mem (Metric.closedBall a r) (grow a r 1 z)) := by
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr nz)
  have le := mul_le_mul_of_nonneg_right
    (le_max_right (1 : Real) ((r+1) / Norm.norm (z-a))) pos.le
  rw [pushCancel _ pos.ne'] at le
  rw [Metric.mem_closedBall, dist_eq_norm, grow, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
  change Not (Max.max (1 : Real) (1 * (r+1) / Norm.norm (z-a)) * Norm.norm (z-a) <= r)
  rw [one_mul]
  exact not_le_of_gt ((lt_add_one r).trans_le le)

set_option maxHeartbeats 900000 in
private theorem ball_test (a : ProbeSpace p) (r : Real)
    (nz : forall y, Not (q y = a))
    (avoid : forall y, Not (Membership.mem (Metric.closedBall a r) (q y)))
    (n : Nat) (x : Homology Rat T n)
    (zero : homologyMap Rat n (exteriorMap q {a} nz) x = 0) :
    homologyMap Rat n (exteriorMap q (Metric.closedBall a r) avoid) x = 0 := by
  let P := TopCat.of (Set.compl ({a} : Set (ProbeSpace p)))
  let W := TopCat.of (Set.compl (Metric.closedBall a r))
  let u := exteriorMap q {a} nz
  let v : Quiver.Hom P W :=
    TopCat.ofHom (ContinuousMap.mk
      (fun z => Subtype.mk _ (grow_out a r z.val z.property))
      ((grow_cont a r (fun _ => 1) (fun z : P => z.val)
        continuous_const continuous_subtype_val (fun z => z.property)).subtype_mk _))
  let f := exteriorMap q (Metric.closedBall a r) avoid
  have stay (z : Prod unitInterval T) :
      Not (Membership.mem (Metric.closedBall a r) (grow a r z.1 (q z.2))) :=
    fun h => avoid z.2 ((Metric.mem_closedBall).mpr
      ((grow_le _ _ _ _).trans (Metric.mem_closedBall.mp h)))
  have hom : Nonempty (TopCat.Homotopy f (CategoryStruct.comp u v)) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk
      (fun z => Subtype.mk _ (stay z))
      ((grow_cont a r Prod.fst (fun z : Prod unitInterval T => q z.2)
        continuous_fst (q.continuous.comp continuous_snd) (fun z => nz z.2)).subtype_mk _)) ?_ ?_)
    next =>
      intro z
      apply Subtype.ext
      change grow a r 0 (q z) = q z
      simp [grow]
    next => intro z; rfl
  have eq : homologyMap Rat n f = homologyMap Rat n (CategoryStruct.comp u v) :=
    congrArg ModuleCat.Hom.hom
      (hom.some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)
  rw [homologyMap_comp] at eq
  exact (DFunLike.congr_fun eq x).trans
    ((congrArg (homologyMap Rat n v) zero).trans (map_zero _))

private theorem empty_test (pos : 0 < p) (x : Homology Rat T (2*p-1)) :
    homologyMap Rat (2*p-1) (exteriorMap q EmptyCollection.emptyCollection
      (fun _ h => False.elim h)) x = 0 := by
  let i : Quiver.Hom T (TopCat.of (ProbeSpace p)) := TopCat.ofHom q
  let j : Quiver.Hom (TopCat.of (ProbeSpace p))
      (TopCat.of (Set.compl (EmptyCollection.emptyCollection : Set (ProbeSpace p)))) :=
    TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk y (fun h => False.elim h))
      (continuous_id.subtype_mk _))
  have ex := singularChainComplex_exactAt_of_contractible Rat
    (TopCat.of (ProbeSpace p)) (2*p-1) (by omega)
  have sub := ModuleCat.isZero_iff_subsingleton.mp
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex)
  exact (DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) i j) x).trans
    ((congrArg (homologyMap Rat (2*p-1) j)
      (sub.elim (homologyMap Rat (2*p-1) i x) 0)).trans (map_zero _))

set_option maxHeartbeats 1500000 in
/-- One finite choice from a dense set detects all measurements in
the exterior of a compact obstacle separated from the coordinate image. -/
theorem exterior_tests (pos : 0 < p)
    (K : Set (ProbeSpace p)) (compact : IsCompact K)
    (gap : forall a, Membership.mem K a -> Not (Membership.mem (closure (Set.range q)) a))
    (S : ProbeSpace p -> Prop)
    (dense : forall a r, 0 < r ->
      Exists fun b => S b /\ Membership.mem (Metric.ball a r) b) :
    Exists fun s : Finset (ProbeSpace p) =>
    Exists fun safe : forall a, Membership.mem s a -> forall y, Not (q y = a) =>
      (forall a, Membership.mem s a -> S a) /\
      forall x : Homology Rat T (2*p-1),
        (forall a, forall ha : Membership.mem s a,
          homologyMap Rat (2*p-1) (exteriorMap q {a} (safe a ha)) x = 0) ->
        homologyMap Rat (2*p-1) (exteriorMap q K
          (fun y h => gap (q y) h (subset_closure (Set.mem_range_self y)))) x = 0 := by
  classical
  have data (a : K) : Exists fun b : ProbeSpace p => Exists fun r : Real =>
      S b /\ Membership.mem (Metric.ball b r) a.val /\
        forall y, Not (Membership.mem (Metric.closedBall b r) (q y)) := by
    have op := (isClosed_closure (s := Set.range q)).isOpen_compl
    refine Exists.elim (Metric.isOpen_iff.mp op a.val (gap _ a.property)) fun r hr =>
      Exists.elim (dense a.val _ (half_pos hr.1)) fun b hb => ?_
    have near := Metric.mem_ball.mp hb.2
    refine Exists.intro b (Exists.intro (r/2) (And.intro hb.1 (And.intro ?_ ?_)))
    next => rw [Metric.mem_ball, dist_comm]; exact near
    next =>
      intro y hit
      have lt := (dist_triangle (q y) b a.val).trans_lt
        (add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hit) near)
      rw [add_halves] at lt
      exact hr.2 (Metric.mem_ball.mpr lt) (subset_closure (Set.mem_range_self y))
  choose t r ok using data
  let C (i : K) := Metric.closedBall (t i) (r i)
  let B (i : K) := Metric.ball (t i) (r i)
  have safe (i : K) (y) : Not (q y = t i) := by
    intro eq
    apply (ok i).2.2 y
    rw [eq]
    exact Metric.mem_closedBall_self (Metric.pos_of_mem_ball (ok i).2.1).le
  have cover : K <= Set.iUnion B :=
    fun a ha => Set.mem_iUnion.mpr (Exists.intro (Subtype.mk a ha) (ok _).2.1)
  refine Exists.elim (compact.elim_finite_subcover B (fun _ => Metric.isOpen_ball) cover)
    fun s hs => ?_
  have good (b) (hb : Membership.mem (s.image t) b) : S b /\ forall y, Not (q y = b) := by
    refine Exists.elim (Finset.mem_image.mp hb) fun i hi => ?_
    rw [<- hi.2]
    exact And.intro (ok i).1 (safe i)
  refine Exists.intro (s.image t) (Exists.intro (fun b hb => (good b hb).2)
    (And.intro (fun b hb => (good b hb).1) ?_))
  intro x zero
  let D (u : Finset K) := Set.iUnion (fun i : K => Set.iUnion (fun _ : Membership.mem u i => C i))
  have miss (u : Finset K) (y) : Not (Membership.mem (D u) (q y)) := by
    intro h
    refine Exists.elim (Set.mem_iUnion.mp h) fun i hi =>
      Exists.elim (Set.mem_iUnion.mp hi) fun _ hC => (ok i).2.2 y hC
  have step (u : Finset K) (sub : u <= s) :
      IsCompact (D u) /\ homologyMap Rat (2*p-1) (exteriorMap q (D u) (miss u)) x = 0 := by
    induction u using Finset.induction_on with
    | empty =>
      have emp : D EmptyCollection.emptyCollection = EmptyCollection.emptyCollection := by
        ext y
        simp [D]
      suffices forall W, W = EmptyCollection.emptyCollection ->
          forall h, IsCompact W /\ homologyMap Rat (2*p-1) (exteriorMap q W h) x = 0 from
        this _ emp _
      intro W eq h
      subst W
      exact And.intro isCompact_empty (empty_test q pos x)
    | @insert i u _ ih =>
      have ins : D (insert i u) = Union.union (D u) (C i) := by
        ext y
        simp only [D, Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
        constructor
        next =>
          intro m
          refine Exists.elim m fun j hj => Exists.elim hj fun h' hC => ?_
          rcases h' with eq | old
          next => subst j; exact Or.inr hC
          next => exact Or.inl (Exists.intro j (Exists.intro old hC))
        next =>
          intro m
          rcases m with old | new
          next =>
            refine Exists.elim old fun j hj => Exists.elim hj fun h' hC => ?_
            exact Exists.intro j (Exists.intro (Or.inr h') hC)
          next => exact Exists.intro i (Exists.intro (Or.inl rfl) new)
      have prev := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      have now := ball_test q (t i) (r i) (safe i) (ok i).2.2 _ x
        (zero (t i) (Finset.mem_image_of_mem t (sub (Finset.mem_insert_self _ _))))
      have cc : IsCompact (C i) := isCompact_closedBall _ _
      suffices forall W, W = Union.union (D u) (C i) ->
          forall h, IsCompact W /\ homologyMap Rat (2*p-1) (exteriorMap q W h) x = 0 from
        this _ ins _
      intro W eq h
      subst W
      exact And.intro (prev.1.union cc)
        (merge_exterior q prev.1 cc (miss u) (ok i).2.2 x prev.2 now)
  have sub : K <= D s := by
    intro a ha
    refine Exists.elim (Set.mem_iUnion.mp (hs ha)) fun i hi =>
      Exists.elim (Set.mem_iUnion.mp hi) fun h hit =>
        Set.mem_iUnion.mpr (Exists.intro i (Set.mem_iUnion.mpr
          (Exists.intro h (Metric.ball_subset_closedBall hit))))
  exact smaller q sub (miss s) _ x (step s le_rfl).2

end
end LegendreTensor.Hodge
