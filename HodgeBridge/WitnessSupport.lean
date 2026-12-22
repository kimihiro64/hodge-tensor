/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LocalMeasurements

/-!
# From one analytic reading to one priced algebraic component
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace
open scoped Classical

namespace LegendreTensor.Hodge
noncomputable section

section Measure

variable (Y : CycleBase) (p : Nat) (hp : 0 < p)
    (U V : Opens (TopCat.of (ComplexPoint Y))) (q : ContinuousMap V (ProbeSpace p))
    (K : Set (ProbeSpace p))
    (gap : forall a, Membership.mem K a ->
      Not (Membership.mem (closure (Set.range (overlapTuple Y p V q U))) a))
    (b : OpenGroup (2*p-1) (Min.min V U)) (d : OpenGroup (2*p) (Max.max V U))

/-- A second cancellation occurs when the restricted measurement
extends across the earlier patch while still avoiding K. -/
theorem earlier_zero (matchB : matched p hp U V b d)
    (g : ContinuousMap U (ProbeSpace p)) (off : forall y, Not (Membership.mem K (g y)))
    (agree : forall z : (Min.min V U : Opens (TopCat.of (ComplexPoint Y))),
      g (Subtype.mk z.val z.property.2) = q (Subtype.mk z.val z.property.1)) :
    exteriorReading Y p V q U K gap b = 0 := by
  let T := TopCat.of (ComplexPoint Y)
  let j := (Opens.toTopCat T).map (homOfLE (show Min.min V U <= U from inf_le_right))
  let r := exteriorMap (T := (Opens.toTopCat T).obj U) g K off
  have kill : homologyMap Rat (2*p-1) j b = 0 := matched_killed p hp U V matchB
  have eq : exteriorMap (overlapTuple Y p V q U) K
      (fun y h => gap _ h (subset_closure (Set.mem_range_self y))) =
      CategoryStruct.comp j r := TopCat.ext (fun z => Subtype.ext (agree z).symm)
  unfold exteriorReading
  rw [eq]
  exact (DFunLike.congr_fun (homologyMap_comp Rat (2*p-1) j r) b).trans
    ((congrArg (homologyMap Rat (2*p-1) r) kill).trans (map_zero _))

variable [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1700000 in
/-- Global avoidance of one level forces this particular boundary
to vanish in the punctured target. The lift need only live on the union. -/
theorem puncture_zero (matchB : matched p hp U V b d)
    (A : Closeds Y.left) (reach : outside Y A <= Max.max V U)
    (a : ProbeSpace p) (safe : forall y, Not (overlapTuple Y p V q U y = a))
    (proper : codimAtLeast Y (p+1) (Min.min A (levelClosure Y p V q a)))
    (avoid : representedIn (2*p) (outside Y (levelClosure Y p V q a)) Top.top
      (openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d)) :
    homologyMap Rat (2*p-1) (exteriorMap (overlapTuple Y p V q U) {a} safe) b = 0 := by
  let Z := levelClosure Y p V q a
  let B := Min.min V (outside Y Z)
  have bv : B <= V := inf_le_left
  have take : Min.min (Max.max V U) (outside Y Z) <= Max.max B U :=
    fun _ h => Or.elim h.1 (fun m => Or.inl (And.intro m h.2)) Or.inr
  refine Exists.elim (analytic_refine Y p _ A Z reach proper d avoid) fun k hk =>
    Exists.elim hk fun w hw => Exists.elim (simultaneous_match p hp U V B _ bv take w)
      fun c hc => ?_
  have same : matched p hp U V c d := by
    rw [<- hw]
    exact hc.1
  rw [matched_unique p hp U V matchB same]
  let j : B -> V := fun y => Subtype.mk y.val (bv y.property)
  have cont : Continuous j := continuous_subtype_val.subtype_mk _
  have off (y : B) : Not (q (j y) = a) :=
    fun eq => y.property.2.2 (subset_closure (Exists.intro (j y) (And.intro eq rfl)))
  let map : Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint Y))).obj B)
      (TopCat.of (Set.compl ({a} : Set (ProbeSpace p)))) :=
    TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk (q (j y)) (off y))
      ((q.continuous.comp cont).subtype_mk off))
  exact hc.2 _ _ map (TopCat.ext (fun _ => rfl))

/-- The component is an actual point of the chosen algebraic level
of exact codimension p and is generically outside A. -/
def chargedCut (A : Closeds Y.left) (x : PeriodDomain Y p) (Z : Closeds Y.left) : Prop :=
    Not (Membership.mem (outsideImage Y p Z) x) /\
    codimAtLeast Y p Z /\ codimAtLeast Y (p+1) (Min.min A Z) /\
    Exists fun z : Y.left => Membership.mem (Z : Set Y.left) z /\
      Not (Membership.mem (A : Set Y.left) z) /\
      Exists fun h : Order.coheight z = p =>
        Not (componentPeriod Y p z h x = 0) /\
        rationalPeriod Y p (HSMul.hSMul (Inv.inv (componentPeriod Y p z h x))
          (cycleComponentSheafClass Y z h)) x = 1 /\
        scalarRepair Y p x /\ patchSaving Y p x

def paidLevel (A : Closeds Y.left) (x : PeriodDomain Y p) : Prop :=
  Exists fun a : ProbeSpace p => chargedCut Y p A x (levelClosure Y p V q a)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1800000 in
/-- A single nonzero measurement on one matched boundary selects one
level. There is no hypothesis on a second lift of the same class. -/
theorem pay_reading (matchB : matched p hp U V b d)
    (A : Closeds Y.left) (depth : codimAtLeast Y 1 A) (reach : outside Y A <= Max.max V U)
    (regular : fromSections Y V p q) (compact : IsCompact K)
    (hit : Not (exteriorReading Y p V q U K gap b = 0))
    (x : PeriodDomain Y p)
    (push : openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d = x) :
    paidLevel Y p V q A x := by
  let t := overlapTuple Y p V q U
  refine Exists.elim (exterior_tests t hp K compact gap _
    (dense_proper_levels Y V p q A depth (sectionTuple_levels Y V p q regular))) fun s hs =>
    Exists.elim hs fun safe tests => ?_
  by_contra none
  apply hit
  apply tests.2 b
  intro a ha
  have both := tests.1 a ha
  apply puncture_zero Y p hp U V q b d matchB A reach a (safe a ha) both.2
  rw [push]
  by_contra blocked
  refine Exists.elim (detect_inside Y p _ both.1 x blocked) fun z hz =>
    Exists.elim hz.2 fun h nz => ?_
  have off : Not (Membership.mem (A : Set Y.left) z) := by
    intro mem
    have deep := both.2 z (And.intro mem hz.1)
    rw [h] at deep
    exact (Nat.not_succ_le_self p) (ENat.natCast_le_natCast.mp deep)
  have pay := price_component Y p x z h nz
  have out : Not (Membership.mem (outsideImage Y p (levelClosure Y p V q a)) x) :=
    fun h => blocked (Exists.intro le_top h)
  apply none
  refine Exists.intro a (And.intro out ?_)
  exact (And.intro both.1 (And.intro both.2 (Exists.intro z
    (And.intro hz.1 (And.intro off (Exists.intro h (And.intro nz (And.intro pay.1
      (And.intro pay.2 (scalarRepair.saving Y p x pay.2))))))))))

theorem paidLevel.saving {A : Closeds Y.left} {x : PeriodDomain Y p}
    (h : paidLevel Y p V q A x) : patchSaving Y p x := by
  refine Exists.elim h fun _ hs => Exists.elim hs.2.2.2 fun _ hz =>
    Exists.elim hz.2.2 fun _ h0 => h0.2.2.2

end Measure

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (A : Closeds X.left) (z : X.left)
    (c : RelativeCohomology Rat (stratumPair X A z) (2*p))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
/-- Only confinement is required to construct the new overlap and its
unit cycle. When k is positive, the required open is automatic for
every last choice. A nonzero exterior reading pays on this same x. -/
theorem witness_levels (k : Nat) (pos : 0 < k) (v : AmbientClass X (2*p))
    (clean : cleanComponent X p k v A z) (x : PeriodDomain X p)
    (witness : finiteWitness X p A z c hp v x) :
    Exists fun s : Finset (Label X p A z c) => 2 <= s.card /\
    forall i, Membership.mem s i ->
      let W := addPatches (away X A z) (piece X p A z c) (s.erase i)
      let T := piece X p A z c i
      forall (q : ContinuousMap T (ProbeSpace p)) (K : Set (ProbeSpace p)),
        fromSections X T p q -> IsCompact K -> confined X p W T q K ->
        Exists fun R : Opens (TopCat.of (ComplexPoint X)) =>
          R <= W /\ Max.max T R = Max.max T W /\
          Exists fun gap : forall a, Membership.mem K a ->
            Not (Membership.mem (closure (Set.range (overlapTuple X p T q R))) a) =>
          Exists fun b => Exists fun d => matched p hp R T b d /\
            openHomologyMap (2*p) (show Max.max T R <= Top.top from le_top) d = x /\
            onUnion X p R T v d = 1 /\
            (Not (exteriorReading X p T q R K gap b = 0) ->
              paidLevel X p T q (Max.max A (pointClosed X z)) x) := by
  refine Exists.elim (finite_witness_collision X p k A z v clean pos c hp x witness)
    fun u hu => Exists.elim hu.2 fun s hs => Exists.intro s (And.intro hs.1 ?_)
  intro i hi W T q K reg compact conf
  refine Exists.elim ((hs.2 i hi).2 q K conf) fun R hr => Exists.elim hr fun sub hsub =>
    Exists.elim hsub.2.2 fun L hL => Exists.elim hL.2 fun b hb => Exists.elim hb fun d hd => ?_
  let H := Max.max A (pointClosed X z)
  have depth : codimAtLeast X 1 H :=
    weaken_depth X pos (depth_union X clean.1 (point_depth X k z clean.2.1.ge))
  have reach : outside X H <= Max.max T R := by
    rw [hsub.1]
    exact le_sup_left.trans le_sup_right
  let inc := sup_le (piece_le X p A z c i)
    (sub.trans (patches_le (away_le X A z) (piece_le X p A z c) (s.erase i)))
  have lift : openHomologyMap (2*p) (show Max.max T R <= Top.top from le_top) d = x :=
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) inc
      (show outside X A <= Top.top from le_top)) d).trans
        ((congrArg (patchPush X p A) hd.2.2).trans hu.1)
  have one : onUnion X p R T v d = 1 :=
    (congrArg (rationalPeriod X p v) lift).trans witness.1
  refine Exists.intro R (And.intro sub (And.intro hsub.1 (Exists.intro hsub.2.1
    (Exists.intro b (Exists.intro d (And.intro hd.1 (And.intro lift (And.intro one ?_))))))))
  exact fun hit => pay_reading X p hp R T q K _ b d hd.1 H depth reach reg compact hit x lift

/-- One reading of one lift. Its patch pair need only contain a
Zariski open, with no prescribed homology lift on that smaller open. -/
def readsLift (D : Closeds X.left) (V : Opens (TopCat.of (ComplexPoint X)))
    (q : ContinuousMap V (ProbeSpace p)) (x : PeriodDomain X p) : Prop :=
  codimAtLeast X 1 D /\ fromSections X V p q /\
  Exists fun U : Opens (TopCat.of (ComplexPoint X)) => outside X D <= Max.max V U /\
  Exists fun K : Set (ProbeSpace p) => IsCompact K /\
  Exists fun gap : forall a, Membership.mem K a ->
    Not (Membership.mem (closure (Set.range (overlapTuple X p V q U))) a) =>
  Exists fun b => Exists fun d => matched p hp U V b d /\
    openHomologyMap (2*p) (show Max.max V U <= Top.top from le_top) d = x /\
    Not (exteriorReading X p V q U K gap b = 0)

def visibleBoundary (x : PeriodDomain X p) : Prop :=
  Exists fun D => Exists fun V => Exists fun q => readsLift X p hp D V q x

def selectedLevel (W : Submodule Rat (PeriodDomain X p)) (Z : Closeds X.left) : Prop :=
  Exists fun x => Membership.mem W x /\
  Exists fun D => Exists fun V => Exists fun q => readsLift X p hp D V q x /\
  Exists fun a => levelClosure X p V q a = Z /\ chargedCut X p D x Z

set_option maxHeartbeats 1000000 in
private theorem choose_cut (W : Submodule Rat (PeriodDomain X p)) (x : PeriodDomain X p)
    (mem : Membership.mem W x) (h : visibleBoundary X p hp x) :
    Exists fun Z => selectedLevel X p hp W Z /\ codimAtLeast X p Z /\
      Not (Membership.mem (outsideImage X p Z) x) := by
  refine Exists.elim h fun D hd => Exists.elim hd fun V hv => Exists.elim hv fun q hq =>
    Exists.elim hq.2.2 fun U hu => Exists.elim hu.2 fun K hk => Exists.elim hk.2 fun gap hg =>
    Exists.elim hg fun b hb => Exists.elim hb fun d h0 => ?_
  refine Exists.elim (pay_reading X p hp U V q K gap b d h0.1 D hq.1 hu.1
    hq.2.1 hk.1 h0.2.2 x h0.2.1) fun a ha =>
      Exists.intro (levelClosure X p V q a) (And.intro ?_ (And.intro ha.2.1 ha.1))
  exact Exists.intro x (And.intro mem (Exists.intro D (Exists.intro V
    (Exists.intro q (And.intro hq (Exists.intro a (And.intro rfl ha)))))))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- Select only levels that remove an observer still present. Each
selection consumes at least one dimension. The resulting single support
works for every visible class in W, even for different patch pairs. -/
theorem finite_levels (W : Submodule Rat (PeriodDomain X p)) :
    Exists fun s : Finset (Closeds X.left) =>
      let Z := s.sup id
      (forall L, Membership.mem s L -> selectedLevel X p hp W L) /\
      codimAtLeast X p Z /\
      s.card + Module.finrank Rat (show Submodule Rat (PeriodDomain X p) from
        Min.min W (outsideImage X p Z)) <= Module.finrank Rat W /\
      forall x, Membership.mem W x -> visibleBoundary X p hp x ->
        Not (Membership.mem (outsideImage X p Z) x) := by
  classical
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let F := fun B => Min.min W (outsideImage X p B)
  have run (n : Nat) (B : Closeds X.left) (rank : Module.finrank Rat (F B) = n) :
      Exists fun t : Finset (Closeds X.left) =>
        (forall L, Membership.mem t L -> selectedLevel X p hp W L) /\
        codimAtLeast X p (t.sup id) /\
        t.card + Module.finrank Rat (F (Max.max B (t.sup id))) <= n /\
        forall y, Membership.mem (F (Max.max B (t.sup id))) y ->
          Not (visibleBoundary X p hp y) := by
    induction n using Nat.strong_induction_on generalizing B with
    | h n ih =>
      by_cases more : Exists fun x => Membership.mem (F B) x /\ visibleBoundary X p hp x
      next =>
        refine Exists.elim more fun x hx =>
          Exists.elim (choose_cut X p hp W x hx.1.1 hx.2) fun L hl => ?_
        have lt : F (Max.max B L) < F B := by
          apply lt_of_le_not_ge (inf_le_inf le_rfl (outsideImage_anti X p le_sup_left))
          intro back
          exact hl.2.2 (outsideImage_anti X p le_sup_right (back hx.1).2)
        have drop := Submodule.finrank_lt_finrank_of_lt lt
        rw [rank] at drop
        refine Exists.elim (ih _ drop _ rfl) fun t ht =>
          Exists.intro (Insert.insert L t) (And.intro ?_ ?_)
        next =>
          intro D hd
          exact Or.elim (Finset.mem_insert.mp hd) (fun eq => by rw [eq]; exact hl.1) (ht.1 D)
        next =>
          rw [Finset.sup_insert, id_eq, <- sup_assoc]
          refine And.intro (depth_union X hl.2.1 ht.2.1) (And.intro ?_ ht.2.2.2)
          have card := Finset.card_insert_le L t
          have rest := ht.2.2.1
          omega
      next =>
        refine Exists.intro EmptyCollection.emptyCollection ?_
        rw [Finset.sup_empty, sup_bot_eq, Finset.card_empty, zero_add]
        exact And.intro (fun L h => False.elim (Finset.notMem_empty L h))
          (And.intro (fun _ h => False.elim h) (And.intro rank.le
            (fun x hx vis => more (Exists.intro x (And.intro hx vis)))))
  refine Exists.elim (run _ Bot.bot rfl) fun t ht => ?_
  rw [bot_sup_eq] at ht
  refine Exists.intro t (And.intro ht.1 (And.intro ht.2.1 (And.intro
    (ht.2.2.1.trans (Submodule.finrank_mono inf_le_left)) ?_)))
  exact fun x mx vis out => ht.2.2.2 x (And.intro mx out) vis

/-- If the readings cover a class, the finite union of actual levels
supports that class, with at most the Betti number of levels. -/
theorem support_by_levels (v : AmbientClass X (2*p))
    (cover : forall x, Not (rationalPeriod X p v x = 0) -> visibleBoundary X p hp x) :
    Exists fun s : Finset (Closeds X.left) =>
      let Z := s.sup id
      (forall L, Membership.mem s L -> selectedLevel X p hp Top.top L) /\
      codimAtLeast X p Z /\
      s.card + Module.finrank Rat (outsideImage X p Z) <= Module.finrank Rat (PeriodDomain X p) /\
      Exists fun w : SupportedClass X (analyticSupport X Z) (2*p) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X (analyticSupport X Z) (2*p) w = v := by
  refine Exists.elim (finite_levels X p hp Top.top) fun s hs =>
    Exists.intro s (And.intro hs.1 (And.intro hs.2.1 (And.intro ?_ ?_)))
  next =>
    have bound := hs.2.2.1
    have eq : Min.min (Top.top : Submodule Rat (PeriodDomain X p))
        (outsideImage X p (s.sup id)) = outsideImage X p (s.sup id) :=
      inf_eq_right.mpr le_top
    rw [eq, finrank_top] at bound
    exact bound
  next =>
    apply (periods_off_iff X p v _).mp
    intro x hx
    by_contra nz
    exact hs.2.2.2 x (by trivial) (cover x nz) hx

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1600000 in
/-- The missing input is existence on one finite witness per nonempty
family. This also includes the first stratum of codimension zero. -/
theorem hodge_of_one_reading (supply :
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (hq : 0 < q) (v : AmbientClass Y (2*q)) (s t : FilteredSource Y q),
        filteredToDeRhamCohomology Y q (2*q : Nat) s =
          fieldToDeRhamCohomologyLinear Rat Y (2*q) v ->
        filteredToDeRhamCohomology Y q (2*q : Nat) t =
          deRhamConj Y (2*q : Nat) (fieldToDeRhamCohomologyLinear Rat Y (2*q) v) ->
        forall r, r < q -> forall A z, cleanComponent Y q r v A z ->
        forall c, stratumReading Y q v A z c ->
          (Exists fun x => finiteWitness Y q A z c hq v x) ->
            Exists fun x => finiteWitness Y q A z c hq v x /\ visibleBoundary Y q hq x) :
    HodgeConjecture := by
  apply hodge_iff_finite_overlap.mpr
  intro Y _ _ _ q hq v s t hs ht r lt B y clean u read ex
  refine Exists.elim (finite_levels Y q hq Top.top) fun S hS =>
    Exists.elim (supply Y q hq v s t hs ht r lt B y clean u read ex) fun x hx =>
      Exists.intro x (And.intro hx.1 ?_)
  have block := hS.2.2.2 x (by trivial) hx.2
  refine Exists.elim (detect_inside Y q _ hS.2.1 x (fun h => block h.choose_spec))
    fun w hw => Exists.elim hw.2 fun eq hit => ?_
  exact scalarRepair.saving Y q x (price_component Y q x w eq hit).2

end
end LegendreTensor.Hodge
