/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FiniteCarrier
import NeighborhoodPeriods
import OverlapBoundary

/-!
# Simultaneous overlap tests for a minimal family of contractible patches
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

section
open scoped Classical

variable {Y : TopCat.{0}} {I : Type} {R U : Opens Y} {V : I -> Opens Y} {n : Nat}

private theorem minimal_patches (hu : U <= R) (hv : forall i, V i <= R)
    (cover : forall y, Membership.mem R y ->
      Membership.mem U y \/ Exists fun i => Membership.mem (V i) y)
    (F : Module.Dual Rat (OpenGroup n R))
    (base : forall y, F (openHomologyMap n hu y) = 0)
    (one : Exists fun x => F x = 1) :
    Exists fun s : Finset I => s.Nonempty /\
      (Exists fun d => F (openHomologyMap n (patches_le hu hv s) d) = 1) /\
      forall t : Finset I, t.card < s.card ->
        forall w, F (openHomologyMap n (patches_le hu hv t) w) = 0 := by
  refine Exists.elim one fun x hx => ?_
  refine Exists.elim (finite_open_carrier hu hv cover n x) fun s hs =>
    Exists.elim hs fun d hd => ?_
  let test (t : Finset I) := Exists fun u => F (openHomologyMap n (patches_le hu hv t) u) = 1
  have any : Exists fun m : Nat => Exists fun t : Finset I => t.card = m /\ test t :=
    Exists.intro s.card (Exists.intro s (And.intro rfl
      (Exists.intro d ((congrArg F hd).trans hx))))
  refine Exists.elim (Nat.find_spec any) fun t ht => Exists.intro t (And.intro ?_
    (And.intro ht.2 ?_))
  next =>
    by_contra empty
    have e : addPatches U V t <= U := by
      simp [addPatches, Finset.not_nonempty_iff_eq_empty.mp empty]
    refine Exists.elim ht.2 fun y hy => ?_
    have zero := base (openHomologyMap n e y)
    exact one_ne_zero (hy.symm.trans ((congrArg F (DFunLike.congr_fun
      (openHomologyMap_comp n e hu) y)).trans
      zero))
  next =>
    intro a small y
    by_contra ne
    let f := openHomologyMap n (patches_le hu hv a)
    have hit : test a := by
      refine Exists.intro (HSMul.hSMul (Inv.inv (F (f y))) y) ?_
      change F (f _) = 1
      rw [map_smul, map_smul, smul_eq_mul]
      exact (isUnit_iff_ne_zero.mpr ne).inv_mul_cancel
    rw [ht.1] at small
    exact (not_lt_of_ge (Nat.find_min' any (Exists.intro a (And.intro rfl hit)))) small

private theorem last_patch [DecidableEq I] (U : Opens Y) (V : I -> Opens Y)
    (s : Finset I) (i : I) (hi : Membership.mem s i) :
    addPatches U V s = Max.max (V i) (addPatches U V (s.erase i)) := by
  have h : s.sup V = Max.max (V i) ((s.erase i).sup V) := by
    have e := Finset.sup_insert (s := s.erase i) (b := i) (f := V)
    rw [Finset.insert_erase hi] at e
    exact e
  unfold addPatches
  rw [h, sup_left_comm]

theorem overlap_unit {p : Nat} (hp : 0 < p)
    (F : Module.Dual Rat (OpenGroup (2*p) R))
    {W T : Opens Y} [ContractibleSpace T] (hw : W <= R) (ht : T <= R)
    (zero : forall y, F (openHomologyMap (2*p) hw y) = 0)
    (w : OpenGroup (2*p) R) (one : F w = 1)
    (lift : Exists fun d => openHomologyMap (2*p) (sup_le ht hw) d = w) :
    let G := F.comp (openHomologyMap (2*p) (sup_le ht hw))
    Exists fun b => overlapReading p hp W T G b /\
      Not (Exists fun g : Module.Dual Rat (OpenGroup (2*p-1) W) => forall a,
        b a = g (openHomologyMap (2*p-1) (show Min.min T W <= W from inf_le_right) a)) /\
      Exists fun z => Exists fun d => matched p hp W T z d /\
        openHomologyMap (2*p-1) (show Min.min T W <= W from inf_le_right) z = 0 /\
        b z = 1 /\ openHomologyMap (2*p) (sup_le ht hw) d = w := by
  intro G
  have prev : forall y,
      G (openHomologyMap (2*p) (show W <= Max.max T W from le_sup_right) y) = 0 := by
    intro y
    exact (congrArg F (DFunLike.congr_fun
      (openHomologyMap_comp (2*p) le_sup_right (sup_le ht hw)) y).symm).trans (zero y)
  refine Exists.elim (read_overlap p hp W T G prev) fun b hb =>
    Exists.elim lift fun d hd => ?_
  have g : G d = 1 := (congrArg F hd).trans one
  refine Exists.intro b (And.intro hb (And.intro ?_ ?_))
  next =>
    intro h
    exact one_ne_zero (g.symm.trans ((overlap_split_iff p hp W T G b hb).mp h d))
  next =>
    refine Exists.elim (match_from_union p hp W T d) fun z hz =>
      Exists.intro z (Exists.intro d ?_)
    exact And.intro hz (And.intro (matched_killed p hp W T hz)
      (And.intro ((hb z d hz).trans g) hd))

end

open scoped Classical

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (p : Nat) (A : Closeds X.left) (z : X.left)
  (c : RelativeCohomology Rat (stratumPair X A z) (2*p))

/-- Each eligible patch lies in a neighborhood where this particular
relative reading is zero. The patch itself is contractible. -/
def eligible (T : Opens (TopCat.of (ComplexPoint X))) : Prop :=
  ContractibleSpace T /\
    Exists fun B : Opens (TopCat.of (ComplexPoint X)) =>
      T <= B /\ Exists fun h : B <= outside X A =>
        relativeCohomologyMap Rat (2*p) (cutMap (away_le X A z) h) c = 0

abbrev Label := Subtype (eligible X p A z c)

def piece (i : Label X p A z c) := i.val

theorem piece_le (i : Label X p A z c) :
    piece X p A z c i <= outside X A :=
  i.property.2.choose_spec.1.trans i.property.2.choose_spec.2.choose

theorem piece_cover (zeros : localZeros X p A z c) :
    forall y, Membership.mem (outside X A) y ->
      Membership.mem (away X A z) y \/ Exists fun i => Membership.mem (piece X p A z c i) y := by
  intro y hy
  by_cases mem : Membership.mem (cycleComponentSupport X z) y
  next =>
    refine Or.inr ?_
    refine Exists.elim (zeros y hy mem (outside X A) hy) fun B hb =>
      Exists.elim hb.2.2 fun h eq => ?_
    refine Exists.elim (exists_contractibleOpen_le X y B hb.2.1) fun T ht => ?_
    have good : eligible X p A z c T :=
      And.intro ht.2.1 (Exists.intro B (And.intro ht.2.2 (Exists.intro h eq)))
    exact Exists.intro (Subtype.mk T good) ht.1
  next =>
    exact Or.inl (And.intro trivial (fun h => Or.elim h hy.2 mem))

/-- Restrict the ambient period to the current open. -/
def onOpen (v : AmbientClass X (2*p)) : Module.Dual Rat (OpenGroup (2*p) (outside X A)) :=
  (rationalPeriod X p v).comp (patchPush X p A)

set_option maxHeartbeats 1200000 in
theorem single_piece_zero (v : AmbientClass X (2*p)) (read : stratumReading X p v A z c)
    (i : Label X p A z c) (d : OpenGroup (2*p) (addPatches (away X A z)
      (piece X p A z c) {i})) :
    onOpen X p A v (openHomologyMap (2*p)
      (patches_le (away_le X A z) (piece_le X p A z c) {i}) d) = 0 := by
  refine Exists.elim i.property.2 fun B hb => Exists.elim hb.2 fun h eq => ?_
  have cover : addPatches (away X A z) (piece X p A z c) {i} <= Max.max B (away X A z) := by
    rw [addPatches, Finset.sup_singleton]
    exact sup_le le_sup_right (le_sup_of_le_left hb.1)
  refine Exists.elim (cut_period (away_le X A z) h cover (2*p) c d) fun a ha => ?_
  rw [eq, map_zero, LinearMap.zero_apply] at ha
  exact (read _).symm.trans ha.symm

/-- A common unit period is detected whichever patch is added last.
The old open and its overlap change with the choice of the last patch. -/
def finiteWitness (hp : 0 < p) (v : AmbientClass X (2*p)) (x : PeriodDomain X p) : Prop :=
  rationalPeriod X p v x = 1 /\
  Exists fun u : PatchCycles X p A => patchPush X p A u = x /\
  Exists fun s : Finset (Label X p A z c) => 2 <= s.card /\
    (forall t : Finset (Label X p A z c), t.card < s.card ->
      forall d, onOpen X p A v (openHomologyMap (2*p)
        (patches_le (away_le X A z) (piece_le X p A z c) t) d) = 0) /\
    forall i, Membership.mem s i ->
      let W := addPatches (away X A z) (piece X p A z c) (s.erase i)
      let T := piece X p A z c i
      let hw := patches_le (away_le X A z) (piece_le X p A z c) (s.erase i)
      let ht := piece_le X p A z c i
      let j := openHomologyMap (2*p) (sup_le ht hw)
      let G := (onOpen X p A v).comp j
      let k := openHomologyMap (2*p-1) (show Min.min T W <= W from inf_le_right)
      Exists fun b => overlapReading p hp W T G b /\
        Not (Exists fun g : Module.Dual Rat (OpenGroup (2*p-1) W) => forall a, b a = g (k a)) /\
        Exists fun a => Exists fun d => matched p hp W T a d /\
          k a = 0 /\ b a = 1 /\ j d = u

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_witness (hp : 0 < p) (v : AmbientClass X (2*p))
    (read : stratumReading X p v A z c) (zeros : localZeros X p A z c)
    (one : Exists fun u => onOpen X p A v u = 1) :
    Exists fun x => finiteWitness X p A z c hp v x := by
  let F := onOpen X p A v
  let U := away X A z
  let V := piece X p A z c
  let hu := away_le X A z
  let hv := piece_le X p A z c
  have base : forall y, F (openHomologyMap (2*p) hu y) = 0 := by
    intro y
    let j := openHomologyMap (2*p) hu
    have eq : (relativeHomologyProjection Rat (stratumPair X A z) (2*p)).hom (j y) = 0 :=
      (relativeProjection_eq_zero_iff _ _ _).mpr (Exists.intro y rfl)
    exact (read (j y)).symm.trans ((congrArg
      (relativeCohomologyEquivDualHomology Rat (stratumPair X A z) (2*p) c) eq).trans
        (map_zero _))
  refine Exists.elim (minimal_patches hu hv (piece_cover X p A z c zeros) F base one)
    fun s hs => Exists.elim hs.2.1 fun d hd => ?_
  have size : 2 <= s.card := by
    have pos := Finset.card_pos.mpr hs.1
    by_contra low
    have eq : s.card = 1 := by omega
    refine Exists.elim (Finset.card_eq_one.mp eq) fun i hi => ?_
    subst s
    exact one_ne_zero (hd.symm.trans (single_piece_zero X p A z c v read i d))
  let u := openHomologyMap (2*p) (patches_le hu hv s) d
  refine Exists.intro (patchPush X p A u) (And.intro hd (Exists.intro u (And.intro rfl
    (Exists.intro s (And.intro size (And.intro hs.2.2 ?_))))))
  intro i hi W T hw ht j G k
  have htC : ContractibleSpace T := i.property.1
  have le : addPatches U V s <= Max.max T W := (last_patch U V s i hi).le
  have lift : Exists fun e => j e = u :=
    Exists.intro (openHomologyMap (2*p) le d)
      (DFunLike.congr_fun (openHomologyMap_comp (2*p) le (sup_le ht hw)) d).symm
  exact overlap_unit hp F hw ht (hs.2.2 _ (Finset.card_erase_lt_of_mem hi)) u hd lift

private theorem normalized_open (v : AmbientClass X (2*p))
    (h : Not (vanishesOff X p v A)) : Exists fun w => onOpen X p A v w = 1 := by
  have nz : Exists fun w => Not (onOpen X p A v w = 0) := by
    by_contra! zero
    apply h
    intro x hx
    refine Exists.elim (LinearMap.mem_range.mp hx) fun d hd => ?_
    exact (congrArg (rationalPeriod X p v) hd.symm).trans (zero d)
  refine Exists.elim nz fun w hw => ?_
  refine Exists.intro (HSMul.hSMul (Inv.inv (onOpen X p A v w)) w) ?_
  rw [map_smul, smul_eq_mul]
  exact (isUnit_iff_ne_zero.mpr hw).inv_mul_cancel

/-- The minimum family condition, with a simultaneous lift in every
ordering, itself needs no arithmetic hypothesis. Failure of gluing
forces the arithmetic obstruction on every such witness after a
single further exclusion. -/
theorem failed_gluing_price (hp : 0 < p) (v : hodgeClasses Rat X p)
    (k : Nat) (lt : k < p) (clean : cleanComponent X p k v.val A z)
    (read : stratumReading X p v.val A z c)
    (fail : Not (gluesAfter X p k hp A z c)) :
    Exists fun D => codimAtLeast X (k+1) D /\
      let B := Max.max A D
      let d := relativeCohomologyMap Rat (2*p)
        (stratumMap X (show A <= B from le_sup_left) z) c
      cleanComponent X p k v.val B z /\ stratumReading X p v.val B z d /\
        (Exists fun x => finiteWitness X p B z d hp v.val x) /\
        forall x, finiteWitness X p B z d hp v.val x -> stratumPrices X p v x := by
  refine Exists.elim (stabilize_below X p k A) fun D hd =>
    Exists.intro D (And.intro hd.1 ?_)
  intro B d
  have no : Not (vanishesOff X p v.val B) :=
    fun h => fail ((gluesAfter_iff X p k v.val hp read).mpr
      (Exists.intro D (And.intro hd.1 h)))
  have cleanB := clean_deeper X p k v.val clean hd.1
  have readB : stratumReading X p v.val B z d := stratum_refine X p v.val le_sup_left read
  have first := finite_witness X p B z d hp v.val readB
    (local_zeros X p k v.val lt cleanB d) (normalized_open X p B v.val no)
  refine And.intro cleanB (And.intro readB (And.intro first ?_))
  intro x hx
  have mem : Membership.mem (outsideImage X p B) x :=
    Exists.intro hx.2.choose hx.2.choose_spec.1
  exact price_stratum X p hp v x (lifts_of_stableBelow X p k lt hd.2 x mem) hx.1

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1600000 in
/-- One successful arithmetic comparison on any one of the finite
witnesses suffices. Neither the witness nor the cover is fixed in
advance of the input. -/
theorem hodge_iff_finite_overlap :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (hq : 0 < q) (v : AmbientClass Y (2*q)) (s t : FilteredSource Y q),
        filteredToDeRhamCohomology Y q (2*q : Nat) s =
          fieldToDeRhamCohomologyLinear Rat Y (2*q) v ->
        filteredToDeRhamCohomology Y q (2*q : Nat) t =
          deRhamConj Y (2*q : Nat) (fieldToDeRhamCohomologyLinear Rat Y (2*q) v) ->
        forall r, r < q -> forall A z, cleanComponent Y q r v A z ->
        forall c, stratumReading Y q v A z c ->
          (Exists fun x => finiteWitness Y q A z c hq v x) ->
            Exists fun x => finiteWitness Y q A z c hq v x /\ patchSaving Y q x := by
  constructor
  next =>
    intro h Y _ _ _ q _ v s t hs ht _ _ A z _ c _ witness
    have alg : Membership.mem (algebraicCycleClassSpan Y q) v :=
      h Y q (And.intro (Exists.intro s hs) (Exists.intro t ht))
    refine Exists.elim witness fun x hx => Exists.intro x (And.intro hx ?_)
    apply (patchSaving_iff Y q x).mpr
    intro lift
    exact one_ne_zero (hx.1.symm.trans ((algebraic_iff_lift_tests Y q v).mp alg x lift))
  next =>
    intro save
    apply hodge_iff_neighborhood_gluing.mpr
    intro Y _ _ _ q hq v s t hs ht r lt A z clean c read _
    let w : hodgeClasses Rat Y q :=
      Subtype.mk v (And.intro (Exists.intro s hs) (Exists.intro t ht))
    by_contra fail
    refine Exists.elim (failed_gluing_price Y q A z c hq w r lt clean read fail) fun D hd => ?_
    have hit := save Y q hq v s t hs ht r lt (Max.max A D) z hd.2.1 _
      hd.2.2.1 hd.2.2.2.1
    refine Exists.elim hit fun x hx => ?_
    exact (hd.2.2.2.2 x hx.1).2.2.1 hx.2

end
end LegendreTensor.Hodge
