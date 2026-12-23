/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ScalarMultiplication

/-!
# A scalar action or calibrated separated tables on every smaller neighborhood
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p)) (hp : 0 < p)
    (U : PatchOpen X) (A : Closeds X.left) (z : X.left)
    (P : chargeReturn X p U) (V : PatchOpen X) [ContractibleSpace V]
    (a : linkClass X p (Min.min V U)) (x : V) (f : V -> Complex)

open scoped Classical

def scalarWindow : Prop :=
  Exists fun W : PatchOpen X => Membership.mem W x.val /\
    Exists fun le : W <= V =>
      Exists fun b => readsTransition X p v hp U W b /\
        actsOnLinks X p U W A b (transitionLine X p U W b)
          (lineMultiplier (f x)) (fun y => f (Subtype.mk y.val (le y.property)))

def pricedLevels : Prop :=
  forall m r : Nat, forall s : Fin m -> lowSample X p V, germGenerators X p V x s r ->
  forall W : PatchOpen X, Membership.mem W x.val -> forall n : Nat,
    Exists fun t : Fin n -> V =>
      (forall i, Membership.mem W (t i).val) /\
      (forall i, Membership.mem (exceptionSet X A U) (t i).val) /\
      Function.Injective (fun i => f (t i)) /\ (forall i, Not (f (t i) = f x)) /\
      levelTests X V f x t (fun j => f (t j)) = 1 /\
      Exists fun b : Fin n -> PeriodDomain X p =>
        (forall i, representativeAt X p v hp U V P a x (b i)) /\
        (forall i, representativeAt X p v hp U V P a (t i) (b i)) /\
        (forall F E : Fin n -> sampleReader X p V,
          (forall i, calibratedAt X p V x (F i)) ->
          (forall i, calibratedAt X p V (t i) (E i)) ->
          forall D H, (pairedTable X p V s F E D b b H).rank <= r) /\
        Not (pairedBudget X p V s x r t b b
          (levelTests X V f x t (fun j => f (t j))))

set_option maxHeartbeats 1800000 in
omit [ContractibleSpace V] in
private theorem finite_window (maximal : maximalQuiet X p v A z U)
    (closed : closedLevels X V f) (W : PatchOpen X) (hx : Membership.mem W x.val)
    (le : W <= V)
    (finite : (Set.image f {y : V | Membership.mem W y.val /\
      Membership.mem (exceptionSet X A U) y.val /\ Not (f y = f x)}).Finite) :
    scalarWindow X p v hp U A V x f := by
  let C (c : Complex) := (closed c).choose
  let K := finite.toFinset
  have miss : Not (Membership.mem K (f x)) := by
    intro h
    refine Exists.elim (finite.mem_toFinset.mp h) fun y hy => ?_
    exact hy.1.2.2 hy.2
  have avoid (J : Finset Complex) (h : Not (Membership.mem J (f x))) :
      Not (Membership.mem ((J.sup C : Closeds X.left) : Set X.left)
        (Point.underlying (X := X) x.val)) := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun t => t
    | @insert c J _ ih =>
      rw [Finset.sup_insert]
      intro mem
      refine Or.elim mem (fun eq => h ?_) (fun e =>
        ih (fun t => h (Finset.mem_insert_of_mem t)) e)
      exact Finset.mem_insert.mpr (Or.inl (((closed c).choose_spec x).mp eq))
  let O := Min.min W (outside X (K.sup C))
  have hO : Membership.mem O x.val := And.intro hx (And.intro trivial (avoid K miss))
  refine Exists.elim (exists_contractibleOpen_le X x.val O hO) fun L hL => ?_
  have ct := hL.2.1
  have sub : L <= V := hL.2.2.trans (inf_le_left.trans le)
  let g (y : L) := f (Subtype.mk y.val (sub y.property))
  have fixed (y : L) (mem : Membership.mem (exceptionSet X A U) y.val) : g y = f x := by
    let y' : V := Subtype.mk y.val (sub y.property)
    have ho := hL.2.2 y.property
    by_contra ne
    have hit : Membership.mem K (f y') := finite.mem_toFinset.mpr
      (Exists.intro y' (And.intro (And.intro ho.1 (And.intro mem ne)) rfl))
    have incl : C (f y') <= K.sup C := Finset.le_sup hit
    exact ho.2.2 (incl (((closed _).choose_spec y').mpr rfl))
  refine Exists.elim (transition_class X p v hp U L maximal.2.2.1) fun b hb =>
    Exists.intro L (And.intro hL.1 (Exists.intro sub
      (Exists.intro b (And.intro hb ?_))))
  exact line_action X p U L A b g (f x) fixed

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem scalar_or_price (maximal : maximalQuiet X p v A z U) (ret : retractsCharges X p U P)
    (read : readsTransition X p v hp U V a) (closed : closedLevels X V f) :
    scalarWindow X p v hp U A V x f \/ pricedLevels X p v hp U A P V a x f := by
  by_cases done : scalarWindow X p v hp U A V x f
  next => exact Or.inl done
  refine Or.inr ?_
  intro m r s gen W hx n
  refine Exists.elim (paired_price X p v hp U V A z s x P a maximal ret read gen)
    fun N hN => ?_
  let L := Min.min W N
  let S := Set.image f {y : V | Membership.mem L y.val /\
    Membership.mem (exceptionSet X A U) y.val /\ Not (f y = f x)}
  have inf : S.Infinite := fun fin =>
    done (finite_window X p v hp U A z V x f maximal closed L
      (And.intro hx hN.1) (inf_le_right.trans hN.2.1) fin)
  let e := Set.Infinite.natEmbedding S inf
  let t (i : Fin n) := (show Exists fun y : V =>
    (Membership.mem L y.val /\ Membership.mem (exceptionSet X A U) y.val /\
      Not (f y = f x)) /\ f y = (e i.val).val from (e i.val).property).choose
  have info (i : Fin n) : (Membership.mem L (t i).val /\
      Membership.mem (exceptionSet X A U) (t i).val /\ Not (f (t i) = f x)) /\
      f (t i) = (e i.val).val := Exists.choose_spec (e i.val).property
  have inj : Function.Injective (fun i => f (t i)) := by
    intro i j eq
    exact Fin.val_injective (e.injective
      (Subtype.ext ((info i).2.symm.trans (eq.trans (info j).2))))
  have table : levelTests X V f x t (fun j => f (t j)) = 1 := by
    apply Matrix.ext
    intro i j
    have off : Not (f x = f (t j)) := Ne.symm (info j).1.2.2
    have same : f (t i) = f (t j) <-> i = j :=
      Iff.intro (fun h => inj h) (fun h => by rw [h])
    simp only [levelTests, Matrix.of_apply, Matrix.one_apply, ite_eq_right off, sub_zero, same]
  have ex (i) := (info i).1.2.1
  refine Exists.intro t (And.intro (fun i => (info i).1.1.1)
    (And.intro ex (And.intro inj (And.intro (fun i => (info i).1.2.2) (And.intro table ?_)))))
  rw [table]
  exact hN.2.2 n t (fun i => (info i).1.1.2) ex


/-- One fixed analytic family has to serve every separated test of
length n. Readers and maps on the ambient class may be chosen last. -/
def readsSeparated {m : Nat} (s : Fin m -> lowSample X p V) (n : Nat) : Prop :=
  forall t : Fin n -> V, (forall i, Membership.mem (exceptionSet X A U) (t i).val) ->
    Function.Injective (fun i => f (t i)) -> (forall i, Not (f (t i) = f x)) ->
    forall b : Fin n -> PeriodDomain X p,
    (forall i, representativeAt X p v hp U V P a x (b i)) ->
    (forall i, representativeAt X p v hp U V P a (t i) (b i)) ->
    Exists fun F : Fin n -> sampleReader X p V =>
    Exists fun E : Fin n -> sampleReader X p V =>
      (forall i, calibratedAt X p V x (F i)) /\
      (forall i, calibratedAt X p V (t i) (E i)) /\
      Exists fun D => Exists fun H => pairedTable X p V s F E D b b H =
        levelTests X V f x t (fun j => f (t j))

def exactLevelCost : Prop :=
  forall n : Nat, Exists fun s : Fin n -> lowSample X p V =>
    germGenerators X p V x s n /\ readsSeparated X p v hp U A P V a x f s n /\
    forall m r : Nat, forall u : Fin m -> lowSample X p V,
      germGenerators X p V x u r -> readsSeparated X p v hp U A P V a x f u n -> n <= r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4800 in
/-- Calibration attains width n. The lower bound only tests separated
lists of actual exceptional points and their matched ambient lifts. -/
theorem level_optimum (price : pricedLevels X p v hp U A P V a x f) :
    exactLevelCost X p v hp U A P V a x f := by
  intro n
  refine Exists.elim (exact_test_capacity X p hp V n) fun s hs =>
    Exists.intro s (And.intro (hs.2 x).1 (And.intro ?_ ?_))
  next =>
    intro t _ _ _ b _ _
    refine Exists.elim (hs.1 n x t (levelTests X V f x t (fun j => f (t j))))
      fun F hF => Exists.elim hF fun E hE =>
      Exists.intro (fun _ => F) (Exists.intro E (And.intro (fun _ => hE.1)
        (And.intro hE.2.1 (Exists.intro 1 (Exists.intro (fun _ _ _ => 0) ?_)))))
    rw [paired_cancel, Matrix.mul_one]
    exact hE.2.2
  next =>
    intro m r u gen enc
    refine Exists.elim (price m r u gen V x.property n) fun t ht =>
      Exists.elim ht.2.2.2.2.2 fun b hb =>
      Exists.elim (enc t ht.2.1 ht.2.2.1 ht.2.2.2.1 b hb.1 hb.2.1) fun F hF =>
      Exists.elim hF fun E hE => Exists.elim hE.2.2 fun D hD => Exists.elim hD fun H eq => ?_
    have rank := hb.2.2.1 F E hE.1 hE.2.1 D H
    rw [eq, ht.2.2.2.2.1, Matrix.rank_one, Fintype.card_fin] at rank
    exact rank

/-- The common measurement is chosen before points or neighborhoods.
Its restrictions describe precisely the local charge images. -/
def measuredCover (l : Module.Dual Rat (chargeSpace X p U)) : Prop :=
  FiniteDimensional Rat (chargeSpace X p U) /\ retractsCharges X p U P /\
    readsCharges X p v U l /\
    (forall y, Exists fun N : PatchOpen X => Membership.mem N y /\
      forall W : PatchOpen X, Membership.mem W y -> W <= N ->
        chargeImage X p U W = localDirections X p U y) /\
    (forall y, Membership.mem (exceptionSet X A U) y ->
      Exists fun q : chargeSpace X p U => Membership.mem (localDirections X p U y) q /\
        l q = 1) /\
    forall T : PatchOpen X, forall [ContractibleSpace T],
      (Exists fun c => readsTransition X p v hp U T c /\
        linkDual X p (Min.min T U) c = l.comp (chargeRead X p hp U P T)) /\
      (forall W : PatchOpen X, forall [ContractibleSpace W], forall h : W <= T,
        forall w, chargeRead X p hp U P T
          (openHomologyMap (2*p-1) (inf_le_inf h (le_refl U)) w) =
            chargeRead X p hp U P W w) /\
      forall q, Membership.mem (chargeImage X p U T) q <->
        Exists fun w : OpenGroup (2*p-1) (Min.min T U) =>
          openHomologyMap (2*p-1) (show Min.min T U <= T from inf_le_left) w = 0 /\
          openHomologyMap (2*p-1) (show Min.min T U <= U from inf_le_right) w = 0 /\
          chargeRead X p hp U P T w = q

set_option maxHeartbeats 1600000 in
theorem measure_cover (maximal : maximalQuiet X p v A z U) :
    Exists fun R => Exists fun l => measuredCover X p v hp U A R l := by
  refine Exists.elim (charge_return X p U) fun R ret =>
    Exists.elim (charge_period X p v U maximal.2.2.1) fun l read =>
    Exists.intro R (Exists.intro l (And.intro (charge_finite X p U) (And.intro ret
      (And.intro read (And.intro (local_stable X p U) (And.intro ?_ ?_))))))
  next =>
    intro y hy
    refine Exists.elim (exceptional_unit X p v U A z maximal y hy) fun b hb =>
      Exists.intro _ (And.intro hb.2 ((read b).trans hb.1))
  next =>
    intro T inst
    exact And.intro (charge_transition X p v hp U R T ret l read)
      (And.intro (fun W _ => charge_natural X p hp U R T W)
        (charge_image_iff X p U hp R ret T))

variable (l : Module.Dual Rat (chargeSpace X p U))

def pricedPoint (y : ComplexPoint X) : Prop :=
  fullGerm X A z U y /\
    Exists fun O => Exists fun g => punctureAt X z y O g /\
    Exists fun T : PatchOpen X => Exists fun _ : ContractibleSpace T =>
      Exists fun hy : Membership.mem T y =>
        (forall w : T, Membership.mem (Point.overOpen (X := X) O) w.val) /\
        Exists fun c => readsTransition X p v hp U T c /\
          linkDual X p (Min.min T U) c = l.comp (chargeRead X p hp U P T) /\
          let t : T := Subtype.mk y hy
          let f := fun w : T => Point.evaluate O g w.val
          pricedLevels X p v hp U A P T c t f /\ exactLevelCost X p v hp U A P T c t f

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5500 in
theorem price_full (witness : hodgeClasses Rat X p) (maximal : maximalQuiet X p witness.val A z U)
    (data : measuredCover X p witness.val hp U A P l) (below : Order.coheight z < dim X.left)
    (y : ComplexPoint X) (full : fullGerm X A z U y) :
    pricedPoint X p witness.val hp U A z P l y := by
  refine Exists.elim (puncture_of_full X p witness U A z y maximal full below) fun O ho =>
    Exists.elim ho fun g hg => ?_
  let N : PatchOpen X := Opens.mk (Point.overOpen (X := X) O) (Point.isOpen_overOpen O)
  refine Exists.elim (exists_contractibleOpen_le X y N hg.1) fun T ht => ?_
  have ct := ht.2.1
  have inside (w : T) : Membership.mem (Point.overOpen (X := X) O) w.val :=
    ht.2.2 w.property
  let t : T := Subtype.mk y ht.1
  let f (w : T) := Point.evaluate O g w.val
  refine Exists.elim (data.2.2.2.2.2 T).1 fun c hc =>
    And.intro full (Exists.intro O (Exists.intro g (And.intro hg
      (Exists.intro T (Exists.intro ct (Exists.intro ht.1
        (And.intro inside (Exists.intro c (And.intro hc.1 (And.intro hc.2 ?_))))))))))
  have test := scalar_or_price X p witness.val hp U A z P T c t f maximal data.2.1 hc.1
    (section_levels X O T inside g)
  refine Or.elim test (fun window => ?_) (fun price =>
    And.intro price (level_optimum X p witness.val hp U A P T c t f price))
  refine Exists.elim hg.2 fun D hd => Exists.elim window fun W hw =>
    Exists.elim hw.2 fun h hW => Exists.elim hW fun a ha => ?_
  have contain (b : W) : Membership.mem (Point.overOpen (X := X) O) b.val :=
    inside (Subtype.mk b.val (h b.property))
  have center : Membership.mem (cycleComponentSupport X z) y := by
    by_contra absent
    have outsideY : Membership.mem (outside X (pointClosed X z)) y :=
      And.intro trivial absent
    refine Exists.elim (full _ outsideY Bot.bot (fun a => a)) fun u hu => ?_
    exact hu.1.2 (exception_inside X p witness.val A z U maximal u hu.2.1)
  have varies (d : Complex) : Exists fun b : W =>
      Membership.mem (cycleComponentSupport X z) b.val /\ Not (Point.evaluate O g b.val = d) := by
    by_cases h : Point.evaluate O g y = d
    next =>
      refine Exists.elim (full W hw.1 D hd.1) fun u hu =>
        Exists.intro (Subtype.mk u hu.1)
          (And.intro (exception_inside X p witness.val A z U maximal u hu.2.1) ?_)
      intro e
      exact hu.2.2 ((hd.2 u (contain (Subtype.mk u hu.1))).mpr (e.trans h.symm))
    next => exact Exists.intro (Subtype.mk y hw.1) (And.intro center h)
  refine Exists.elim (coordinate_cut X p witness.val hp U W A z a maximal O contain g varies ha.1
    (transitionLine X p U W a) (lineMultiplier (f t)) ha.2) fun K hk =>
    Exists.elim hk.2 fun C hC =>
    Exists.elim (full W hw.1 (K.sup C) hC.2.1) fun u hu => ?_
  exact False.elim (hu.2.2 (hC.2.2 (Subtype.mk u hu.1) hu.2.1))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5200 in
/-- Under Hodge failure the same stratum works for every thin carrier.
The measurement is fixed on the whole cover before choosing the point,
the regular section, the analytic family or the number of labels. -/
theorem hodge_paired_tests (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
      Exists fun k => k < q /\ Exists fun D => Exists fun y =>
        failedBands Y q w s t D y k /\
        forall W, thinCarrier Y q w.val D y W ->
          Exists fun R => Exists fun f => measuredCover Y q w.val pos W D R f /\
            Exists fun c => pricedPoint Y q w.val pos W D y R f c := by
  refine Exists.elim (hodge_annular_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun s ha =>
    Exists.elim ha fun t hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y stuck => ?_
  refine Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro s (Exists.intro t (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y (And.intro stuck ?_)))))))))))))))
  have below : Order.coheight y < dim Y.left := by
    rw [stuck.2.1.2.1]
    exact ENat.natCast_lt_natCast.mpr (hk.1.trans h.1)
  intro W thin
  refine Exists.elim (measure_cover Y q w.val pos W D y thin.1) fun R hR =>
    Exists.elim hR fun f data => Exists.intro R (Exists.intro f (And.intro data ?_))
  refine Exists.elim (stuck.2.2.2 W thin).2 fun c hc => Exists.intro c ?_
  exact price_full Y q pos W D y R f w thin.1 data below c hc.1

end
end LegendreTensor.Hodge
