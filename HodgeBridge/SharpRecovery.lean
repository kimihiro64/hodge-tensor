/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SharpSamples

/-!
# Parity of single level readings on normalized transition lifts
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))


open scoped Classical

/-- A query asks about one value and uses just one ambient probe.
After centering it may be wrong by any even integer. -/
def parityQuery {n : Nat} (f : V -> Complex) (y : V) (t : Fin n -> V)
    (b : outsideImage X p A) (u : Fin n -> outsideImage X p A) (c : Complex) : Prop :=
  Exists fun L : LinearMap (RingHom.id Rat) (outsideImage X p A) Real =>
    forall i, Exists fun k : Int =>
      (if f (t i) = c then (1 : Real) else 0) - (if f y = c then 1 else 0) =
        L (u i - b) + 2 * k

/-- Take one lift at each center. Only the probes and even errors
can change between queries. The test size is the old image rank. -/
def parityTests (f : V -> Complex) : Prop :=
  let d := Module.finrank Rat (outsideImage X p A)
  forall y : V, forall t : Fin d -> V,
    chargedCenter X p U V A a y -> (forall i, chargedCenter X p U V A a (t i)) ->
    Exists fun b : outsideImage X p A => Exists fun u : Fin d -> outsideImage X p A =>
      fixedLift X p hp U V A a y b /\
      (forall i, fixedLift X p hp U V A a (t i) (u i)) /\
      forall c : Complex, parityQuery X p V A f y t b u c

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
private theorem parity_budget {n m : Nat} (s : Fin m -> lowSample X p V)
    (f : V -> Complex) (y : V) (t : Fin n -> V)
    (b : outsideImage X p A) (u : Fin n -> outsideImage X p A)
    (F : sampleReader X p V) (E : Fin n -> sampleReader X p V)
    (compute : forall L, Exists fun D : Matrix (Fin m) (Fin n) Real =>
      sampleDifferences X p V s F E * D = liftTable X p A b u L)
    (width : m + 1 = n)
    (query : forall c : Complex, parityQuery X p V A f y t b u c)
    (c : Fin n -> Complex) :
    linkBudget X p V s m (levelTests X V f y t c) F E := by
  let L := fun j => (query (c j)).choose
  let k := fun i j => ((query (c j)).choose_spec i).choose
  let G : Matrix (Fin n) (Fin n) Real := Matrix.of fun i j => 2 * (k i j : Real)
  let T := levelTests X V f y t c
  let Z := liftTable X p A b u L
  have eq : T = Z + G := by
    apply Matrix.ext
    intro i j
    exact ((query (c j)).choose_spec i).choose_spec
  refine Exists.elim (compute L) fun D hd =>
    Exists.intro D (Exists.intro G (Exists.intro 2 (Exists.intro 0
      (Exists.intro 1 (Exists.intro 0 ?_)))))
  dsimp only
  rw [hd]
  refine And.intro le_rfl (And.intro le_rfl (And.intro le_rfl (And.intro zero_lt_one
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  next =>
    intro i j
    let z (x : V) : Int := if f x = c j then 1 else 0
    refine Exists.intro (z (t i) - z y - 2 * k i j) ?_
    have h : Z = T - G := (eq_sub_iff_add_eq.mpr eq.symm)
    change ((2 : Nat) : Real)^0 * Z i j = _
    rw [h]
    simp [T, levelTests, G, z]
  next =>
    intro i j
    exact Exists.intro (k i j) (by simp [G])
  next =>
    change (T - (Z + G)).frobeniusSq <= _
    rw [eq, sub_self]
    simp [Matrix.frobeniusSq]
  next =>
    have smaller : (m : Real) < n := Nat.cast_lt.mpr (by omega)
    have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa using mul_lt_mul_of_pos_right smaller pos

variable (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)

set_option maxHeartbeats 1700000 in
include unit in
/-- Before any points are selected the analytic samples can be
fixed at width exactly one less than the outside image. -/
theorem parity_fit (read : readsTransition X p v hp U V a)
    (x : V) (f : V -> Complex) (tests : parityTests X p hp U V A a f) :
    let d := Module.finrank Rat (outsideImage X p A)
    Exists fun r : Nat => r + 1 = d /\
      Exists fun s : Fin r -> lowSample X p V =>
        germGenerators X p V x s r /\
        (forall m, germGenerators X p V x s m -> r <= m) /\
        fitsCharges X p U V A a s f r d := by
  let r := Module.finrank Rat (liftKernel X p v A)
  have width := lift_width X p v A u unit
  refine Exists.elim (exact_test_capacity X p hp V r) fun s hs =>
    Exists.intro r (And.intro width (Exists.intro s
      (And.intro (hs.2 x).1 (And.intro (hs.2 x).2.1 ?_))))
  intro y t hy ht c
  refine Exists.elim (tests y t hy ht) fun b hb => Exists.elim hb fun w hw =>
    Exists.elim (centered_samples X p v hp U V A a read s hs.1 y t b w hw.1 hw.2.1)
      fun F hf => Exists.elim hf fun E he =>
    Exists.intro F (Exists.intro E (And.intro he.1 (And.intro he.2.1 ?_)))
  exact parity_budget X p V A s f y t b w F E he.2.2 width hw.2.2 c

def parityChart : Prop :=
  Exists fun O : X.left.Opens =>
    (forall y : V, Membership.mem (Point.overOpen (X := X) O) y.val) /\
    Exists fun g : LocalSection X O =>
      let f := fun y : V => Point.evaluate O g y.val
      (forall c : Complex, Exists fun y : V =>
        Membership.mem (cycleComponentSupport X z) y.val /\ Not (f y = c)) /\
      Exists fun b => readsTransition X p v hp U V b /\
      parityTests X p hp U V A b f

def parityAtlas : Prop :=
  forall y : ComplexPoint X,
    Exists fun W : Opens (TopCat.of (ComplexPoint X)) =>
      Membership.mem W y /\
        ((forall t : W, Not (Membership.mem (exceptionSet X A U) t.val)) \/
          parityChart X p v hp U W A z)

set_option maxHeartbeats 1800000 in
include unit in
theorem parity_to_germs (data : parityAtlas X p v hp U A z) : germAtlas X p v hp U A z := by
  intro y
  refine Exists.elim (data y) fun W hw => Exists.intro W (Exists.intro hw.1 ?_)
  refine Or.imp_right (fun chart => ?_) hw.2
  refine Exists.elim chart fun O ho => Exists.elim ho.2 fun g hg =>
    Exists.elim hg.2 fun b hb =>
    Exists.elim (parity_fit X p v hp U W A b u unit hb.1 (Subtype.mk y hw.1) _
      hb.2) fun r hr => Exists.elim hr.2 fun s hs =>
    Exists.intro O (And.intro ho.1 (Exists.intro g (And.intro hg.1
      (Exists.intro b (And.intro hb.1 (Exists.intro r (Exists.intro s
        (Exists.intro r (And.intro hs.1 (Exists.intro _ hs.2.2))))))))))

variable (maximal : maximalQuiet X p v A z U)

set_option maxHeartbeats 1900000 in
include maximal in
theorem support_from_parity (k : Nat) (hz : Order.coheight z = k)
    (u : PatchCycles X p A) (unit : rationalPeriod X p v (patchPush X p A u) = 1)
    (data : parityAtlas X p v hp U A z) :
    Exists fun D : Closeds X.left =>
      D <= pointClosed X z /\ codimAtLeast X (k+1) D /\
      vanishesOff X p v (Max.max A D) /\
      Module.finrank Rat (outsideImage X p (Max.max A D)) <
        Module.finrank Rat (outsideImage X p A) /\
      (k+1 = p ->
        let x := patchPush X p A u
        Exists fun y : X.left => Membership.mem (D : Set X.left) y /\
          Exists fun h : Order.coheight y = p => Not (componentPeriod X p y h x = 0) /\
            scalarRepair X p x /\ patchSaving X p x) := by
  exact support_from_germs X p v hp U A z maximal k hz u unit
    (parity_to_germs X p v hp U A z u unit data)

/-- A specific tuple defeats every choice of fixed ambient lifts,
even when the probe may be chosen separately for each single query. -/
def missedQuery (f : V -> Complex) : Prop :=
  let d := Module.finrank Rat (outsideImage X p A)
  Exists fun y : V => Exists fun t : Fin d -> V =>
    chargedCenter X p U V A a y /\ (forall i, chargedCenter X p U V A a (t i)) /\
    (Exists fun b : outsideImage X p A => Exists fun w : Fin d -> outsideImage X p A =>
      fixedLift X p hp U V A a y b /\ forall i, fixedLift X p hp U V A a (t i) (w i)) /\
    forall b : outsideImage X p A, forall w : Fin d -> outsideImage X p A,
      fixedLift X p hp U V A a y b -> (forall i, fixedLift X p hp U V A a (t i) (w i)) ->
        Exists fun c : Complex => Not (parityQuery X p V A f y t b w c)

def missedAt (x : ComplexPoint X) : Prop :=
  forall W : Opens (TopCat.of (ComplexPoint X)), Membership.mem W x ->
    (Exists fun y : W => Membership.mem (exceptionSet X A U) y.val) /\
    forall O : X.left.Opens,
      (forall y : W, Membership.mem (Point.overOpen (X := X) O) y.val) ->
      forall g : LocalSection X O,
        let f := fun y : W => Point.evaluate O g y.val
        (forall c : Complex, Exists fun y : W =>
          Membership.mem (cycleComponentSupport X z) y.val /\ Not (f y = c)) ->
        forall b, readsTransition X p v hp U W b ->
          missedQuery X p hp U W A b f

set_option maxHeartbeats 2200000 in
include maximal in
theorem missed_of_no_atlas (fail : Not (parityAtlas X p v hp U A z)) :
    Exists fun x => missedAt X p v hp U A z x := by
  refine Exists.elim (not_forall.mp fail) fun x hx => Exists.intro x ?_
  intro W hw
  have miss := not_exists.mp hx W
  refine And.intro ?_ ?_
  next =>
    by_contra! empty
    exact miss (And.intro hw (Or.inl empty))
  next =>
    intro O inner g f varies b read
    have bad : Not (parityTests X p hp U W A b f) := fun good =>
      miss (And.intro hw (Or.inr (Exists.intro O (And.intro inner (Exists.intro g
        (And.intro varies (Exists.intro b (And.intro read good))))))))
    refine Exists.elim (not_forall.mp bad) fun y hy =>
      Exists.elim (not_forall.mp hy) fun t ht => Exists.intro y (Exists.intro t ?_)
    have ref := not_imp.mp ht
    have rows := not_imp.mp ref.2
    refine And.intro ref.1 (And.intro rows.1 (And.intro ?_ ?_))
    next =>
      have pick := fixed_lift_exists X p v hp U W A z b maximal read
      refine Exists.elim (pick y ref.1) fun h hh =>
        Exists.intro h (Exists.intro (fun i => (pick (t i) (rows.1 i)).choose)
          (And.intro hh (fun i => (pick (t i) (rows.1 i)).choose_spec)))
    next =>
      intro h u first rest
      apply not_forall.mp
      exact fun all => rows.2 (Exists.intro h (Exists.intro u
        (And.intro first (And.intro rest all))))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5500 in
/-- The same filtered class, old omission and unit force the
failure of this construction on every thin carrier at one step. -/
theorem hodge_parity_obstruction (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun w : hodgeClasses Rat Y q =>
    Exists fun s : FilteredSource Y q => Exists fun t : FilteredSource Y q =>
      filteredPair Y q w s t /\
      Exists fun k => k < q /\ Exists fun A => Exists fun z =>
        cleanComponent Y q k w.val A z /\
        Exists fun u : PatchCycles Y q A =>
          rationalPeriod Y q w.val (patchPush Y q A u) = 1 /\
          (Exists fun U => thinCarrier Y q w.val A z U) /\
          forall U, thinCarrier Y q w.val A z U ->
            forall hp : 0 < q, Exists fun x => missedAt Y q w.val hp U A z x := by
  by_contra no
  apply bad
  apply hodge_iff_deeper_drop.mpr
  intro Y i sm pr q b s t hs ht k lt D z clean c read u one
  let w : hodgeClasses Rat Y q :=
    Subtype.mk b (And.intro (Exists.intro s hs) (Exists.intro t ht))
  have unit : rationalPeriod Y q b (patchPush Y q D u) = 1 := (read u).symm.trans one
  by_contra stall
  apply no
  refine Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr ?_)))
  refine Exists.intro q (Exists.intro w (Exists.intro s (Exists.intro t ?_)))
  refine And.intro (And.intro hs ht) (Exists.intro k (And.intro lt ?_))
  refine Exists.intro D (Exists.intro z (And.intro clean (Exists.intro u ?_)))
  refine And.intro unit (And.intro (thin_carrier Y q b D z k lt clean) ?_)
  intro W thin pos
  apply missed_of_no_atlas Y q b pos W D z thin.1
  intro data
  refine Exists.elim (support_from_parity Y q b pos W D z thin.1 k clean.2.1 u unit data)
    fun C hc => stall (Exists.intro C (And.intro hc.2.1 hc.2.2.2.1))

end
end LegendreTensor.Hodge
