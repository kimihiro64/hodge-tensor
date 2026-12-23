/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import SharedNerve

/-!
# A fixed quotient and one split injection after every deeper deletion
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
    (p : Nat) (hp : 0 < p) (v : hodgeClasses Rat X p) (s t : FilteredSource X p)
    (A : Closeds X.left) (z : X.left) (b : PeriodDomain X p) (x : ComplexPoint X)
    (U V : PatchOpen X) (k : Nat) (e : ReducedInput X p)

set_option maxHeartbeats 1400000 in
/-- An arbitrary extension may discard a period on a nonpersistent
class. Correct it without enlarging the target or changing its values
on the classes surviving every cut. -/
theorem preserve_period (left : quietOn X p v.val U) (right : quietOn X p v.val V)
    (mem : Membership.mem (allCuts X p A z (Max.max U V)) b)
    (one : rationalPeriod X p v.val b = 1) :
    Exists fun P => projectsDirections X p A z U V P /\
      Exists fun f : Module.Dual Rat (persistentDirections X p A z U V) =>
        forall y, f (P y) = rationalPeriod X p v.val y := by
  let r := rationalPeriod X p v.val
  let Q := persistentDirections X p A z U V
  have kill : sideDirections X p U V <= LinearMap.ker r := by
    refine sup_le ?_ ?_
    next =>
      intro y hy
      refine Exists.elim hy fun d hd => ?_
      rw [<- hd]
      exact left d
    next =>
      intro y hy
      refine Exists.elim hy fun d hd => ?_
      rw [<- hd]
      exact right d
  let g := (sideDirections X p U V).liftQ r kill
  let f := g.comp Q.subtype
  refine Exists.elim (project_directions X p A z U V) fun P proj => ?_
  have agree (y) (hy : Membership.mem (allCuts X p A z (Max.max U V)) y) :
      f (P y) = r y := congrArg g (proj.2 y hy)
  let c := P b
  have unit : f c = 1 := (agree b mem).trans one
  let T := P + (r - f.comp P).smulRight c
  refine Exists.intro T (And.intro (And.intro ?_ ?_) (Exists.intro f ?_))
  next =>
    intro y hy
    have a : P y = 0 := proj.1 hy
    have d : r y = 0 := kill hy
    change T y = 0
    unfold T
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, d, a, map_zero, sub_self, zero_smul, add_zero]
  next =>
    intro y hy
    unfold T
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, agree y hy, sub_self, zero_smul, add_zero]
    exact proj.2 y hy
  next =>
    intro y
    change f (P y + HSMul.hSMul (r y - f (P y)) c) = r y
    rw [map_add f, map_smul f, unit, smul_eq_mul, mul_one, add_comm, sub_add_cancel]

/-- The same functional evaluates every smaller match through a single
vector measurement, including classes outside the persistent image. -/
def periodOnMatches (M : overlapProjection X p A z U V)
    (f : Module.Dual Rat (persistentDirections X p A z U V)) : Prop :=
  forall (B C : PatchOpen X) (u : B <= U) (h : C <= V) w d,
    matched p hp C B w d ->
      f (M (openHomologyMap (2*p-1) (inf_le_inf u h) w)) =
        rationalPeriod X p v.val
          (openHomologyMap (2*p) (show Max.max B C <= Top.top from le_top) d)

/-- Choose the projection and the overlap measurement before the cut,
the closed set and both transition terms. The depth here is k+1 even
when the target class has higher codimension. -/
def sharedChart : Prop :=
  geometricChart X p hp v s A z b U V k e /\
  FiniteDimensional Rat (persistentDirections X p A z U V) /\
  Exists fun P => projectsDirections X p A z U V P /\ Not (P b = 0) /\
  Exists fun M => readsDirections X p hp A z U V P M /\
  Exists fun f => periodOnMatches X p hp v A z U V M f /\
  Exists fun a => Exists fun q => comparesPrimitives X p hp U V e a 0 q /\
    forall D, stratumCut X z D ->
      let B := cutOpen X A U D
      let C := cutOpen X A V D
      let S := Max.max B C
      let h := comparedCut X p hp U V A D q
      let u := signedOnCut X p hp U V A D a
      lowMap X p B C h = u /\
      Exists fun L => calibrated X p A z S b L /\
      Exists fun r : OddReturn X p =>
        CategoryStruct.comp (oddComparison X p) r = CategoryStruct.id _ /\
        forall Z, codimAtLeast X (k+1) Z ->
          forall g, lowMap X p B C g = u ->
            (Exists fun w => h = g + filteredImage X p B C w) /\
            forall w, h = g + filteredImage X p B C w ->
              sharedNerve X p hp A z U V M B C (offLevel X C Z) inf_le_left inf_le_left
                P b x r g (filteredImage X p B C w) L

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6100 in
theorem shared_chart (hz : Order.coheight z = k)
    (he : reducedBetti X p hp e = v.val) (prim : isPrimitive X p hp V e 0)
    (one : rationalPeriod X p v.val b = 1)
    (src : (V : Set (ComplexPoint X)) <= (fullChart X x).source)
    (chart : geometricChart X p hp v s A z b U V k e) :
    sharedChart X p hp v s A z b x U V k e := by
  have right : quietOn X p v.val V := by
    rw [<- he]
    exact (quiet_iff_primitive X p hp V e).mpr (Exists.intro 0 prim)
  have empty : stratumCut X z Bot.bot := And.intro bot_le (fun h => h)
  have mem : Membership.mem (allCuts X p A z (Max.max U V)) b :=
    allCuts_mono X p A z (sup_le_sup inf_le_left inf_le_left)
      (cut_allCuts X p U V A z b Bot.bot empty chart.1.2.1)
  refine Exists.elim (preserve_period X p v A z b U V chart.1.1.2.2.1 right mem one)
    fun P hpj => Exists.elim hpj.2 fun f hf => ?_
  have proj := hpj.1
  refine Exists.elim (overlap_projection X p hp A z U V P proj) fun M read => ?_
  have nz := persistent_unit X p A z U V v.val chart.1.1.2.2.1 right b mem one P proj
  have reads : periodOnMatches X p hp v A z U V M f := by
    intro B C u h w d matchD
    rw [read_smaller X p hp A z U V P M read B C u h w d matchD]
    exact hf _
  refine Exists.elim chart.2.2 fun a ha => Exists.elim ha fun q hq =>
    And.intro chart (And.intro (persistent_finite X p A z U V) (Exists.intro P
      (And.intro proj (And.intro nz (Exists.intro M (And.intro read
        (Exists.intro f (And.intro reads (Exists.intro a (Exists.intro q (And.intro hq.1 ?_)))))))))))
  intro D hd B C S h u
  have val := chart.2.1 D hd
  refine Exists.elim (hq.2 D hd) fun E he => Exists.elim val.1 fun L cal =>
    Exists.elim val.2.1 fun r ret => And.intro he.2.2.2.1
      (Exists.intro L (And.intro cal (Exists.intro r (And.intro ret ?_))))
  intro Z deep g hg
  let F := Max.max E (Min.min Z (pointClosed X z))
  have cut := puncture_chart X (k+1) A z U V k (Nat.lt_succ_self k) hz
    chart.1.1.1 D E Z he.1 deep
  let R := offLevel X C Z
  have carry := carries_after_cuts X p A z U V D F hd cut.1 R cut.2.2
  have low := he.2.2.2.2 g hg
  refine And.intro low.1 ?_
  intro w hw
  have terms := compact_terms X p hp A z b B C R inf_le_left r g (filteredImage X p B C w)
    L F cut.2.2 cal (low.2 w hw r ret F cut.1 le_sup_left)
  exact share_nerve X p hp A z U V M B C R inf_le_left inf_le_left inf_le_left P b x r
    g (filteredImage X p B C w) L proj read nz (fun _ hy => src hy.1) carry terms

def sharedStratum : Prop :=
  levelStratum X p hp v s t A z k /\
  Exists fun e => reducedBetti X p hp e = v.val /\
    Exists fun y => Exists fun c => mobileUnit X p v.val A z y c /\
      stratumPrices X p v c /\ (Exists fun d => survives X p k v A z d c) /\
      Exists fun N : PatchOpen X => Membership.mem N y /\ isPrimitive X p hp N e 0 /\
        Exists fun W => sharedChart X p hp v s A z c y W N k e

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5500 in
theorem shared_at_failure (stall : levelStratum X p hp v s t A z k) :
    sharedStratum X p hp v s t A z k := by
  have reading := stall.1.1
  have germ := reading.1.1.1
  have hz := germ.1.1.1.2.1.2.1
  refine Exists.elim stall.2 fun d hd => Exists.elim reading.2 fun y hy =>
    Exists.elim hy fun c hc => Exists.elim (hc.2.2.2.1 d hd.1) fun O ho => ?_
  let P : PatchOpen X := Opens.mk (fullChart X y).source (fullChart X y).open_source
  let N := Min.min O P
  have hn : Membership.mem N y := And.intro ho.1 (mem_localChart_source X (dim X.left) y)
  have pn : isPrimitive X p hp N d 0 := by
    have prim := ho.2
    have sub : N <= O := inf_le_left
    unfold isPrimitive at prim
    rw [zero_comp] at prim
    unfold isPrimitive
    rw [zero_comp, <- analyticOn_natural X p hp sub d, <- prim, comp_zero]
  refine Exists.elim (hc.2.2.2.2 N hn) fun W hw => ?_
  have chart := realize_chart X p hp v s A z c W N k hz d hd.1 pn hc.1.1 hw.1 hw.2
  have src : (N : Set (ComplexPoint X)) <= (fullChart X y).source := fun _ h => h.2
  have detector := shared_chart X p hp v s A z c y W N k d hz hd.1 pn hc.1.1 src chart
  exact And.intro stall (Exists.intro d (And.intro hd.1 (Exists.intro y
    (Exists.intro c (And.intro hc.1 (And.intro hc.2.1 (And.intro hc.2.2.1
      (Exists.intro N (And.intro hn (And.intro pn (Exists.intro W detector)))))))))))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5500 in
theorem hodge_shared_detection (bad : Not HodgeConjecture) :
    Exists fun Y : CycleBase => Exists fun _ : IsIntegral Y.left =>
    Exists fun _ : Smooth Y.hom => Exists fun _ : IsProjective Y.hom =>
    Exists fun q : Nat => Exists fun pos : 0 < q => q < dim Y.left /\
    Exists fun w : hodgeClasses Rat Y q =>
    Exists fun a : FilteredSource Y q => Exists fun b : FilteredSource Y q =>
      filteredPair Y q w a b /\
        Exists fun k => k < q /\ Exists fun D => Exists fun y =>
          sharedStratum Y q pos w a b D y k := by
  refine Exists.elim (hodge_level_obstruction bad) fun Y hY =>
    Exists.elim hY fun i hi => Exists.elim hi fun sm hs => Exists.elim hs fun pr hr =>
    Exists.elim hr fun q hq => Exists.elim hq fun pos h =>
    Exists.elim h.2 fun w hw => Exists.elim hw fun a ha =>
    Exists.elim ha fun b hb => Exists.elim hb.2 fun k hk =>
    Exists.elim hk.2 fun D hD => Exists.elim hD fun y hy => ?_
  exact Exists.intro Y (Exists.intro i (Exists.intro sm (Exists.intro pr
    (Exists.intro q (Exists.intro pos (And.intro h.1 (Exists.intro w
      (Exists.intro a (Exists.intro b (And.intro hb.1 (Exists.intro k (And.intro hk.1
        (Exists.intro D (Exists.intro y
          (shared_at_failure Y q pos w a b D y k hy)))))))))))))))

end
end LegendreTensor.Hodge
