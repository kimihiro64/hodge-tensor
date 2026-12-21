/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PeriodLattice

/-!
# Integral samples for a product complement

Intersect the rational joint image with the ambient pair lattice before
choosing representatives. This makes the generating condition insensitive
to apparent rank drops caused by rescaling a rational basis.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) {I : Type} (B : Module.Basis I Rat (PeriodDomain X p))

abbrev ProjectionSpace := Prod (PeriodDomain X p) (PeriodDomain X p)

/-- The full intersection, including elements requiring rational lifts
in the complement. -/
def integralImage (Z : Closeds (productSpace X X).left) : Submodule Int (ProjectionSpace X p) :=
  let L := periodLattice X p B
  Min.min ((LinearMap.range (projectionPair X p Z)).restrictScalars Int) (L.prod L)

def integralFrame (Z : Closeds (productSpace X X).left) {n : Nat}
    (C : Fin n -> ProductTest X p Z) : Prop :=
  Submodule.span Int (Set.range fun i => projectionPair X p Z (C i)) =
    integralImage X p B Z

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
set_option maxRecDepth 3800 in
set_option maxHeartbeats 1600000 in
/-- Integer generators cost at most the same number of samples as a
rational frame. Their two projected coordinates lie in the chosen lattice. -/
theorem finite_integral_frame [Fintype I] (Z : Closeds (productSpace X X).left) :
    Exists fun n : Nat => Exists fun C : Fin n -> ProductTest X p Z =>
      integralFrame X p B Z C /\ n <= 2 * Fintype.card I := by
  let L := periodLattice X p B
  let S := integralImage X p B Z
  have fin : Module.Finite Int L := Module.Finite.span_of_finite Int (Set.finite_range B)
  have le : S <= L.prod L := inf_le_right
  let emb := (Submodule.prodEquiv L L).toLinearMap.comp (Submodule.inclusion le)
  have inj : Function.Injective emb :=
    (Submodule.prodEquiv L L).injective.comp (Submodule.inclusion_injective le)
  have finite : Module.Finite Int S := Module.Finite.of_injective emb inj
  have tf : Module.IsTorsionFree Int (ProjectionSpace X p) := Module.IsTorsionFree.trans Rat
  have free : Module.Free Int S := Module.free_of_finite_type_torsion_free'
  let n := Module.finrank Int S
  let F := Module.finBasis Int S
  have lift (i : Fin n) : Exists fun c => projectionPair X p Z c = (F i).val := by
    apply LinearMap.mem_range.mp
    exact (F i).property.1
  let C := fun i => (lift i).choose
  refine Exists.intro n (Exists.intro C (And.intro ?_ ?_))
  next =>
    have eq : (fun i => projectionPair X p Z (C i)) = Function.comp S.subtype F :=
      funext fun i => (lift i).choose_spec
    rw [integralFrame, eq, Set.range_comp, <- Submodule.map_span, F.span_eq,
      Submodule.map_subtype_top]
  next =>
    have freeL : Module.Free Int L := Module.Free.of_basis (B.restrictScalars Int)
    have count : Module.finrank Int L = Fintype.card I :=
      Module.finrank_eq_card_basis (B.restrictScalars Int)
    have bound := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, count, <- two_mul] at bound
    exact bound

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
theorem integralFrame_mem (Z : Closeds (productSpace X X).left) {n : Nat}
    (C : Fin n -> ProductTest X p Z) (frame : integralFrame X p B Z C) (i : Fin n) :
    Membership.mem (integralImage X p B Z) (projectionPair X p Z (C i)) := by
  rw [<- show Submodule.span Int (Set.range fun i => projectionPair X p Z (C i)) =
    integralImage X p B Z from frame]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- The actual alternating period test on a pair of projected coordinates. -/
def projectedMinor (v : AmbientClass X (2*p)) (x y : ProjectionSpace X p) : Rat :=
  let L := rationalPeriod X p v
  L x.1 * L y.2 - L x.2 * L y.1

theorem pairMinor_projected (v : hodgeClasses Rat X p)
    (Z : Closeds (productSpace X X).left) (x y : ProductTest X p Z) :
    pairMinor X p v Z x y = projectedMinor X p v.val
      (projectionPair X p Z x) (projectionPair X p Z y) := by
  rw [pairMinor, (projected_pair X p v Z x).1, (projected_pair X p v Z x).2,
    (projected_pair X p v Z y).1, (projected_pair X p v Z y).2]
  rfl

private theorem extend_left (v : AmbientClass X (2*p)) (q : Nat)
    {n : Nat} (F : Fin n -> ProjectionSpace X p) (y : ProjectionSpace X p)
    (h : forall i, Exists fun z : Int => projectedMinor X p v (F i) y = (q:Rat) * z)
    (x : ProjectionSpace X p) (hx : Membership.mem (Submodule.span Int (Set.range F)) x) :
    Exists fun z : Int => projectedMinor X p v x y = (q:Rat) * z := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine Exists.elim hx (fun i hi => ?_)
    rw [<- hi]
    exact h i
  | zero =>
    refine Exists.intro 0 ?_
    simp [projectedMinor]
  | add x w _ _ hx hw =>
    refine Exists.elim hx (fun a ha => Exists.elim hw (fun b hb => ?_))
    refine Exists.intro (a+b) ?_
    rw [Int.cast_add, mul_add, <- ha, <- hb]
    simp only [projectedMinor, Prod.fst_add, Prod.snd_add, map_add]
    ring
  | smul a x _ hx =>
    refine Exists.elim hx (fun b hb => ?_)
    refine Exists.intro (a*b) ?_
    rw [Int.cast_mul, mul_left_comm, <- hb, <- Int.cast_smul_eq_zsmul Rat]
    simp only [projectedMinor, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
    ring

private theorem reverse_minor (v : AmbientClass X (2*p)) (q : Nat)
    (x y : ProjectionSpace X p)
    (h : Exists fun z : Int => projectedMinor X p v x y = (q:Rat) * z) :
    Exists fun z : Int => projectedMinor X p v y x = (q:Rat) * z := by
  refine Exists.elim h (fun z hz => Exists.intro (-z) ?_)
  rw [Int.cast_neg, mul_neg, <- hz]
  unfold projectedMinor
  ring

set_option maxHeartbeats 1200000 in
/-- Minor divisibility on the finite sample list propagates with no
division to every projected pair in the full lattice intersection. -/
theorem all_integral_minors (v : hodgeClasses Rat X p) (q : Nat)
    (Z : Closeds (productSpace X X).left) {n : Nat}
    (C : Fin n -> ProductTest X p Z) (frame : integralFrame X p B Z C)
    (test : forall i j, Exists fun z : Int =>
      pairMinor X p v Z (C i) (C j) = (q:Rat) * z)
    (x y : ProjectionSpace X p) (hx : Membership.mem (integralImage X p B Z) x)
    (hy : Membership.mem (integralImage X p B Z) y) :
    Exists fun z : Int => projectedMinor X p v.val x y = (q:Rat) * z := by
  let F := fun i => projectionPair X p Z (C i)
  have eq : Submodule.span Int (Set.range F) = integralImage X p B Z := frame
  rw [<- eq] at hx hy
  refine extend_left X p v.val q F y ?_ x hx
  intro i
  refine reverse_minor X p v.val q y (F i) (extend_left X p v.val q F (F i) ?_ y hy)
  intro j
  have e := test j i
  rw [pairMinor_projected] at e
  exact e

end
end LegendreTensor.Hodge
