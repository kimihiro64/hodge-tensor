/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FrameArithmetic

/-!
# A finite family of period power tests for each variety and degree

One exclusion is fixed before the two spanning lists. Each individual
test may use its own length, modulus, denominators and approximation.
The readout is the totalized rational inverse from the two samples.
-/

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : hodgeClasses Rat X p) (Z : Closeds (productSpace X X).left)
    (u w : ProductTest X p Z)

/-- A saving must survive the cost of clearing the inverse at every
possible size of the nonzero minor in the determinant bound. -/
def frameSaving : Prop :=
  Exists fun m : Nat =>
  Exists fun a : Nat =>
  Exists fun d : Nat =>
  Exists fun D : Nat =>
  Exists fun R : Nat =>
  Exists fun e : Real =>
  Exists fun A : Matrix (PeriodWord m) (PeriodWord m) Real =>
  Exists fun G : Matrix (PeriodWord m) (PeriodWord m) Real =>
    0 < m /\ 0 < a /\ 0 < d /\ clearsSample X p v Z u w D /\
    (forall i j, Exists fun z : Int => (a:Real) * A i j = z) /\
    (forall i j, Exists fun z : Int => G i j = (d:Real) * z) /\
    A.rank <= R /\ 0 <= e /\ e < 1 /\
    ((samplePower X p v Z u w m - (A + G)) *
      sampleReadout X p v Z u w m).frobeniusSq <= e^2 * (2:Real)^m /\
    forall t : Nat, t <= 2^m -> (1-e^2) * (2:Real)^m <= (t:Real) ->
      ((a:Real) * d)^R * (D:Real)^(m*t) * (1+e)^(2^m) <
        (d:Real)^t * 2^(2^m - t)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3800 in
/-- The singular case has zero totalized readout. For a nonsingular
pair the determinant estimate applies at every length. -/
theorem frame_saving_iff : frameSaving X p v Z u w <-> pairMinor X p v Z u w = 0 := by
  constructor
  next =>
    intro h
    by_contra nz
    refine Exists.elim h (fun m h => Exists.elim h (fun a h => ?_))
    refine Exists.elim h (fun d h => Exists.elim h (fun D h => ?_))
    refine Exists.elim h (fun R h => Exists.elim h (fun e h => ?_))
    refine Exists.elim h (fun A h => Exists.elim h (fun G h => ?_))
    have inputs := h.2.2.2.2
    have rest := inputs.2.2
    have cost := sample_cost X p v Z u w nz m A G h.2.1 h.2.2.1 h.2.2.2.1
      inputs.1 inputs.2.1 rest.1 rest.2.1 rest.2.2.2.1
    refine Exists.elim cost (fun t ht => ?_)
    exact (not_lt_of_ge ht.2.2) (rest.2.2.2.2 t ht.1 ht.2.1)
  next =>
    intro eq
    have inv (i j : Bool) : sampleInverse X p v Z u w i j = 0 := by
      rw [sampleInverse, eq, div_zero]
    have empty : sampleReadout X p v Z u w 1 = 0 := by
      apply Matrix.ext
      intro i j
      rw [sampleReadout, Matrix.of_apply, Matrix.zero_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 1))
      rw [inv, Rat.cast_zero]
    have clear : clearsSample X p v Z u w 1 :=
      And.intro (by decide) (fun i j => Exists.intro 0 (by rw [inv, mul_zero, Int.cast_zero]))
    refine Exists.intro 1 (Exists.intro 1 (Exists.intro 2 (Exists.intro 1 ?_)))
    refine Exists.intro 0 (Exists.intro 0 (Exists.intro 0 (Exists.intro 0 ?_)))
    refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro clear ?_)))
    refine And.intro (fun _ _ => Exists.intro 0 (by simp))
      (And.intro (fun _ _ => Exists.intro 0 (by simp)) ?_)
    refine And.intro (by simp) (And.intro le_rfl (And.intro zero_lt_one (And.intro ?_ ?_)))
    next => simp [empty, Matrix.frobeniusSq]
    next =>
      intro t ht _
      rw [show ((2:Nat):Real) = 2 by norm_num, <- pow_add, Nat.add_sub_of_le ht]
      norm_num

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1600000 in
/-- A single spanning list of each kind suffices. The samples need
not be chosen to normalize the period matrix. -/
theorem algebraic_from_frame (hp : 0 < p) (hz : codimAtLeast (productSpace X X) p Z)
    {n h : Nat} (C : Fin n -> ProductTest X p Z) (hc : spansProjections X p Z C)
    (V : Fin h -> hodgeClasses Rat X p) (hv : Submodule.span Rat (Set.range V) = Top.top)
    (tests : forall i j k, frameSaving X p (V i) Z (C j) (C k)) :
    hodgeClasses Rat X p <= algebraicCycleClassSpan X p := by
  let H := hodgeClasses Rat X p
  let A := (algebraicCycleClassSpan X p).comap H.subtype
  have inA (i) : Membership.mem A (V i) := by
    by_contra bad
    refine Exists.elim (nonzero_pair X p hp (V i) bad Z hz C hc)
      (fun j hj => Exists.elim hj (fun k hk => ?_))
    exact hk ((frame_saving_iff X p (V i) Z (C j) (C k)).mp (tests i j k))
  have le : Submodule.span Rat (Set.range V) <= A := by
    apply Submodule.span_le.mpr
    intro x hx
    refine Exists.elim hx (fun i hi => ?_)
    rw [<- hi]
    exact inA i
  rw [hv] at le
  intro y hy
  exact le (show Membership.mem (Top.top : Submodule Rat H) (Subtype.mk y hy)
    from Submodule.mem_top)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
/-- The finite indexing concerns the homology and Hodge inputs on
each fixed variety. It gives no bound on the search for the support
or on the length, heights and precision in an individual test. -/
theorem hodge_iff_frame_savings :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat), 0 < q ->
        Exists fun W : Closeds (productSpace Y Y).left =>
        Exists fun n : Nat =>
        Exists fun C : Fin n -> ProductTest Y q W =>
        Exists fun V : Fin (Module.finrank Rat (hodgeClasses Rat Y q)) -> hodgeClasses Rat Y q =>
          codimAtLeast (productSpace Y Y) q W /\
          n <= 2 * Module.finrank Rat (PeriodDomain Y q) /\
          spansProjections Y q W C /\ Submodule.span Rat (Set.range V) = Top.top /\
          forall i j k, frameSaving Y q (V i) W (C j) (C k) := by
  constructor
  next =>
    intro alg Y _ _ _ q hq
    have dim : Module.Finite Rat (PeriodDomain Y q) := period_homology_finite Y (2*q)
    have fv : Module.Finite Rat (AmbientClass Y (2*q)) :=
      Module.Finite.of_injective (rationalPeriod Y q) (periodEquiv Y (2*q)).injective
    let V := Module.finBasis Rat (hodgeClasses Rat Y q)
    refine Exists.elim (least_joint_image Y q hq) (fun W hw => ?_)
    refine Exists.elim (finite_projections Y q W) (fun n hn => Exists.elim hn (fun C hc => ?_))
    refine Exists.intro W (Exists.intro n (Exists.intro C (Exists.intro V
      (And.intro hw.1 (And.intro hc.2 (And.intro hc.1 (And.intro V.span_eq ?_)))))))
    intro i j k
    apply (frame_saving_iff Y q (V i) W (C j) (C k)).mpr
    have zero (x : ProductTest Y q W) : projectedBit Y q (V i) W x false = 0 := by
      have mem := (hw.2 _ _).mp (Exists.intro x (And.intro rfl rfl))
      rw [(projected_pair Y q (V i) W x).1]
      exact (algebraic_iff_lift_tests Y q (V i).val).mp (alg Y q (V i).property) _ mem.1
    rw [pairMinor, zero, zero, zero_mul, mul_zero, sub_zero]
  next =>
    intro tests
    apply hodge_iff_period_or_label_saving.mpr
    intro Y _ _ _ q hq v
    refine Exists.elim (tests Y q hq) (fun W hw => Exists.elim hw (fun _ hn => ?_))
    refine Exists.elim hn (fun C hc => Exists.elim hc (fun V hv => ?_))
    have alg := algebraic_from_frame Y q W hq hv.1 C hv.2.2.1 V hv.2.2.2.1 hv.2.2.2.2
    refine Exists.elim ((algebraic_iff_period_saving Y q hq v).mp (alg v.property))
      (fun m hm => Exists.elim hm.2 (fun Z hz => ?_))
    exact Exists.intro m (And.intro hm.1 (Exists.intro Z
      (And.intro hz.1 (fun c => Or.inl (hz.2 c)))))

end
end LegendreTensor.Hodge
