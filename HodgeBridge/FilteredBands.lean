/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import BandBoundary

/-!
# Filtered periods on identical ambient inputs and their local differences
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))
    (U : Opens (TopCat.of (ComplexPoint X))) (b : PeriodDomain X p)
    (P : Nat -> Opens (TopCat.of (ComplexPoint X)))

/-- Recover the rational class when the filtered input has rational
comparison image. Values outside that image are never used. -/
def rationalInput (s : FilteredSource X p) : AmbientClass X (2*p) :=
  Function.invFun (fieldToDeRhamCohomologyLinear Rat X (2*p))
    (filteredToDeRhamCohomology X p (2*p : Nat) s)

omit [IsProjective X.hom] in
theorem inputs_of_pair (w : hodgeClasses Rat X p) (s t : FilteredSource X p)
    (pair : filteredPair X p w s t) :
    rationalInput X p s = w.val /\ rationalInput X p t = w.val := by
  have left := Function.leftInverse_invFun (rational_comparison_injective X (2*p))
  unfold rationalInput
  rw [pair.1, pair.2, comparison_fixed X (2*p)]
  exact And.intro (left _) (left _)

abbrev bandHom := OpenGroup (2*p) (bandUnion X U P)

abbrev bandHigher := RelativeHomology Rat (ambientWindow X (bandUnion X U P)) (2*p+1)

def bandPush :=
  openHomologyMap (2*p) (show bandUnion X U P <= Top.top from le_top)

/-- The zeroth band is reserved for the common reference. -/
def bandMask (word : Nat -> Bool) : Set Nat :=
  {j | Exists fun i => j = i+1 /\ word i = true}

def filteredBandRead (s t : FilteredSource X p) (word : Nat -> Bool)
    (L : Module.Dual Rat (bandHom X p U P)) : Prop :=
  readsBands X p (rationalInput X p s) U P (bandMask word) L /\
    readsBands X p (rationalInput X p t) U P (bandMask word) L

/-- Choose the homology inputs and the relative differences once.
Each binary word selects sides of this fixed union. -/
def realizesWords (s t : FilteredSource X p)
    (d : Nat -> bandHom X p U P) (a : Nat -> bandHigher X p U P) : Prop :=
  (forall i, bandPush X p U P (d i) = b) /\
  (forall i, windowBoundary X p (bandUnion X U P) (a i) = d (i+1) - d 0) /\
  forall word : Nat -> Bool,
    (Exists fun L => filteredBandRead X p U P s t word L) /\
    forall L, filteredBandRead X p U P s t word L ->
      L (d 0) = 0 /\
      forall i, L (windowBoundary X p (bandUnion X U P) (a i)) =
        if word i then 1 else 0

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4500 in
set_option backward.isDefEq.respectTransparency false in
theorem band_words (w : hodgeClasses Rat X p) (s t : FilteredSource X p)
    (pair : filteredPair X p w s t) (quiet : quietOn X p w.val U)
    (one : rationalPeriod X p w.val b = 1)
    (disj : forall i j : Nat, Not (j = i) -> forall y, Membership.mem (P i) y ->
      Membership.mem (P j) y -> False)
    (lift : forall i, carriesUnit X p U b (P i)) :
    Exists fun d => Exists fun a => realizesWords X p U b P s t d a := by
  let Z := bandUnion X U P
  let c := fun i => (lift i).choose
  have hc (i) := (lift i).choose_spec
  let d := fun i => bandMap X p U P i (c i)
  have same (i) : bandPush X p U P (d i) = b := by
    let j : Max.max (P i) U <= Z := sup_le_sup (le_iSup P i) le_rfl
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) j le_top) (c i)).symm.trans (hc i)
  have diff (i : Nat) : Exists fun a => windowBoundary X p Z a = d (i+1) - d 0 := by
    apply (window_boundary_iff X p Z _).mp
    change bandPush X p U P (d (i+1) - d 0) = 0
    rw [map_sub, same, same, sub_self]
  refine Exists.intro d (Exists.intro (fun i => (diff i).choose)
    (And.intro same (And.intro (fun i => (diff i).choose_spec) ?_)))
  intro word
  have eq := inputs_of_pair X p w s t pair
  have conv (L) : filteredBandRead X p U P s t word L <->
      readsBands X p w.val U P (bandMask word) L := by
    unfold filteredBandRead
    rw [eq.1, eq.2, and_self]
  refine And.intro (Exists.elim (select_bands X p w.val U P quiet disj (bandMask word))
    (fun L h => Exists.intro L ((conv L).mpr h))) ?_
  intro L h
  have actual := (conv L).mp h
  have off : Not (Membership.mem (bandMask word) 0) := by
    intro h0
    exact Exists.elim h0 fun i h => Nat.succ_ne_zero i h.1.symm
  have zero : L (d 0) = 0 := readsBands.omitted X p w.val U P actual off (c 0)
  refine And.intro zero ?_
  intro i
  rw [(diff i).choose_spec, map_sub, zero, sub_zero]
  by_cases bit : word i = true
  next =>
    rw [ite_eq_left bit]
    exact readsBands.selected X p w.val U b P actual
      (Exists.intro i (And.intro rfl bit)) (c (i+1)) (hc (i+1)) one
  next =>
    rw [ite_eq_right bit]
    refine readsBands.omitted X p w.val U P actual ?_ (c (i+1))
    intro hit
    exact Exists.elim hit fun j hj => bit ((congrArg word (Nat.succ.inj hj.1)).trans hj.2)

end
end LegendreTensor.Hodge
