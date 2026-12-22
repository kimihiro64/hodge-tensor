/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import MovingLevels

/-!
# A link measured on an overlap survives approximation
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

local macro "linkExact" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex.ShortExact "homology_exact\u2081")

private theorem boundary_dies (P : TopPair.{0}) (p : Nat) (pos : 0 < p)
    (a : RelativeHomology Rat P (2*p)) :
    homologyMap Rat (2*p-1) P.hom (lowerBoundary P p pos a) = 0 := by
  have ex := linkExact (relativeChainShortComplex_shortExact Rat P) (2*p) (2*p-1)
    (by change 2*p-1+1 = 2*p; omega)
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ex
  exact (h _).mpr (Exists.intro a rfl)

abbrev LinkSpace (p : Nat) := TopCat.of (Subtype fun z : Fin p -> Complex => Not (z = 0))

variable {Y : TopCat.{0}} (p : Nat) (pos : 0 < p) (U V : Opens Y)

abbrev LinkMap :=
  Quiver.Hom ((Opens.toTopCat Y).obj (Min.min V U)) (LinkSpace p)

def linkTest (g : LinkMap p U V)
    (L : Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1))) :=
  L.comp (homologyMap Rat (2*p-1) g)

set_option maxHeartbeats 900000 in
private theorem small_match (B W : Opens Y) (bv : B <= V) (h : W <= Max.max B U)
    (d : OpenGroup (2*p) W) :
    Exists fun a : RelativeHomology Rat (cutPair B U) (2*p) =>
      matched p pos U V
        (openHomologyMap (2*p-1) (show Min.min B U <= Min.min V U from inf_le_inf bv le_rfl)
          (lowerBoundary (cutPair B U) p pos a))
        (openHomologyMap (2*p) (h.trans (sup_le_sup bv le_rfl)) d) := by
  let i : U <= Max.max V U := le_sup_right
  let j : V <= Max.max V U := le_sup_left
  let b : B <= Max.max V U := bv.trans j
  let m : Quiver.Hom (cutPair B U) (cutPair V U) :=
    openInclusionPairMap Y (homOfLE inf_le_left) (homOfLE inf_le_left)
      (homOfLE bv) (homOfLE (show Min.min B U <= Min.min V U from inf_le_inf bv le_rfl))
  refine Exists.elim (project_cut i b h (2*p) d) fun a ha =>
    Exists.intro a (Exists.intro (relativeHomologyMap Rat (2*p) m a) (And.intro ?_ ?_))
  next => exact (boundary_map m p pos a).symm
  next =>
    have eq : CategoryStruct.comp m (cutMap i j) = cutMap i b := rfl
    rw [<- eq, relativeHomologyMap_comp, LinearMap.comp_apply] at ha
    exact ha

set_option maxHeartbeats 1500000 in
/-- A reading through the link vanishes on every cycle carried by U
together with any smaller second patch on which the link extends. -/
theorem link_vanish (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V U)))
    (g : LinkMap p U V) (L : Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1)))
    (read : overlapReading p pos U V F (linkTest p U V g L))
    (B W : Opens Y) (bv : B <= V) (h : W <= Max.max B U)
    (q : Quiver.Hom ((Opens.toTopCat Y).obj B) (LinkSpace p))
    (same : CategoryStruct.comp ((Opens.toTopCat Y).map
      (homOfLE (show Min.min B U <= Min.min V U from inf_le_inf bv le_rfl))) g =
        CategoryStruct.comp ((Opens.toTopCat Y).map
          (homOfLE (show Min.min B U <= B from inf_le_left))) q)
    (d : OpenGroup (2*p) W) :
    F (openHomologyMap (2*p) (h.trans (sup_le_sup bv le_rfl)) d) = 0 := by
  refine Exists.elim (small_match p pos U V B W bv h d) fun a ha => ?_
  rw [<- read _ _ ha]
  have eq := congrArg (homologyMap Rat (2*p-1)) same
  rw [homologyMap_comp, homologyMap_comp] at eq
  let z : OpenGroup (2*p-1) (Min.min B U) := lowerBoundary (cutPair B U) p pos a
  let j := (Opens.toTopCat Y).map (homOfLE (show Min.min B U <= B from inf_le_left))
  have die : homologyMap Rat (2*p-1) j z = 0 := boundary_dies _ p pos a
  have vanish := (congrArg (homologyMap Rat (2*p-1) q) die).trans (map_zero _)
  have zero := (DFunLike.congr_fun eq z).trans vanish
  exact (congrArg L zero).trans (map_zero L)

private theorem safe_line (v w : Fin p -> Complex)
    (small : Norm.norm (w - v) < Norm.norm v) (t : unitInterval) :
    Not (v + HSMul.hSMul t.val (w - v) = 0) := by
  intro eq
  have bad : HSMul.hSMul t.val (w - v) = -v := eq_neg_of_add_eq_zero_right eq
  have le : Norm.norm (HSMul.hSMul t.val (w - v)) <= Norm.norm (w - v) := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  rw [bad, norm_neg] at le
  exact (not_lt_of_ge le) small

set_option maxHeartbeats 1000000 in
/-- Pointwise relative error strictly below one is enough. The
homotopy never needs a value of either map away from the overlap. -/
theorem link_stable (g h : LinkMap p U V)
    (small : forall y, Norm.norm ((h y).val - (g y).val) < Norm.norm (g y).val)
    (L : Module.Dual Rat (Homology Rat (LinkSpace p) (2*p-1))) :
    linkTest p U V g L = linkTest p U V h L := by
  let A := (Opens.toTopCat Y).obj (Min.min V U)
  let line : Prod unitInterval A -> Fin p -> Complex := fun z =>
    (g z.2).val + HSMul.hSMul z.1.val ((h z.2).val - (g z.2).val)
  have cont : Continuous line := by
    have c : Continuous (fun z : Prod unitInterval A => (g z.2).val) :=
      continuous_subtype_val.comp (g.hom.continuous.comp continuous_snd)
    have d : Continuous (fun z : Prod unitInterval A => (h z.2).val) :=
      continuous_subtype_val.comp (h.hom.continuous.comp continuous_snd)
    exact c.add ((continuous_subtype_val.comp continuous_fst).smul (d.sub c))
  have safe (z : Prod unitInterval A) : Not (line z = 0) :=
    safe_line p _ _ (small z.2) z.1
  have homotopy : Nonempty (TopCat.Homotopy g h) := by
    refine Nonempty.intro (ContinuousMap.Homotopy.mk (ContinuousMap.mk
      (fun z => Subtype.mk (line z) (safe z)) (cont.subtype_mk safe)) ?_ ?_)
    next =>
      intro y
      apply Subtype.ext
      change (g y).val + HSMul.hSMul (0 : Real) ((h y).val - (g y).val) = (g y).val
      rw [zero_smul, add_zero]
    next =>
      intro y
      apply Subtype.ext
      change (g y).val + HSMul.hSMul (1 : Real) ((h y).val - (g y).val) = (h y).val
      rw [one_smul, add_comm, sub_add_cancel]
  have same : homologyMap Rat (2*p-1) g = homologyMap Rat (2*p-1) h :=
    congrArg ModuleCat.Hom.hom
      (homotopy.some.congr_homologyMap_singularChainComplexFunctor
        (ModuleCat.of Rat Rat) (2*p-1))
  unfold linkTest
  rw [same]

end
end LegendreTensor.Hodge
