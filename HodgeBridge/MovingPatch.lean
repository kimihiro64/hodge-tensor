/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PhaseQuotient

/-!
# One vanishing restriction from a marked motion
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable {Y : TopCat.{0}} (p : Nat) (U V : Opens Y) (t : ContinuousMap V Complex)
    (w : ContinuousMap V Real) (move : ContinuousMap (Prod V Complex) V) (r : Real)

set_option maxHeartbeats 1200000 in
/-- The motion deforms the inclusion of the entire second patch into
a map through the first. No control of zeros or ratios is needed. -/
theorem moving_patch (collar : diskCollar U V t w move r)
    (F : Module.Dual Rat (OpenGroup (2*p) (Max.max V U)))
    (zero : forall x, F (openHomologyMap (2*p) (show U <= Max.max V U from le_sup_right) x) = 0) :
    transitionOnly p U V F := by
  refine And.intro zero ?_
  let T := (Opens.toTopCat Y).obj V
  let B := (Opens.toTopCat Y).obj U
  let i : V <= Max.max V U := le_sup_left
  let j : U <= Max.max V U := le_sup_right
  let a := (Opens.toTopCat Y).map (homOfLE i)
  let b := (Opens.toTopCat Y).map (homOfLE j)
  let c : Complex := ((r + 1 : Real) : Complex)
  have big : r < Norm.norm c := by
    have hr := collar.1
    rw [show c = ((r+1 : Real) : Complex) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg hr.le zero_le_one)]
    exact lt_add_one _
  let g : T -> B := fun y => Subtype.mk (move (y,c)).val (collar.2.2.2.2 y c (fun _ => big))
  have cg : Continuous g := (continuous_subtype_val.comp
    (move.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  let d : Quiver.Hom T B := TopCat.ofHom (ContinuousMap.mk g cg)
  let line : Prod unitInterval T -> Complex :=
    fun z => t z.2 + HSMul.hSMul z.1.val (c - t z.2)
  have cs : Continuous (fun z : Prod unitInterval T => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have cl : Continuous line :=
    (t.continuous.comp continuous_snd).add
      (cs.smul (continuous_const.sub (t.continuous.comp continuous_snd)))
  let H : Prod unitInterval T -> (Opens.toTopCat Y).obj (Max.max V U) :=
    fun z => a (move (z.2,line z))
  have ch : Continuous H :=
    a.hom.continuous.comp (move.continuous.comp (continuous_snd.prodMk cl))
  have h : TopCat.Homotopy a (CategoryStruct.comp d b) := by
    refine ContinuousMap.Homotopy.mk (ContinuousMap.mk H ch) ?_ ?_
    next =>
      intro y
      change a (move (y,line (0,y))) = a y
      rw [show line (0,y) = t y by simp [line]]
      exact congrArg (fun v : V => a v) (collar.2.1 y)
    next =>
      intro y
      apply Subtype.ext
      change (move (y,line (1,y))).val = (move (y,c)).val
      rw [show line (1,y) = c by simp [line, add_comm (t y) (c - t y)]]
  have eq : homologyMap Rat (2*p) a = homologyMap Rat (2*p) (CategoryStruct.comp d b) :=
    congrArg ModuleCat.Hom.hom
      (h.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) (2*p))
  rw [homologyMap_comp] at eq
  intro x
  exact (congrArg F (DFunLike.congr_fun eq x)).trans (zero (homologyMap Rat (2*p) d x))

end
end LegendreTensor.Hodge
