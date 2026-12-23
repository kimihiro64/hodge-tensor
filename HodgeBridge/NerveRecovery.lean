/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import NerveReturn

/-!
# Uniform homology recovery through the dyadic nerve
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (J H : PatchOpen X) (i : H <= J)
    (r : Real) (m : Nat) (F : Finset (gridLabel X))
    (q : ContinuousMap H (chartSpace X))

def nerveEncoder (a : Quiver.Hom (patchSpace X H) (nerveSpace X x H r m F)) : Prop :=
  forall y, activeNear X r m F (a y).val (q y)

def nerveDecoder (b : Quiver.Hom (nerveSpace X x H r m F) (patchSpace X J)) : Prop :=
  forall a, nerveEncoder X x H r m F q a -> forall n : Nat,
    (homologyMap Rat n b).comp (homologyMap Rat n a) = openHomologyMap n i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5200 in
/-- The decoder is chosen before the encoder and before the degree.
The minimum cover works as it stands, without adding more labels. -/
theorem recover_nerve (net : leastChartNet X x H r m F)
    (eq : forall y : H, q y = fullChart X x y.val)
    (s : Finset (chartSpace X)) (fit : buffered X x J H s r)
    (back : Quiver.Hom (windowSpace X s r) (patchSpace X J))
    (recov : chartRecovery X J H i s r q back) :
    (Exists fun a => nerveEncoder X x H r m F q a) /\
      Exists fun b => nerveDecoder X x J H i r m F q b := by
  refine Exists.elim (chart_weights X x H r m F net.2.1 q eq) fun u hu =>
    Exists.elim (realize_nerve X x J H r m F s fit) fun d hd =>
    And.intro (Exists.intro (TopCat.ofHom u) hu)
      (Exists.intro (CategoryStruct.comp d back) ?_)
  intro a ha n
  let f := CategoryStruct.comp a d
  let g : ContinuousMap H (chartSpace X) := ContinuousMap.mk (fun y => (f y).val)
    (continuous_subtype_val.comp f.hom.continuous)
  have small (y : H) : Norm.norm (g y - q y) <= r := by
    change Norm.norm ((d (a y)).val - q y) <= r
    rw [hd]
    exact (nerve_error X x H r m F (a y) (q y) (ha y)).trans (half_le_self fit.1.le)
  refine Exists.elim (recov n g small) fun safe same => ?_
  have factor : chartMap X H s r g safe = CategoryStruct.comp a d := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    rfl
  rw [factor, homologyMap_comp] at same
  rw [homologyMap_comp]
  exact same

end
end LegendreTensor.Hodge
