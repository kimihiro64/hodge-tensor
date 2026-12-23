/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PerturbedChart

/-!
# One geometric recovery map for all admissible perturbations
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (J H : PatchOpen X) (i : H <= J)

def chartRecovery (s : Finset (chartSpace X)) (r : Real)
    (q : ContinuousMap H (chartSpace X))
    (back : Quiver.Hom (windowSpace X s r) (patchSpace X J)) : Prop :=
  forall (n : Nat) (a : ContinuousMap H (chartSpace X)),
    (forall y, Norm.norm (a y - q y) <= r) ->
    Exists fun safe : forall y, Membership.mem (chartWindow X s r) (a y) =>
      (homologyMap Rat n back).comp (homologyMap Rat n (chartMap X H s r a safe)) =
        openHomologyMap n i

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4800 in
/-- Construct the target and the return map without any choice of
periods. Every class carried by H is recovered in J at every degree. -/
theorem recover_in_chart (src : (J : Set (ComplexPoint X)) <= (fullChart X x).source)
    (compact : IsCompact (closure (H : Set (ComplexPoint X))))
    (inside : closure (H : Set (ComplexPoint X)) <= (J : Set (ComplexPoint X))) :
    Exists fun q : ContinuousMap H (chartSpace X) =>
      fromSections X H (dim X.left) q /\
      (forall y : H, q y = fullChart X x y.val) /\
      Exists fun s => Exists fun r => buffered X x J H s r /\
        Exists fun back => chartRecovery X J H i s r q back := by
  refine Exists.elim (chart_window X x J H src compact inside) fun s hs =>
    Exists.elim hs fun r fit => Exists.elim (carrier_sections X x J H src inside) fun q hq =>
    Exists.elim (exact_coordinates X x J H src s r fit i q hq.2) fun mem h =>
    Exists.elim h fun back eq => Exists.intro q (And.intro hq.1 (And.intro hq.2
      (Exists.intro s (Exists.intro r (And.intro fit (Exists.intro back ?_))))))
  intro n a small
  refine Exists.elim (stable_chart X x J H s r fit q hq.2 mem n a small)
    fun safe same => Exists.intro safe ?_
  have recover := congrArg (homologyMap Rat n) eq
  rw [homologyMap_comp] at recover
  rw [same]
  exact recover

variable (n : Nat) (w : OpenGroup n H)

set_option maxHeartbeats 1500000 in
omit [Smooth X.hom] in
/-- The same map recovers every rational linear reading, including
the two signed terms. The pushforward of this cycle is nonzero. -/
theorem detect_in_chart (nz : Not (openHomologyMap n i w = 0))
    (s : Finset (chartSpace X)) (r : Real)
    (q : ContinuousMap H (chartSpace X))
    (back : Quiver.Hom (windowSpace X s r) (patchSpace X J))
    (recover : chartRecovery X J H i s r q back)
    (a : ContinuousMap H (chartSpace X)) (small : forall y, Norm.norm (a y - q y) <= r) :
    Exists fun safe : forall y, Membership.mem (chartWindow X s r) (a y) =>
      let t := homologyMap Rat n (chartMap X H s r a safe) w
      Not (t = 0) /\ homologyMap Rat n back t = openHomologyMap n i w /\
      forall L : Module.Dual Rat (OpenGroup n J),
        (L.comp (homologyMap Rat n back)) t = L (openHomologyMap n i w) := by
  refine Exists.elim (recover n a small) fun safe eq => Exists.intro safe ?_
  intro t
  have val : homologyMap Rat n back t = openHomologyMap n i w := DFunLike.congr_fun eq w
  refine And.intro ?_ (And.intro val (fun L => congrArg L val))
  intro zero
  exact nz (val.symm.trans ((congrArg (homologyMap Rat n back) zero).trans (map_zero _)))

end
end LegendreTensor.Hodge
