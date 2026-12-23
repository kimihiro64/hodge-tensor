/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ChartWindows

/-!
# Regular coordinates and an inverse on the finite union
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom]
    (x : ComplexPoint X) (J H : PatchOpen X)
    (src : (J : Set (ComplexPoint X)) <= (fullChart X x).source)
    (inside : closure (H : Set (ComplexPoint X)) <= (J : Set (ComplexPoint X)))
    (s : Finset (chartSpace X)) (r : Real) (fit : buffered X x J H s r)

include src inside in
/-- Obtain all coordinates from sections on one Zariski neighborhood. -/
theorem carrier_sections :
    Exists fun q : ContinuousMap H (chartSpace X) =>
      fromSections X H (dim X.left) q /\
      forall y : H, q y = fullChart X x y.val := by
  let n := dim X.left
  have sub (y : H) : Membership.mem (fullChart X x).source y.val :=
    src (inside (subset_closure y.property))
  refine Exists.elim (chart_sections X H n n x sub id) fun q hq =>
    Exists.intro q (And.intro hq.1 ?_)
  intro y
  exact funext (hq.2 y)

abbrev windowSpace :=
  (Opens.toTopCat (TopCat.of (chartSpace X))).obj (chartWindow X s r)

abbrev patchSpace (J : PatchOpen X) :=
  (Opens.toTopCat (TopCat.of (ComplexPoint X))).obj J

include src fit in
set_option maxHeartbeats 1500000 in
/-- The map on the entire finite union has the prescribed value at
every point without needing to choose a ball containing the point. -/
theorem window_inverse :
    Exists fun back : Quiver.Hom (windowSpace X s r) (patchSpace X J) =>
      forall y, (back y).val = (fullChart X x).symm y.val := by
  let e := fullChart X x
  have info (y : windowSpace X s r) :
      Membership.mem e.target y.val /\ Membership.mem J (e.symm y.val) := by
    refine Exists.elim (fit.2.1 y.property) fun w hw => ?_
    rw [<- hw.2]
    refine And.intro (e.map_source (src hw.1)) ?_
    rw [e.left_inv (src hw.1)]
    exact hw.1
  have cont : Continuous (fun y : windowSpace X s r => e.symm y.val) :=
    e.continuousOn_symm.comp_continuous continuous_subtype_val (fun y => (info y).1)
  exact Exists.intro (TopCat.ofHom (ContinuousMap.mk
    (fun y => Subtype.mk (e.symm y.val) (info y).2)
    (cont.subtype_mk (fun y => (info y).2)))) (fun _ => rfl)

def chartMap (q : ContinuousMap H (chartSpace X))
    (mem : forall y, Membership.mem (chartWindow X s r) (q y)) :
    Quiver.Hom (patchSpace X H) (windowSpace X s r) :=
  TopCat.ofHom (ContinuousMap.mk (fun y => Subtype.mk (q y) (mem y))
    (q.continuous.subtype_mk mem))

include src fit in
set_option maxHeartbeats 1800000 in
theorem exact_coordinates (i : H <= J) (q : ContinuousMap H (chartSpace X))
    (eq : forall y : H, q y = fullChart X x y.val) :
    Exists fun mem : forall y, Membership.mem (chartWindow X s r) (q y) =>
    Exists fun back : Quiver.Hom (windowSpace X s r) (patchSpace X J) =>
      CategoryStruct.comp (chartMap X H s r q mem) back =
        (Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE i) := by
  have mem (y : H) : Membership.mem (chartWindow X s r) (q y) := by
    rw [eq]
    exact fit.2.2 _ (subset_closure y.property) (Metric.mem_closedBall_self fit.1.le)
  refine Exists.elim (window_inverse X x J H src s r fit) fun back inv =>
    Exists.intro mem (Exists.intro back ?_)
  apply TopCat.ext
  intro y
  apply Subtype.ext
  refine (inv (chartMap X H s r q mem y)).trans ?_
  exact (congrArg (fullChart X x).symm (eq y)).trans
    ((fullChart X x).left_inv (src (i y.property)))

end
end LegendreTensor.Hodge
