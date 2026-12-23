/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TransferBoundary

/-!
# A fixed observer in annuli of a regular section
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (U : Opens (TopCat.of (ComplexPoint X))) (A : Closeds X.left)
    (z : X.left) (x : ComplexPoint X) (b : PeriodDomain X p)

variable (O : X.left.Opens) (f : LocalSection X O)

/-- The central level is a proper algebraic deletion on this stratum. -/
def punctureAt : Prop :=
  Membership.mem (Point.overOpen (X := X) O) x /\
  Exists fun D : Closeds X.left => Not (Membership.mem (D : Set X.left) z) /\
    forall y : ComplexPoint X, Membership.mem (Point.overOpen (X := X) O) y ->
      (Membership.mem (D : Set X.left) (Point.underlying (X := X) y) <->
        Point.evaluate O f y = Point.evaluate O f x)

def sectionRadius (y : ComplexPoint X) : Real :=
  dist (Point.evaluate O f y) (Point.evaluate O f x)

private def radOpen (S : Set Real) (op : IsOpen S) :
    Opens (TopCat.of (ComplexPoint X)) :=
  Opens.mk _ (Point.isOpen_overOpen_inter_preimage (X := X) O f
    (Set.preimage (fun t : Complex => dist t (Point.evaluate O f x)) S)
      (op.preimage (continuous_id.dist continuous_const)))

def carriesUnit (P : Opens (TopCat.of (ComplexPoint X))) : Prop :=
  Exists fun a : OpenGroup (2*p) (Max.max P U) =>
    openHomologyMap (2*p) (show Max.max P U <= Top.top from le_top) a = b

set_option maxHeartbeats 1300000 in
omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] in
private theorem away_from_center
    (P : Opens (TopCat.of (ComplexPoint X)))
    (onChart : forall y, Membership.mem P y ->
      Membership.mem (Point.overOpen (X := X) O) y)
    (pos : forall y, Membership.mem P y -> 0 < sectionRadius X x O f y)
    (lift : carriesUnit X p U b P) :
    Exists fun a : Real => 0 < a /\
    Exists fun J : Opens (TopCat.of (ComplexPoint X)) =>
      J <= P /\ (forall y, Membership.mem J y -> a < sectionRadius X x O f y) /\
        carriesUnit X p U b J := by
  let I := Subtype (fun a : Real => 0 < a)
  let W := fun a : I => Min.min P (radOpen X x O f (Set.Ioi a.val) isOpen_Ioi)
  have small (i : I) : W i <= Max.max P U := inf_le_left.trans le_sup_left
  have cov (y) (h : Membership.mem (Max.max P U) y) :
      Membership.mem U y \/ Exists fun i => Membership.mem (W i) y := by
    refine Or.elim h (fun hy => Or.inr ?_) Or.inl
    refine Exists.elim (exists_between (pos y hy)) fun a ha =>
      Exists.intro (Subtype.mk a ha.1) (And.intro hy (And.intro (onChart y hy) ha.2))
  have dir : Directed LE.le W := by
    intro i j
    refine Exists.intro (Subtype.mk (Min.min i.val j.val) (lt_min i.property j.property))
      (And.intro ?_ ?_)
    next =>
      intro y hy
      exact And.intro hy.1 (And.intro hy.2.1 (lt_of_le_of_lt (min_le_left i.val j.val) hy.2.2))
    next =>
      intro y hy
      exact And.intro hy.1 (And.intro hy.2.1 (lt_of_le_of_lt (min_le_right i.val j.val) hy.2.2))
  have ni : Nonempty I := Nonempty.intro (Subtype.mk 1 zero_lt_one)
  refine Exists.elim lift fun d hd =>
    Exists.elim (finite_open_carrier (Y := TopCat.of (ComplexPoint X))
      le_sup_right small cov (2*p) d) fun s hs => Exists.elim hs fun c hc =>
    Exists.elim (dir.finset_le s) fun i hi => ?_
  have le : addPatches U W s <= Max.max (W i) U :=
    sup_le le_sup_right ((Finset.sup_le hi).trans le_sup_left)
  refine Exists.intro i.val (And.intro i.property (Exists.intro (W i)
    (And.intro inf_le_left (And.intro (fun _ h => h.2.2)
      (Exists.intro (openHomologyMap (2*p) le c) ?_)))))
  rw [<- hd, <- hc]
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) le le_top) c).symm.trans
    (DFunLike.congr_fun (openHomologyMap_comp (2*p) (patches_le le_sup_right small s)
      le_top) c)

variable (N : Opens (TopCat.of (ComplexPoint X))) (E : Closeds X.left)

/-- A single observer is chosen before the chart, the function,
the deletion and the radius. The old open is kept intact. -/
theorem jointLift.annulus (lift : jointLift X p A z U x b)
    (reg : punctureAt X z x O f) (hn : Membership.mem N x)
    (miss : Not (Membership.mem (E : Set X.left) z)) (r : Real) (hr : 0 < r) :
    Exists fun a : Real => 0 < a /\
    Exists fun J : Opens (TopCat.of (ComplexPoint X)) =>
      J <= Min.min N (outside X (Max.max A E)) /\
      (forall y, Membership.mem J y ->
        a < sectionRadius X x O f y /\ sectionRadius X x O f y < r) /\
      carriesUnit X p U b J := by
  refine Exists.elim reg.2 fun D hd => ?_
  let M := Min.min N (radOpen X x O f (Set.Iio r) isOpen_Iio)
  have hx : Membership.mem M x := And.intro hn (And.intro reg.1
    (show dist (Point.evaluate O f x) (Point.evaluate O f x) < r by simpa using hr))
  let W := Min.min M (outside X (Max.max D E))
  have gen : genericPatch X z x W :=
    Exists.intro M (And.intro hx (Exists.intro (Max.max D E)
      (And.intro (fun h => Or.elim h hd.1 miss) le_rfl)))
  let P := Min.min W (outside X A)
  have pos (y) (hy : Membership.mem P y) : 0 < sectionRadius X x O f y :=
    dist_pos.mpr (fun e => hy.1.2.2 (Or.inl ((hd.2 y hy.1.1.2.1).mpr e)))
  refine Exists.elim (away_from_center X p U x b O f P
    (fun _ hy => hy.1.1.2.1) pos (lift W gen)) fun a ha =>
    Exists.elim ha.2 fun J hj =>
    Exists.intro a (And.intro ha.1 (Exists.intro J (And.intro ?_
      (And.intro (fun y hy => And.intro (hj.2.1 y hy) (hj.1 hy).1.1.2.2) hj.2.2))))
  intro y hy
  have h := hj.1 hy
  exact And.intro h.1.1.1 (And.intro trivial
    (fun e => Or.elim e h.2.2 (fun t => h.1.2.2 (Or.inr t))))

end
end LegendreTensor.Hodge
