/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PersistentDirections

/-!
# One vector measurement on the uncut overlap
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (A : Closeds X.left) (z : X.left) (U V : PatchOpen X)

abbrev overlapProjection :=
  LinearMap (RingHom.id Rat) (OpenGroup (2*p-1) (Min.min U V))
    (persistentDirections X p A z U V)

def readsDirections (P : ambientProjection X p A z U V)
    (M : overlapProjection X p A z U V) : Prop :=
  forall w d, matched p hp V U w d ->
    M w = P (openHomologyMap (2*p) (show Max.max U V <= Top.top from le_top) d)

private theorem factor_direction {E F : Type} [AddCommGroup E] [Module Rat E]
    [AddCommGroup F] [Module Rat F] (g : LinearMap (RingHom.id Rat) E F)
    (f : LinearMap (RingHom.id Rat) E (persistentDirections X p A z U V))
    (le : LinearMap.ker g <= LinearMap.ker f) :
    Exists fun h : LinearMap (RingHom.id Rat) F (persistentDirections X p A z U V) =>
      forall a, h (g a) = f a := by
  let r := ((LinearMap.ker g).liftQ f le).comp g.quotKerEquivRange.symm.toLinearMap
  refine Exists.elim (LinearMap.exists_extend r) fun h hh => Exists.intro h ?_
  intro a
  have e : h (g a) = r (g.rangeRestrict a) := DFunLike.congr_fun hh (g.rangeRestrict a)
  rw [e]
  change (LinearMap.ker g).liftQ f le
    (g.quotKerEquivRange.symm (Subtype.mk (g a) (LinearMap.mem_range_self g a))) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5200 in
/-- Both side kernels are used. The earlier open need not be
contractible. This measurement is chosen before the cuts. -/
theorem overlap_projection (P : ambientProjection X p A z U V)
    (proj : projectsDirections X p A z U V P) :
    Exists fun M => readsDirections X p hp A z U V P M := by
  let i : V <= Max.max U V := le_sup_right
  let j : U <= Max.max U V := le_sup_left
  let o : Max.max U V <= Top.top := le_top
  let g := (relativeHomologyProjection Rat (nestedPair i) (2*p)).hom
  let m := cutMap i j
  let q := lowerBoundary (cutPair U V) p hp
  let R := P.comp (openHomologyMap (2*p) o)
  have kill (W : PatchOpen X) (a : W <= Max.max U V)
      (sub : LinearMap.range (openHomologyMap (2*p) (show W <= Top.top from le_top)) <=
        sideDirections X p U V) (y : OpenGroup (2*p) W) :
      R (openHomologyMap (2*p) a y) = 0 := by
    refine (congrArg P (DFunLike.congr_fun (openHomologyMap_comp (2*p) a o) y).symm).trans ?_
    exact LinearMap.mem_ker.mp (proj.1 (sub (LinearMap.mem_range_self _ _)))
  have kg : LinearMap.ker g <= LinearMap.ker R := by
    intro d hd
    refine Exists.elim ((relativeProjection_eq_zero_iff (nestedPair i) _ d).mp hd) fun y hy => ?_
    exact (congrArg R hy.symm).trans (kill V i le_sup_right y)
  refine Exists.elim (factor_direction X p A z U V g R kg) fun f hf => ?_
  let T := f.comp (relativeHomologyMap Rat (2*p) m)
  have kq : LinearMap.ker q <= LinearMap.ker T := by
    intro a ha
    refine Exists.elim ((lowerBoundary_zero_iff (cutPair U V) p hp a).mp ha) fun y hy => ?_
    refine (congrArg T hy.symm).trans ?_
    exact (congrArg f (relativeProjection_natural m (2*p) y)).trans
      ((hf (openHomologyMap (2*p) j y)).trans (kill U j le_sup_left y))
  refine Exists.elim (factor_direction X p A z U V q T kq) fun M hM => Exists.intro M ?_
  intro w d h
  refine Exists.elim h fun a ha => ?_
  have eq : relativeHomologyMap Rat (2*p) m a = g d := ha.2
  exact (congrArg M ha.1.symm).trans ((hM a).trans ((congrArg f eq).trans (hf d)))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem read_smaller (P : ambientProjection X p A z U V)
    (M : overlapProjection X p A z U V) (read : readsDirections X p hp A z U V P M)
    (B C : PatchOpen X) (u : B <= U) (v : C <= V)
    (w : OpenGroup (2*p-1) (Min.min B C)) (d : OpenGroup (2*p) (Max.max B C))
    (h : matched p hp C B w d) :
    M (openHomologyMap (2*p-1) (inf_le_inf u v) w) =
      P (openHomologyMap (2*p) (show Max.max B C <= Top.top from le_top) d) := by
  have h1 := match_chart X p hp B V C v w d h
  have h2 := matched_enlarge p hp V U B u _ _ h1
  have eq := read _ _ h2
  have into := DFunLike.congr_fun (openHomologyMap_comp (2*p-1) (inf_le_inf (le_refl B) v)
    (inf_le_inf u (le_refl V))) w
  refine (congrArg M into).trans (eq.trans (congrArg P ?_))
  let l : Max.max B C <= Max.max B V := sup_le_sup le_rfl v
  let h : Max.max B V <= Max.max U V := sup_le_sup u le_rfl
  exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) h le_top)
    (openHomologyMap (2*p) l d)).symm.trans (DFunLike.congr_fun
      (openHomologyMap_comp (2*p) l (h.trans le_top)) d).symm

end
end LegendreTensor.Hodge
