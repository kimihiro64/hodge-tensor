/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import PersistentCarrier

/-!
# One split injection carrying the distinguished cycle and all directions
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory.Abelian

namespace LegendreTensor.Hodge
noncomputable section


variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (hp : 0 < p) (A : Closeds X.left) (z : X.left) (U V : PatchOpen X)
    (M : overlapProjection X p A z U V) (B C R : PatchOpen X)
    (u : B <= U) (v : C <= V) (le : R <= C)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4800 in
/-- Correct a section in a kernel direction so that one prescribed
nonzero input maps to the original signed witness. The corrected
image still consists of actual matched boundaries. -/
theorem align_section (H : PatchOpen X) (i : H <= Min.min B R)
    (T : directionLift X p A z U V (2*p-1) H)
    (lift : simultaneousLift X p hp A z U V M B R u (le.trans v) H i T)
    (c : persistentDirections X p A z U V) (nz : Not (c = 0))
    (w : OpenGroup (2*p-1) H)
    (hit : M (openHomologyMap (2*p-1) (i.trans (inf_le_inf u (le.trans v))) w) = c)
    (actual : Membership.mem (actualBoundaries X p hp B C)
      (openHomologyMap (2*p-1) (i.trans (inf_le_inf le_rfl le)) w)) :
    Exists fun L : directionLift X p A z U V (2*p-1) H => L c = w /\
      forall y, Membership.mem (actualBoundaries X p hp B C)
        (openHomologyMap (2*p-1) (i.trans (inf_le_inf le_rfl le)) (L y)) /\
        M (openHomologyMap (2*p-1) (i.trans (inf_le_inf u (le.trans v))) (L y)) = y := by
  let Q := persistentDirections X p A z U V
  let K := Submodule.comap (openHomologyMap (2*p-1) (i.trans (inf_le_inf le_rfl le)))
    (actualBoundaries X p hp B C)
  have old (y : Q) : Membership.mem K (T y) := by
    refine Exists.elim (lift y).1 fun d hd =>
      Submodule.mem_comap.mpr ((actual_iff X p hp B C _).mpr
        (Exists.intro (openHomologyMap (2*p) (sup_le_sup le_rfl le) d) ?_))
    rw [openHomologyMap_comp (2*p-1) i (inf_le_inf (le_refl B) le), LinearMap.comp_apply]
    exact match_chart X p hp B C R le _ _ hd
  let Z : Submodule Rat Q := Bot.bot
  have off : Not (Membership.mem Z c) := fun h => nz h
  refine Exists.elim (LinearMap.exists_extend_of_notMem (0 : Module.Dual Rat Z) off (1 : Rat))
    fun f hf => ?_
  let L := T + f.smulRight (w - T c)
  refine Exists.intro L (And.intro ?_ ?_)
  next =>
    unfold L
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, hf.2, one_smul, add_comm, sub_add_cancel]
  next =>
    intro y
    have hw : Membership.mem K w := actual
    have mem := K.add_mem (old y) (K.smul_mem (f y) (K.sub_mem hw (old c)))
    refine And.intro mem ?_
    unfold L
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul, map_sub, map_add,
      map_smul, map_sub, (lift y).2, hit, (lift c).2, sub_self, smul_zero, add_zero]

attribute [local instance] analyticHasDerivedCategory
attribute [local implicit_reducible] TopCat.Sheaf

variable (P : ambientProjection X p A z U V)
    (b : PeriodDomain X p) (x : ComplexPoint X)
    (r : OddReturn X p) (g j : OnMeeting X B C (OddForms X p))
    (L : AddMonoidHom (EvenReading X p (Max.max B C)) Rat)

/-- The domain of the encoding is precisely the space fixed before the
cuts. The signed cycle is the value at P b of the very same map. -/
def sharedNerve : Prop :=
  let n := 2*p-1
  let J := Min.min B C
  Exists fun H : PatchOpen X =>
    IsCompact (closure (H : Set (ComplexPoint X))) /\
    closure (H : Set (ComplexPoint X)) <= ((Min.min B R : PatchOpen X) : Set (ComplexPoint X)) /\
    Exists fun i : H <= J => Exists fun T : directionLift X p A z U V n H =>
      (forall y, Membership.mem (actualBoundaries X p hp B C) (openHomologyMap n i (T y))) /\
      linkLift X p hp C B b (openHomologyMap n i (T (P b))) /\
      Exists fun q : ContinuousMap H (chartSpace X) =>
        fromSections X H (dim X.left) q /\
        (forall y : H, q y = fullChart X x y.val) /\
        Exists fun t : Real => 0 < t /\
          (Exists fun m => 1 / (2 : Real)^m < (t / 2) / 2) /\
          forall m : Nat, 1 / (2 : Real)^m < (t / 2) / 2 ->
            Exists fun F => leastChartNet X x H t m F /\
              (Exists fun a => nerveEncoder X x H t m F q a) /\
              Exists fun d => nerveDecoder X x J H i t m F q d /\
                forall a, nerveEncoder X x H t m F q a ->
                  let E := (homologyMap Rat n a).comp T
                  let D := homologyMap Rat n d
                  let decode := (M.comp (openHomologyMap n (inf_le_inf u v))).comp D
                  let first := (readTerm X p hp B C r g).comp D
                  let second := (readTerm X p hp B C r j).comp D
                  let w := E (P b)
                  Function.LeftInverse decode E /\ Function.Injective E /\
                  (forall y, D (E y) = openHomologyMap n i (T y)) /\
                  Not (w = 0) /\ first w = returnedValue X p B C L r g /\
                    second w = returnedValue X p B C L r j /\ first w + second w = 1

include le in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6200 in
theorem share_nerve (proj : projectsDirections X p A z U V P)
    (read : readsDirections X p hp A z U V P M) (nz : Not (P b = 0))
    (src : (C : Set (ComplexPoint X)) <= (fullChart X x).source)
    (carry : carriesDirections X p A z U V B R)
    (terms : compactTerms X p hp b B C R le r g j L) :
    sharedNerve X p hp A z U V M B C R u v P b x r g j L := by
  let n := 2*p-1
  let J := Min.min B C
  let l : Min.min B R <= J := inf_le_inf le_rfl le
  let e := inf_le_inf u v
  refine Exists.elim terms fun H0 h0 => Exists.elim h0.2.2 fun i0 hi0 =>
    Exists.elim hi0 fun w0 hw => ?_
  have data := persistent_carrier X p hp A z U V M B R u (le.trans v)
    P proj read carry H0 h0.2.1
  refine Exists.elim data fun H h => Exists.elim h.2.2.2 fun i hi =>
    Exists.elim hi fun T lift => ?_
  let w := openHomologyMap n h.1 w0
  let inc := i.trans l
  have same : openHomologyMap n inc w = openHomologyMap n (i0.trans l) w0 :=
    (DFunLike.congr_fun (openHomologyMap_comp n h.1 inc) w0).symm
  have orig : linkLift X p hp C B b (openHomologyMap n inc w) := by
    rw [same]
    exact hw.1
  refine Exists.elim orig fun d hd => ?_
  have measured : M (openHomologyMap n (inc.trans e) w) = P b := by
    rw [openHomologyMap_comp n inc e, LinearMap.comp_apply]
    exact (read_smaller X p hp A z U V P M read B C u v _ d hd.1).trans (congrArg P hd.2)
  have actual := (actual_iff X p hp B C _).mpr (Exists.intro d hd.1)
  refine Exists.elim (align_section X p hp A z U V M B C R u v le H i T lift
    (P b) nz w measured actual) fun T' hT => ?_
  have mark : openHomologyMap n inc (T' (P b)) = openHomologyMap n (i0.trans l) w0 :=
    (congrArg (openHomologyMap n inc) hT.1).trans same
  have sub : (J : Set (ComplexPoint X)) <= (fullChart X x).source := fun _ hy => src hy.2
  have inside : closure (H : Set (ComplexPoint X)) <= (J : Set (ComplexPoint X)) :=
    fun _ hy => l (h.2.2.1 hy)
  refine Exists.elim (recover_in_chart X x J H inc sub h.2.1 inside) fun q hq =>
    Exists.elim hq.2.2 fun s hs => Exists.elim hs fun t ht =>
    Exists.elim ht.2 fun back hb => ?_
  have cover := inside.trans sub
  refine Exists.elim (dyadic_chart_net X x H h.2.1 cover t ht.1.1) fun m0 hF =>
    Exists.elim hF fun F0 hnet => ?_
  refine Exists.intro H (And.intro h.2.1 (And.intro h.2.2.1 (Exists.intro inc
    (Exists.intro T' (And.intro (fun y => (hT.2 y).1) (And.intro ?_
      (Exists.intro q (And.intro hq.1 (And.intro hq.2.1 (Exists.intro t
        (And.intro ht.1.1 (And.intro (Exists.intro m0 hnet.1) ?_))))))))))))
  next =>
    rw [mark]
    exact hw.1
  intro m mesh
  refine Exists.elim (chart_net_at X x H h.2.1 cover t m mesh) fun F net => ?_
  have res := recover_nerve X x J H inc t m F q net hq.2.1 s ht.1 back hb
  refine Exists.elim res.2 fun b' hb' =>
    Exists.intro F (And.intro net (And.intro res.1 (Exists.intro b' (And.intro hb' ?_))))
  intro a ha E D decode first second w'
  have eq (y) : D (E y) = openHomologyMap n inc (T' y) :=
    DFunLike.congr_fun (hb' a ha n) (T' y)
  have left : Function.LeftInverse decode E := by
    intro y
    change M (openHomologyMap n e (D (E y))) = y
    rw [eq]
    refine (congrArg M (DFunLike.congr_fun (openHomologyMap_comp n inc e) (T' y)).symm).trans ?_
    exact (hT.2 y).2
  have value : D w' = openHomologyMap n (i0.trans l) w0 := (eq (P b)).trans mark
  have gval := congrArg (readTerm X p hp B C r g) value
  have jval := congrArg (readTerm X p hp B C r j) value
  refine And.intro left (And.intro left.injective (And.intro eq (And.intro ?_
    (And.intro (gval.trans hw.2.2.1) (And.intro (jval.trans hw.2.2.2.1) ?_)))))
  next =>
    intro zero
    exact nz (left.injective (zero.trans (map_zero E).symm))
  next =>
    change readTerm X p hp B C r g (D w') + readTerm X p hp B C r j (D w') = 1
    rw [value]
    exact hw.2.2.2.2.1

end
end LegendreTensor.Hodge
