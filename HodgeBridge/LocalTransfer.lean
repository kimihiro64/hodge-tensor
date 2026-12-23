/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import WindowCut

/-!
# Relative boundary rank on a finite family of separated patches
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))

variable (hp : 0 < p) (U V : Opens (TopCat.of (ComplexPoint X)))

variable (A : Closeds X.left) (z : X.left) (a : linkClass X p (Min.min V U))

variable (Z : Opens (TopCat.of (ComplexPoint X))) (h : U <= Z)

/-- Boundaries from the whole space, observed modulo the old quiet
open. The image itself need not be finite-dimensional. -/
def windowBoundaryImage :=
  LinearMap.range ((relativeHomologyProjection Rat (nestedPair h) (2*p)).hom.comp
    (windowBoundary X p Z))

/-- A lower bound using a finite-dimensional subspace, also valid
when the full relative group has infinite dimension. -/
def boundaryRoom (m : Nat) : Prop :=
  Exists fun S : Submodule Rat (RelativeHomology Rat (nestedPair h) (2*p)) =>
    S <= windowBoundaryImage X p U Z h /\ Module.Finite Rat S /\ m <= Module.finrank Rat S

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4900 in
set_option backward.isDefEq.respectTransparency false in
/-- The cost of pushing n independent local readings into the old
outside image. Every lost dimension is still visible modulo U. -/
theorem visible_rank {n : Nat} (sub : Z <= outside X A)
    (b : Fin n -> OpenGroup (2*p) Z)
    (L : Fin n -> Module.Dual Rat (OpenGroup (2*p) Z))
    (kill : forall i, forall d : OpenGroup (2*p) U, L i (openHomologyMap (2*p) h d) = 0)
    (delta : forall i j, L i (b j) = if i = j then 1 else 0) :
    boundaryRoom X p U Z h (n - Module.finrank Rat (outsideImage X p A)) := by
  have dim : Module.Finite Rat (PeriodDomain X p) := period_homology_finite X (2*p)
  let B := Pi.basisFun Rat (Fin n)
  let T := B.constr Rat b
  let g : LinearMap (RingHom.id Rat) (OpenGroup (2*p) Z) (PeriodDomain X p) :=
    openHomologyMap (2*p) (show Z <= Top.top from le_top)
  let F := g.comp T
  let P := (relativeHomologyProjection Rat (nestedPair h) (2*p)).hom
  have read (i : Fin n) : (L i).comp T = LinearMap.proj i := by
    apply B.ext
    intro j
    change L i (T (B j)) = B j i
    rw [show T (B j) = b j from B.constr_basis Rat b j, delta]
    simp [B, Pi.basisFun_apply, Pi.single_apply]
  have inj : Function.Injective (P.comp T) := by
    intro x y e
    have zero : P (T x - T y) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr e)
    refine Exists.elim ((relativeProjection_eq_zero_iff (nestedPair h) _ _).mp zero)
      fun d hd => ?_
    funext i
    have eq : L i (T x - T y) = 0 := (congrArg (L i) hd.symm).trans (kill i d)
    rw [map_sub] at eq
    have value (w : Fin n -> Rat) : L i (T w) = w i := DFunLike.congr_fun (read i) w
    rw [value, value] at eq
    exact sub_eq_zero.mp eq
  have range : LinearMap.range F <= outsideImage X p A := by
    intro x hx
    refine Exists.elim hx fun w hw => Exists.intro (openHomologyMap (2*p) sub (T w)) ?_
    exact (DFunLike.congr_fun (openHomologyMap_comp (2*p) sub le_top) (T w)).symm.trans hw
  let K := LinearMap.ker F
  let D := (P.comp T).comp K.subtype
  have di : Function.Injective D := inj.comp K.subtype_injective
  refine Exists.intro (LinearMap.range D) (And.intro ?_
    (And.intro (Module.Finite.range D) ?_))
  next =>
    intro x hx
    refine Exists.elim hx fun w hw =>
      Exists.elim ((window_boundary_iff X p Z (T w.val)).mp (LinearMap.mem_ker.mp w.property))
        fun c hc => Exists.intro c ?_
    exact (congrArg P hc).trans hw
  next =>
    have eq := LinearMap.finrank_range_add_finrank_ker F
    rw [Module.finrank_pi, Fintype.card_fin] at eq
    have le := Submodule.finrank_mono range
    rw [LinearMap.finrank_range_of_inj di]
    change n - Module.finrank Rat (outsideImage X p A) <= Module.finrank Rat (LinearMap.ker F)
    rw [Nat.sub_le_iff_le_add, add_comm]
    exact eq.ge.trans (Nat.add_le_add_right le _)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5200 in
set_option backward.isDefEq.respectTransparency false in
/-- The n units are represented in one and the same union.
The neighborhoods can be chosen before the representatives. -/
theorem windows_rank [ContractibleSpace V] {n : Nat}
    (read : readsTransition X p v hp U V a) (quiet : quietOn X p v U)
    (old : U <= outside X A) (t : Fin n -> V) (b : Fin n -> outsideImage X p A)
    (lift : forall i, fixedLift X p hp U V A a (t i) (b i))
    (P : Fin n -> Opens (TopCat.of (ComplexPoint X)))
    (hit : forall i, Membership.mem (P i) (t i).val)
    (safe : forall i, P i <= Min.min V (outside X A))
    (disj : forall i j, Not (j = i) -> forall x, Membership.mem (P i) x ->
      Not (Membership.mem (P j) x)) :
    boundaryRoom X p U (allWindows X U P) le_sup_right
      (n - Module.finrank Rat (outsideImage X p A)) := by
  let R := allWindows X U P
  have le : R <= outside X A :=
    sup_le (iSup_le (fun i => (safe i).trans inf_le_right)) old
  have pick (i : Fin n) := fixedLift.on_union X p hp U V A a (t i) (b i) (lift i) (P i) (hit i)
  let d (i : Fin n) : OpenGroup (2*p) R :=
    openHomologyMap (2*p) (sup_le_sup (le_iSup P i) le_rfl) (pick i).choose
  have select := window_selector X p v U P quiet disj
  refine visible_rank X p U A R le_sup_right le d (fun i => (select i).choose)
    (fun i => (select i).choose_spec.1) ?_
  intro i j
  have eq := (select i).choose_spec.2 j (pick j).choose
  rw [(pick j).choose_spec, fixedLift.period X p v hp U V A a read _ _ (lift j)] at eq
  exact eq

/-- On two subopens, one ambient unit admits opposite local
representatives with a detected relative boundary. -/
def detectedPair (B C : Opens (TopCat.of (ComplexPoint X))) : Prop :=
  (Exists fun c => readsLeft X p v B C c) /\
  Exists fun b : OpenGroup (2*p) B => Exists fun d : OpenGroup (2*p) C =>
    openHomologyMap (2*p) (show B <= Top.top from le_top) b =
      openHomologyMap (2*p) (show C <= Top.top from le_top) d /\
    rationalPeriod X p v (openHomologyMap (2*p) (show B <= Top.top from le_top) b) = 1 /\
    Exists fun h => Not (h = 0) /\
      windowBoundary X p (Max.max B C) h =
        openHomologyMap (2*p) (show B <= Max.max B C from le_sup_left) b -
          openHomologyMap (2*p) (show C <= Max.max B C from le_sup_right) d /\
      forall c, readsLeft X p v B C c ->
        windowValue X p B C c (windowBoundary X p (Max.max B C) h) = 1

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5100 in
set_option backward.isDefEq.respectTransparency false in
/-- Follow the marked lift in the old integral relation all the way
to a pair of local representatives. The old open remains on both sides. -/
theorem odd_window_pair [ContractibleSpace V] {n : Nat}
    (read : readsTransition X p v hp U V a) (quiet : quietOn X p v U)
    (t : Fin (n+1) -> V) (b : Fin (n+1) -> outsideImage X p A)
    (lift : forall i, fixedLift X p hp U V A a (t i) (b i))
    (w : Fin n -> Int) (j : Fin n)
    (zero : liftSum X p A (b 0) (fun i => b i.succ) w = 0) (odd : Odd (w j))
    (P : Fin (n+1) -> Opens (TopCat.of (ComplexPoint X)))
    (hit : forall i, Membership.mem (P i) (t i).val)
    (disj : forall i j, Not (j = i) -> forall x, Membership.mem (P i) x ->
      Not (Membership.mem (P j) x)) :
    detectedPair X p v (Max.max (P j.succ) U) (otherWindows X U P j.succ) := by
  let B := Max.max (P j.succ) U
  let C := otherWindows X U P j.succ
  let F : LinearMap (RingHom.id Rat) (OpenGroup (2*p) C) (PeriodDomain X p) :=
    openHomologyMap (2*p) (show C <= Top.top from le_top)
  let S := (LinearMap.range F).comap (outsideImage X p A).subtype
  have keep (i : Fin (n+1)) (ne : Not (i = j.succ)) : Membership.mem S (b i) := by
    let N := iSup (fun k : Subtype (fun a => Not (a = j.succ)) => P k.val)
    have inside : Membership.mem N (t i).val :=
      Opens.mem_iSup.mpr (Exists.intro (Subtype.mk i ne) (hit i))
    exact fixedLift.on_union X p hp U V A a _ _ (lift i) N inside
  have scaled : Membership.mem S (HSMul.hSMul (w j) (b j.succ)) :=
    transfer_row X p A (b 0) (fun i => b i.succ) w zero j (S.restrictScalars Int)
      (keep 0 (Ne.symm (Fin.succ_ne_zero j)))
      (fun i ne => keep i.succ (fun e => ne (Fin.succ_injective n e)))
  have nz : Not ((w j : Rat) = 0) := by
    apply Int.cast_ne_zero.mpr
    intro e
    exact Int.not_even_iff_odd.mpr odd (by rw [e]; exact Even.zero)
  have right : Membership.mem S (b j.succ) := by
    rw [<- Int.cast_smul_eq_zsmul Rat] at scaled
    have back := S.smul_mem (Inv.inv (w j : Rat)) scaled
    rw [smul_smul] at back
    simpa [nz] using back
  have left := fixedLift.on_union X p hp U V A a _ _ (lift j.succ) (P j.succ) (hit j.succ)
  refine Exists.elim left fun l hl => Exists.elim right fun r hr => ?_
  have same : openHomologyMap (2*p) (show B <= Top.top from le_top) l = F r :=
    hl.trans hr.symm
  have one := (congrArg (rationalPeriod X p v) hl).trans
    (fixedLift.period X p v hp U V A a read _ _ (lift j.succ))
  have split := quietOn.shrink X p v quiet (window_overlap X U P disj j.succ)
  have result := window_difference X p v B C split l r same one
  refine And.intro result.1 (Exists.intro l (Exists.intro r (And.intro same (And.intro one ?_))))
  exact Exists.elim result.2 fun c hc =>
    Exists.intro c (And.intro hc.2.1 (And.intro hc.1 hc.2.2))

end
end LegendreTensor.Hodge
