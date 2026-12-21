/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.AlgebraicGeometry.IdealSheaf.LiftTrace
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Scheme support under reduction of finite modules

Use independent scalars on the rows of a matrix of relations. This gives
an inclusion for a whole ideal power, indexed by the number of generators.
-/

set_option autoImplicit false
noncomputable section
universe u

namespace Module

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    {d : Nat} (v : Fin d -> M) (gen : Function.Surjective (Fintype.linearCombination A v))

private theorem on_generators {r : A} (kill : forall i, HSMul.hSMul r (v i) = 0)
    (surj : Function.Surjective (Fintype.linearCombination A v)) :
    Membership.mem (annihilator A M) r := by
  rw [mem_annihilator]
  intro m
  refine Exists.elim (surj m) (fun w hw => ?_)
  rw [<- hw, Fintype.linearCombination_apply, Finset.smul_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [smul_comm, kill, smul_zero]

include gen in
theorem det_mem_annihilator (T : Matrix (Fin d) (Fin d) A)
    (rel : forall i, (Finset.univ.sum fun j => HSMul.hSMul (T i j) (v j)) = 0) :
    Membership.mem (annihilator A M) T.det := by
  refine on_generators v (fun i => ?_) gen
  have h : (Finset.univ.sum fun j => HSMul.hSMul ((T.adjugate * T) i j) (v j)) = 0 := by
    simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [<- Finset.smul_sum, rel, smul_zero, Finset.sum_const_zero]
  rw [Matrix.adjugate_mul] at h
  simpa [Matrix.one_apply, ite_smul] using h

/-- The ideal annihilating the reduction, in the original ring. -/
def reductionAnnihilator (K : Ideal A) (M : Type u) [AddCommGroup M] [Module A M] :
    Ideal A :=
  annihilator A (HasQuotient.Quotient M
    (HSMul.hSMul K (Top.top : Submodule A M)))

theorem mem_reductionAnnihilator (K : Ideal A) (x : A) :
    Membership.mem (reductionAnnihilator K M) x <->
      forall m : M, Membership.mem (HSMul.hSMul K (Top.top : Submodule A M))
        (HSMul.hSMul x m) := by
  rw [reductionAnnihilator, Submodule.annihilator_quotient, Submodule.mem_colon]
  exact Iff.intro (fun h m => h m trivial) (fun h m _ => h m)

include gen in
private theorem coefficients (K : Ideal A) (m : M)
    (h : Membership.mem (HSMul.hSMul K (Top.top : Submodule A M)) m) :
    Exists fun c : Fin d -> A =>
      (forall i, Membership.mem K (c i)) /\
      (Finset.univ.sum fun i => HSMul.hSMul (c i) (v i)) = m := by
  refine Submodule.smul_induction_on (p := fun n => Exists fun c : Fin d -> A =>
    (forall i, Membership.mem K (c i)) /\
    (Finset.univ.sum fun i => HSMul.hSMul (c i) (v i)) = n) h ?_ ?_
  next =>
    intro r hr n _
    refine Exists.elim (gen n) (fun c hc => ?_)
    refine Exists.intro (fun i => r * c i) (And.intro (fun i => K.mul_mem_right _ hr) ?_)
    rw [<- hc, Fintype.linearCombination_apply, Finset.smul_sum]
    simp only [mul_smul]
  next =>
    intro x y hx hy
    refine Exists.elim hx (fun c hc => Exists.elim hy (fun e he => ?_))
    refine Exists.intro (fun i => c i + e i)
      (And.intro (fun i => K.add_mem (hc.1 i) (he.1 i)) ?_)
    simp only [add_smul, Finset.sum_add_distrib, hc.2, he.2]

include gen in
theorem product_mem_reduced_ideal (K : Ideal A) (x : Fin d -> A)
    (hx : forall i, Membership.mem (reductionAnnihilator K M) (x i)) :
    Membership.mem (annihilator A M + K) (Finset.univ.prod x) := by
  choose c hc using fun i => coefficients v gen K _
    ((mem_reductionAnnihilator K (x i)).mp (hx i) (v i))
  let T : Matrix (Fin d) (Fin d) A := Matrix.diagonal x - Matrix.of c
  have det : Membership.mem (annihilator A M) T.det := by
    apply det_mem_annihilator v gen
    intro i
    simp only [T, Matrix.sub_apply, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib,
      (hc i).2, Matrix.diagonal_apply, ite_smul, zero_smul]
    simp
  let q := Ideal.Quotient.mk K
  have eq : q.mapMatrix T = Matrix.diagonal (fun i => q (x i)) := by
    ext i j
    change q (Matrix.diagonal x i j - c i j) = _
    rw [map_sub, show q (c i j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ((hc i).1 j),
      sub_zero, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split
    next => rfl
    next => exact map_zero q
  have modK : q (Finset.univ.prod x) = q T.det := by
    rw [RingHom.map_det, eq, Matrix.det_diagonal, map_prod]
  rw [Ideal.add_eq_sup, Submodule.mem_sup]
  exact Exists.intro T.det (And.intro det (Exists.intro _ (And.intro
    (Ideal.Quotient.eq.mp modK) (add_sub_cancel _ _))))

private theorem power_le_of_products (I J : Ideal A)
    (h : forall x : Fin d -> A, (forall i, Membership.mem I (x i)) ->
      Membership.mem J (Finset.univ.prod x)) : I ^ d <= J := by
  induction d generalizing J with
  | zero =>
    have one : Membership.mem J 1 := by
      simpa using h (fun _ => 0) (fun _ => I.zero_mem)
    rw [(Ideal.eq_top_iff_one J).mpr one]
    exact le_top
  | succ n ih =>
    rw [pow_succ', Ideal.mul_le]
    intro a ha
    let L : Ideal A := Submodule.comap (LinearMap.lsmul A A a) J
    have le : I ^ n <= L := by
      apply ih
      intro x hx
      let y : Fin (n + 1) -> A := Fin.cons a x
      have hy : forall i, Membership.mem I (y i) := by
        intro i
        cases i using Fin.cases with
        | zero => exact ha
        | succ j => exact hx j
      have z := h y hy
      rw [Fin.prod_univ_succ] at z
      exact z
    exact fun b hb => le hb

include gen in
theorem reductionAnnihilator_pow_le (K : Ideal A) :
    reductionAnnihilator K M ^ d <= annihilator A M + K :=
  power_le_of_products _ _ (product_mem_reduced_ideal v gen K)

theorem reduced_le_reductionAnnihilator (K : Ideal A) :
    annihilator A M + K <= reductionAnnihilator K M := by
  rw [Ideal.add_eq_sup]
  apply sup_le
  next =>
    intro r hr
    rw [mem_reductionAnnihilator]
    intro m
    rw [mem_annihilator.mp hr m]
    exact Submodule.zero_mem _
  next =>
    intro r hr
    rw [mem_reductionAnnihilator]
    exact fun m => Submodule.smul_mem_smul hr Submodule.mem_top

variable {B N : Type u} [CommRing B] [Algebra A B] [AddCommGroup N] [Module A N]
  [Module B N] [IsScalarTower A B N] (S : Submonoid A) [IsLocalization S B]
  (g : LinearMap (RingHom.id A) M N) [IsLocalizedModule S g]

include gen S g in
theorem map_annihilator_localization :
    (annihilator A M).map (algebraMap A B) = annihilator B N := by
  have unit (s : S) : IsUnit (algebraMap A B s.val) := IsLocalization.map_units B s
  apply le_antisymm
  next =>
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    apply mem_annihilator.mpr
    intro n
    refine Exists.elim (IsLocalizedModule.surj S g n) (fun z hz => ?_)
    have cancel := (unit z.2).unit.inv_val
    change HSMul.hSMul z.2.val n = g z.1 at hz
    rw [<- IsScalarTower.algebraMap_smul B] at hz
    have zero : HSMul.hSMul (algebraMap A B z.2.val)
        (HSMul.hSMul (algebraMap A B a) n) = 0 := by
      rw [smul_comm, hz, IsScalarTower.algebraMap_smul, <- map_smul,
        mem_annihilator.mp ha, map_zero]
    have e := congrArg (fun y => HSMul.hSMul (unit z.2).unit.inv y) zero
    change (unit z.2).unit.inv * algebraMap A B z.2.val = 1 at cancel
    rw [smul_zero, <- mul_smul, cancel, one_smul] at e
    exact e
  next =>
    intro b hb
    refine Exists.elim (IsLocalization.surj S b) (fun z hz => ?_)
    have vanish (i) : g (HSMul.hSMul z.1 (v i)) = g 0 := by
      rw [map_smul, <- IsScalarTower.algebraMap_smul B, <- hz, mul_smul,
        mem_annihilator.mp hb, map_zero]
    choose c hc using fun i => IsLocalizedModule.exists_of_eq (S := S) (f := g) (vanish i)
    let r : S := Finset.univ.prod c
    have kill : Membership.mem (annihilator A M) (r.val * z.1) := by
      apply on_generators v _ gen
      intro i
      have dvd : Dvd.dvd (c i) r := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
      refine Exists.elim dvd (fun a ha => ?_)
      have eq : HSMul.hSMul (c i).val (HSMul.hSMul z.1 (v i)) = 0 :=
        (hc i).trans (smul_zero _)
      rw [mul_smul, ha, Submonoid.coe_mul, mul_comm (c i).val, mul_smul, eq, smul_zero]
    let J := (annihilator A M).map (algebraMap A B)
    have e : Membership.mem J (algebraMap A B (r.val * z.1)) :=
      Ideal.mem_map_of_mem _ kill
    rw [map_mul, <- hz, mul_comm b, <- mul_assoc] at e
    have u := (unit r).mul (unit z.2)
    have cancel : u.unit.inv * (algebraMap A B r.val * algebraMap A B z.2.val) = 1 :=
      u.unit.inv_val
    have mem := J.mul_mem_left u.unit.inv e
    rwa [<- mul_assoc, cancel, one_mul] at mem

theorem regular_on_support (a : A)
    (reg : Function.Injective fun x : M => HSMul.hSMul a x) :
    Function.Injective fun x : HasQuotient.Quotient A (annihilator A M) => HSMul.hSMul a x := by
  intro x y h
  change HSMul.hSMul a x = HSMul.hSMul a y at h
  let J := annihilator A M
  refine Exists.elim (J.mkQ_surjective x) (fun u hu => ?_)
  refine Exists.elim (J.mkQ_surjective y) (fun w hw => ?_)
  rw [<- hu, <- hw, <- map_smul, <- map_smul, <- sub_eq_zero, <- map_sub,
    <- LinearMap.mem_ker, Submodule.ker_mkQ] at h
  rw [<- hu, <- hw, <- sub_eq_zero, <- map_sub, <- LinearMap.mem_ker, Submodule.ker_mkQ]
  apply mem_annihilator.mpr
  intro m
  apply reg
  change HSMul.hSMul a (HSMul.hSMul (u - w) m) = HSMul.hSMul a (0 : M)
  rw [smul_zero, <- mul_smul, mul_sub]
  exact mem_annihilator.mp h m

/-- Flatness over a Dedekind domain passes to the quotient by the
annihilator, even without finite generation over the base. -/
theorem flat_on_support (R : Type u) [CommRing R] [IsDedekindDomain R]
    [Algebra R A] [Module R M] [IsScalarTower R A M] [Flat R M] :
    Flat R (HasQuotient.Quotient A (annihilator A M)) := by
  have tf : IsTorsionFree R (HasQuotient.Quotient A (annihilator A M)) := by
    constructor
    intro r hr
    have inj : Function.Injective fun x : M => HSMul.hSMul (algebraMap R A r) x := by
      simp only [IsScalarTower.algebraMap_smul]
      exact Flat.isSMulRegular_of_isRegular hr
    intro x y h
    apply regular_on_support _ inj
    simpa only [IsScalarTower.algebraMap_smul] using h
  infer_instance

end Module

namespace AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory
local macro "ssMap" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.IdealSheafData "subscheme\u03b9")
local macro "ssKer" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.IdealSheafData "ker_subscheme\u03b9")

variable {X : Scheme.{u}}
    (L : forall U : X.affineOpens, ModuleCat (X.presheaf.obj (Opposite.op U.val)))
    (d : X.affineOpens -> Nat) (v : forall U, Fin (d U) -> L U)
    (gen : forall U, Function.Surjective
      (Fintype.linearCombination (X.presheaf.obj (Opposite.op U.val)) (v U)))

/-- Modules on the affine opens with the localization property for
principal restrictions. The restriction maps need not be chosen globally. -/
def OnBasicOpens : Prop :=
  forall (U : X.affineOpens) (f : X.presheaf.obj (Opposite.op U.val)),
    let V := X.affineBasicOpen f
    let r : RingHom (X.presheaf.obj (Opposite.op U.val)) (X.presheaf.obj (Opposite.op V.val)) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    letI : Module (X.presheaf.obj (Opposite.op U.val)) (L V) := Module.compHom (L V) r
    Exists fun g : LinearMap (RingHom.id (X.presheaf.obj (Opposite.op U.val))) (L U) (L V) =>
      IsLocalizedModule (Submonoid.powers f) g

/-- The annihilators form an ideal sheaf, without a choice of common
generators for the modules on different affine opens. -/
def moduleIdeal (gen : forall U, Function.Surjective
    (Fintype.linearCombination (X.presheaf.obj (Opposite.op U.val)) (v U)))
    (loc : OnBasicOpens L) : X.IdealSheafData where
  ideal U := Module.annihilator _ (L U)
  map_ideal_basicOpen := by
    intro U f
    let A := X.presheaf.obj (Opposite.op U.val)
    let V := X.affineBasicOpen f
    let B := X.presheaf.obj (Opposite.op V.val)
    let r : RingHom A B := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    let : Algebra A B := r.toAlgebra
    let : IsLocalization (Submonoid.powers f) B := U.property.isLocalization_basicOpen f
    let : Module A (L V) := Module.compHom (L V) r
    let : IsScalarTower A B (L V) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    refine Exists.elim (loc U f) (fun g hg => ?_)
    let := hg
    exact Module.map_annihilator_localization (B := B) (v U) (gen U) (Submonoid.powers f) g

include gen in
/-- The same closed immersion works for every reduction ideal. -/
theorem closed_support (loc : OnBasicOpens L) :
    Exists fun Y : Scheme.{u} => Exists fun j : Quiver.Hom Y X =>
      IsClosedImmersion j /\ forall U : X.affineOpens,
        j.ker.ideal U = Module.annihilator _ (L U) /\
        forall K : Ideal (X.presheaf.obj (Opposite.op U.val)),
          Module.reductionAnnihilator K (L U) ^ d U <= j.ker.ideal U + K /\
          j.ker.ideal U + K <= Module.reductionAnnihilator K (L U) := by
  let J := moduleIdeal L d v gen loc
  refine Exists.intro J.subscheme (Exists.intro (ssMap J) (And.intro inferInstance ?_))
  intro U
  rw [ssKer]
  exact And.intro rfl (fun K => And.intro (Module.reductionAnnihilator_pow_le (v U) (gen U) K)
    (Module.reduced_le_reductionAnnihilator K))

include gen in
/-- On each chart, the same quotient is flat over the given Dedekind
base when the module is flat. Its intersection with any reduction
has the same prime support as the reduced module. -/
theorem closed_flat_support (loc : OnBasicOpens L)
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    [forall U : X.affineOpens, Algebra R (X.presheaf.obj (Opposite.op U.val))]
    [forall U, Module R (L U)]
    [forall U, IsScalarTower R (X.presheaf.obj (Opposite.op U.val)) (L U)]
    [forall U, Module.Flat R (L U)] :
    Exists fun Y : Scheme.{u} => Exists fun j : Quiver.Hom Y X =>
      IsClosedImmersion j /\ forall U : X.affineOpens,
        j.ker.ideal U = Module.annihilator _ (L U) /\
        Module.Flat R (HasQuotient.Quotient _ (j.ker.ideal U)) /\
        forall K : Ideal (X.presheaf.obj (Opposite.op U.val)),
          Module.reductionAnnihilator K (L U) ^ d U <= j.ker.ideal U + K /\
          j.ker.ideal U + K <= Module.reductionAnnihilator K (L U) /\
          forall P : Ideal (X.presheaf.obj (Opposite.op U.val)), P.IsPrime ->
            (j.ker.ideal U + K <= P <-> Module.reductionAnnihilator K (L U) <= P) := by
  refine Exists.elim (closed_support L d v gen loc)
    (fun Y hY => Exists.elim hY (fun j hj => ?_))
  refine Exists.intro Y (Exists.intro j (And.intro hj.1 ?_))
  intro U
  refine And.intro (hj.2 U).1 (And.intro ?_ ?_)
  next =>
    rw [(hj.2 U).1]
    exact Module.flat_on_support R (M := L U)
  next =>
    intro K
    have h := (hj.2 U).2 K
    refine And.intro h.1 (And.intro h.2 ?_)
    intro P prime
    refine Iff.intro ?_ (fun le => h.2.trans le)
    intro le x hx
    exact prime.mem_of_pow_mem (d U) (le (h.1 (Ideal.pow_mem_pow hx _)))

end AlgebraicGeometry.Scheme.IdealSheafData
end
