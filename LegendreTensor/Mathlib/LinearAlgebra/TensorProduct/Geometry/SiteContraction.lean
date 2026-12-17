/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GeodesicExtension

/-!
# Joint contraction at a new site

The old sites are the image of some, and none is the new site. A local
restriction with an old output uses just one covector at the new site.
That covector sees the entire local alphabet. It can be pulled through
a product with any old tensor, without assuming any factorization.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {I : Type u} {F : Type w} [Field F]
    {X Y : Option I -> Type (max v u)} {A : I -> Type (max v u)}

/-- Contract the full alphabet of the new site by one arbitrary row. -/
def siteContract [Fintype (X none)] (T : Tensor F X) (c : X none -> F) :
    Tensor F (fun i => X (some i)) :=
  fun a => Finset.univ.sum fun j =>
    c j * T ((Equiv.piOptionEquivProd :
      Equiv ((i : Option I) -> X i) (Prod (X none) ((i : I) -> X (some i)))).symm (j,a))

variable [Fintype I] [forall i, Fintype (X i)] [forall i, Fintype (A i)]

/-- Fixing the output symbol at the new site selects the row to contract
    before applying the remaining local matrices. -/
theorem act_siteContract (g : LocalMap F X Y) (T : Tensor F X) (y : (i : Option I) -> Y i) :
    act g T y =
      act (fun i => g (some i)) (siteContract T (g none (y none))) (fun i => y (some i)) := by
  classical
  let : DecidableEq (Option I) := fun i j => Classical.propDecidable (i = j)
  let e : Equiv ((i : Option I) -> X i) (Prod (X none) ((i : I) -> X (some i))) :=
    Equiv.piOptionEquivProd
  unfold act
  rw [<- Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [siteContract, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [kernel, Fintype.prod_option]
  change g none (y none) j * kernel (fun i => g (some i)) (fun i => y (some i)) a *
      T (e.symm (j,a)) =
    kernel (fun i => g (some i)) (fun i => y (some i)) a * (g none (y none) j * T (e.symm (j,a)))
  ac_rfl

private def unpack (A : I -> Type (max v u)) (i : I) :
    Equiv (Bundle A some (some i)) (A i) where
  toFun b := b (Subtype.mk i rfl)
  invFun a j := Eq.mpr (congrArg A (Option.some.inj j.property)) a
  left_inv b := by
    funext j
    cases j with
    | mk k h =>
      have e := Option.some.inj h
      subst k
      rfl
  right_inv _ := rfl

open Classical in
/-- Every joint contraction is recoverable with a singleton leg at the new site. -/
theorem siteContract_le (T : Tensor F X) (c : X none -> F) :
    regroup some (ofTensor (siteContract T c)) <= ofTensor T := by
  let B := fun i => X (some i)
  let g : LocalMap F X (Bundle B some) := fun s =>
    match s with
    | none => fun _ => c
    | some i => fun y => identity F B i (unpack B i y)
  change Restricts (placed (siteContract T c) some) T
  refine Exists.intro g ?_
  funext y
  rw [act_siteContract]
  change act (identity F B) (siteContract T c) ((bundleEquiv B some).symm y) = _
  exact congrFun (actIdentity (siteContract T c)) ((bundleEquiv B some).symm y)

open Classical in
/-- All recoverable old tensors are restrictions of single contractions. -/
theorem regroup_le_iff_contract (a : Classes.{u, max v u, w} I F) (T : Tensor F X) :
    regroup some a <= ofTensor T <->
      Exists fun c : X none -> F => a <= ofTensor (siteContract T c) := by
  constructor
  case mp =>
    refine induction a ?_
    intro P h
    change Restricts (placed P.coeff some) T at h
    let g := h.choose
    let z : Bundle P.alphabet some none := fun j => False.elim (by cases j.property)
    let c := g none z
    let l : LocalMap F (fun i => X (some i)) P.alphabet :=
      fun i y => g (some i) ((unpack P.alphabet i).symm y)
    refine Exists.intro c ?_
    change Restricts P.coeff (siteContract T c)
    refine Exists.intro l ?_
    funext y
    let b : (s : Option I) -> Bundle P.alphabet some s := fun s =>
      match s with
      | none => z
      | some i => (unpack P.alphabet i).symm (y i)
    have e := congrFun h.choose_spec b
    rw [act_siteContract] at e
    exact e
  case mpr =>
    intro h
    exact (regroup_mono some h.choose_spec).trans (siteContract_le T h.choose)

open Classical in
/-- In a product with a placed old tensor the latter has just one
    coordinate at the new site. The entire other leg stays joint. -/
theorem siteContract_mul (B : Tensor F A) (T : Tensor F X)
    (c : Prod (Bundle A some none) (X none) -> F) :
    Exists fun d : X none -> F =>
      ofTensor (siteContract (tensor (placed B some) T) c) =
        ofTensor B * ofTensor (siteContract T d) := by
  let z : Bundle A some none := fun j => False.elim (by cases j.property)
  let : Unique (Bundle A some none) :=
    { default := z, uniq := fun b => funext fun j => False.elim (by cases j.property) }
  let d := fun j => c (z,j)
  let L : Presentation.{u, max v u, w} I F :=
    { alphabet := _, coeff := siteContract (tensor (placed B some) T) c }
  let R : Presentation.{u, max v u, w} I F :=
    { alphabet := _, coeff := tensor B (siteContract T d) }
  let e := fun i => Equiv.prodCongr (unpack A i) (Equiv.refl (X (some i)))
  refine Exists.intro d (ofEquiv (A := L) (B := R) e ?_)
  intro x
  change siteContract (tensor (placed B some) T) c x =
    tensor B (siteContract T d) (fun i => e i (x i))
  rw [siteContract, Fintype.sum_prod_type, Fintype.sum_unique]
  conv_rhs => rw [tensor, siteContract, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensor, mul_left_comm]
  apply congrArg (fun u => B (fun s => (e s (x s)).1) * (d j * T u))
  funext s
  cases s <;> rfl

private theorem regroup_tensor_eq {K : Type u} [Fintype K] (x : I -> K)
    (T : Tensor F A) [t : forall k, Fintype (Bundle A x k)] :
    regroup x (ofTensor T) = ofTensor (placed T x) := by
  classical
  have all (s t : forall k, Fintype (Bundle A x k)) :
      @ofTensor K F (Bundle A x) _ _ s (placed T x) =
        @ofTensor K F (Bundle A x) _ _ t (placed T x) :=
    congrArg (fun i => @ofTensor K F (Bundle A x) _ _ i (placed T x)) (Subsingleton.elim s t)
  let old : forall k, Fintype (Bundle A x k) := by
    clear t
    exact fun k => inferInstance
  exact all old t

/-- A restriction from an old factor times a new resource uses one
    recoverable old tensor from the resource itself. This works even
    for a zero old factor and without cancellation in the semiring. -/
theorem factor_recovery {a b : Classes.{u, max v u, w} I F}
    {U : Classes.{u, max v u, w} (Option I) F}
    (h : regroup some a <= regroup some b * U) :
    Exists fun t => And (regroup some t <= U) (a <= b*t) := by
  classical
  revert h
  refine induction b ?_
  intro B
  refine induction U ?_
  intro P le
  change regroup some a <= regroup some (ofTensor B.coeff) * ofTensor P.coeff at le
  rw [regroup_tensor_eq] at le
  have r := (regroup_le_iff_contract a (tensor (placed B.coeff some) P.coeff)).mp le
  have u := siteContract_mul B.coeff P.coeff r.choose
  exact Exists.intro _ (And.intro (siteContract_le P.coeff u.choose)
    (r.choose_spec.trans u.choose_spec.le))

variable {f : RingHom (Classes.{u, max v u, w} I F) NNReal}
  {B U : Classes.{u, max v u, w} (Option I) F} {b c : Real}

/-- A recoverable-value bound survives multiplication by any old
    tensor at its exact price, including a tensor of value zero. -/
theorem RecoveryBound.mul_old (hf : Monotone f) (h : RecoveryBound some f B b)
    (a : Classes.{u, max v u, w} I F) :
    RecoveryBound some f (regroup some a * B) ((f a : Real) * b) := by
  intro d le
  have r := factor_recovery le
  have q := NNReal.coe_le_coe.mpr (hf r.choose_spec.2)
  rw [map_mul, NNReal.coe_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_left (h _ r.choose_spec.1) (f a).2)

variable [Nonempty I]

private theorem freePrices (hf : Monotone f) :
    And (RecoveryBound some f 0 0) (RecoveryBound some f 1 1) := by
  let i := Classical.arbitrary I
  have e := exists_geodesic_extension f hf i i 0 le_rfl zero_le_one
  have h := e.choose_spec
  constructor
  case left =>
    intro a l
    have g := h.1 l
    rw [h.2.1, map_zero] at g
    simpa only [NNReal.coe_zero] using NNReal.coe_le_coe.mpr g
  case right =>
    intro a l
    have g := h.1 l
    rw [h.2.1, map_one] at g
    simpa only [NNReal.coe_one] using NNReal.coe_le_coe.mpr g

private theorem copies (hf : Monotone f) (h : RecoveryBound some f B b) (n : Nat) :
    RecoveryBound some f (n * B) (n * b) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact (freePrices hf).1
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact RecoveryBound.add hf ih h

private theorem carryWord (hf : Monotone f) {D : Classes.{u, max v u, w} (Option I) F}
    {s : Real} (w : ExactWord (Sum.elim (regroup some) (fun _ : Unit => U))
      (Sum.elim (fun a => (f a : Real)) (fun _ => c)) (fun _ => True) D s)
    (h : forall k : Nat, RecoveryBound some f (B * U^k) (b * c^k)) :
    forall k : Nat, RecoveryBound some f (D * B * U^k) (s * b * c^k) := by
  induction w generalizing B b with
  | nat n =>
    intro k
    rw [mul_assoc, mul_assoc]
    exact copies hf (h k) n
  | input j _ =>
    intro k
    cases j with
    | inl a =>
      rw [mul_assoc, mul_assoc]
      exact RecoveryBound.mul_old hf (h k) a
    | inr j =>
      change RecoveryBound some f (U * B * U^k) (c * b * c^k)
      rw [mul_comm U, mul_comm c, mul_assoc B, mul_assoc b, <- pow_succ', <- pow_succ']
      exact h (k+1)
  | mul _ _ l r =>
    intro k
    rw [mul_assoc _ _ B, mul_assoc _ _ b]
    exact l (r h) k

/-- Sharp single-resource criterion. A cap is attainable with every
    old value fixed exactly when all positive powers pay for every old
    tensor recovered from that power. No old auxiliary factors remain. -/
theorem exists_resource_cap_iff (f : RingHom (Classes.{u, max v u, w} I F) NNReal)
    (hf : Monotone f) (U : Classes.{u, max v u, w} (Option I) F)
    (c : Real) (hc : 0 <= c) :
    (Exists fun g : RingHom (Classes.{u, max v u, w} (Option I) F) NNReal =>
      And (Monotone g) (And (forall a, g (regroup some a) = f a) ((g U : Real) <= c))) <->
    forall k : Nat, 0 < k -> RecoveryBound some f (U^k) (c^k) := by
  constructor
  case mp =>
    intro h k hk a l
    have e := NNReal.coe_le_coe.mpr (h.choose_spec.1 l)
    rw [h.choose_spec.2.1, map_pow, NNReal.coe_pow] at e
    apply e.trans
    clear e l hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih h.choose_spec.2.2 (h.choose U).2 (pow_nonneg hc k)
  case mpr =>
    intro h
    let X := fun _ : Unit => U
    let p := fun _ : Unit => c
    have test : ExtensionTest some f X p := by
      intro d s w
      have base (k : Nat) :
          RecoveryBound some f (1 * U^k) (1 * c^k) := by
        rw [one_mul, one_mul]
        cases k with
        | zero => rw [pow_zero, pow_zero]; exact (freePrices hf).2
        | succ k => exact h _ (Nat.succ_pos k)
      have l := carryWord (U := U) (c := c) hf w base 0
      simpa only [pow_zero, mul_one] using l
    have e := (exists_extension_iff some f hf X p (fun _ => hc)).mpr test
    exact Exists.intro e.choose (And.intro e.choose_spec.1
      (And.intro e.choose_spec.2.1 (e.choose_spec.2.2 ())))

end TensorGeometry.Classes

end
