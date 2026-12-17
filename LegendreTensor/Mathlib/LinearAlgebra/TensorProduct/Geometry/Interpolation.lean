/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.BaseChange
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedProduct
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Extracting a total degree with one shared label

Local monomials at a common evaluation point recover the coefficient
of a specified degree by Lagrange interpolation. This is the extraction
step of the copying argument in Euclidean geometry in the asymptotic
spectrum of tensors, Proposition 5.2. The maps below allow arbitrary
local pullbacks of the old indices. The ground field may be finite for
the spectral bound, by descent with a nonzero auxiliary factor.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} [Fintype S] {F : Type w} [Field F]
    {X Y : S -> Type v} {J : Type v} [Fintype J]

variable [forall i, Fintype (X i)]

open Classical in
/-- Acting on the product with a shared label expands once per symbol,
    preserving the old tensor. Only readers of p see the varying column. -/
theorem actShared (T : Tensor F X) (p : S -> Prop) (z : J)
    (f : LocalMap F (fun i => Prod (X i) J) Y) (y : (i : S) -> Y i) :
    act f (tensor T (shared F p z)) y =
      Finset.univ.sum fun j => act (fun i b x => f i b (x, if p i then j else z)) T y := by
  have sh (k : (S -> J) -> F) :
      (Finset.univ.sum fun a => k a * shared F p z a) =
        Finset.univ.sum fun j => k (fun i => if p i then j else z) := by
    simp only [shared, pushDiagonal, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_ite]
  let K := fun (x : (i : S) -> X i) (a : S -> J) =>
    kernel f y (fun i => (x i, a i)) * T x
  unfold act
  calc
    _ = Finset.univ.sum (fun a : Prod ((i : S) -> X i) (S -> J) =>
          K a.1 a.2 * shared F p z a.2) := by
        refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S X (fun _ => J)) _ _ ?_
        intro q
        exact (mul_assoc _ _ _).symm
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [sh]
        rw [Finset.sum_comm]
        rfl

/-- Pulling back the old indices along local functions and multiplying
    by local scalars does not mix distinct old entries. -/
theorem actPull (T : Tensor F X) (b : forall i, Y i -> X i)
    (a : forall i, Y i -> F) (y : (i : S) -> Y i) :
    act (fun i t x => a i t * identity F X i (b i t) x) T y =
      (Finset.univ.prod fun i => a i (y i)) * T (fun i => b i (y i)) := by
  classical
  change (Finset.univ.sum fun x => (Finset.univ.prod fun i =>
    a i (y i) * identity F X i (b i (y i)) (x i)) * T x) = _
  simp only [Finset.prod_mul_distrib, mul_assoc, <- Finset.mul_sum]
  exact congrArg (fun t => (Finset.univ.prod fun i => a i (y i)) * t)
    (congrFun (actIdentity T) (fun i => b i (y i)))

omit [forall i, Fintype (X i)] in
/-- Lagrange weights extract one specified coefficient from every
    monomial of degree smaller than the number of distinct nodes. -/
theorem coefficient_weights (t : J -> F) (inj : Function.Injective t) (c : Nat) :
    Exists fun a : J -> F => forall n : Nat, n < Fintype.card J ->
      (Finset.univ.sum fun j => t j ^ n * a j) = if n = c then 1 else 0 := by
  classical
  refine Exists.intro (fun j => (Lagrange.basis Finset.univ t j).coeff c) ?_
  intro n hn
  have deg : (Polynomial.X ^ n : Polynomial F).degree <
      ((Finset.univ : Finset J).card : WithBot Nat) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ]
    exact WithBot.coe_lt_coe.mpr hn
  have r := congrArg (fun p : Polynomial F => p.coeff c)
    (Lagrange.eq_interpolate inj.injOn deg)
  simp only [Polynomial.coeff_X_pow, Lagrange.interpolate_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.eval_X_pow] at r
  simpa only [eq_comm (a := c) (b := n)] using r.symm

/-- Retain one total degree after locally pulling back the old symbols. -/
def extract (b : forall i, Y i -> X i) (d : forall i, Y i -> Nat) (c : Nat)
    (T : Tensor F X) : Tensor F Y :=
  fun y => if Finset.univ.sum (fun i => d i (y i)) = c then T (fun i => b i (y i)) else 0

/-- One common evaluation symbol suffices for all active sites. The
    coefficient weight is inserted once, at the reader o. The degree
    bound is required only above the old support. -/
theorem Restricts.extract (T : Tensor F X) (b : forall i, Y i -> X i)
    (d : forall i, Y i -> Nat) (c : Nat) (p : S -> Prop) (z : J)
    (o : S) (ho : p o) (quiet : forall i, Not (p i) -> forall y, d i y = 0)
    (bound : forall y : (i : S) -> Y i, Not (T (fun i => b i (y i)) = 0) ->
      Finset.univ.sum (fun i => d i (y i)) < Fintype.card J)
    (t : J -> F) (inj : Function.Injective t) :
    Restricts (TensorGeometry.extract b d c T) (tensor T (shared F p z)) := by
  classical
  let a := (coefficient_weights t inj c).choose
  let m : LocalMap F (fun i => Prod (X i) J) Y :=
    fun i y x => (t x.2 ^ d i y * (if i = o then a x.2 else 1)) * identity F X i (b i y) x.1
  refine Exists.intro m ?_
  funext y
  let n := Finset.univ.sum (fun i => d i (y i))
  let x := fun i => b i (y i)
  have column (j : J) :
      act (fun i y' q => m i y' (q, if p i then j else z)) T y =
        (t j ^ n * a j) * T x := by
    let l := fun (i : S) (r : Y i) =>
      t (if p i then j else z) ^ d i r * (if i = o then a (if p i then j else z) else 1)
    change act (fun i r q => l i r * identity F X i (b i r) q) T y = _
    rw [actPull T b l]
    have e (i : S) : l i (y i) = t j ^ d i (y i) * (if i = o then a j else 1) := by
      by_cases h : p i
      case pos => simp [l, h]
      case neg =>
        have ne : Not (i = o) := by intro hi; subst i; exact h ho
        simp [l, ne, quiet i h]
    simp only [e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  rw [actShared]
  simp only [column, <- Finset.sum_mul]
  change _ = if n = c then T x else 0
  by_cases h : T x = 0
  case pos => simp [h]
  case neg =>
    have k : (Finset.univ.sum fun j => t j ^ n * a j) = if n = c then 1 else 0 :=
      (coefficient_weights t inj c).choose_spec n (bound y h)
    rw [k]
    split <;> simp

variable [forall i, Fintype (Y i)]

namespace Classes

/-- With too few elements for interpolation in the ground field,
    one nonzero auxiliary tensor suffices on both sides. -/
theorem extract_catalyst (T : Tensor F X) (b : forall i, Y i -> X i)
    (d : forall i, Y i -> Nat) (c : Nat) (p : S -> Prop) (z : J)
    (o : S) (ho : p o) (quiet : forall i, Not (p i) -> forall y, d i y = 0)
    (bound : forall y : (i : S) -> Y i, Not (T (fun i => b i (y i)) = 0) ->
      Finset.univ.sum (fun i => d i (y i)) < Fintype.card J) :
    Exists fun m => And (1 <= m)
      (ofTensor (extract b d c T) * m <= ofTensor (tensor T (shared F p z)) * m) := by
  classical
  let : Nonempty S := Nonempty.intro o
  let E := FractionRing (Polynomial F)
  let a := algebraMap F E
  let : Infinite E := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) E)
  let t : J -> E := fun j => Infinite.natEmbedding E ((Fintype.equivFin J j).val)
  have ht : Function.Injective t :=
    (Infinite.natEmbedding E).injective.comp (Fin.val_injective.comp (Fintype.equivFin J).injective)
  have bnd (y : (i : S) -> Y i) (h : Not (a (T (fun i => b i (y i))) = 0)) :
      Finset.univ.sum (fun i => d i (y i)) < Fintype.card J :=
    bound y (fun e => h (by rw [e, map_zero]))
  have changeL : (fun y => a (extract b d c T y)) = extract b d c (fun x => a (T x)) := by
    funext y
    unfold extract
    split <;> simp
  have changeR : (fun x => a (tensor T (shared F p z) x)) =
      tensor (fun x => a (T x)) (shared E p z) := by
    funext x
    simp only [tensor, shared, pushDiagonal, map_mul, map_sum, apply_ite a, map_zero, map_one]
  apply baseChange_catalyst (E := E)
  rw [ofTensor, ofTensor, baseChange_ofRep, baseChange_ofRep, ofRep_le]
  change Restricts (fun y => a (extract b d c T y)) (fun x => a (tensor T (shared F p z) x))
  rw [changeL, changeR]
  exact Restricts.extract (fun x => a (T x)) b d c p z o ho quiet bnd t ht

/-- Any ordinary spectral point pays for the supplied shared symbol
    once, over every field. No extra factor counts the interpolation sum. -/
theorem extract_le (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (T : Tensor F X) (b : forall i, Y i -> X i) (d : forall i, Y i -> Nat)
    (c : Nat) (p : S -> Prop) (z : J) (o : S) (ho : p o)
    (quiet : forall i, Not (p i) -> forall y, d i y = 0)
    (bound : forall y : (i : S) -> Y i, Not (T (fun i => b i (y i)) = 0) ->
      Finset.univ.sum (fun i => d i (y i)) < Fintype.card J) :
    f (ofTensor (extract b d c T)) <= f (ofTensor T) * f (ofTensor (shared F p z)) := by
  have h := extract_catalyst T b d c p z o ho quiet bound
  have m := hf h.choose_spec.1
  have k := hf h.choose_spec.2
  rw [map_one] at m
  rw [map_mul, map_mul] at k
  rw [<- map_mul]
  unfold ofTensor
  rw [ofRep_mul]
  exact le_of_mul_le_mul_right k (zero_lt_one.trans_le m)

end Classes

end TensorGeometry

end
