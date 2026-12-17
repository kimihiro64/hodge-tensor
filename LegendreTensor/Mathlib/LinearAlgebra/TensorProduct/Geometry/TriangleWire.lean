/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/

import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Interpolation
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelGeometry

/-!
# Reading one label from a triangle of wires

A family of triples of wire symbols is sufficient if three local
labels that agree across the wires must be equal. Each reader pulls
back a pair of wire symbols and rejects invalid padding at other sites.
The cardinality comparison uses an arbitrary finite alphabet. The
three reader names may designate the same site.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} [Fintype S] {F : Type w} [Field F]
    {J K : Type v} [Fintype J] [Fintype K]

open Classical in
private def accept (F : Type w) [Field F] (p : Prop) : F := if p then 1 else 0

open Classical in
private theorem shared_check (F : Type w) [Field F] (p : S -> Prop) (o : S)
    (ho : p o) (e : J) (y : S -> J) :
    shared F p e y = accept F (forall s, y s = if p s then y o else e) := by
  rw [shared, pushDiagonal, accept]
  rw [Finset.sum_eq_single (y o) (fun j _ ne => by
    apply ite_eq_right
    intro h
    apply ne
    simpa only [ite_eq_left ho] using congrFun h o) (by simp)]
  split
  next h =>
    split
    next => rfl
    next no => exact False.elim (no fun s => (congrFun h s).symm)
  next no =>
    split
    next h => exact False.elim (no (funext fun s => (h s).symm))
    next => rfl

open Classical in
private theorem check_edge (F : Type w) [Field F] (x y : S) (e : J) (f : S -> J) :
    shared F (fun s => s = x \/ s = y) e
      (fun s => if s = x \/ s = y then f s else e) =
      accept F (f x = f y) := by
  rw [shared_check F _ x (Or.inl rfl)]
  apply congrArg (accept F)
  apply propext
  constructor
  case mp =>
    intro h
    simpa using (h y).symm
  case mpr =>
    intro h s
    by_cases hx : s = x
    next => subst s; simp
    next =>
      by_cases hy : s = y
      next => subst s; simp [h]
      next => simp [hx, hy]

omit [Fintype K] in
open Classical in
private theorem padding (F : Type w) [Field F] (p : S -> Prop) (e : K) (f : S -> K) :
    (Finset.univ.prod fun s => accept F (p s \/ f s = e)) =
      accept F (forall s, p s \/ f s = e) := by
  unfold accept
  split
  next h => exact Finset.prod_eq_one fun s _ => ite_eq_left (h s)
  next h =>
    have a := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a.choose) (ite_eq_right a.choose_spec)

open Classical in
private theorem joint (F : Type w) [Field F] (p q : Prop) :
    accept F p * accept F q = accept F (p /\ q) := by
  unfold accept
  by_cases h : p <;> simp [h]

open Classical in
/-- A local decoding criterion for three wires. At x the incident
    symbols are i,j, at y they are j,k, and at z they are k,i.
    The implication tests all three independent local labels. -/
theorem triangle_restriction (F : Type w) [Field F] (x y z : S)
    (e : J) (d : K) (i j k : K -> J)
    (sync : forall p q r, j p = j q -> k q = k r -> i r = i p -> p = q /\ q = r) :
    ofTensor (shared F (fun s => s = x \/ s = y \/ s = z) d) <=
      ofTensor (shared F (fun s => s = x \/ s = y) e) *
      ofTensor (shared F (fun s => s = y \/ s = z) e) *
      ofTensor (shared F (fun s => s = z \/ s = x) e) := by
  let R := fun s => s = x \/ s = y \/ s = z
  let b := fun (s : S) (u : K) =>
    ((if s = x \/ s = y then j u else e, if s = y \/ s = z then k u else e),
      if s = z \/ s = x then i u else e)
  let c := fun (s : S) (u : K) => accept F (R s \/ u = d)
  let U := shared F (fun s => s = x \/ s = y) e
  let V := shared F (fun s => s = y \/ s = z) e
  let W := shared F (fun s => s = z \/ s = x) e
  change Restricts (shared F R d) (tensor (tensor U V) W)
  refine Exists.intro (fun s u v => c s u *
    identity F (fun _ => Prod (Prod J J) J) s (b s u) v) ?_
  funext f
  rw [actPull _ b c, shared_check F R x (Or.inl rfl)]
  have a1 := check_edge F x y e (fun s => j (f s))
  have a2 := check_edge F y z e (fun s => k (f s))
  have a3 := check_edge F z x e (fun s => i (f s))
  change (Finset.univ.prod fun s => c s (f s)) *
    (U (fun s => (b s (f s)).1.1) * V (fun s => (b s (f s)).1.2) *
      W (fun s => (b s (f s)).2)) = _
  simp only [U, V, W, b, c]
  rw [padding F R d f, a1, a2, a3, joint, joint, joint]
  apply congrArg (accept F)
  apply propext
  constructor
  case mp =>
    intro h s
    have agree := sync _ _ _ h.2.1.1 h.2.1.2 h.2.2
    by_cases hs : R s
    case pos =>
      rw [ite_eq_left hs]
      rcases hs with u | u | u
      next => rw [u]
      next => rw [u, agree.1]
      next => rw [u, agree.1, agree.2]
    case neg => rw [ite_eq_right hs]; exact (h.1 s).resolve_left hs
  case mpr =>
    intro h
    have hy : f y = f x := (h y).trans (ite_eq_left (show R y from Or.inr (Or.inl rfl)))
    have hz : f z = f x := (h z).trans (ite_eq_left (show R z from Or.inr (Or.inr rfl)))
    refine And.intro ?_ (by rw [hy, hz]; exact And.intro (And.intro rfl rfl) rfl)
    intro s
    by_cases hs : R s
    next => exact Or.inl hs
    next => exact Or.inr ((h s).trans (ite_eq_right hs))

/-- The log size of a decodable label times its binary price is
    bounded by the three wire prices at the input alphabet size.
    Logs on both sides are natural. No alphabet size is divided out. -/
theorem triangle_wire_price (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) {a : Real} (ha : 0 <= a) (x y z : S)
    (e : J) (d : K) (i j k : K -> J)
    (sync : forall p q r, j p = j q -> k q = k r -> i r = i p -> p = q /\ q = r) :
    labelPrice f a (fun s => s = x \/ s = y \/ s = z) * Real.log (Fintype.card K) <=
      (wireDist f a x y + wireDist f a y z + wireDist f a z x) *
        Real.log (Fintype.card J) := by
  let P := fun s => s = x \/ s = y \/ s = z
  let A := fun s => s = x \/ s = y
  let B := fun s => s = y \/ s = z
  let C := fun s => s = z \/ s = x
  have hP : P x := Or.inl rfl
  have hA : A x := Or.inl rfl
  have hB : B y := Or.inl rfl
  have hC : C z := Or.inl rfl
  have pos (r : S -> Prop) (o : S) (ho : r o) :
      0 < (f (ofTensor (shared F r e)) : Real) := by
    have h := hf (one_le_shared F r o ho e)
    rw [map_one] at h
    exact zero_lt_one.trans_le (NNReal.one_le_coe.mpr h)
  have lower := hf (one_le_shared F P x hP d)
  rw [map_one] at lower
  have p := zero_lt_one.trans_le (NNReal.one_le_coe.mpr lower)
  have order := NNReal.coe_le_coe.mpr (hf (triangle_restriction F x y z e d i j k sync))
  rw [map_mul, map_mul, NNReal.coe_mul, NNReal.coe_mul] at order
  have log := Real.log_le_log p order
  rw [Real.log_mul (mul_pos (pos A x hA) (pos B y hB)).ne' (pos C z hC).ne',
    Real.log_mul (pos A x hA).ne' (pos B y hB).ne'] at log
  have h2 := Real.log_pos (show (1 : Real) < 2 from one_lt_two)
  have value : bitPrice f a (ofTensor (shared F P d)) <=
      bitPrice f a (ofTensor (shared F A e)) + bitPrice f a (ofTensor (shared F B e)) +
        bitPrice f a (ofTensor (shared F C e)) := by
    unfold bitPrice
    rw [<- mul_add, <- mul_add]
    exact mul_le_mul_of_nonneg_left log (div_nonneg ha h2.le)
  rw [bitPrice_shared f hf a P x hP, bitPrice_shared f hf a A x hA,
    bitPrice_shared f hf a B y hB, bitPrice_shared f hf a C z hC, <- add_mul, <- add_mul,
    <- mul_div_assoc, <- mul_div_assoc, div_le_div_iff_of_pos_right h2] at value
  exact value

end TensorGeometry.Classes

end
