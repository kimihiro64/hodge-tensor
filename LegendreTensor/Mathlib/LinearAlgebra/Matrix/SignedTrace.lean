/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TraceQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Replacement with alternating traces

The two traces need not vanish separately. A common multiplier preserves
their difference and makes a signed trace relation into an ordinary
trace relation in each representation. Apply this to whole words before
integrating either tangent.
-/

set_option autoImplicit false
noncomputable section

open Module
namespace Matrix

variable {K A n m : Type*} [Field K] [Ring A] [Algebra K A]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private theorem represent_right [Module.Finite K A] (t u : Dual K A) (Z : A)
    (ker : forall a, (forall b, t (a * Z * b) = 0) -> u a = 0) :
    Exists fun W : A => forall a, t (a * Z * W) = u a := by
  let L : LinearMap (RingHom.id K) A (Dual K A) :=
    { toFun := fun a => t.comp (LinearMap.mulLeft K (a * Z))
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro c
        change t ((a + b) * Z * c) = t (a * Z * c) + t (b * Z * c)
        rw [add_mul, add_mul, map_add]
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro b
        change t (HSMul.hSMul c a * Z * b) = HSMul.hSMul c (t (a * Z * b))
        rw [smul_mul_assoc, smul_mul_assoc, map_smul] }
  have mem : Membership.mem (LinearMap.range L.dualMap) u := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro a ha
    exact ker a (fun b => DFunLike.congr_fun (LinearMap.mem_ker.mp ha) b)
  refine Exists.elim mem (fun h hh => ?_)
  refine Exists.elim ((evalEquiv K A).surjective h) (fun W hw => ?_)
  rw [<- hw] at hh
  exact Exists.intro W (fun a => DFunLike.congr_fun hh a)

private theorem zero_both [CharZero K] (X : Matrix n n K) (Y : Matrix m m K)
    (k : Nat) (h : forall j : Nat, 0 < j -> trace (X ^ (k * j)) + trace (Y ^ (k * j)) = 0) :
    trace X = 0 /\ trace Y = 0 := by
  have nil : IsNilpotent (fromBlocks X 0 0 Y ^ k) := by
    apply isNilpotent_of_trace_pow_eq_zero
    intro j hj
    rw [<- pow_mul, fromBlocks_diagonal_pow, trace, Fintype.sum_sum_type]
    exact h j hj
  refine Exists.elim nil (fun j hj => ?_)
  rw [<- pow_mul, fromBlocks_diagonal_pow] at hj
  have xn : IsNilpotent X := by
    refine Exists.intro (k * j) (Matrix.ext (fun a b => ?_))
    exact congrArg (fun T : Matrix (Sum n m) (Sum n m) K => T (Sum.inl a) (Sum.inl b)) hj
  have yn : IsNilpotent Y := by
    refine Exists.intro (k * j) (Matrix.ext (fun a b => ?_))
    exact congrArg (fun T : Matrix (Sum n m) (Sum n m) K => T (Sum.inr a) (Sum.inr b)) hj
  exact And.intro (isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent xn))
    (isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent yn))

variable (f : AlgHom K A (Matrix n n K)) (g : AlgHom K A (Matrix m m K))

/-- Trace in a representation as a linear functional on its source. -/
def repTrace : Dual K A := (traceLinearMap n K K).comp f.toLinearMap

theorem repTrace_cycle (a b : A) : repTrace f (a * b) = repTrace f (b * a) := by
  change trace (f (a * b)) = trace (f (b * a))
  rw [map_mul, map_mul, trace_mul_comm]

private theorem total_radical [CharZero K] (a : A) (k : Nat)
    (h : forall b, (repTrace f + repTrace g) (a ^ k * b) = 0) :
    repTrace f a = 0 /\ repTrace g a = 0 := by
  change trace (f a) = 0 /\ trace (g a) = 0
  apply zero_both _ _ k
  intro j hj
  rw [<- map_pow f, <- map_pow g, pow_mul]
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ j => rw [pow_succ']; exact h _

/-- A common multiplier keeps the difference of traces on all elements.
It sends each element invisible to the signed pairing into the kernel
of both ordinary trace pairings. -/
theorem signed_trace_multiplier [CharZero K] [Module.Finite K A] :
    Exists fun P : A =>
      (forall a, (repTrace f - repTrace g) (P * a) = (repTrace f - repTrace g) a) /\
      (forall a, (forall b, (repTrace f - repTrace g) (a * b) = 0) ->
        repTrace f (P * a) = 0 /\ repTrace g (P * a) = 0) := by
  let t := repTrace f + repTrace g
  let u := repTrace f - repTrace g
  have tc (a b : A) : t (a * b) = t (b * a) :=
    by simp only [t, LinearMap.add_apply, repTrace_cycle f a b, repTrace_cycle g a b]
  have uc (a b : A) : u (a * b) = u (b * a) :=
    by simp only [u, LinearMap.sub_apply, repTrace_cycle f a b, repTrace_cycle g a b]
  have first : Exists fun Z : A => forall a, t (a * Z) = u a := by
    have ker (a : A) (h : forall b, t (a * 1 * b) = 0) : u a = 0 := by
      have e := total_radical f g a 1 (by simpa only [mul_one, pow_one] using h)
      exact sub_eq_zero.mpr (e.1.trans e.2.symm)
    simpa only [mul_one] using represent_right t u 1 ker
  refine Exists.elim first (fun Z hz => ?_)
  have ker (a : A) (h : forall b, u (a * Z * b) = 0) : u a = 0 := by
    have z (b : A) : t ((a * Z) ^ 2 * b) = 0 := by
      rw [sq, mul_assoc, tc (a * Z), <- mul_assoc (a * Z * b) a Z, hz, mul_assoc (a * Z)]
      exact h (b * a)
    have e := total_radical f g (a * Z) 2 z
    rw [<- hz]
    change repTrace f (a * Z) + repTrace g (a * Z) = 0
    rw [e.1, e.2, zero_add]
  refine Exists.elim (represent_right u u Z ker) (fun W hw => ?_)
  refine Exists.intro (Z * W) (And.intro ?_ ?_)
  next =>
    intro a
    change u (Z * W * a) = u a
    rw [uc, <- mul_assoc, hw]
  next =>
    intro a h
    apply total_radical f g _ 1
    intro b
    rw [pow_one]
    change t (Z * W * a * b) = 0
    rw [mul_assoc, mul_assoc, tc Z, hz, uc W, mul_assoc]
    exact h _

private theorem signed_word (u : Dual K A) (cyc : forall a b, u (a * b) = u (b * a))
    (P : A) (keep : forall a, u (P * a) = u a) {i : Type*} (L : i -> A)
    (w : List i) (T : A) :
    u ((w.map (fun a => P * L a)).prod * T) = u ((w.map L).prod * T) := by
  induction w generalizing T with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      mul_assoc, mul_assoc, keep, cyc, mul_assoc, ih, <- mul_assoc, cyc,
      <- mul_assoc]

private theorem middle_cancel (u : Dual K A) (cyc : forall a b, u (a * b) = u (b * a))
    (P : A) (keep : forall a, u (P * a) = u a) (a b c : A) :
    u ((a * (P * b)) * c) = u (a * b * c) := by
  rw [mul_assoc, cyc a, mul_assoc P, mul_assoc P, keep, cyc _ a, <- mul_assoc]

variable {B : Type*} [CommRing B] [Algebra K B] (x : AlgHom K B K)
open Algebra

private theorem integrate_visible [CharZero K] [FormallySmooth K B]
    (L : LinearMap (RingHom.id K) B A) (tan : IsPointTangent x L)
    (test : forall a b c, repTrace f ((L a * L b - L b * L a) * c) = 0) :
    Exists fun D : LinearMap (RingHom.id K) B (Matrix n n K) =>
      IsPointTangent x D /\ HasPointArc x D /\
      forall w : List B, trace (w.map D).prod = repTrace f (w.map L).prod := by
  let E := f.toLinearMap.comp L
  have tangent : IsPointTangent x E := by
    intro a b
    simp only [E, LinearMap.comp_apply, tan a b, map_add, map_smul]
  have prod (w : List B) : (w.map E).prod = f (w.map L).prod :=
    List.prod_map_hom w L f
  have short (a b : B) (w : List B) (_ : w.length < Fintype.card n ^ 2) :
      trace ((E a * E b - E b * E a) * (w.map E).prod) = 0 := by
    rw [prod]
    change trace ((f (L a) * f (L b) - f (L b) * f (L a)) * f (w.map L).prod) = 0
    rw [<- map_mul f, <- map_mul f, <- map_sub, <- map_mul f]
    exact test a b _
  refine Exists.elim ((exists_pointArc_preserving_traces_iff x E tangent).mpr short)
    (fun D h => ?_)
  refine Exists.intro D (And.intro h.1 (And.intro h.2.1 (fun w => ?_)))
  rw [h.2.2 w, prod]
  rfl

/-- Integrate both parities simultaneously while retaining only their
joint trace condition. No vanishing in either parity is assumed. -/
theorem integrate_signed [CharZero K] [Module.Finite K A] [FormallySmooth K B]
    (L : LinearMap (RingHom.id K) B A) (tan : IsPointTangent x L)
    (test : forall a b c, (repTrace f - repTrace g) ((L a * L b - L b * L a) * c) = 0) :
    Exists fun D : LinearMap (RingHom.id K) B (Matrix n n K) =>
    Exists fun E : LinearMap (RingHom.id K) B (Matrix m m K) =>
      IsPointTangent x D /\ IsPointTangent x E /\ HasPointArc x D /\ HasPointArc x E /\
      forall w : List B, trace (w.map D).prod - trace (w.map E).prod =
        (repTrace f - repTrace g) (w.map L).prod := by
  let u := repTrace f - repTrace g
  have cyc (a b : A) : u (a * b) = u (b * a) :=
    by simp only [u, LinearMap.sub_apply, repTrace_cycle f a b, repTrace_cycle g a b]
  refine Exists.elim (signed_trace_multiplier f g) (fun P hp => ?_)
  let H := (LinearMap.mulLeft K P).comp L
  have tangent : IsPointTangent x H := by
    intro a b
    simp only [H, LinearMap.comp_apply, tan a b, map_add, map_smul]
  have both (a b : B) (c : A) :
      repTrace f ((H a * H b - H b * H a) * c) = 0 /\
      repTrace g ((H a * H b - H b * H a) * c) = 0 := by
    change repTrace f ((P * L a * H b - P * L b * H a) * c) = 0 /\
      repTrace g ((P * L a * H b - P * L b * H a) * c) = 0
    rw [mul_assoc P, mul_assoc P (L b), <- mul_sub, mul_assoc P]
    apply hp.2
    intro d
    change u ((L a * (P * L b) - L b * (P * L a)) * c * d) = 0
    rw [mul_assoc, sub_mul, map_sub, middle_cancel u cyc P hp.1, middle_cancel u cyc P hp.1,
      <- map_sub, <- sub_mul]
    exact test a b _
  refine Exists.elim (integrate_visible f x H tangent (fun a b c => (both a b c).1))
    (fun D hd => ?_)
  refine Exists.elim (integrate_visible g x H tangent (fun a b c => (both a b c).2))
    (fun E he => ?_)
  refine Exists.intro D (Exists.intro E (And.intro hd.1 (And.intro he.1
    (And.intro hd.2.1 (And.intro he.2.1 (fun w => ?_))))))
  rw [hd.2.2 w, he.2.2 w]
  have eq := signed_word u cyc P hp.1 L w 1
  rw [mul_one, mul_one] at eq
  exact eq

private theorem linear_word_zero {i : Type*} (L : i -> A) (u : Dual K A)
    (test : forall w : List i, u (w.map L).prod = 0)
    (a : A) (ha : Membership.mem (Algebra.adjoin K (Set.range L)) a) : u a = 0 := by
  change Membership.mem (Algebra.adjoin K (Set.range L)).toSubmodule a at ha
  rw [Algebra.adjoin_eq_span] at ha
  refine Submodule.span_induction (p := fun t _ => u t = 0) ?_ (map_zero u) ?_ ?_ ha
  next =>
    intro t ht
    have words (b : A) (hb : Membership.mem (Submonoid.closure (Set.range L)) b) :
        Exists fun w : List i => (w.map L).prod = b := by
      refine Submonoid.closure_induction
        (motive := fun z _ => Exists fun w : List i => (w.map L).prod = z) ?_ ?_ ?_ hb
      next =>
        intro z hz
        exact Exists.elim hz (fun j hj => Exists.intro [j] (by simp [hj]))
      next => exact Exists.intro [] rfl
      next =>
        intro v w _ _ hv hw
        refine Exists.elim hv (fun l hl => Exists.elim hw (fun r hr => ?_))
        exact Exists.intro (l ++ r) (by rw [List.map_append, List.prod_append, hl, hr])
    exact Exists.elim (words t ht) (fun w hw => by rw [<- hw]; exact test w)
  next =>
    intro a b _ _ ea eb
    rw [map_add, ea, eb, add_zero]
  next =>
    intro c a _ e
    rw [map_smul, e, smul_zero]

/-- Simultaneous word length bound for two traces. The two words use the
same input list. No vanishing is required of an individual trace. -/
theorem trace_words_match {i : Type*} (d : i -> Matrix n n K) (e : i -> Matrix m m K)
    (X : Matrix n n K) (Y : Matrix m m K)
    (h : forall w : List i, w.length < (Fintype.card n + Fintype.card m) ^ 2 ->
      trace (X * (w.map d).prod) = trace (Y * (w.map e).prod))
    (w : List i) : trace (X * (w.map d).prod) = trace (Y * (w.map e).prod) := by
  let M (a : i) := fromBlocks (d a) 0 0 (e a)
  let T := fromBlocks X 0 0 (-Y)
  have prod (v : List i) :
      (v.map M).prod = fromBlocks (v.map d).prod 0 0 (v.map e).prod := by
    induction v with
    | nil => exact fromBlocks_one.symm
    | cons a v ih =>
      simp only [List.map_cons, List.prod_cons, ih, M, fromBlocks_multiply,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have reading (v : List i) : trace (T * (v.map M).prod) =
      trace (X * (v.map d).prod) - trace (Y * (v.map e).prod) := by
    rw [prod]
    simp only [T, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [neg_mul, trace, Fintype.sum_sum_type]
    change trace (X * (v.map d).prod) + trace (-(Y * (v.map e).prod)) = _
    rw [trace_neg, sub_eq_add_neg]
  have short (v : List i) (hv : v.length < Fintype.card (Sum n m) ^ 2) :
      trace (T * (v.map M).prod) = 0 := by
    rw [Fintype.card_sum] at hv
    rw [reading, h v hv, sub_self]
  exact sub_eq_zero.mp ((reading w).symm.trans (trace_mul_word_eq_zero M T short w))

/-- An exact joint trace criterion. A replacement keeps every alternating
word trace on the same pair of spaces. Each new tangent has
a compatible formal lift. -/
theorem signed_pointArc_iff [CharZero K] [FormallySmooth K B]
    (D : LinearMap (RingHom.id K) B (Matrix n n K))
    (E : LinearMap (RingHom.id K) B (Matrix m m K))
    (hd : IsPointTangent x D) (he : IsPointTangent x E) :
    (Exists fun U : LinearMap (RingHom.id K) B (Matrix n n K) =>
    Exists fun V : LinearMap (RingHom.id K) B (Matrix m m K) =>
      IsPointTangent x U /\ IsPointTangent x V /\ HasPointArc x U /\ HasPointArc x V /\
      forall w : List B, trace (w.map U).prod - trace (w.map V).prod =
        trace (w.map D).prod - trace (w.map E).prod) <->
    forall a b : B, forall w : List B, w.length < (Fintype.card n + Fintype.card m) ^ 2 ->
      trace ((D a * D b - D b * D a) * (w.map D).prod) =
      trace ((E a * E b - E b * E a) * (w.map E).prod) := by
  refine Iff.intro (fun sol => ?_) (fun test => ?_)
  next =>
    refine Exists.elim sol (fun U h => Exists.elim h (fun V h a b w _ => ?_))
    have p := h.2.2.2.2 (a :: b :: w)
    have q := h.2.2.2.2 (b :: a :: w)
    have u := (hasPointArc_iff x U h.1).mp h.2.2.1 a b
    have v := (hasPointArc_iff x V h.2.1).mp h.2.2.2.1 a b
    simp only [List.map_cons, List.prod_cons, <- Matrix.mul_assoc] at p q
    rw [u.eq, v.eq] at p
    rw [sub_mul, sub_mul, trace_sub, trace_sub]
    have swap (r s t z : K) (e : r - s = t - z) : r - t = s - z := by
      calc
        r - t = (r - s) - (t - z) + (s - z) := by abel
        _ = s - z := by rw [e, sub_self, zero_add]
    exact swap _ _ _ _ (p.symm.trans q)
  next =>
    let H := D.prod E
    let S := Algebra.adjoin K (Set.range H)
    let L : LinearMap (RingHom.id K) B S :=
      { toFun := fun a => Subtype.mk (H a) (Algebra.subset_adjoin (Set.mem_range_self a))
        map_add' := fun a b => Subtype.ext (map_add H a b)
        map_smul' := fun c a => Subtype.ext (map_smul H c a) }
    have tangent : IsPointTangent x L := by
      intro a b
      exact Subtype.ext (Prod.ext (hd a b) (he a b))
    let p := AlgHom.fst K (Matrix n n K) (Matrix m m K)
    let q := AlgHom.snd K (Matrix n n K) (Matrix m m K)
    let f := p.comp S.val
    let g := q.comp S.val
    have joint (a b : B) (c : S) :
        (repTrace f - repTrace g) ((L a * L b - L b * L a) * c) = 0 := by
      let T := H a * H b - H b * H a
      let u := (repTrace p - repTrace q).comp (LinearMap.mulLeft K T)
      have e (w : List B) : u (w.map H).prod = 0 := by
        change trace (p (T * (w.map H).prod)) - trace (q (T * (w.map H).prod)) = 0
        rw [map_mul p, map_mul q, <- List.prod_map_hom w H p, <- List.prod_map_hom w H q]
        exact sub_eq_zero.mpr (trace_words_match D E _ _ (test a b) w)
      exact linear_word_zero H u e (S.val c) c.property
    refine Exists.elim (integrate_signed f g x L tangent joint)
      (fun U h => Exists.elim h (fun V h => ?_))
    refine Exists.intro U (Exists.intro V (And.intro h.1 (And.intro h.2.1
      (And.intro h.2.2.1 (And.intro h.2.2.2.1 (fun w => ?_))))))
    rw [h.2.2.2.2]
    change trace (f (w.map L).prod) - trace (g (w.map L).prod) = _
    rw [<- List.prod_map_hom w L f, <- List.prod_map_hom w L g]
    rfl

end Matrix
end
