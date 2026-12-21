/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.FormalArc
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TraceWords
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Replacement of a tangent while retaining every word trace

The trace pairing may have a kernel on the generated algebra.
Realize its quotient on the original space by removing off-diagonal
blocks. Apply the construction to integrate the resulting tangent.
-/

set_option autoImplicit false

open Module
noncomputable section
namespace Matrix
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private theorem min_sandwich [CharZero K] (S : Subalgebra K (Matrix n n K))
    (X : S) (ne : Not (X = 0)) (rad : forall A : S, trace (S.val (X * A)) = 0) :
    Exists fun Y : S => Not (Y = 0) /\ forall A : S, Y * A * Y = 0 := by
  classical
  let dim (T : S) := finrank K (LinearMap.range (LinearMap.mulLeft K T))
  let prop (m : Nat) := Exists fun T : S => Not (T = 0) /\
    (forall A : S, trace (S.val (T * A)) = 0) /\ dim T = m
  have some : Exists prop := Exists.intro (dim X) (Exists.intro X
    (And.intro ne (And.intro rad rfl)))
  refine Exists.elim (Nat.find_spec some) (fun Y hy => ?_)
  refine Exists.intro Y (And.intro hy.1 (fun A => ?_))
  by_contra hn
  have le : dim Y <= dim (Y * A * Y) := by
    rw [hy.2.2]
    apply Nat.find_min' some
    refine Exists.intro (Y * A * Y) (And.intro hn (And.intro ?_ rfl))
    intro B
    rw [mul_assoc Y A Y, mul_assoc]
    exact hy.2.1 _
  have same : LinearMap.range (LinearMap.mulLeft K (Y * A * Y)) =
      LinearMap.range (LinearMap.mulLeft K Y) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ le
    intro t ht
    refine Exists.elim ht (fun B hb => ?_)
    refine Exists.intro (A * (Y * B)) ?_
    rw [<- hb, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_assoc, mul_assoc]
  have mem : Membership.mem (LinearMap.range (LinearMap.mulLeft K (Y * A * Y))) Y := by
    rw [same]
    exact Exists.intro 1 (mul_one Y)
  refine Exists.elim mem (fun B hb => ?_)
  change Y * A * Y * B = Y at hb
  have nil : IsNilpotent (S.val (Y * A)) := by
    apply isNilpotent_of_trace_pow_eq_zero
    intro j hj
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ hj)
    | succ m =>
      rw [<- map_pow, pow_succ', mul_assoc]
      exact hy.2.1 _
  have fix (j : Nat) : (Y * A)^j * Y * B^j = Y := by
    induction j with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ j ih =>
      rw [pow_succ, pow_succ' B, mul_assoc _ (Y * A), mul_assoc, <- mul_assoc _ B,
        hb, <- mul_assoc, ih]
  refine Exists.elim nil (fun j hj => ?_)
  have zero : (Y * A)^j = 0 := by
    apply Subtype.ext
    change S.val ((Y * A)^j) = 0
    rw [map_pow, hj]
  apply hy.1
  rw [<- fix j, zero, zero_mul, zero_mul]

private theorem sandwich_projection (S : Subalgebra K (Matrix n n K))
    (Y : S) (h : forall A : S, Y * A * Y = 0) :
    Exists fun P : Matrix n n K => P * P = P /\
      (forall A : S, P * (S.val A * P) = S.val A * P) /\
      S.val Y * P = 0 /\ P * S.val Y = S.val Y := by
  let rep := toLinAlgEquiv' (R := K) (n := n)
  let act := rep.toAlgHom.comp S.val
  let W : Submodule K (n -> K) :=
    { carrier := {v | forall A : S, act Y (act A v) = 0}
      zero_mem' := fun A => by rw [map_zero, map_zero]
      add_mem' := fun {v w} hv hw A => by rw [map_add, map_add, hv A, hw A, zero_add]
      smul_mem' := fun c v hv A => by rw [map_smul, map_smul, hv A, smul_zero] }
  have stable (A : S) (v : n -> K) (hv : Membership.mem W v) :
      Membership.mem W (act A v) := by
    intro B
    have e := hv (B * A)
    rw [map_mul, Module.End.mul_apply] at e
    exact e
  have im (v : n -> K) : Membership.mem W (act Y v) := by
    intro A
    rw [<- Module.End.mul_apply, <- Module.End.mul_apply, <- map_mul, <- map_mul,
      h, map_zero, LinearMap.zero_apply]
  refine Exists.elim W.exists_isCompl (fun V hv => ?_)
  let P := W.projection V hv
  have pin (v : n -> K) : Membership.mem W (P v) := Submodule.projection_apply_mem hv v
  have fixed (v : n -> K) (h : Membership.mem W v) : P v = v :=
    Submodule.projection_apply_left hv (Subtype.mk v h)
  refine Exists.intro (rep.symm P) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  next =>
    apply rep.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact LinearMap.ext (fun v => fixed _ (pin v))
  next =>
    intro A
    apply rep.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact LinearMap.ext (fun v => fixed _ (stable A _ (pin v)))
  next =>
    apply rep.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, map_zero]
    apply LinearMap.ext
    intro v
    have e := pin v 1
    rw [map_one, Module.End.one_apply] at e
    exact e
  next =>
    apply rep.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact LinearMap.ext (fun v => fixed _ (im v))

private theorem drop_block (S : Subalgebra K (Matrix n n K)) (P : Matrix n n K)
    (idem : P * P = P) (stable : forall A : S, P * (S.val A * P) = S.val A * P) :
    Exists fun f : AlgHom K S (Matrix n n K) => (forall A, trace (f A) = trace (S.val A)) /\
      forall Y : S, S.val Y * P = 0 -> P * S.val Y = S.val Y -> f Y = 0 := by
  let Q := 1 - P
  have pq : P * Q = 0 := by rw [show Q = 1 - P from rfl, mul_sub, mul_one, idem, sub_self]
  have vanish (A : S) : Q * (S.val A * P) = 0 := by
    rw [show Q = 1 - P from rfl, sub_mul, one_mul, stable, sub_self]
  have shorten (A : S) : Q * S.val A * Q = Q * S.val A := by
    change Q * S.val A * (1 - P) = _
    rw [mul_sub, mul_one, Matrix.mul_assoc, vanish, sub_zero]
  let f : AlgHom K S (Matrix n n K) :=
    { toFun := fun A => S.val A * P + Q * S.val A
      map_one' := by rw [map_one, one_mul, mul_one]; dsimp [Q]; abel
      map_zero' := by rw [map_zero, zero_mul, mul_zero, zero_add]
      map_add' := by
        intro A B
        rw [map_add, add_mul, mul_add]
        abel
      map_mul' := by
        intro A B
        have e : Q * S.val A * (S.val B * P) = 0 := by
          rw [Matrix.mul_assoc, <- Matrix.mul_assoc (S.val A), <- map_mul]
          exact vanish (A * B)
        rw [map_mul, add_mul, mul_add, mul_add, e, zero_add,
          Matrix.mul_assoc (S.val A) P, stable, <- Matrix.mul_assoc (S.val A),
          Matrix.mul_assoc (S.val A) P, <- Matrix.mul_assoc P, pq, zero_mul, mul_zero,
          add_zero, <- Matrix.mul_assoc (Q * S.val A) Q, shorten, Matrix.mul_assoc Q]
      commutes' := by
        intro c
        rw [S.val.commutes, <- Algebra.commutes c Q, <- mul_add]
        change _ * (P + (1 - P)) = _
        rw [show P + (1 - P) = 1 by abel, mul_one] }
  refine Exists.intro f (And.intro ?_ ?_)
  next =>
    intro A
    change trace (S.val A * P + (1 - P) * S.val A) = _
    rw [trace_add, sub_mul, one_mul, trace_sub, trace_mul_comm (S.val A)]
    abel
  next =>
    intro Y h1 h2
    change S.val Y * P + (1 - P) * S.val Y = 0
    rw [h1, sub_mul, one_mul, h2, sub_self, zero_add]

/-- Represent the quotient by the radical of the trace pairing on the
same space. All traces are retained. The dimension being minimized is
the dimension of the image algebra. -/
theorem exists_trace_quotient [CharZero K] (S : Subalgebra K (Matrix n n K)) :
    Exists fun f : AlgHom K S (Matrix n n K) => (forall A, trace (f A) = trace (S.val A)) /\
      forall A : S, f A = 0 <-> forall B : S, trace (S.val (A * B)) = 0 := by
  classical
  let dim (f : AlgHom K S (Matrix n n K)) := finrank K (LinearMap.range f.toLinearMap)
  let prop (m : Nat) := Exists fun f : AlgHom K S (Matrix n n K) =>
    (forall A, trace (f A) = trace (S.val A)) /\ dim f = m
  have some : Exists prop :=
    Exists.intro (dim S.val) (Exists.intro S.val (And.intro (fun _ => rfl) rfl))
  refine Exists.elim (Nat.find_spec some) (fun f hf =>
    Exists.intro f (And.intro hf.1 (fun A => ?_)))
  refine Iff.intro (fun z B => ?_) (fun rad => ?_)
  next => rw [<- hf.1, map_mul, z, zero_mul, trace_zero]
  by_contra nonzero
  let X := f.rangeRestrict A
  have ne : Not (X = 0) := fun e => nonzero (congrArg f.range.val e)
  have vanish : forall B : f.range, trace (f.range.val (X * B)) = 0 := by
    intro B
    refine Exists.elim (f.rangeRestrict_surjective B) (fun C hc => ?_)
    rw [<- hc]
    change trace (f A * f C) = 0
    rw [<- map_mul, hf.1, rad]
  refine Exists.elim (min_sandwich f.range X ne vanish) (fun Y hy => ?_)
  refine Exists.elim (sandwich_projection f.range Y hy.2) (fun P hp => ?_)
  refine Exists.elim (drop_block f.range P hp.1 hp.2.1) (fun g hg => ?_)
  let k := g.comp f.rangeRestrict
  have le : dim f <= dim k := by
    rw [hf.2]
    apply Nat.find_min' some
    refine Exists.intro k (And.intro (fun T => ?_) rfl)
    rw [show k T = g (f.rangeRestrict T) from rfl, hg.1]
    exact hf.1 T
  have ker : LinearMap.ker f.toLinearMap <= LinearMap.ker k.toLinearMap := by
    intro T hT
    have z : f.rangeRestrict T = 0 := Subtype.ext (LinearMap.mem_ker.mp hT)
    apply LinearMap.mem_ker.mpr
    change g (f.rangeRestrict T) = 0
    rw [z, map_zero]
  have same : LinearMap.ker f.toLinearMap = LinearMap.ker k.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le ker
    have d1 := f.toLinearMap.finrank_range_add_finrank_ker
    have d2 := k.toLinearMap.finrank_range_add_finrank_ker
    unfold dim at le
    omega
  refine Exists.elim (f.rangeRestrict_surjective Y) (fun Z hz => ?_)
  have z : Membership.mem (LinearMap.ker k.toLinearMap) Z := by
    apply LinearMap.mem_ker.mpr
    change g (f.rangeRestrict Z) = 0
    rw [hz]
    exact hg.2 Y hp.2.2.1 hp.2.2.2
  rw [<- same] at z
  apply hy.1
  rw [<- hz]
  exact Subtype.ext (LinearMap.mem_ker.mp z)

/-- A short trace test extends to multiplication by any element of the
generated algebra. -/
theorem trace_mul_adjoin_zero {i : Type*} (f : i -> Matrix n n K)
    (D : Matrix n n K)
    (h : forall w : List i, w.length < Fintype.card n ^ 2 ->
      trace (D * (w.map f).prod) = 0)
    (M : Matrix n n K) (mem : Membership.mem (Algebra.adjoin K (Set.range f)) M) :
    trace (D * M) = 0 := by
  change Membership.mem (Algebra.adjoin K (Set.range f)).toSubmodule M at mem
  rw [Algebra.adjoin_eq_span] at mem
  refine Submodule.span_induction (p := fun T _ => trace (D * T) = 0)
    ?_ ?_ ?_ ?_ mem
  next =>
    intro T ht
    have word : Exists fun w : List i => (w.map f).prod = T := by
      refine Submonoid.closure_induction
        (motive := fun X _ => Exists fun w : List i => (w.map f).prod = X) ?_ ?_ ?_ ht
      next =>
        intro A hA
        refine Exists.elim hA (fun a ha => Exists.intro [a] ?_)
        simp [ha]
      next => exact Exists.intro [] rfl
      next =>
        intro A B _ _ hA hB
        refine Exists.elim hA (fun a ha => Exists.elim hB (fun b hb => ?_))
        exact Exists.intro (a ++ b) (by rw [List.map_append, List.prod_append, ha, hb])
    exact Exists.elim word (fun w hw => by rw [<- hw]; exact trace_mul_word_eq_zero f D h w)
  next => rw [mul_zero, trace_zero]
  next =>
    intro A B _ _ hA hB
    rw [mul_add, trace_add, hA, hB, zero_add]
  next =>
    intro c T _ ht
    rw [mul_smul_comm, trace_smul, ht, smul_zero]

end Matrix
namespace Algebra
open Matrix

variable {K B n : Type*} [Field K] [CharZero K] [CommRing B] [Algebra K B]
    [FormallySmooth K B] [Fintype n] [DecidableEq n]

/-- A finite cutoff on the word length decides whether an integrable
replacement exists with exactly the same word traces. The inputs a and b
and all letters of the words still range over the entire algebra. -/
theorem exists_pointArc_preserving_traces_iff (x : AlgHom K B K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K)) (tan : IsPointTangent x D) :
    (Exists fun E : LinearMap (RingHom.id K) B (Matrix n n K) =>
      IsPointTangent x E /\ HasPointArc x E /\
        forall w : List B, trace (w.map E).prod = trace (w.map D).prod) <->
    (forall a b : B, forall w : List B, w.length < Fintype.card n ^ 2 ->
      trace ((D a * D b - D b * D a) * (w.map D).prod) = 0) := by
  refine Iff.intro (fun sol => ?_) (fun test => ?_)
  next =>
    refine Exists.elim sol (fun E h a b w _ => ?_)
    have h1 := h.2.2 (a :: b :: w)
    have h2 := h.2.2 (b :: a :: w)
    have comm := (hasPointArc_iff x E h.1).mp h.2.1 a b
    simp only [List.map_cons, List.prod_cons, <- Matrix.mul_assoc] at h1 h2
    rw [sub_mul, trace_sub, <- h1, <- h2, comm.eq, sub_self]
  next =>
    let S := Algebra.adjoin K (Set.range D)
    let L : LinearMap (RingHom.id K) B S :=
      { toFun := fun a => Subtype.mk (D a) (Algebra.subset_adjoin (Set.mem_range_self a))
        map_add' := fun a b => Subtype.ext (map_add D a b)
        map_smul' := fun c a => Subtype.ext (map_smul D c a) }
    refine Exists.elim (exists_trace_quotient S) (fun f hf => ?_)
    let E := f.toLinearMap.comp L
    have tangent : IsPointTangent x E := by
      intro a b
      have eq : L (a * b) = HSMul.hSMul (x a) (L b) + HSMul.hSMul (x b) (L a) :=
        Subtype.ext (tan a b)
      simp only [E, LinearMap.comp_apply, eq, map_add, map_smul]
    refine Exists.intro E (And.intro tangent (And.intro ?_ ?_))
    next =>
      apply pointArc_of_commute x E tangent
      intro a b
      change f (L a) * f (L b) = f (L b) * f (L a)
      rw [<- map_mul f, <- map_mul f]
      apply sub_eq_zero.mp
      rw [<- map_sub]
      apply (hf.2 _).mpr
      intro M
      exact trace_mul_adjoin_zero D _ (test a b) (S.val M) M.property
    next =>
      intro w
      have eq := hf.1 (w.map L).prod
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map] at eq
      exact eq

omit [CharZero K] [FormallySmooth K B] in
private theorem extend_traces {m : Nat}
    (D : LinearMap (RingHom.id K) B (Matrix n n K)) (g : Fin m -> B)
    (expand : forall a, Exists fun c : Fin m -> K =>
      D a = Finset.univ.sum (fun i => HSMul.hSMul (c i) (D (g i))))
    (test : forall i j, forall w : List (Fin m), w.length < Fintype.card n ^ 2 ->
      trace ((D (g i) * D (g j) - D (g j) * D (g i)) *
        (w.map (fun k => D (g k))).prod) = 0)
    (a b : B) (w : List B) :
    trace ((D a * D b - D b * D a) * (w.map D).prod) = 0 := by
  let f := fun i => D (g i)
  let S := Algebra.adjoin K (Set.range f)
  have gen (c : B) : Membership.mem S (D c) := by
    refine Exists.elim (expand c) (fun u hu => ?_)
    rw [hu]
    exact S.sum_mem (fun i _ => S.smul_mem
      (Algebra.subset_adjoin (Set.mem_range_self (f := f) i)) _)
  have mem : Membership.mem S (w.map D).prod := by
    induction w with
    | nil => exact S.one_mem
    | cons c w ih =>
      rw [List.map_cons, List.prod_cons]
      exact S.mul_mem (gen c) ih
  let M := (w.map D).prod
  have fixed (X : Matrix n n K) (c : B)
      (h : forall i, trace ((f i * X - X * f i) * M) = 0) :
      trace ((D c * X - X * D c) * M) = 0 := by
    refine Exists.elim (expand c) (fun u hu => ?_)
    rw [hu, Matrix.sum_mul, Matrix.mul_sum, <- Finset.sum_sub_distrib, Matrix.sum_mul,
      trace_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [smul_mul_assoc, mul_smul_comm, <- smul_sub, smul_mul_assoc, trace_smul]
    exact (congrArg (fun t => HSMul.hSMul (u i) t) (h i)).trans (smul_zero _)
  apply fixed (D b) a
  intro i
  rw [<- neg_sub, neg_mul, trace_neg]
  apply neg_eq_zero.mpr
  apply fixed (f i) b
  intro j
  exact trace_mul_adjoin_zero f _ (test j i) M mem

/-- Choose the letters before testing commutators. A basis of the tangent
image gives a finite alphabet, even when the source is infinite. The same
letters suffice for the two distinguished positions and for the word. -/
theorem finite_pointArc_trace_test (x : AlgHom K B K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K)) (tan : IsPointTangent x D) :
    Exists fun m : Nat => m <= Fintype.card n ^ 2 /\ Exists fun g : Fin m -> B =>
      (forall a, Exists fun c : Fin m -> K =>
        D a = Finset.univ.sum (fun i => HSMul.hSMul (c i) (D (g i)))) /\
      ((Exists fun E : LinearMap (RingHom.id K) B (Matrix n n K) =>
        IsPointTangent x E /\ HasPointArc x E /\
          forall w : List B, trace (w.map E).prod = trace (w.map D).prod) <->
       forall i j, forall w : List (Fin m), w.length < Fintype.card n ^ 2 ->
        trace ((D (g i) * D (g j) - D (g j) * D (g i)) *
          (w.map (fun k => D (g k))).prod) = 0) := by
  let R := LinearMap.range D
  let m := finrank K R
  let b := finBasis K R
  have lifts (i : Fin m) : Exists fun a => D a = R.subtype (b i) := (b i).property
  let g (i : Fin m) := Classical.choose (lifts i)
  have hg (i : Fin m) : D (g i) = R.subtype (b i) := Classical.choose_spec (lifts i)
  have expand (a : B) : Exists fun c : Fin m -> K =>
      D a = Finset.univ.sum (fun i => HSMul.hSMul (c i) (D (g i))) := by
    let t : R := D.rangeRestrict a
    refine Exists.intro (fun i => b.repr t i) ?_
    have e := congrArg R.subtype (b.sum_repr t)
    rw [map_sum] at e
    simp only [map_smul] at e
    simp only [hg]
    exact e.symm
  refine Exists.intro m (And.intro ?_ (Exists.intro g (And.intro expand ?_)))
  next =>
    have bound : m <= finrank K (Matrix n n K) := Submodule.finrank_le R
    rw [finrank_matrix, finrank_self, mul_one, <- sq] at bound
    exact bound
  next =>
    rw [exists_pointArc_preserving_traces_iff x D tan]
    refine Iff.intro (fun h i j w hw => ?_) (fun h a b w _ => ?_)
    next =>
      have e := h (g i) (g j) (w.map g) (by rwa [List.length_map])
      rw [List.map_map] at e
      exact e
    next => exact extend_traces D g expand h a b w

end Algebra
end
