/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.SignedTrace

/-!
# Alternating trace replacement for a fixed two-term complex

For a differential between two finite vector spaces, pass to the
kernel and cokernel before replacing the actions. The common part
cancels under every word. Lift back through the algebra of chain maps.
-/

set_option autoImplicit false
open Module Algebra
noncomputable section
namespace Matrix

variable {K B n m k : Type*} [Field K] [CommRing B] [Algebra K B]
    [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k]

omit [DecidableEq n] [DecidableEq m] in
private theorem inner_map (d : Matrix m n K) :
    Exists fun s : Matrix n m K => d * s * d = d := by
  classical
  let f := toLin' d
  refine Exists.elim (LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict) (fun a ha => ?_)
  refine Exists.elim a.exists_extend (fun g hg => ?_)
  refine Exists.intro (LinearMap.toMatrix' g) ?_
  apply toLin'.injective
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change f (g (f v)) = f v
  have e : g (f v) = a (f.rangeRestrict v) := DFunLike.congr_fun hg (f.rangeRestrict v)
  rw [e]
  exact congrArg (LinearMap.range f).subtype (DFunLike.congr_fun ha (f.rangeRestrict v))

omit [DecidableEq n] in
private theorem split_idem (P : Matrix n n K) (idp : P * P = P) :
    Exists fun r : Nat => Exists fun i : Matrix n (Fin r) K =>
      Exists fun p : Matrix (Fin r) n K => p * i = 1 /\ i * p = P := by
  classical
  let f := toLin' P
  let W := LinearMap.range f
  let e := (finBasis K W).equivFun
  let i := W.subtype.comp e.symm.toLinearMap
  let p := e.toLinearMap.comp f.rangeRestrict
  have fixed (v : W) : f.rangeRestrict (W.subtype v) = v := by
    apply Subtype.ext
    change f (W.subtype v) = W.subtype v
    refine Exists.elim v.property (fun w hw => ?_)
    change f w = W.subtype v at hw
    rw [<- hw]
    have h := congrArg (toLin' (R := K)) idp
    rw [toLin'_mul] at h
    exact DFunLike.congr_fun h w
  refine Exists.intro (finrank K W) (Exists.intro (LinearMap.toMatrix' i)
    (Exists.intro (LinearMap.toMatrix' p) (And.intro ?_ ?_)))
  next =>
    apply toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix', toLin'_one]
    apply LinearMap.ext
    intro v
    change e (f.rangeRestrict (W.subtype (e.symm v))) = v
    rw [fixed, LinearEquiv.apply_symm_apply]
  next =>
    apply toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change W.subtype (e.symm (e (f.rangeRestrict v))) = f v
    rw [LinearEquiv.symm_apply_apply]
    rfl

variable (x : AlgHom K B K)

/-- Read through two rectangular maps. -/
def cutAction (p : Matrix k n K) (i : Matrix n k K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K)) :
    LinearMap (RingHom.id K) B (Matrix k k K) where
  toFun a := p * D a * i
  map_add' a b := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem cutAction_tangent (p : Matrix k n K) (i : Matrix n k K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K)) (h : IsPointTangent x D) :
    IsPointTangent x (cutAction p i D) := by
  intro a b
  change p * D (a * b) * i = _
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul]
  rfl

omit [CommRing B] [Algebra K B] in
private theorem chain_words (d : Matrix m n K)
    (D : B -> Matrix n n K) (E : B -> Matrix m m K)
    (chain : forall a, d * D a = E a * d) (w : List B) :
    d * (w.map D).prod = (w.map E).prod * d := by
  induction w with
  | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
      Matrix.mul_one, Matrix.one_mul]
  | cons a w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      <- Matrix.mul_assoc, chain, Matrix.mul_assoc, ih, Matrix.mul_assoc]

private theorem cut_words (p : Matrix k n K) (i : Matrix n k K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K)) (pi : p * i = 1)
    (stable : Or (forall w : List B, (i * p) * ((w.map D).prod * i) = (w.map D).prod * i)
      (forall a, p * D a * (i * p) = p * D a)) (w : List B) :
    (w.map (cutAction p i D)).prod = p * (w.map D).prod * i := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.mul_one, pi]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    change p * D a * i * (p * (w.map D).prod * i) = _
    rw [Matrix.mul_assoc (p * D a) i, Matrix.mul_assoc p (w.map D).prod,
      <- Matrix.mul_assoc i p, <- Matrix.mul_assoc p (D a),
      Matrix.mul_assoc (p * D a) (w.map D).prod]
    cases stable with
    | inl h => rw [h w]
    | inr h => rw [<- Matrix.mul_assoc, h]

private theorem extend_words (p : Matrix k n K) (i : Matrix n k K)
    (D : LinearMap (RingHom.id K) B (Matrix k k K)) (pi : p * i = 1) (a : B) (w : List B) :
    ((a :: w).map (cutAction i p D)).prod = i * ((a :: w).map D).prod * p := by
  induction w generalizing a with
  | nil => simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons, ih b, List.map_cons, List.prod_cons]
    change i * D a * p * (i * ((b :: w).map D).prod * p) = _
    rw [Matrix.mul_assoc (i * D a) p, <- Matrix.mul_assoc p, <- Matrix.mul_assoc p i,
      pi, Matrix.one_mul]
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]

omit [DecidableEq n] in
private theorem extend_commute (p : Matrix k n K) (i : Matrix n k K)
    (D : LinearMap (RingHom.id K) B (Matrix k k K)) (pi : p * i = 1)
    (comm : forall a b, Commute (D a) (D b)) :
    forall a b, Commute (cutAction i p D a) (cutAction i p D b) := by
  intro a b
  classical
  have e (s t : B) := extend_words p i D pi s ([t] : List B)
  have h := e a b
  have j := e b a
  simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one] at h j
  rw [(comm a b).eq] at h
  exact h.trans j.symm

variable {l : Type*} [Fintype l] [DecidableEq l]

private theorem compressed_trace (d : Matrix m n K) (s : Matrix n m K)
    (p : Matrix k n K) (i : Matrix n k K) (q : Matrix l m K) (j : Matrix m l K)
    (pi : p * i = 1) (ip : i * p = 1 - s * d) (qj : q * j = 1) (jq : j * q = 1 - d * s)
    (di : d * i = 0) (qd : q * d = 0)
    (D : LinearMap (RingHom.id K) B (Matrix n n K))
    (E : LinearMap (RingHom.id K) B (Matrix m m K))
    (chain : forall a, d * D a = E a * d) (w : List B) :
    trace (w.map (cutAction p i D)).prod - trace (w.map (cutAction q j E)).prod =
      trace (w.map D).prod - trace (w.map E).prod := by
  have stable (v : List B) : (i * p) * ((v.map D).prod * i) = (v.map D).prod * i := by
    rw [ip, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, <- Matrix.mul_assoc d,
      chain_words d D E chain, Matrix.mul_assoc _ d i, di, Matrix.mul_zero, Matrix.mul_zero,
      sub_zero]
  have stable' (a : B) : q * E a * (j * q) = q * E a := by
    rw [jq, Matrix.mul_sub, Matrix.mul_one, <- Matrix.mul_assoc, Matrix.mul_assoc q (E a) d,
      <- chain, <- Matrix.mul_assoc q, qd, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [cut_words p i D pi (Or.inl stable), cut_words q j E qj (Or.inr stable'),
    trace_mul_comm _ i, <- Matrix.mul_assoc i, ip, trace_mul_comm _ j, <- Matrix.mul_assoc j, jq,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, trace_sub, trace_sub,
    Matrix.mul_assoc s, chain_words d D E chain, <- Matrix.mul_assoc s, trace_mul_comm _ d,
    <- Matrix.mul_assoc d]
  abel

private theorem extended_trace (p : Matrix k n K) (i : Matrix n k K)
    (D : LinearMap (RingHom.id K) B (Matrix k k K)) (pi : p * i = 1) (a : B) (w : List B) :
    trace ((a :: w).map (cutAction i p D)).prod = trace ((a :: w).map D).prod := by
  rw [extend_words p i D pi, trace_mul_comm _ p, <- Matrix.mul_assoc p, pi, Matrix.one_mul]

/-- A single arc in the algebra of chain maps, expressed coefficientwise
so compatibility includes all higher orders. -/
def HasChainArc (d : Matrix m n K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K))
    (E : LinearMap (RingHom.id K) B (Matrix m m K)) : Prop :=
  Exists fun F : AlgHom K B (PowerSeries (Prod (Matrix n n K) (Matrix m m K))) =>
    forall a, PowerSeries.coeff 0 (F a) = algebraMap K _ (x a) /\
      PowerSeries.coeff 1 (F a) = (D a, E a) /\
      forall r, d * (PowerSeries.coeff r (F a)).1 = (PowerSeries.coeff r (F a)).2 * d

private theorem chain_arc [FormallySmooth K B] (d : Matrix m n K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K))
    (E : LinearMap (RingHom.id K) B (Matrix m m K)) (hd : IsPointTangent x D)
    (he : IsPointTangent x E) (chain : forall a, d * D a = E a * d)
    (cd : forall a b, Commute (D a) (D b)) (ce : forall a b, Commute (E a) (E b)) :
    HasChainArc x d D E := by
  let H := D.prod E
  let S := Algebra.adjoin K (Set.range H)
  have central (T : Prod (Matrix n n K) (Matrix m m K)) (mem : Membership.mem S T) :
      d * T.1 = T.2 * d := by
    refine Algebra.adjoin_induction (p := fun M _ => d * M.1 = M.2 * d) ?_ ?_ ?_ ?_ mem
    next =>
      intro M h
      exact Exists.elim h (fun a ha => by rw [<- ha]; exact chain a)
    next =>
      intro c
      change d * algebraMap K (Matrix n n K) c = algebraMap K (Matrix m m K) c * d
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
    next =>
      intro M N _ _ h1 h2
      rw [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, h1, h2]
    next =>
      intro M N _ _ h1 h2
      rw [Prod.fst_mul, Prod.snd_mul, <- Matrix.mul_assoc, h1, Matrix.mul_assoc, h2,
        Matrix.mul_assoc]
  let L : LinearMap (RingHom.id K) B S :=
    { toFun := fun a => Subtype.mk (H a) (Algebra.subset_adjoin (Set.mem_range_self a))
      map_add' := fun a b => Subtype.ext (map_add H a b)
      map_smul' := fun c a => Subtype.ext (map_smul H c a) }
  have tan : IsPointTangent x L := fun a b => Subtype.ext (Prod.ext (hd a b) (he a b))
  have comm (a b : B) : Commute (L a) (L b) :=
    Subtype.ext (Prod.ext (cd a b).eq (ce a b).eq)
  refine Exists.elim (pointArc_of_commute x L tan comm) (fun F hF => ?_)
  refine Exists.intro ((PowerSeries.mapAlgHom S.val).comp F) (fun a => ?_)
  simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    (hF a).1, (hF a).2]
  exact And.intro (S.val.commutes (x a)) (And.intro rfl
    (fun r => central _ (PowerSeries.coeff r (F a)).property))

private theorem commute_readings {r t : Type*} [Fintype r] [Fintype t]
    [DecidableEq r] [DecidableEq t] [FormallySmooth K B]
    (D : LinearMap (RingHom.id K) B (Matrix n n K))
    (E : LinearMap (RingHom.id K) B (Matrix m m K))
    (U : LinearMap (RingHom.id K) B (Matrix r r K))
    (V : LinearMap (RingHom.id K) B (Matrix t t K))
    (hu : IsPointTangent x U) (hv : IsPointTangent x V)
    (read : forall w : List B, trace (w.map U).prod - trace (w.map V).prod =
      trace (w.map D).prod - trace (w.map E).prod)
    (test : forall a b : B, forall w : List B,
      trace ((D a * D b - D b * D a) * (w.map D).prod) =
      trace ((E a * E b - E b * E a) * (w.map E).prod))
    [CharZero K] :
    Exists fun R : LinearMap (RingHom.id K) B (Matrix r r K) =>
    Exists fun T : LinearMap (RingHom.id K) B (Matrix t t K) =>
      IsPointTangent x R /\ IsPointTangent x T /\
      (forall a b, Commute (R a) (R b)) /\ (forall a b, Commute (T a) (T b)) /\
      forall w : List B, trace (w.map R).prod - trace (w.map T).prod =
        trace (w.map D).prod - trace (w.map E).prod := by
  have shift (a b : B) (w : List B) (_ : w.length < (Fintype.card r + Fintype.card t) ^ 2) :
      trace ((U a * U b - U b * U a) * (w.map U).prod) =
      trace ((V a * V b - V b * V a) * (w.map V).prod) := by
    have e := test a b w
    have p := read (a :: b :: w)
    have q := read (b :: a :: w)
    simp only [List.map_cons, List.prod_cons, <- Matrix.mul_assoc] at p q
    rw [sub_mul, sub_mul, trace_sub, trace_sub] at e
    rw [sub_mul, sub_mul, trace_sub, trace_sub]
    have swap (x y z t : K) (h : x - y = z - t) : x - z = y - t := by
      calc
        x - z = (x - y) - (z - t) + (y - t) := by abel
        _ = y - t := by rw [h, sub_self, zero_add]
    exact swap _ _ _ _ (p.trans ((swap _ _ _ _ e).trans q.symm))
  refine Exists.elim ((signed_pointArc_iff x U V hu hv).mpr shift)
    (fun R h => Exists.elim h (fun T h => ?_))
  exact Exists.intro R (Exists.intro T (And.intro h.1 (And.intro h.2.1
    (And.intro ((hasPointArc_iff x R h.1).mp h.2.2.1)
      (And.intro ((hasPointArc_iff x T h.2.1).mp h.2.2.2.1)
        (fun w => (h.2.2.2.2 w).trans (read w)))))))

/-- The same alternating trace condition suffices even when the fixed
differential must be respected in every coefficient of a single arc.
There are no restrictions on the rank or the two matrix dimensions. -/
theorem chain_pointArc_iff [CharZero K] [FormallySmooth K B]
    (d : Matrix m n K)
    (D : LinearMap (RingHom.id K) B (Matrix n n K))
    (E : LinearMap (RingHom.id K) B (Matrix m m K))
    (hd : IsPointTangent x D) (he : IsPointTangent x E)
    (chain : forall a, d * D a = E a * d) :
    (Exists fun U : LinearMap (RingHom.id K) B (Matrix n n K) =>
    Exists fun V : LinearMap (RingHom.id K) B (Matrix m m K) =>
      IsPointTangent x U /\ IsPointTangent x V /\ HasChainArc x d U V /\
      forall w : List B, trace (w.map U).prod - trace (w.map V).prod =
        trace (w.map D).prod - trace (w.map E).prod) <->
    forall a b : B, forall w : List B, w.length < (Fintype.card n + Fintype.card m) ^ 2 ->
      trace ((D a * D b - D b * D a) * (w.map D).prod) =
      trace ((E a * E b - E b * E a) * (w.map E).prod) := by
  refine Iff.intro (fun sol => ?_) (fun test => ?_)
  next =>
    apply (signed_pointArc_iff x D E hd he).mp
    refine Exists.elim sol (fun U h => Exists.elim h (fun V h => ?_))
    have tan : IsPointTangent x (U.prod V) :=
      fun a b => Prod.ext (h.1 a b) (h.2.1 a b)
    have arc : HasPointArc x (U.prod V) := by
      refine Exists.elim h.2.2.1 (fun F hf => ?_)
      exact Exists.intro F (fun a => And.intro (hf a).1 (hf a).2.1)
    have comm := (hasPointArc_iff x (U.prod V) tan).mp arc
    refine Exists.intro U (Exists.intro V (And.intro h.1 (And.intro h.2.1
      (And.intro ?_ (And.intro ?_ h.2.2.2)))))
    next =>
      apply pointArc_of_commute x U h.1
      exact fun a b => congrArg Prod.fst (comm a b).eq
    next =>
      apply pointArc_of_commute x V h.2.1
      exact fun a b => congrArg Prod.snd (comm a b).eq
  next =>
    refine Exists.elim (inner_map d) (fun s hs => ?_)
    have left : (1 - s * d) * (1 - s * d) = 1 - s * d := by
      rw [mul_sub, mul_one, sub_mul, one_mul, Matrix.mul_assoc s,
        <- Matrix.mul_assoc d, hs, sub_self, sub_zero]
    have right : (1 - d * s) * (1 - d * s) = 1 - d * s := by
      rw [mul_sub, mul_one, sub_mul, one_mul, <- Matrix.mul_assoc (d * s),
        hs, sub_self, sub_zero]
    refine Exists.elim (split_idem _ left) (fun r h =>
      Exists.elim h (fun i h => Exists.elim h (fun p hp => ?_)))
    refine Exists.elim (split_idem _ right) (fun t h =>
      Exists.elim h (fun j h => Exists.elim h (fun q hq => ?_)))
    have di : d * i = 0 := by
      have e : d * (i * p) = 0 := by
        rw [hp.2, Matrix.mul_sub, Matrix.mul_one, <- Matrix.mul_assoc, hs, sub_self]
      have v := congrArg (fun M => M * i) e
      change d * (i * p) * i = (0 : Matrix m n K) * i at v
      rw [Matrix.mul_assoc, Matrix.mul_assoc i, hp.1, Matrix.mul_one, Matrix.zero_mul] at v
      exact v
    have qd : q * d = 0 := by
      have e : (j * q) * d = 0 := by
        rw [hq.2, Matrix.sub_mul, Matrix.one_mul, hs, sub_self]
      have v := congrArg (fun M => q * M) e
      change q * (j * q * d) = q * (0 : Matrix m n K) at v
      rw [<- Matrix.mul_assoc, <- Matrix.mul_assoc q j, hq.1, Matrix.one_mul,
        Matrix.mul_zero] at v
      exact v
    have small := commute_readings x D E _ _ (cutAction_tangent x p i D hd)
      (cutAction_tangent x q j E he)
      (compressed_trace d s p i q j hp.1 hp.2 hq.1 hq.2 di qd D E chain)
      (fun a b => trace_words_match D E _ _ (test a b))
    refine Exists.elim small (fun R h => Exists.elim h (fun T h => ?_))
    have u := cutAction_tangent x i p R h.1
    have v := cutAction_tangent x j q T h.2.1
    refine Exists.intro (cutAction i p R) (Exists.intro (cutAction j q T)
      (And.intro u (And.intro v (And.intro ?_ ?_))))
    next =>
      refine chain_arc x d _ _ u v ?_ (extend_commute p i R hp.1 h.2.2.1)
        (extend_commute q j T hq.1 h.2.2.2.1)
      intro a
      change d * (i * R a * p) = j * T a * q * d
      rw [<- Matrix.mul_assoc, <- Matrix.mul_assoc d i, di, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.mul_assoc _ q d, qd, Matrix.mul_zero]
    next =>
      intro w
      cases w with
      | nil => simp only [List.map_nil, List.prod_nil]
      | cons a w =>
        rw [extended_trace p i R hp.1, extended_trace q j T hq.1]
        exact h.2.2.2.2 _

end Matrix
end
