/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.IndexConvexity

/-!
# Endpoint prices for an exterior branch

Use formal coordinates for the moving mark and for both endpoints.
Perform the contraction once before choosing any background placement.
At the other endpoint the same array admits a reversed factorization
whose larger internal alphabet is local and costs zero.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

open Exterior

universe u v w t

variable {S : Type u} {I : Type t} {A B : I -> Type (max v t)} {F : Type w}
    [Fintype I] [Fintype S] [Field F] [Nonempty S]
    [forall i, Fintype (A i)] [forall i, Fintype (B i)]
    (f : RingHom (Classes.{u, max v t, w} S F) NNReal)

omit [Nonempty S] in
private theorem price_restrict (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) {a : Real} (ha : 0 <= a)
    {b c : Classes.{u, v, w} S F} (hb : 1 <= b) (le : b <= c) :
    bitPrice f a b <= bitPrice f a c := by
  have e := hf hb
  rw [map_one] at e
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans_le (NNReal.one_le_coe.mpr e))
      (NNReal.coe_le_coe.mpr (hf le))) (div_nonneg ha (Real.log_nonneg one_le_two))

open Classical in
omit [Nonempty S] in
private theorem pair_group {H : Type*} [Fintype H] (p : I -> S) (i j : I) (w : H) :
    atSites (pairWire F i j w) p =
      ofTensor (pairWire F (p i) (p j) (ULift.up.{t} w)) := by
  let r := fun b => Or (b = i) (b = j)
  let q := fun s => Or (s = p i) (s = p j)
  have eq : readerImage p r = q := by
    funext s
    apply propext
    constructor
    case mp =>
      intro h
      rw [<- h.choose_spec.2]
      exact h.choose_spec.1.imp (congrArg p) (congrArg p)
    case mpr =>
      intro h
      exact Or.elim h (fun e => Exists.intro i (And.intro (Or.inl rfl) e.symm))
        (fun e => Exists.intro j (And.intro (Or.inr rfl) e.symm))
  exact (regroup_shared F p r w).trans (by rw [eq]; rfl)

omit [Nonempty S] in
private theorem pair_unit {H : Type*} [Fintype H] (p : I -> S) (i j : I) (w : H) :
    1 <= atSites (pairWire F i j w) p := by
  rw [pair_group]
  exact one_le_shared F (fun s => Or (s = p i) (s = p j)) (p i) (Or.inl rfl) (ULift.up.{t} w)

variable {H M : Type (max v t)} [Fintype H] [Fintype M]

omit [Nonempty S] in
private theorem pair_price (hf : Monotone f) (a : Real)
    (p : I -> S) (i j : I) (w : H) :
    bitPrice f a (atSites (pairWire F i j w) p) =
      wireDist f a (p i) (p j) / Real.log 2 * Real.log (Fintype.card H) := by
  have e := bitPrice_shared f hf a (fun s => Or (s = p i) (s = p j))
    (p i) (Or.inl rfl) (ULift.up.{t} w)
  rw [Fintype.card_ulift] at e
  rw [pair_group, div_mul_eq_mul_div, mul_div_assoc]
  exact e

omit [Nonempty S] in
private theorem atSites_mul (T : Tensor F A) (U : Tensor F B) (p : I -> S) :
    atSites (tensor T U) p = atSites T p * atSites U p :=
  regroup_mul p (ofTensor T) (ofTensor U)

open Classical in
omit [Nonempty S] in
private theorem cross_bound
    (T : Tensor F A) (i b r : I) (w : H) (z : M)
    (D E : A i -> M -> H -> F) (K : A i -> A i -> H -> H -> F)
    (fac : forall l j u v, K l j u v = Finset.univ.sum fun m => D j m u * E l m v)
    (p : I -> S) :
    atSites (markedArray T id i b r w K) p <=
      atSites T (Function.update p i (p b)) * atSites (pairWire F i b z) p *
        atSites (pairWire F i r w) p := by
  let x := Function.update (id : I -> I) i b
  have same (j : I) (ne : Not (j = i)) : x j = id j := Function.update_of_ne ne _ _
  have move : (fun j => p (x j)) = Function.update p i (p b) := by
    funext j
    by_cases h : j = i
    case pos => subst j; simp [x]
    case neg => rw [same j h, Function.update_of_ne h]; rfl
  have step := Restricts.marked_contraction T x id i r same z w D E K fac
  rw [show x i = b from Function.update_self _ _ _] at step
  have le : atSites (markedArray T id i b r w K) p <=
      atSites (tensor (tensor (placed T x) (pairWire F i b z)) (pairWire F i r w)) p :=
    Restricts.placed_at p step
  have eq : atSites (placed T x) p = atSites T (Function.update p i (p b)) :=
    (regroup_atSites T x p).trans (congrArg (atSites T) move)
  rw [atSites_mul, atSites_mul, eq] at le
  exact le

open Classical in
/-- One array works for every placement p. The source letter is
    contracted at b, with the new letter at i. -/
theorem price_cross (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (ht : Not (T = 0)) (i b r : I) (w : H) (z : M)
    (D E : A i -> M -> H -> F) (K : A i -> A i -> H -> H -> F)
    (fac : forall l j u v, K l j u v = Finset.univ.sum fun m => D j m u * E l m v)
    (hu : Not (markedArray T id i b r w K = 0)) (p : I -> S) :
    bitPrice f a (atSites (markedArray T id i b r w K) p) <=
      bitPrice f a (atSites T (Function.update p i (p b))) +
        wireDist f a (p i) (p b) / Real.log 2 * Real.log (Fintype.card M) +
        wireDist f a (p i) (p r) / Real.log 2 * Real.log (Fintype.card H) := by
  have le := cross_bound T i b r w z D E K fac p
  have up := price_restrict f hf ha (one_le_atSites _ p hu) le
  have pos := one_le_atSites T (Function.update p i (p b)) ht
  have prod : 1 <= atSites T (Function.update p i (p b)) * atSites (pairWire F i b z) p := by
    simpa only [one_mul] using mulMono pos (pair_unit (F := F) p i b z)
  rw [bitPrice_mul f hf a prod (pair_unit p i r w), bitPrice_mul f hf a pos (pair_unit p i b z),
    pair_price f hf a p i b z, pair_price f hf a p i r w] at up
  exact up

omit [Fintype H] in
private theorem array_swap (T : Tensor F A) (i b r : I) (w : H)
    (K : A i -> A i -> H -> H -> F) :
    markedArray T id i b r w K =
      markedArray T id i r b w (fun l j v u => K l j u v) := by
  classical
  funext x
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine if_congr (and_congr_right (fun _ => ?_)) rfl rfl
  exact Iff.intro (fun e s hr hb => e s hb hr) (fun e s hb hr => e s hr hb)

open Classical in
private theorem stay_bound (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (ht : Not (T = 0)) (i b r : I) (w : H)
    (K : A i -> A i -> H -> H -> F)
    (hu : Not (markedArray T id i b r w K = 0)) (p : I -> S) (e : p i = p b) :
    bitPrice f a (atSites (markedArray T id i b r w K) p) <=
      bitPrice f a (atSites T p) +
        wireDist f a (p b) (p r) / Real.log 2 * Real.log (Fintype.card H) := by
  have ex : Nonempty (A i) := by
    apply Classical.byContradiction
    exact fun no => ht (funext fun x => False.elim (no (Nonempty.intro (x i))))
  let D := fun (j : A i) (m : Prod (A i) H) (u : H) =>
    if m = (j,u) then (1 : F) else 0
  let E := fun (l : A i) (m : Prod (A i) H) (v : H) => K l m.1 m.2 v
  have fac (l j : A i) (u v : H) :
      K l j u v = Finset.univ.sum fun m => D j m u * E l m v := by
    simp [D, E, ite_mul]
  have h := price_cross f hf ha T ht i b r w (Classical.choice ex,w) D E K fac hu p
  have same : Function.update p i (p b) = p := by rw [<- e, Function.update_eq_self]
  have z : wireDist f a (p b) (p b) = 0 := (wirePseudoMetric f hf ha).dist_self _
  rw [same, e, z, zero_div, zero_mul, add_zero] at h
  exact h

open Classical in
/-- Endpoint bounds for the same child, using all three implementations.
    At the first endpoint the mark stays at b. At the second it can stay
    at r or cross from b. The two placements agree off the mark. -/
theorem endpoint_prices (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (ht : Not (T = 0)) (i b r : I) (w : H) (z : M)
    (D E : A i -> M -> H -> F) (K : A i -> A i -> H -> H -> F)
    (fac : forall l j u v, K l j u v = Finset.univ.sum fun m => D j m u * E l m v)
    (hu : Not (markedArray T id i b r w K = 0))
    (p q : I -> S) (same : forall j, Not (j = i) -> p j = q j)
    (pb : p i = p b) (qr : q i = q r) (qb : q b = p i) (pr : p r = q i) :
    let U := markedArray T id i b r w K
    let d := wireDist f a (p i) (q i) / Real.log 2
    let offset := d * Real.log (Fintype.card H)
    And (bitPrice f a (atSites U p) <= bitPrice f a (atSites T p) + offset)
      (bitPrice f a (atSites U q) <= min (bitPrice f a (atSites T q) + offset)
        (bitPrice f a (atSites T p) + d * Real.log (Fintype.card M))) := by
  intro U d offset
  have sym : wireDist f a (q i) (p i) = wireDist f a (p i) (q i) :=
    (wirePseudoMetric f hf ha).dist_comm _ _
  have near := stay_bound f hf ha T ht i b r w K hu p pb
  rw [<- pb, pr] at near
  refine And.intro near (le_min ?_ ?_)
  case refine_1 =>
    have rev := array_swap T i b r w K
    rw [rev] at hu
    have far := stay_bound f hf ha T ht i r b w _ hu q qr
    rw [<- rev, <- qr, qb, sym] at far
    exact far
  case refine_2 =>
    have move : Function.update q i (q b) = p := by
      funext j
      by_cases h : j = i
      case pos => subst j; rw [Function.update_self, qb]
      case neg => rw [Function.update_of_ne h, same j h]
    have h := price_cross f hf ha T ht i b r w z D E K fac hu q
    have zq : wireDist f a (q i) (q i) = 0 := (wirePseudoMetric f hf ha).dist_self _
    rw [move, qb, <- qr, zq, zero_div, zero_mul, add_zero, sym] at h
    exact h

/-- Select a nonzero branch once at the central placement. -/
theorem choose_child (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (U V : Tensor F B) (h : Not (U + V = 0)) (z : I -> S) :
    Or (And (Not (U = 0)) (bitPrice f a (atSites (U + V) z) <=
        bitPrice f a (atSites U z) + a))
      (And (Not (V = 0)) (bitPrice f a (atSites (U + V) z) <=
        bitPrice f a (atSites V z) + a)) := by
  classical
  by_cases u : U = 0
  case pos =>
    rw [u, zero_add] at h
    rw [u, zero_add]
    exact Or.inr (And.intro h (le_add_of_nonneg_right ha))
  case neg =>
    by_cases v : V = 0
    case pos =>
      rw [v, add_zero]
      exact Or.inl (And.intro u (le_add_of_nonneg_right ha))
    case neg =>
      have le : atSites (U + V) z <= atSites U z + atSites V z :=
        Restricts.addDirect (placed U z) (placed V z)
      have up := bitPrice_le_max f hf ha (one_le_atSites _ z h) le
      rcases max_choice (bitPrice f a (atSites U z)) (bitPrice f a (atSites V z)) with l | r
      case inl => rw [l] at up; exact Or.inl (And.intro u up)
      case inr => rw [r] at up; exact Or.inr (And.intro v up)

/-- One fixed child keeps the first endpoint bound and clips the other
    by the first plus c, after the same offset in both. The coordinates
    b and r are the two fixed readers. -/
def clippedSide (a d : Real) (T : Tensor F A) (U : Tensor F B)
    (i b r : I) (offset c : Real) : Prop :=
  forall p q : I -> S, (forall j, Not (j = i) -> p j = q j) ->
    p i = p b -> q i = q r -> q b = p i -> p r = q i ->
    wireDist f a (p i) (q i) / Real.log 2 = d ->
    And (bitPrice f a (atSites U p) <= bitPrice f a (atSites T p) + offset)
      (bitPrice f a (atSites U q) <=
        min (bitPrice f a (atSites T q)) (bitPrice f a (atSites T p) + c) + offset)

open Classical in
private theorem array_clip (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (ht : Not (T = 0)) (i b r : I) (w : H) (z : M)
    (D E : A i -> M -> H -> F) (K : A i -> A i -> H -> H -> F)
    (fac : forall l j u v, K l j u v = Finset.univ.sum fun m => D j m u * E l m v)
    (hu : Not (markedArray T id i b r w K = 0)) {d c : Real}
    (cost : d * Real.log ((Fintype.card M : Real) / Fintype.card H) <= c) :
    clippedSide f a d T (markedArray T id i b r w K) i b r (d * Real.log (Fintype.card H)) c := by
  intro p q same pb qr qb pr dist
  have e := endpoint_prices f hf ha T ht i b r w z D E K fac hu p q same pb qr qb pr
  dsimp only at e
  rw [dist] at e
  have pm : 0 < (Fintype.card M : Real) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr (Nonempty.intro z))
  have ph : 0 < (Fintype.card H : Real) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr (Nonempty.intro w))
  rw [Real.log_div pm.ne' ph.ne', mul_sub] at cost
  refine And.intro e.1 (e.2.trans ?_)
  rw [<- min_add_add_right]
  exact min_le_min le_rfl (by linarith only [cost])

open Classical in
private theorem marked_sum (hf : Monotone f) (a : Real)
    (T : Tensor F A) (ht : Not (T = 0)) (z : I -> S) (b r : I) (w : H)
    (U V : Tensor F (fun j => Prod (Bundle A id j) H))
    (eq : U + V = tensor (placed T id) (pairWire F b r w)) :
    And (Not (U + V = 0)) (bitPrice f a (atSites (U + V) z) =
      bitPrice f a (atSites T z) +
        wireDist f a (z b) (z r) / Real.log 2 * Real.log (Fintype.card H)) := by
  have base : atSites (placed T id) z = atSites T z := regroup_atSites T id z
  have one := one_le_atSites T z ht
  have unit := pair_unit (F := F) z b r w
  rw [eq, atSites_mul, base, bitPrice_mul f hf a one unit, pair_price f hf a z b r w]
  refine And.intro ?_ rfl
  intro bad
  have pos : 1 <= atSites T z * atSites (pairWire F b r w) z := by
    simpa only [one_mul] using mulMono one unit
  rw [<- base, <- atSites_mul, bad] at pos
  have zero : atSites (0 : Tensor F (fun j => Prod (Bundle A id j) H)) z = 0 :=
    ofRep_zero _ (fun _ => rfl)
  rw [zero] at pos
  have e := hf pos
  rw [map_one, map_zero] at e
  exact zero_lt_one.not_ge e

/-- One child and one offset, selected before the background placements.
    The loss at the central placement is at most the ambient scale. -/
def admitsClip (a : Real) (T : Tensor F A) (z : I -> S) (i b r : I) (c : Real) : Prop :=
  let d := wireDist f a (z b) (z r) / Real.log 2
  Exists fun U : Presentation.{t, max v t, w} I F => Exists fun o : Real =>
    And (Not (U.coeff = 0)) (And
      (bitPrice f a (atSites T z) + o <= bitPrice f a (atSites U.coeff z) + a)
      (Or (clippedSide f a d T U.coeff i b r o c) (clippedSide f a d T U.coeff i r b o (-c))))

open Classical in
/-- A complementary matrix pair with the stated two dimension prices
    implements a split, regardless of the number of background indices. -/
theorem split_pair {N : Type (max v t)} [Fintype N]
    (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (ht : Not (T = 0)) (z : I -> S) (i b r : I) (c : Real)
    (w : H) (u : M) (v : N)
    (D E : A i -> M -> H -> F) (P Q : A i -> N -> H -> F)
    (K L : A i -> A i -> H -> H -> F)
    (hK : forall l j s t, K l j s t = Finset.univ.sum fun m => D j m s * E l m t)
    (hL : forall l j s t, L l j s t = Finset.univ.sum fun n => P j n s * Q l n t)
    (split : forall l j s t, K l j s t + L l j t s =
      if And (l = j) (s = t) then 1 else 0)
    (upper : wireDist f a (z b) (z r) / Real.log 2 *
      Real.log ((Fintype.card M : Real) / Fintype.card H) <= c)
    (lower : wireDist f a (z b) (z r) / Real.log 2 *
      Real.log ((Fintype.card N : Real) / Fintype.card H) <= -c) :
    admitsClip f a T z i b r c := by
  let U := markedArray T id i b r w K
  let V := markedArray T id i r b w L
  have e := marked_sum f hf a T ht z b r w U V (markedArray_add T id i b r w K L split)
  let o := wireDist f a (z b) (z r) / Real.log 2 * Real.log (Fintype.card H)
  rcases choose_child f hf ha U V e.1 z with left | right
  case inl =>
    refine Exists.intro { alphabet := _, coeff := U } (Exists.intro o
      (And.intro left.1 (And.intro (e.2.symm.le.trans left.2) (Or.inl ?_))))
    exact array_clip f hf ha T ht i b r w u D E K hK left.1 upper
  case inr =>
    refine Exists.intro { alphabet := _, coeff := V } (Exists.intro o
      (And.intro right.1 (And.intro (e.2.symm.le.trans right.2) (Or.inr ?_))))
    exact array_clip f hf ha T ht i r b w v P Q L hL right.1 lower

private theorem trivial_clip (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (ht : Not (T = 0)) (i b r : I) {c d : Real}
    (bound : d * Real.log (Fintype.card (A i)) <= c) :
    clippedSide f a d T T i b r 0 c := by
  intro p q same _ _ _ _ dist
  have e := price_one_move f hf ha T ht p q i same
  rw [dist] at e
  rw [add_zero, add_zero]
  exact And.intro le_rfl (le_min le_rfl (by linarith only [(abs_le.mp e).1, bound]))

/-- A common threshold of either sign can be used for the entire
    family of placements. Outside the transport range the original
    tensor works unchanged, including at zero distance or width one. -/
theorem threshold_split (hf : Monotone f) {a : Real} (ha : 0 <= a)
    (T : Tensor F A) (ht : Not (T = 0)) (z : I -> S) (i b r : I) (c : Real) :
    admitsClip f a T z i b r c := by
  classical
  let d := wireDist f a (z b) (z r) / Real.log 2
  let Q := Fintype.card (A i)
  have trivial (h : Or (d * Real.log Q <= c) (d * Real.log Q <= -c)) :
      admitsClip f a T z i b r c := by
    refine Exists.intro { alphabet := A, coeff := T } (Exists.intro 0
      (And.intro ht (And.intro (add_le_add le_rfl ha) ?_)))
    exact h.imp (trivial_clip f hf ha T ht i b r) (trivial_clip f hf ha T ht i r b)
  rcases le_or_gt (d * Real.log Q) c with u | u
  case inl => exact trivial (Or.inl u)
  case inr =>
    rcases le_or_gt (d * Real.log Q) (-c) with l | l
    case inl => exact trivial (Or.inr l)
    case inr =>
      have pos : 0 < d * Real.log Q := by linarith only [u, l]
      have dn : 0 <= wireDist f a (z b) (z r) :=
        (labelPrice_bounds f hf ha (fun j => Or (j = z b) (j = z r)) (z b) (Or.inl rfl)).1
      have hd : 0 < d := by
        apply lt_of_le_of_ne (div_nonneg dn (Real.log_nonneg one_le_two))
        intro eq
        rw [show d = 0 from eq.symm, zero_mul] at pos
        exact lt_irrefl _ pos
      have hQ : 2 <= Q := by
        apply le_of_not_gt
        intro small
        rcases (show Or (Q = 0) (Q = 1) by omega) with h | h
        case inl => simp [h] at pos
        case inr => simp [h] at pos
      have ranges : |c - 0| <= d * Real.log Q := by
        rw [sub_zero]
        exact abs_le.mpr (And.intro (by linarith only [l]) u.le)
      have e := log_ratio_bounds hQ hd ranges
      let k := degree Q (Real.exp ((c - 0) / d))
      have hi : k < Q := e.2.1
      let order := Fintype.equivFin (A i)
      let : LinearOrder (A i) := LinearOrder.lift' order order.injective
      have get (j : Nat) (hj : j <= Q) : Nonempty (Level (A i) j) := by
        apply Fintype.card_pos_iff.mp
        rw [card_level]
        exact Nat.choose_pos hj
      let w := Classical.choice (get k hi.le)
      let u := Classical.choice (get (k+1) hi)
      let v := Classical.choice (get (k-1) (by omega))
      refine split_pair f hf ha T ht z i b r c w u v
        (fun j m s => contraction F j (k+1) k s m)
        (fun l m t => creation F l k (k+1) m t)
        (fun j n s => contraction F j k (k-1) n s)
        (fun l n t => creation F l (k-1) k t n)
        (fun l j s t => upper F k l j s t) (fun l j s t => lower F k l j t s)
        ?hK ?hL ?split ?upper ?lower
      case hK => intro l j s t; rw [upper, Matrix.mul_apply]
      case hL =>
        intro l j s t
        rw [lower, Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
      case split =>
        intro l j s t
        rw [<- Matrix.add_apply, split_identity]
        by_cases h : l = j
        case pos => simp [h, Matrix.one_apply]
        case neg => simp [h]
      case upper =>
        rw [card_level, card_level]
        exact e.2.2.1.trans_eq (sub_zero c)
      case lower =>
        rw [card_level, card_level]
        exact e.2.2.2.trans_eq (zero_sub c)

end TensorGeometry.Classes

end
