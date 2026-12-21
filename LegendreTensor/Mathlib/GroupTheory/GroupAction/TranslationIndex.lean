/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# Indices forced by translations of a cocycle

A normal subgroup supplies translations. The subgroup defining a cover need
not be normal. Its index pays for all independent coordinates of the
translations that survive reduction modulo the chosen integer. An invariant
pairing gives a second obstruction through the local boundary equations.
-/

set_option autoImplicit false

namespace Subgroup

variable {G : Type*} [Group G]

/-- If K is normal, adjoining H on the right does not change the
number of cosets seen from K, even when H is not normal. -/
theorem relIndex_sup_of_normal_source (H K : Subgroup G) [K.Normal] :
    H.relIndex K = H.relIndex (Max.max K H) := by
  let L := Max.max K H
  have sub : K <= L := le_sup_left
  let inc : K -> L := fun k => Subtype.mk k.val (sub k.property)
  let small := QuotientGroup.leftRel (H.subgroupOf K)
  let large := QuotientGroup.leftRel (H.subgroupOf L)
  have compat (x y : K) : small.r x y <-> large.r (inc x) (inc y) := by
    unfold small large
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    rfl
  let f : Quotient small -> Quotient large :=
    Quotient.map inc (fun {x y} h => (compat x y).mp h)
  have inj : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro eq
        exact Quotient.sound ((compat x y).mpr (Quotient.exact eq))
  have onto : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      refine Exists.elim (mem_sup_of_normal_left.mp x.property) (fun k hk => ?_)
      refine Exists.elim hk.2 (fun h hh => ?_)
      let z : K := Subtype.mk k hk.1
      refine Exists.intro (Quotient.mk small z) (Quotient.sound ?_)
      apply QuotientGroup.leftRel_apply.mpr
      change Membership.mem H (Inv.inv k * x.val)
      rw [<- hh.2, inv_mul_cancel_left]
      exact hh.1
  exact Nat.card_congr (Equiv.ofBijective f (And.intro inj onto))

/-- A quotient of a normal subgroup which is invisible on the covering
subgroup gives a divisor of the full index. -/
theorem range_card_dvd_index_of_normal_source (H K : Subgroup G) [K.Normal]
    {W : Type*} [Group W] (f : MonoidHom K W)
    (kill : forall k : K, Membership.mem H k.val -> f k = 1) :
    Dvd.dvd (Nat.card f.range) H.index := by
  have h : H.subgroupOf K <= f.ker := fun k hk => MonoidHom.mem_ker.mpr (kill k hk)
  have b : Dvd.dvd (H.relIndex K) H.index := by
    rw [relIndex_sup_of_normal_source]
    exact relIndex_dvd_index_of_le le_sup_right
  rw [<- index_ker]
  exact dvd_trans (index_dvd_of_le h) b

/-- A second quotient already visible in the first image gives the same
index restriction. The source of the second quotient can be an integral lattice. -/
theorem quotient_card_dvd_index (H K : Subgroup G) [K.Normal]
    {W A Q : Type*} [Group W] [Group A] [Group Q] (f : MonoidHom K W)
    (kill : forall k : K, Membership.mem H k.val -> f k = 1)
    (s : MonoidHom A W) (q : MonoidHom A Q) (onto : Function.Surjective q)
    (seen : s.range <= f.range) (desc : s.ker <= q.ker) :
    Dvd.dvd (Nat.card Q) H.index := by
  have h := index_dvd_of_le desc
  rw [index_ker, index_ker, q.range_eq_top_of_surjective onto, card_top] at h
  exact dvd_trans h (dvd_trans (card_dvd_of_le seen)
    (range_card_dvd_index_of_normal_source H K f kill))

end Subgroup

namespace MonoidHom

open Multiplicative

variable {I : Type*}

/-- Reduce all integral coordinates after multiplying by a common scalar. -/
def scaledReduction (I : Type*) (d : Int) (N : Nat) :
    MonoidHom (Multiplicative (I -> Int)) (Multiplicative (I -> ZMod N)) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mk'
    (fun x : I -> Int => fun i => ((d * x i : Int) : ZMod N)) (by
      intro x y
      funext i
      simp only [Pi.add_apply, mul_add, Int.cast_add]))

/-- The unscaled reduction covers every tuple of residues. -/
theorem scaledReduction_one_surjective (I : Type*) (N : Nat) :
    Function.Surjective (scaledReduction I 1 N) := by
  intro y
  refine Exists.intro (ofAdd (fun i => (toAdd y i).cast)) ?_
  apply toAdd.injective
  funext i
  change ((1 * (toAdd y i).cast : Int) : ZMod N) = toAdd y i
  rw [one_mul, ZMod.intCast_zmod_cast]

/-- Every factor of the modulus surviving the common scale contributes
independently in each coordinate, including on nonnormal covers. -/
theorem scaled_index_dvd {G : Type*} [Group G] [Finite I]
    (H K : Subgroup G) [K.Normal] (f : MonoidHom K (Multiplicative (I -> Int)))
    (d : Int) (N q : Nat)
    (read : forall x : I -> Int, Exists fun k : K => forall i, toAdd (f k) i = d * x i)
    (kill : forall k : K, Membership.mem H k.val ->
      forall i, Dvd.dvd (N : Int) (toAdd (f k) i))
    (loss : forall z : Int, Dvd.dvd (N : Int) (d * z) -> Dvd.dvd (q : Int) z) :
    Dvd.dvd (q ^ Nat.card I) H.index := by
  have card : Nat.card (Multiplicative (I -> ZMod q)) = q ^ Nat.card I := by
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_zmod]
  rw [<- card]
  let F := (scaledReduction I 1 N).comp f
  have zero (k : K) (hk : Membership.mem H k.val) : F k = 1 := by
    apply toAdd.injective
    funext i
    change ((1 * toAdd (f k) i : Int) : ZMod N) = 0
    rw [one_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (kill k hk i)
  refine Subgroup.quotient_card_dvd_index H K F zero (scaledReduction I d N)
    (scaledReduction I 1 q) (scaledReduction_one_surjective I q) ?_ ?_
  case refine_1 =>
    intro y hy
    refine Exists.elim (mem_range.mp hy) (fun x hx => ?_)
    refine Exists.elim (read (toAdd x)) (fun k hk => mem_range.mpr (Exists.intro k ?_))
    rw [<- hx]
    apply toAdd.injective
    funext i
    change ((1 * toAdd (f k) i : Int) : ZMod N) = ((d * toAdd x i : Int) : ZMod N)
    rw [one_mul, hk i]
  case refine_2 =>
    intro x hx
    apply mem_ker.mpr
    apply toAdd.injective
    funext i
    have e := congrArg (fun y : Multiplicative (I -> ZMod N) => toAdd y i) (mem_ker.mp hx)
    change ((d * toAdd x i : Int) : ZMod N) = 0 at e
    change ((1 * toAdd x i : Int) : ZMod q) = 0
    rw [one_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (loss _
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))

end MonoidHom

namespace MulAction

variable {G L V : Type*} [Group G] [Group L] [AddCommGroup V]
    [DistribMulAction L V]

/-- If the value at g is fixed by its linear action and the cocycle vanishes
on J, a single positive multiple of that value, together with its entire
orbit, is realized on the kernel. The multiplier is at most the index
of the linear image of J. -/
theorem exists_translation_orbit (r : MonoidHom G L) (c : G -> V)
    (law : forall x y, c (x * y) = c x + HSMul.hSMul (r x) (c y))
    (J : Subgroup G) (zero : forall x, Membership.mem J x -> c x = 0)
    (fin : Not ((J.map r).index = 0))
    (g : G) (fix : HSMul.hSMul (r g) (c g) = c g) :
    Exists fun n : Nat => And (0 < n) (And (n <= (J.map r).index)
      (forall u : G, Exists fun k : r.ker =>
        c k.val = HSMul.hSMul n (HSMul.hSMul (r u) (c g)))) := by
  have power (n : Nat) : c (g ^ n) = HSMul.hSMul n (c g) := by
    induction n with
    | zero => rw [pow_zero, zero 1 J.one_mem, zero_smul]
    | succ n ih =>
      have fixed (m : Nat) : HSMul.hSMul (r g) (HSMul.hSMul m (c g)) =
          HSMul.hSMul m (c g) := by
        induction m with
        | zero => rw [zero_smul, smul_zero]
        | succ m hm => rw [succ_nsmul, smul_add, hm, fix]
      rw [pow_succ', law, ih, fixed, succ_nsmul, add_comm]
  refine Exists.elim (Subgroup.exists_pow_mem_of_index_ne_zero fin (r g))
    (fun n hn => Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ?_)))
  refine Exists.elim (Subgroup.mem_map.mp hn.2.2) (fun j hj => ?_)
  let z := g ^ n * Inv.inv j
  have rz : r z = 1 := by
    unfold z
    rw [map_mul, map_pow, map_inv, hj.2, mul_inv_cancel]
  have cz : c z = HSMul.hSMul n (c g) := by
    unfold z
    rw [law, zero _ (J.inv_mem hj.1), smul_zero, add_zero, power]
  intro u
  let k := u * z * Inv.inv u
  have rk : r k = 1 := by
    unfold k
    rw [map_mul, map_mul, rz, mul_one, map_inv, mul_inv_cancel]
  refine Exists.intro (Subtype.mk k (MonoidHom.mem_ker.mpr rk)) ?_
  have ck : c k = HSMul.hSMul (r u) (c z) := by
    have prod : k * u = u * z := by
      unfold k
      rw [inv_mul_cancel_right]
    have eq := congrArg c prod
    rw [law k u, rk, one_smul, law u z, add_comm (c u)] at eq
    exact add_right_cancel eq
  change c k = _
  rw [ck, cz]
  exact smul_comm (r u) n (c g)

/-- Read every integral tuple at one common scale from the orbit of a
translation. The linear readout may clear a lattice denominator. -/
theorem power_dvd_index_of_translation_orbit {I : Type*} [Finite I]
    (r : MonoidHom G L) (c : G -> V)
    (law : forall x y, c (x * y) = c x + HSMul.hSMul (r x) (c y))
    (J : Subgroup G) (zero : forall x, Membership.mem J x -> c x = 0)
    (fin : Not ((J.map r).index = 0))
    (g : G) (fix : HSMul.hSMul (r g) (c g) = c g)
    (P : AddMonoidHom V (I -> Int)) (d : Int)
    (axes : forall i : I, Exists fun u : G => forall j : I,
      And (j = i -> P (HSMul.hSMul (r u) (c g)) j = d)
        (Not (j = i) -> P (HSMul.hSMul (r u) (c g)) j = 0)) :
    Exists fun n : Nat => And (0 < n) (And (n <= (J.map r).index)
      (forall (H : Subgroup G) (N : Nat), 0 < N ->
        (forall k : r.ker, Membership.mem H k.val ->
          forall i, Dvd.dvd (N : Int) (P (c k.val) i)) ->
        Dvd.dvd ((N / Nat.gcd N ((n : Int) * d).natAbs) ^ Nat.card I) H.index)) := by
  classical
  let _ := Fintype.ofFinite I
  refine Exists.elim (exists_translation_orbit r c law J zero fin g fix) (fun n hn => ?_)
  refine Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ?_))
  let F : AddMonoidHom (Additive r.ker) (I -> Int) :=
    AddMonoidHom.mk' (fun k => P (c (Additive.toMul k).val)) (by
      intro x y
      let a := Additive.toMul x
      let b := Additive.toMul y
      change P (c (a.val * b.val)) = P (c a.val) + P (c b.val)
      rw [law, MonoidHom.mem_ker.mp a.property, one_smul, map_add])
  have axis (i : I) : Membership.mem F.range (Pi.single i (n * d)) := by
    refine Exists.elim (axes i) (fun u hu => ?_)
    refine Exists.elim (hn.2.2 u) (fun k hk => ?_)
    refine AddMonoidHom.mem_range.mpr (Exists.intro (Additive.ofMul k) ?_)
    change P (c k.val) = Pi.single i (n * d)
    rw [hk, map_nsmul]
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply]
    by_cases eq : j = i
    case pos => rw [ite_eq_left eq, (hu j).1 eq]
    case neg => rw [ite_eq_right eq, (hu j).2 eq, mul_zero]
  intro H N hN kill
  let q := N / Nat.gcd N ((n : Int) * d).natAbs
  have loss (z : Int) (hz : Dvd.dvd (N : Int) (n * d * z)) :
      Dvd.dvd (q : Int) z := by
    have h := Int.natAbs_dvd_natAbs.mpr hz
    rw [Int.natAbs_natCast, Int.natAbs_mul] at h
    rw [<- Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    refine (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_left _ hN)).mpr ?_
    rw [<- Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right _ _) h
  let f : MonoidHom r.ker (Multiplicative (I -> Int)) :=
    { toFun := fun k => Multiplicative.ofAdd (P (c k.val))
      map_one' := by
        change Multiplicative.ofAdd (P (c 1)) = 1
        rw [zero 1 J.one_mem, map_zero, ofAdd_zero]
      map_mul' := by
        intro k l
        change Multiplicative.ofAdd (P (c (k.val * l.val))) = _
        rw [law, MonoidHom.mem_ker.mp k.property, one_smul, map_add, ofAdd_add] }
  refine MonoidHom.scaled_index_dvd H r.ker f (n * d) N q ?_ kill loss
  intro x
  let w := fun i : I => HSMul.hSMul (x i) (Pi.single i (n * d) : I -> Int)
  have mem : Membership.mem F.range (Finset.univ.sum w) :=
    F.range.sum_mem (fun i _ => F.range.zsmul_mem (axis i) (x i))
  refine Exists.elim (AddMonoidHom.mem_range.mp mem) (fun k hk => ?_)
  refine Exists.intro (Additive.toMul k) ?_
  intro j
  change F k j = _
  let ev := Pi.evalAddMonoidHom (fun _ : I => Int) j
  change ev (F k) = _
  rw [hk, map_sum]
  have eq (i : I) : ev (w i) = if j = i then n * d * x i else 0 := by
    change (HSMul.hSMul (x i) (Pi.single i (n * d) : I -> Int)) j = _
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Pi.single_apply]
    by_cases h : j = i
    case pos => rw [ite_eq_left h, ite_eq_left h, mul_comm]
    case neg => rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have off (i : I) (_ : Membership.mem Finset.univ i) (ne : Not (i = j)) :
      ev (w i) = 0 := by rw [eq, ite_eq_right (Ne.symm ne)]
  rw [Finset.sum_eq_single j off (by simp), eq, ite_eq_left rfl]

section Pairing

variable {I A : Type*} [AddCommGroup A] [DistribMulAction G V]

/-- A pairing of local cocycle values with their boundary lifts. In the
parabolic cup formula P supplies the transported prefix of the preceding
values. Only additivity of this operator is needed for scaling. -/
def parabolicSum [Fintype I] (B : AddMonoidHom V (AddMonoidHom V A))
    (g : I -> G) (P : AddMonoidHom (I -> V) (I -> V)) (v w : I -> V) : A :=
  Finset.univ.sum fun i => B (v i + (HSMul.hSMul (g i) (P v i) - P v i)) (w i)

/-- An invariant pairing kills the ambiguity between lifts with
the same displacement. -/
theorem pairing_sub_eq_of_displacement (B : AddMonoidHom V (AddMonoidHom V A))
    (inv : forall (g : G) (x y : V), B (HSMul.hSMul g x) (HSMul.hSMul g y) = B x y)
    (g : G) {u w : V} (eq : HSMul.hSMul g u - u = HSMul.hSMul g w - w)
    (x : V) : B (HSMul.hSMul g x - x) u = B (HSMul.hSMul g x - x) w := by
  have fix : HSMul.hSMul g (u - w) = u - w := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      rw [sub_eq_sub_iff_add_eq_add] at eq
      rw [add_comm (HSMul.hSMul g w) u] at eq
      exact eq)
  apply sub_eq_zero.mp
  rw [<- map_sub, map_sub B, AddMonoidHom.sub_apply]
  exact sub_eq_zero.mpr (by
    have h := inv g x (u - w)
    rw [fix] at h
    exact h)

/-- Two scaled local equations give a squared gain in the numerator
and a single cost for clearing the lifts. Neither lift is required
to be unique, and no invertibility of the scales is used. -/
theorem parabolicSum_scale [Fintype I] (B : AddMonoidHom V (AddMonoidHom V A))
    (inv : forall (g : G) (x y : V), B (HSMul.hSMul g x) (HSMul.hSMul g y) = B x y)
    (g : I -> G) (P : AddMonoidHom (I -> V) (I -> V))
    (v w y : I -> V) (a b : Nat)
    (hw : forall i, HSMul.hSMul (g i) (w i) - w i = HSMul.hSMul a (v i))
    (hy : forall i, HSMul.hSMul (g i) (y i) - y i = HSMul.hSMul b (v i)) :
    HSMul.hSMul b (parabolicSum B g P (HSMul.hSMul a v) w) =
      HSMul.hSMul (a * a) (parabolicSum B g P v y) := by
  unfold parabolicSum
  rw [<- Finset.sum_nsmul, <- Finset.sum_nsmul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have scale (x : V) (n : Nat) :
      HSMul.hSMul (g i) (HSMul.hSMul n x) - HSMul.hSMul n x =
        HSMul.hSMul n (HSMul.hSMul (g i) x - x) := by
    rw [smul_comm (g i) n, nsmul_sub]
  have same : HSMul.hSMul (g i) (HSMul.hSMul b (w i)) - HSMul.hSMul b (w i) =
      HSMul.hSMul (g i) (HSMul.hSMul a (y i)) - HSMul.hSMul a (y i) := by
    rw [scale, scale, hw, hy, smul_comm b a]
  have e := pairing_sub_eq_of_displacement B inv (g i) same
    (w i + HSMul.hSMul a (P v i))
  have form : HSMul.hSMul (g i) (w i + HSMul.hSMul a (P v i)) -
      (w i + HSMul.hSMul a (P v i)) =
      HSMul.hSMul a (v i + (HSMul.hSMul (g i) (P v i) - P v i)) := by
    rw [smul_add, add_sub_add_comm, hw, scale, nsmul_add]
  rw [form] at e
  rw [map_nsmul P, Pi.smul_apply, Pi.smul_apply, scale, <- nsmul_add,
    <- map_nsmul, e, map_nsmul B, AddMonoidHom.nsmul_apply, map_nsmul, mul_smul]

end Pairing

end MulAction
