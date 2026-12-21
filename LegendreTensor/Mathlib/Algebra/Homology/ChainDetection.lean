/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Data.ZMod.Basic

/-!
# Integral detection by modular chains

If a modular cycle has boundary N times b, the class of b modulo
integral boundaries records the obstruction to lifting. A pairing
that vanishes modulo N on integral cycles must read all modular
chains through a single additive character of these obstructions.

For a filtration of torsion-free quotients, reverse maps with prescribed
multipliers bound the precision lost in descending the filtration. A
single sharp division and a scaling isomorphism force exact thresholds.
-/

set_option autoImplicit false

namespace AddMonoidHom

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Boundaries after division by the modulus. -/
def dividedBoundaries (d : AddMonoidHom A B) (N : Nat) : AddSubgroup B where
  carrier := {b | Membership.mem d.range (HSMul.hSMul N b)}
  zero_mem' := by
    rw [Set.mem_ofPred, smul_zero]
    exact d.range.zero_mem
  add_mem' := by
    intro b c hb hc
    rw [Set.mem_ofPred, smul_add]
    exact d.range.add_mem hb hc
  neg_mem' := by
    intro b hb
    rw [Set.mem_ofPred, smul_neg]
    exact d.range.neg_mem hb

/-- The same character must work for every chain. It kills integral boundaries. -/
theorem cycle_divisibility_iff_character (d : AddMonoidHom A B)
    (p : AddMonoidHom A Int) (N : Nat) :
    (forall z, d z = 0 -> Dvd.dvd (N : Int) (p z)) <->
      Exists fun f : AddMonoidHom (d.dividedBoundaries N) (ZMod N) =>
        And (forall b : d.dividedBoundaries N, Membership.mem d.range b.val -> f b = 0)
          (forall x (b : d.dividedBoundaries N), d x = HSMul.hSMul N b.val ->
            f b = (p x : ZMod N)) := by
  constructor
  case mp =>
    intro h
    have lifts (b : d.dividedBoundaries N) :
        Exists fun x => d x = HSMul.hSMul N b.val := b.property
    choose s hs using lifts
    let F := fun b => (p (s b) : ZMod N)
    have read (x : A) (b : d.dividedBoundaries N) (hx : d x = HSMul.hSMul N b.val) :
        F b = (p x : ZMod N) := by
      have hz : d (s b - x) = 0 := by rw [map_sub, hs, hx, sub_self]
      have w := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h _ hz)
      rw [map_sub, Int.cast_sub] at w
      exact sub_eq_zero.mp w
    have add (b c : d.dividedBoundaries N) : F (b + c) = F b + F c := by
      have e : d (s b + s c) = HSMul.hSMul N (b + c).val := by
        rw [map_add, hs, hs, <- smul_add]
        rfl
      rw [read _ _ e, map_add, Int.cast_add]
    refine Exists.intro (AddMonoidHom.mk' F add) (And.intro ?_ read)
    intro b hb
    refine Exists.elim (mem_range.mp hb) (fun y hy => ?_)
    have eq : d (HSMul.hSMul N y) = HSMul.hSMul N b.val := by rw [map_nsmul, hy]
    change F b = 0
    rw [read _ _ eq, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul]
  case mpr =>
    intro h
    refine Exists.elim h (fun f hf => ?_)
    intro z hz
    have e : d z = HSMul.hSMul N (0 : d.dividedBoundaries N).val := by
      change d z = HSMul.hSMul N (0 : B)
      rw [hz, smul_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((hf.2 z 0 e).symm.trans (map_zero f))

/-- Charge only the order needed to fill the divided boundary of this chain. -/
theorem detect_cycle (d : AddMonoidHom A B) (p : AddMonoidHom A Int)
    {x : A} {b : B} {N m : Nat} (hx : d x = HSMul.hSMul N b)
    (fill : Membership.mem d.range (HSMul.hSMul m b))
    (signal : Not (Dvd.dvd (N : Int) ((m : Int) * p x))) :
    Exists fun z => And (d z = 0) (Not (Dvd.dvd (N : Int) (p z))) := by
  refine Exists.elim (mem_range.mp fill) (fun u hu => ?_)
  refine Exists.intro (HSMul.hSMul m x - HSMul.hSMul N u) ?_
  constructor
  case left =>
    rw [map_sub, map_nsmul, map_nsmul, hx, hu, smul_comm m N b, sub_self]
  case right =>
    rw [map_sub, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    intro h
    exact signal ((dvd_sub_left (dvd_mul_right (N : Int) (p u))).mp h)

/-- Detection at arbitrarily large dyadic moduli is equivalent to a
nonvanishing integral pairing. The filling multiplier can vary with the chain. -/
theorem nonzero_cycle_iff_dyadic (d : AddMonoidHom A B) (p : AddMonoidHom A Int) :
    (Exists fun z => And (d z = 0) (Not (p z = 0))) <->
      forall T : Nat, Exists fun t : Nat => And (T <= t)
        (Exists fun x : A => Exists fun b : B => Exists fun m : Nat =>
          And (d x = HSMul.hSMul ((2 : Nat) ^ t) b)
            (And (Membership.mem d.range (HSMul.hSMul m b))
              (Not (Dvd.dvd (((2 : Nat) ^ t : Nat) : Int) ((m : Int) * p x))))) := by
  constructor
  case mp =>
    intro h T
    refine Exists.elim h (fun z hz => ?_)
    let t := T + (p z).natAbs
    refine Exists.intro t (And.intro (Nat.le_add_right _ _) ?_)
    refine Exists.intro z (Exists.intro 0 (Exists.intro 1 ?_))
    rw [hz.1, smul_zero, smul_zero, Nat.cast_one, one_mul]
    refine And.intro rfl (And.intro d.range.zero_mem ?_)
    intro hdiv
    apply hz.2
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv ?_
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self
  case mpr =>
    intro h
    refine Exists.elim (h 0) (fun t ht => ?_)
    refine Exists.elim ht.2 (fun x hx => ?_)
    refine Exists.elim hx (fun b hb => ?_)
    refine Exists.elim hb (fun m hm => ?_)
    refine Exists.elim (detect_cycle d p hm.1 hm.2.1 hm.2.2) (fun z hz => ?_)
    refine Exists.intro z (And.intro hz.1 (fun hzero => hz.2 ?_))
    rw [hzero]
    exact dvd_zero _

/-- Divisibility of a class by the specified power of a natural number. -/
def HasDivision (p s : Nat) (x : A) : Prop :=
  Exists fun y : A => x = HSMul.hSMul (p ^ s) y

/-- Transport a division through an additive comparison. -/
theorem HasDivision.map {p s : Nat} {x : A} (h : HasDivision p s x)
    (f : AddMonoidHom A B) : HasDivision p s (f x) := by
  refine Exists.elim h (fun y hy => Exists.intro (f y) ?_)
  rw [hy, map_nsmul]

/-- A multiplier prime to the base can be discarded by Bezout. -/
theorem HasDivision.cancel_coprime {p s k : Nat} {x : A}
    (h : HasDivision p s (HSMul.hSMul k x)) (hk : Nat.Coprime k p) :
    HasDivision p s x := by
  refine Exists.elim h (fun y hy => ?_)
  have e := Nat.gcd_eq_gcd_ab k (p ^ s)
  rw [(hk.pow_right s).gcd_eq_one, Nat.cast_one] at e
  refine Exists.intro (HSMul.hSMul (Nat.gcdA k (p ^ s)) y +
    HSMul.hSMul (Nat.gcdB k (p ^ s)) x) ?_
  calc
    x = HSMul.hSMul (1 : Int) x := (one_smul _ _).symm
    _ = _ := by
      rw [e, add_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul,
        Nat.cast_smul_eq_nsmul, smul_comm k, hy, smul_comm _ (p ^ s), smul_add]

/-- Cancel a common power in a torsion-free group. -/
theorem HasDivision.cancel_power [IsAddTorsionFree A] {p n s : Nat} {x : A}
    (h : HasDivision p (n + s) (HSMul.hSMul (p ^ n) x)) (hp : 0 < p) :
    HasDivision p s x := by
  refine Exists.elim h (fun y hy => Exists.intro y ?_)
  rw [pow_add, mul_smul] at hy
  exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
    (pow_ne_zero n hp.ne') (add_comm _ _) hy

/-- A larger exponent supplies every smaller one. -/
theorem HasDivision.weaken {p s t : Nat} {x : A} (h : HasDivision p s x)
    (hle : t <= s) : HasDivision p t x := by
  refine Exists.elim h (fun y hy => Exists.intro (HSMul.hSMul (p ^ (s - t)) y) ?_)
  rw [hy, <- mul_smul, <- pow_add, Nat.add_sub_of_le hle]

section Filtration

variable {M : Nat -> Type*} [forall i, AddCommGroup (M i)]
  [forall i, IsAddTorsionFree (M i)] {x : forall i, M i}

/-- Descending from layer b to a costs at most the number of multiples
of p in (a,b] when b is below p squared. A strip containing no multiple
has no size restriction. Only the reverse comparison on x is needed. -/
theorem HasDivision.descend {p a b r s : Nat} (hp : Nat.Prime p)
    (back : forall i, Exists fun g : AddMonoidHom (M (i + 1)) (M i) =>
      g (x (i + 1)) = HSMul.hSMul (i + 1) (x i))
    (hab : a <= b) (hrange : Or (b < p * p) (a / p = b / p))
    (hcost : r + b / p <= s + a / p) (hb : HasDivision p s (x b)) :
    HasDivision p r (x a) := by
  induction b, hab using Nat.le_induction generalizing s with
  | base => exact hb.weaken (by omega)
  | succ i hai ih =>
    refine Exists.elim (back i) (fun g hg => ?_)
    have hx := hb.map g
    rw [hg] at hx
    have hlow : a / p <= i / p := Nat.div_le_div_right hai
    by_cases hd : Dvd.dvd p (i + 1)
    case neg =>
      rw [Nat.succ_div_of_not_dvd hd] at hcost hrange
      exact ih (by omega) hcost (hx.cancel_coprime (hp.coprime_iff_not_dvd.mpr hd).symm)
    case pos =>
      have he := Nat.succ_div_of_dvd hd
      have hlt : (i + 1) / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd) hp.pos
      have hunit := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)
      have hm : p * ((i + 1) / p) = i + 1 := Nat.mul_div_cancel' hd
      have hh : HasDivision p (1 + (s - 1))
          (HSMul.hSMul (p ^ 1) (HSMul.hSMul ((i + 1) / p) (x i))) := by
        rw [pow_one, <- mul_smul, hm]
        exact hx.weaken (by omega)
      exact ih (by omega) (s := s - 1) (by omega)
        ((hh.cancel_power hp.pos).cancel_coprime hunit.symm)

omit [forall i, IsAddTorsionFree (M i)] in
/-- Divisions persist under the forward maps. -/
theorem HasDivision.advance {p a b s : Nat}
    (forward : forall i, Exists fun f : AddMonoidHom (M i) (M (i + 1)) =>
      f (x i) = x (i + 1))
    (hab : a <= b) (ha : HasDivision p s (x a)) : HasDivision p s (x b) := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ i _ ih =>
    refine Exists.elim (forward i) (fun f hf => ?_)
    rw [<- hf]
    exact ih.map f

/-- A primitive initial class and a single sharp division at layer n*p
force every intermediate threshold. No self-similarity is needed. -/
theorem HasDivision.first_threshold {p n j m : Nat} (hp : Nat.Prime p) (hn : n < p)
    (forward : forall i, Exists fun f : AddMonoidHom (M i) (M (i + 1)) =>
      f (x i) = x (i + 1))
    (back : forall i, Exists fun g : AddMonoidHom (M (i + 1)) (M i) =>
      g (x (i + 1)) = HSMul.hSMul (i + 1) (x i))
    (primitive : Not (HasDivision p 1 (x 0))) (seed : HasDivision p n (x (n * p)))
    (hj : j <= n) : HasDivision p j (x m) <-> j * p <= m := by
  have hn' := Nat.mul_lt_mul_of_pos_right hn hp.pos
  have hj' := Nat.mul_le_mul_right p hj
  constructor
  case mp =>
    intro h
    by_contra hlt
    have hdiv := (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.lt_of_not_ge hlt)
    apply primitive
    exact descend hp back (Nat.zero_le _) (Or.inl (by omega))
      (by rw [Nat.zero_div]
          omega) h
  case mpr =>
    intro h
    apply advance forward h
    apply descend hp back hj' (Or.inl hn') _ seed
    rw [Nat.mul_div_cancel _ hp.pos, Nat.mul_div_cancel _ hp.pos, Nat.add_comm]

/-- Suppose scaling the index by p eventually transports a class by an
additive equivalence followed by multiplication by p^n. The first sharp
division then determines the entire filtration, including the indices
strictly between consecutive multiples of p. -/
theorem HasDivision.threshold {p n j : Nat} (hp : Nat.Prime p) (hn : n < p)
    (forward : forall i, Exists fun f : AddMonoidHom (M i) (M (i + 1)) =>
      f (x i) = x (i + 1))
    (back : forall i, Exists fun g : AddMonoidHom (M (i + 1)) (M i) =>
      g (x (i + 1)) = HSMul.hSMul (i + 1) (x i))
    (scale : forall i, p - 1 <= i -> Exists fun e : AddEquiv (M i) (M (i * p)) =>
      x (i * p) = HSMul.hSMul (p ^ n) (e (x i)))
    (primitive : Not (HasDivision p 1 (x 0))) (seed : HasDivision p n (x (n * p)))
    (hj : 0 < j) (hjn : j <= n) (t m : Nat) :
    HasDivision p (t * n + j) (x m) <-> j * p ^ (t + 1) <= m := by
  induction t generalizing m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, pow_one]
    exact first_threshold hp hn forward back primitive seed hjn
  | succ t ih =>
    have hmin : p - 1 < j * p ^ (t + 1) := by
      have hpos := Nat.mul_pos hj (Nat.pow_pos (n := t) hp.pos)
      rw [pow_succ, <- Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.sub_one_lt hp.ne_zero) (Nat.le_mul_of_pos_left _ hpos)
    have step (i : Nat) (hi : p - 1 <= i) :
        HasDivision p (n + (t * n + j)) (x (i * p)) <-> j * p ^ (t + 1) <= i := by
      refine Exists.elim (scale i hi) (fun e he => ?_)
      rw [he, <- ih i]
      constructor
      case mp =>
        intro h
        have h' := (h.cancel_power hp.pos).map e.symm.toAddMonoidHom
        change HasDivision p (t * n + j) (e.symm (e (x i))) at h'
        rw [e.symm_apply_apply] at h'
        exact h'
      case mpr =>
        intro h
        refine Exists.elim (h.map e.toAddMonoidHom) (fun y hy => Exists.intro y ?_)
        rw [pow_add, mul_smul, <- hy]
        rfl
    rw [Nat.succ_mul, Nat.add_comm (t * n), Nat.add_assoc, pow_succ p (t + 1),
      <- Nat.mul_assoc, <- Nat.le_div_iff_mul_le hp.pos]
    constructor
    case mp =>
      intro h
      have hm := Nat.div_mul_le_self m p
      have h' := descend hp back hm (Or.inr (Nat.mul_div_cancel _ hp.pos))
        (r := n + (t * n + j)) (by rw [Nat.mul_div_cancel _ hp.pos]) h
      by_cases hlarge : p - 1 <= m / p
      case pos => exact (step _ hlarge).mp h'
      case neg =>
        have hle := Nat.mul_le_mul_right p (Nat.le_of_not_ge hlarge)
        exact False.elim (Nat.not_le.mpr hmin
          ((step _ (Nat.le_refl _)).mp (advance forward hle h')))
    case mpr =>
      intro h
      exact advance forward (Nat.div_mul_le_self m p)
        ((step _ (Nat.le_trans (Nat.le_of_lt hmin) h)).mpr h)

end Filtration

/-- A moving class in an ambient group need not be fixed under the
comparison or even belong to the reference lattice. At scale i either
one returns to the reference lattice for q i digits, when q i is small,
or one advances the orbit at cost n. The sum caps the charge at each
scale separately. No inverse or surjectivity of the comparison is needed. -/
theorem orbit_division_bound (p n : Nat) (q : Nat -> Nat)
    (L : Nat -> AddSubgroup A) (R : AddSubgroup A)
    (F : AddMonoidHom A A) (x : Nat -> A)
    (orbit : forall i, x (i + 1) = F (x i))
    (unit : forall i y, Membership.mem R y -> Not (x i = HSMul.hSMul p y))
    (small : forall i, q i <= n -> forall y, Membership.mem (L i) y ->
      Membership.mem R (HSMul.hSMul (p ^ q i) y))
    (next : forall i y, Membership.mem (L i) y ->
      Membership.mem (L (i + 1)) (HSMul.hSMul (p ^ n) (F y)))
    (k a s : Nat) (stop : q (a + k) = 0) {z : A}
    (hz : Membership.mem (L a) z) (h : x a = HSMul.hSMul (p ^ s) z) :
    s <= Finset.sum (Finset.range k) (fun i => min n (q (a + i))) := by
  have localBound (b t : Nat) (hb : q b <= n) (v : A) (hv : Membership.mem (L b) v)
      (he : x b = HSMul.hSMul (p ^ t) v) : t <= q b := by
    by_contra hgt
    have eq : t = (1 + (t - (q b + 1))) + q b := by omega
    apply unit b _ (R.nsmul_mem (small b hb v hv) (p ^ (t - (q b + 1))))
    conv => lhs; rw [he, eq]
    rw [pow_add, pow_add, pow_one, mul_smul, mul_smul]
  induction k generalizing a s z with
  | zero =>
    rw [Nat.add_zero] at stop
    rw [Finset.sum_range_zero]
    exact (localBound a s (by omega) z hz h).trans (Nat.le_of_eq stop)
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.add_zero]
    by_cases hs : q a <= n
    case pos =>
      rw [Nat.min_eq_right hs]
      exact (localBound a s hs z hz h).trans (Nat.le_add_left _ _)
    case neg =>
      rw [Nat.min_eq_left (by omega)]
      by_cases hsn : s <= n
      case pos => exact hsn.trans (Nat.le_add_left _ _)
      case neg =>
        have step : x (a + 1) =
            HSMul.hSMul (p ^ (s - n)) (HSMul.hSMul (p ^ n) (F z)) := by
          rw [orbit, h, map_nsmul, <- mul_smul, <- pow_add, Nat.sub_add_cancel (by omega)]
        have ht := ih (a + 1) (s - n) (by rw [show a + 1 + k = a + (k + 1) by omega]
                                          exact stop) (next a z hz) step
        have eq (i : Nat) : a + 1 + i = a + (i + 1) := by omega
        simp only [eq] at ht
        exact (Nat.sub_le_iff_le_add).mp ht

/-- In a multi-indexed filtration, a simultaneous comparison costs n
regardless of the number of coordinates. Below p squared one can
instead pay for the individual multiples of p. The smaller charge
applies at each scale, including for unequal coordinates. -/
theorem multidegree_division_bound {I : Type*} [Fintype I]
    {p n : Nat} (hn : n < p) (M : (I -> Nat) -> AddSubgroup A)
    (F : AddMonoidHom A A) (x : Nat -> A)
    (orbit : forall i, x (i + 1) = F (x i))
    (unit : forall i y, Membership.mem (M 0) y -> Not (x i = HSMul.hSMul p y))
    (small : forall b : I -> Nat, (forall i, b i < p * p) ->
      forall y, Membership.mem (M b) y ->
      Membership.mem (M 0)
        (HSMul.hSMul (p ^ Finset.sum Finset.univ (fun i => b i / p)) y))
    (strip : forall b : I -> Nat, M b <= M (fun i => b i / p * p))
    (scale : forall (b : I -> Nat) y, Membership.mem (M (fun i => b i * p)) y ->
      Membership.mem (M b) (HSMul.hSMul (p ^ n) (F y)))
    (m : I -> Nat) (k s : Nat) (stop : forall i, m i < p ^ (k + 1))
    {z : A} (hz : Membership.mem (M m) z) (h : x 0 = HSMul.hSMul (p ^ s) z) :
    s <= Finset.sum (Finset.range k) (fun r =>
      min n (Finset.sum Finset.univ (fun i => m i / p ^ (r + 1)))) := by
  let b (r : Nat) (i : I) := m i / p ^ r
  let q (r : Nat) := Finset.sum Finset.univ (fun i => b r i / p)
  have shift (r : Nat) (i : I) : b r i / p = m i / p ^ (r + 1) := by
    rw [pow_succ, <- Nat.div_div_eq_div_mul]
  have short (r : Nat) (hr : q r <= n) (i : I) : b r i < p * p := by
    have le : b r i / p <= q r :=
      Finset.single_le_sum (f := fun j => b r j / p)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.div_lt_iff_lt_mul (Nat.lt_of_le_of_lt (Nat.zero_le n) hn)).mp
      (Nat.lt_of_le_of_lt (le.trans hr) hn)
  have advance (r : Nat) (y : A) (hy : Membership.mem (M (b r)) y) :
      Membership.mem (M (b (r + 1))) (HSMul.hSMul (p ^ n) (F y)) := by
    apply scale
    have he : b (r + 1) = fun i => b r i / p := funext (fun i => (shift r i).symm)
    rw [he]
    exact strip (b r) hy
  have hend : q (0 + k) = 0 := by
    rw [Nat.zero_add]
    exact Finset.sum_eq_zero (fun i _ => (shift k i).trans (Nat.div_eq_of_lt (stop i)))
  have hz' : Membership.mem (M (b 0)) z := by simpa only [b, pow_zero, Nat.div_one] using hz
  have bound := orbit_division_bound p n q (fun r => M (b r)) (M 0) F x orbit unit
    (fun r hr => small _ (short r hr)) advance k 0 s hend hz' h
  simpa only [Nat.zero_add, q, shift] using bound

end AddMonoidHom
