/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
# Integer weights for copying a shared label

After the extraction in the copying lemma of Euclidean geometry in
the asymptotic spectrum of tensors (Proposition 5.2), all symbols lie
between zero and B. The extracted support imposes just one equation.
A single exposed layer must retain every pair of independent labels.
We characterize the possible integer weights at the new site for
every number of old readers, including a single one.
-/

set_option autoImplicit false

namespace TensorGeometry.CopyWeight

variable {J : Type*} {B h g v p : Int} {Z : Int -> Int}

/-- Local potential of each nondistinguished reader. -/
def potential (p u : Int) : Int := (u - 1) * u / 2 - p * u

private theorem twice (p u : Int) :
    2 * potential p u = (u - 1) * u - 2 * p * u := by
  have h := Int.even_mul_succ_self (u - 1)
  rw [sub_add_cancel] at h
  unfold potential
  rw [mul_sub, Int.two_mul_ediv_two_of_even h, mul_assoc]

/-- On the extracted support the sum of the local potentials has a
    linear part and an exact sum of squared differences. -/
theorem expansion (s : Finset J) (u : J -> Int) (p v d : Int)
    (eq : d = s.sum fun j => u j - v) :
    2 * (s.sum fun j => potential p (u j) - potential p v) =
      (2*v-1-2*p)*d + s.sum fun j => (u j-v)^2 := by
  rw [eq, Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, twice, twice]
  ring

/-- A difference condition on the new site, expressed using the
    incoming and outgoing secant slopes at one old label. -/
def Separates (B shift : Int) (Z : Int -> Int) (h p : Int) : Prop :=
  (forall g, h < g -> g <= B -> (p+1)*(g-h) <= Z g - Z h) /\
    (forall g, 0 <= g -> g < h -> (p-shift)*(g-h) <= Z g - Z h)

private theorem linear_bound (hp : Separates B B Z h p)
    (hg : 0 <= g) (hg' : g <= B) (hv : 0 <= v) (hv' : v <= B) :
    abs (g-h) <= 2*(Z g-Z h)+(2*v-1-2*p)*(g-h) := by
  rcases lt_trichotomy h g with lt | same | gt
  case inl =>
    rw [abs_of_nonneg (by omega : 0 <= g-h)]
    have t := mul_nonneg hv (by omega : 0 <= g-h)
    linarith only [hp.1 g lt hg', t]
  case inr.inl => simp [same]
  case inr.inr =>
    rw [abs_of_nonpos (by omega : g-h <= 0)]
    have t := mul_nonneg (by omega : 0 <= B-v) (by omega : 0 <= h-g)
    linarith only [hp.2 g hg gt, t]

/-- Quantitative separation by local weights. The subtractions at v
    are all assigned to the distinguished reader. -/
theorem gap (s : Finset J) (u : J -> Int) (hp : Separates B B Z h p)
    (hg : 0 <= g) (hg' : g <= B) (hv : 0 <= v) (hv' : v <= B)
    (eq : g-h = s.sum fun j => u j-v) :
    abs (g-h) + (s.sum fun j => (u j-v)^2) <=
      2 * (Z g - Z h + s.sum fun j => potential p (u j) - potential p v) := by
  rw [mul_add, expansion s u p v _ eq, <- add_assoc]
  exact add_le_add_left (linear_bound hp hg hg' hv hv') _

/-- The zero layer keeps every independent pair of common labels
    and nothing else. -/
theorem zero_iff (s : Finset J) (u : J -> Int) (hp : Separates B B Z h p)
    (hg : 0 <= g) (hg' : g <= B) (hv : 0 <= v) (hv' : v <= B)
    (eq : g-h = s.sum fun j => u j-v) :
    (Z g - Z h + s.sum (fun j => potential p (u j) - potential p v) = 0) <->
      g = h /\ forall j, Membership.mem s j -> u j = v := by
  constructor
  case mp =>
    intro hz
    have b := gap s u hp hg hg' hv hv' eq
    rw [hz, mul_zero] at b
    have nn : 0 <= s.sum (fun j => (u j-v)^2) :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have ab := le_abs_self (g-h)
    have ba := neg_le_abs (g-h)
    have z : s.sum (fun j => (u j-v)^2) = 0 := by omega
    refine And.intro (by omega) fun j hj => ?_
    have van := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (u i-v))).mp z j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp van)
  case mpr =>
    intro hkeep
    rw [hkeep.1, sub_self, zero_add]
    exact Finset.sum_eq_zero fun j hj => by rw [hkeep.2 j hj, sub_self]

variable {shift : Int}

/-- A gap of at least shift + 1 between consecutive slopes of Z. -/
def Curved (B shift : Int) (Z : Int -> Int) : Prop :=
  forall h, 0 < h -> h < B -> shift+1 <= (Z (h+1)-Z h) - (Z h-Z (h-1))

private theorem slopes (hz : Curved B shift Z) (hw : 0 <= shift) {a b : Int} (ha : 0 <= a)
    (hab : a <= b) (hb : b < B) : Z (a+1)-Z a <= Z (b+1)-Z b := by
  induction b, hab using Int.leInduction with
  | base => exact le_rfl
  | succ t ht ih =>
    have k := hz (t+1) (by omega) hb
    rw [add_sub_cancel_right] at k
    have := ih (by omega)
    omega

private theorem secant {a b m : Int} (hab : a <= b)
    (bound : forall i, a <= i -> i < b -> m <= Z (i+1)-Z i) :
    m*(b-a) <= Z b - Z a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ t ht ih =>
    have k := ih (fun i hi hi' => bound i hi (by omega))
    have l := bound t ht (by omega)
    linarith only [k, l]

/-- Choose the separating slope for each h, including the endpoints. -/
theorem Curved.separates (hz : Curved B shift Z) (hw : 0 <= shift) (hh : 0 <= h) (hh' : h <= B) :
    Exists fun p => Separates B shift Z h p := by
  let p := if h = 0 then Z 1 - Z 0 - 1 else Z h - Z (h-1) + shift
  refine Exists.intro p ?_
  constructor
  case left =>
    intro g hg hg'
    apply secant (le_of_lt hg)
    intro i hi hi'
    have m := slopes hz hw hh hi (by omega)
    unfold p
    split
    case isTrue h0 =>
      subst h
      rw [zero_add] at m
      omega
    case isFalse hn =>
      have := hz h (by omega) (by omega)
      omega
  case right =>
    intro g hg hg'
    have k : (shift-p)*(h-g) <= -Z h - -Z g := by
      apply secant (Z := fun i => -Z i) (le_of_lt hg')
      intro i hi hi'
      have m := slopes hz hw (by omega : 0 <= i) (by omega : i <= h-1) (by omega)
      rw [sub_add_cancel] at m
      have hn : Not (h = 0) := by omega
      unfold p
      rw [ite_eq_right hn]
      omega
    linarith only [k]

/-- Strict separation after subtracting the equality at (h,v).
    In particular the first reader's weight is already determined. -/
def Exposes (s : Finset J) (B : Int) (Z : Int -> Int) (h : Int)
    (C : J -> Int -> Int) : Prop :=
  forall g v : Int, 0 <= g -> g <= B -> 0 <= v -> v <= B ->
    forall u : J -> Int, (forall i, Membership.mem s i -> 0 <= u i /\ u i <= B) ->
      g-h = s.sum (fun i => u i-v) ->
      Not (g = h /\ forall j, Membership.mem s j -> u j = v) ->
      0 < Z g - Z h + s.sum (fun j => C j (u j) - C j v)

/-- Sufficiency with the same potential at every other reader. -/
theorem Curved.exposes (hz : Curved B B Z) (s : Finset J) (hh : 0 <= h) (hh' : h <= B) :
    Exists fun C => Exposes s B Z h C := by
  let p := (hz.separates (by omega) hh hh').choose
  have hp : Separates B B Z h p := (hz.separates (by omega) hh hh').choose_spec
  refine Exists.intro (fun _ => potential p) ?_
  intro g v hg hg' hv hv' u _ eq bad
  have b := gap s u hp hg hg' hv hv' eq
  have n := mt (zero_iff s u hp hg hg' hv hv' eq).mp bad
  have t : 0 <= s.sum (fun j => (u j-v)^2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := abs_nonneg (g-h)
  change 0 < Z g - Z h + s.sum (fun j => potential p (u j) - potential p v)
  omega

variable {s : Finset J} {C : J -> Int -> Int}

private theorem single (he : Exposes s B Z h C) {j : J} (hj : Membership.mem s j)
    {a : Int} (hg : 0 <= g) (hg' : g <= B) (hv : 0 <= v) (hv' : v <= B)
    (ha : 0 <= a) (ha' : a <= B) (hw : g-h = a-v) (hne : Not (g = h)) :
    0 < Z g - Z h + (C j a - C j v) := by
  classical
  let u := fun i => if i = j then a else v
  have hu (i) (_ : Membership.mem s i) : 0 <= u i /\ u i <= B := by
    unfold u
    split <;> omega
  have evalAt (F : J -> Int -> Int) :
      s.sum (fun i => F i (u i) - F i v) = F j a - F j v := by
    rw [Finset.sum_eq_single j]
    next => simp [u]
    next =>
      intro i _ hi
      simp [u, hi]
    next => exact fun hn => False.elim (hn hj)
  have e : g-h = s.sum (fun i => u i - v) :=
    hw.trans (evalAt (fun _ t => t)).symm
  have t := he g v hg hg' hv hv' u hu e (fun m => hne m.1)
  rw [evalAt C] at t
  exact t

private theorem pair (he : Exposes s B Z h C) (hh : 0 <= h) (hh' : h <= B)
    {j k : J} (hj : Membership.mem s j) (hk : Membership.mem s k) (hne : Not (j = k))
    (hv : 0 < v) (hv' : v < B) :
    1 + (C k v - C k (v-1)) <= C j (v+1) - C j v := by
  classical
  let u := fun i => if i = j then v+1 else if i = k then v-1 else v
  have hu (i) (_ : Membership.mem s i) : 0 <= u i /\ u i <= B := by
    unfold u
    split
    next => omega
    next => split <;> omega
  have evalAt (F : J -> Int -> Int) :
      s.sum (fun i => F i (u i) - F i v) =
        (F j (v+1) - F j v) + (F k (v-1) - F k v) := by
    have e (i : J) : F i (u i) - F i v =
        (if i = j then F i (v+1) - F i v else 0) +
        (if i = k then F i (v-1) - F i v else 0) := by
      unfold u
      by_cases a : i = j
      next =>
        subst i
        simp [hne]
      next => by_cases b : i = k <;> simp [a, b, Ne.symm hne]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', hj, hk, ite_true]
  have e : h-h = s.sum (fun i => u i - v) := by
    have t := evalAt (fun _ x => x)
    omega
  have bad : Not (h = h /\ forall i, Membership.mem s i -> u i = v) := by
    intro a
    have f := a.2 j hj
    simp [u] at f
  have t := he h v hh hh' (by omega) (by omega) u hu e bad
  rw [evalAt C] at t
  omega

private theorem stair (he : Exposes s B Z h C) (hh : 0 < h) (hh' : h < B)
    {j k : J} (hj : Membership.mem s j) (hk : Membership.mem s k) (hne : Not (j = k))
    (t : Int) (ht : 0 <= t) (ht' : t < B) :
    1 - (Z (h+1)-Z h) + t <= C j (t+1) - C j t := by
  induction t, ht using Int.leInduction generalizing j k with
  | base =>
    have l := single (g := h+1) (a := 1) (v := 0) he hj (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [zero_add]
    omega
  | succ t ht ih =>
    have l := ih hk hj (Ne.symm hne) (by omega)
    have m := pair (v := t+1) he (by omega) (by omega) hj hk hne (by omega) ht'
    rw [add_sub_cancel_right] at m
    omega

/-- Any exposing family at an interior point forces the stated
    second-difference bound. No symmetry of the readers is assumed. -/
theorem Exposes.necessary (he : Exposes s B Z h C) (hh : 0 < h) (hh' : h < B)
    {j k : J} (hj : Membership.mem s j) (hk : Membership.mem s k) (hne : Not (j = k)) :
    B+1 <= (Z (h+1)-Z h) - (Z h-Z (h-1)) := by
  have l := stair he hh hh' hj hk hne (B-1) (by omega) (by omega)
  rw [sub_add_cancel] at l
  have m := single (g := h-1) (a := B-1) (v := B) he hj (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Exact feasibility for all shared symbols, with at least two
    nondistinguished readers. The family may depend on the shared h. -/
theorem exposes_iff {j k : J} (hj : Membership.mem s j) (hk : Membership.mem s k)
    (hne : Not (j = k)) :
    (forall h, 0 <= h -> h <= B -> Exists fun C => Exposes s B Z h C) <-> Curved B B Z := by
  constructor
  case mp =>
    intro f h hh hh'
    exact (f h hh.le hh'.le).choose_spec.necessary hh hh' hj hk hne
  case mpr =>
    intro hz h hh hh'
    exact hz.exposes s hh hh'

/-- With a single nondistinguished reader the threshold falls to two. -/
theorem singleton_iff (j : J) :
    (forall h, 0 <= h -> h <= B -> Exists fun C => Exposes {j} B Z h C) <->
      Curved B 1 Z := by
  constructor
  case mp =>
    intro f h hh hh'
    have he := (f h hh.le hh'.le).choose_spec
    have a := single (g := h+1) (a := 1) (v := 0) he (Finset.mem_singleton_self j)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have b := single (g := h-1) (a := 0) (v := 1) he (Finset.mem_singleton_self j)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  case mpr =>
    intro hz h hh hh'
    let p := (hz.separates (by omega) hh hh').choose
    have hp : Separates B 1 Z h p := (hz.separates (by omega) hh hh').choose_spec
    refine Exists.intro (fun _ t => -p*t) ?_
    intro g v hg hg' _ _ u _ eq bad
    rw [Finset.sum_singleton] at eq
    rw [Finset.sum_singleton]
    rcases lt_trichotomy h g with lt | same | gt
    case inl => nlinarith only [hp.1 g lt hg', lt, congrArg (fun x => p*x) eq]
    case inr.inl =>
      apply False.elim
      apply bad
      refine And.intro same.symm ?_
      intro i hi
      rw [Finset.mem_singleton.mp hi]
      omega
    case inr.inr => nlinarith only [hp.2 g hg gt, gt, congrArg (fun x => p*x) eq]

/-- With only the distinguished reader the support already imposes g = h. -/
theorem empty (Z : Int -> Int) (B h : Int) (C : J -> Int -> Int) :
    Exposes ({} : Finset J) B Z h C := by
  intro g v _ _ _ _ u _ eq bad
  rw [Finset.sum_empty] at eq
  exact False.elim (bad (And.intro (sub_eq_zero.mp eq)
    (fun i hi => False.elim (Finset.notMem_empty i hi))))

end TensorGeometry.CopyWeight
