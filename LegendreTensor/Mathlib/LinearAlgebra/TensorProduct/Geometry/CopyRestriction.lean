/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyWeight
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Interpolation
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightFace

/-!
# Copy a shared label and return an independent one

This proves the marginal copying bound of Euclidean geometry in the
asymptotic spectrum of tensors, Proposition 5.2. A common evaluation
symbol selects one integer equation. One exposed layer then forces
all the equalities. The output contains both the new copy and an
independent symbol shared by the original readers. Pairing the label
alphabets under squaring removes the fixed auxiliary cost.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} [DecidableEq S] {Q J : Type v} {X : S -> Type v} {F : Type w} [Field F]

open Classical in
/-- Append the distinguished reader's symbol at z. At the other sites
    the appended symbol is fixed to the padding value e. -/
def appendCopy (T : Tensor F X) (read : forall i, X i -> Q) (o z : S) (e : Q) :
    Tensor F (fun i => Prod (X i) Q) :=
  fun y => if forall i, (y i).2 = if i = z then read o (y o).1 else e
    then T (fun i => (y i).1) else 0

namespace CopyWeight

variable [Fintype S] {B : Nat}

/-- Local degrees for the extraction. The set R contains the readers
    other than the distinguished o. The new reader is z. -/
def degree (o z : S) (R : Finset S) (B : Nat) (h : forall i, X i -> Nat)
    (c : Q -> Nat) (i : S) (x : Prod (X i) Q) : Nat :=
  (if i = z then c x.2 else 0) +
  (if i = o then B - h i x.1 + R.card * c x.2 else 0) +
  (if Membership.mem R i then B - c x.2 else 0)

variable (o z : S) (R : Finset S) (h : forall i, X i -> Nat)
    (c : Q -> Nat) (y : (i : S) -> Prod (X i) Q)

private theorem total (B : Nat) :
    Finset.univ.sum (fun i => degree o z R B h c i (y i)) =
      c (y z).2 + (B - h o (y o).1 + R.card * c (y o).2) +
      R.sum (fun i => B - c (y i).2) := by
  simp only [degree, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_mem, Finset.univ_inter]

/-- The degree lies below the supplied alphabet size, including the
    endpoint B = 0. -/
theorem degree_bound (hc : forall x, c x <= B) :
    Finset.univ.sum (fun i => degree o z R B h c i (y i)) <= 2*((R.card+1)*B) := by
  rw [total, Nat.add_mul, one_mul]
  have k := R.sum_le_card_nsmul (fun i => B - c (y i).2) B (fun _ _ => Nat.sub_le _ _)
  rw [smul_eq_mul] at k
  have k1 := Nat.mul_le_mul_left R.card (hc (y o).2)
  have k2 := hc (y z).2
  omega

/-- The coefficient at the selected degree imposes one equation in
    the integers, regardless of the characteristic. -/
theorem degree_iff (hh : h o (y o).1 <= B) (hc : forall x, c x <= B) :
    Finset.univ.sum (fun i => degree o z R B h c i (y i)) = (R.card+1)*B <->
      (c (y z).2 : Int) - h o (y o).1 =
        R.sum (fun i => (c (y i).2 : Int) - c (y o).2) := by
  rw [total, <- Int.natCast_inj]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Nat.cast_sum,
    Int.natCast_sub hh, Int.natCast_sub (hc _), Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  rw [add_mul, one_mul]
  omega

private def price (B t : Int) : Int := (B+1)*potential 0 t + t

private theorem twice_price (B t : Int) :
    2*price B t = (B+1)*((t-1)*t)+2*t := by
  have m := Int.even_mul_succ_self (t-1)
  rw [sub_add_cancel] at m
  unfold price potential
  rw [zero_mul, sub_zero, mul_add, mul_left_comm, Int.two_mul_ediv_two_of_even m]

private theorem curved (B : Nat) : Curved B B (price B) := by
  intro t _ _
  have a := twice_price B (t+1)
  have b := twice_price B t
  have d := twice_price B (t-1)
  linarith only [a,b,d]

private def slope (B h : Nat) : Int :=
  if hb : h <= B then ((curved B).separates (by omega) (h := h)
    (by omega) (by omega)).choose else 0

private theorem slope_spec {t : Nat} (hb : t <= B) :
    Separates B B (price B) t (slope B t) := by
  unfold slope
  rw [dite_eq_left hb]
  exact ((curved B).separates (by omega) (h := t) (by omega) (by omega)).choose_spec

/-- One signed integer weight at each local alphabet. No reader
    other than z needs to see the new symbol. -/
def localWeight (B : Nat) (i : S) (x : Prod (X i) Q) : Int :=
  (if i = z then price B (c x.2) else 0) +
  (if i = o then -price B (h i x.1) -
    R.card * potential (slope B (h i x.1)) (c x.2) else 0) +
  (if Membership.mem R i then potential (slope B (h i x.1)) (c x.2) else 0)

private theorem weight_total (B : Nat)
    (common : forall i, Membership.mem R i -> h i (y i).1 = h o (y o).1) :
    Finset.univ.sum (fun i => localWeight o z R h c B i (y i)) =
      price B (c (y z).2) - price B (h o (y o).1) +
        R.sum (fun i => potential (slope B (h o (y o).1)) (c (y i).2) -
          potential (slope B (h o (y o).1)) (c (y o).2)) := by
  simp only [localWeight, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  have u : (R.sum fun i => potential (slope B (h i (y i).1)) (c (y i).2)) =
      R.sum fun i => potential (slope B (h o (y o).1)) (c (y i).2) :=
    Finset.sum_congr rfl fun i hi => by rw [common i hi]
  rw [u]
  ring

/-- The two selections together give the desired independent labels. -/
theorem select (hc : forall x, c x <= B) (hh : h o (y o).1 <= B)
    (common : forall i, Membership.mem R i -> h i (y i).1 = h o (y o).1)
    (eq : Finset.univ.sum (fun i => degree o z R B h c i (y i)) = (R.card+1)*B) :
    0 <= Finset.univ.sum (fun i => localWeight o z R h c B i (y i)) /\
      (Finset.univ.sum (fun i => localWeight o z R h c B i (y i)) = 0 <->
        c (y z).2 = h o (y o).1 /\
          forall i, Membership.mem R i -> c (y i).2 = c (y o).2) := by
  rw [weight_total o z R h c y B common]
  have e := (degree_iff o z R h c y hh hc).mp eq
  let u : S -> Int := fun i => c (y i).2
  have g0 : (0 : Int) <= c (y z).2 := by omega
  have g1 : (c (y z).2 : Int) <= B := Int.ofNat_le.mpr (hc _)
  have v0 : (0 : Int) <= c (y o).2 := by omega
  have v1 : (c (y o).2 : Int) <= B := Int.ofNat_le.mpr (hc _)
  constructor
  case left =>
    have k := gap R u (slope_spec hh) g0 g1 v0 v1 e
    have sq : 0 <= R.sum (fun i => (u i - (c (y o).2 : Int))^2) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have t := (add_nonneg (abs_nonneg _) sq).trans k
    exact nonneg_of_mul_nonneg_right t (by decide : (0 : Int) < 2)
  case right =>
    simpa only [u, Int.natCast_inj] using zero_iff R u (slope_spec hh) g0 g1 v0 v1 e

variable (read : forall i, X i -> Q) (T : Tensor F X)

open Classical in
/-- On the original alphabet with a single additional index per site,
    impose precisely the copy and agreement conditions. -/
def retained : Tensor F (fun i => Prod (X i) Q) :=
  fun x => if (x z).2 = read o (x o).1 /\
    (forall i, Membership.mem R i -> (x i).2 = (x o).2)
    then T (fun i => (x i).1) else 0

open Classes in
private theorem projected (hc : forall x, c x <= B) (inj : Function.Injective c)
    (common : forall x : (i : S) -> X i, Not (T x = 0) ->
      forall i, Membership.mem R i -> read i (x i) = read o (x o)) :
    let a := fun i x => c (read i x)
    let W := localWeight o z R a c B
    let U := extract (fun i (x : Prod (X i) Q) => x.1)
      (degree o z R B a c) ((R.card+1)*B) T
    (forall x, Not (U x = 0) -> 0 <= Finset.univ.sum (fun i => W i (x i))) /\
      weightPart W 0 U = retained o z R read T := by
  classical
  intro a W U
  have fact (x : (i : S) -> Prod (X i) Q) (hx : Not (T (fun i => (x i).1) = 0)) :
      let E := Finset.univ.sum (fun i => degree o z R B a c i (x i)) = (R.card+1)*B
      let G := (x z).2 = read o (x o).1 /\
        (forall i, Membership.mem R i -> (x i).2 = (x o).2)
      let v := Finset.univ.sum (fun i => W i (x i))
      (E -> 0 <= v /\ (v = 0 <-> G)) /\ (G -> E) := by
    intro E G v
    have hv := hc (read o (x o).1)
    constructor
    case left =>
      intro eq
      have k := select o z R a c x hc hv
        (fun i hi => congrArg c (common _ hx i hi)) eq
      exact And.intro k.1 (by simpa only [G, a, v, W, inj.eq_iff] using k.2)
    case right =>
      intro g
      apply (degree_iff o z R a c x hv hc).mpr
      rw [g.1, show a o (x o).1 = c (read o (x o).1) from rfl, sub_self]
      exact (Finset.sum_eq_zero fun i hi => by rw [g.2 i hi, sub_self]).symm
  constructor
  case left =>
    intro x hu
    unfold U extract at hu
    split at hu
    next e => exact ((fact x hu).1 e).1
    next => exact False.elim (hu rfl)
  case right =>
    funext x
    unfold weightPart U extract retained
    by_cases ht : T (fun i => (x i).1) = 0
    case pos => simp [ht]
    case neg =>
      have k := fact x ht
      by_cases e : Finset.univ.sum (fun i => degree o z R B a c i (x i)) = (R.card+1)*B
      case pos =>
        rw [ite_eq_left e]
        exact if_congr ((k.1 e).2) rfl rfl
      case neg =>
        rw [ite_eq_right e, ite_eq_right (mt k.2 e)]
        simp

variable [Fintype Q] [forall i, Fintype (X i)]

omit [DecidableEq S] in
open Classical in
private theorem shared_at (p : S -> Prop) (hp : p o) (e : Q) (a : S -> Q) :
    shared F p e a = if forall i, a i = if p i then a o else e then 1 else 0 := by
  unfold shared
  rw [pushDiagonal, Finset.sum_eq_single (a o)]
  next =>
    have k : (fun i => if p i then a o else e) = a <->
        forall i, a i = if p i then a o else e :=
      Iff.intro (fun h i => congrFun h.symm i) (fun h => funext fun i => (h i).symm)
    exact if_congr k rfl rfl
  next =>
    intro j _ hj
    apply ite_eq_right
    intro eq
    have t := congrFun eq o
    exact hj (by simpa [hp] using t)
  next => exact fun hn => False.elim (hn (Finset.mem_univ _))

/-- Split the retained index into two padded factors by local matrices.
    The return symbol lives only at the old readers. -/
theorem return_label (e : Q) (hz : Not (z = o)) (hz' : Not (Membership.mem R z)) :
    Restricts (tensor (appendCopy T read o z e)
      (shared F (fun i => i = o \/ Membership.mem R i) e))
      (retained o z R read T) := by
  classical
  let p := fun i => i = o \/ Membership.mem R i
  have ho : p o := Or.inl rfl
  let Y := fun i => Prod (Prod (X i) Q) Q
  let b : forall i, Y i -> Prod (X i) Q := fun i t =>
    (t.1.1, if i = z then t.1.2 else t.2)
  let ok : forall i, Y i -> Prop := fun i t =>
    (Not (i = z) -> t.1.2 = e) /\ (Not (p i) -> t.2 = e)
  let d : forall i, Y i -> F := fun i t => if ok i t then 1 else 0
  refine Exists.intro (fun i t x => d i t * identity F (fun i => Prod (X i) Q) i (b i t) x) ?_
  funext y
  rw [actPull _ b d]
  unfold tensor
  rw [shared_at o p ho]
  let A := forall i, (y i).1.2 = if i = z then read o (y o).1.1 else e
  let D := forall i, (y i).2 = @ite Q (p i) (Classical.propDecidable _) (y o).2 e
  let G := (b z (y z)).2 = read o (b o (y o)).1 /\
    (forall i, Membership.mem R i -> (b i (y i)).2 = (b o (y o)).2)
  have facts : (forall i, ok i (y i)) /\ G <-> A /\ D := by
    constructor
    case mp =>
      intro h
      constructor
      case left =>
        intro i
        by_cases hi : i = z
        case pos =>
          subst i
          simpa [b] using h.2.1
        case neg => simpa [hi] using (h.1 i).1 hi
      case right =>
        intro i
        by_cases hi : p i
        case neg => simpa [hi] using (h.1 i).2 hi
        case pos =>
          simp only [hi, ite_true]
          rcases hi with same | mem
          next => rw [same]
          next =>
            have ni : Not (i = z) := by intro eq; subst i; exact hz' mem
            simpa [b, ni, Ne.symm hz] using h.2.2 i mem
    case mpr =>
      intro h
      constructor
      case left =>
        intro i
        exact And.intro (fun hi => by simpa [hi] using h.1 i)
          (fun hi => by simpa [hi] using h.2 i)
      case right =>
        refine And.intro (by simpa [b] using h.1 z) ?_
        intro i mem
        have ni : Not (i = z) := by intro eq; subst i; exact hz' mem
        have hi : p i := Or.inr mem
        simpa [b, ni, Ne.symm hz, hi] using h.2 i
  have mask : Finset.univ.prod (fun i => d i (y i)) =
      if forall i, ok i (y i) then 1 else 0 := by
    split
    next good => exact Finset.prod_eq_one fun i _ => ite_eq_left (good i)
    next bad =>
      have i : Exists fun i => Not (ok i (y i)) := not_forall.mp bad
      exact Finset.prod_eq_zero (Finset.mem_univ i.choose) (ite_eq_right i.choose_spec)
  rw [mask]
  unfold retained appendCopy
  rw [ite_mul, one_mul, zero_mul, <- ite_and, mul_ite, mul_one, mul_zero, <- ite_and]
  split
  next k =>
    have v := facts.mp k
    split
    next => rfl
    next hn => exact False.elim (hn (And.intro v.2 v.1))
  next k =>
    split
    next v => exact False.elim (k (facts.mpr (And.intro v.2 v.1)))
    next => rfl

open Classes in
/-- Finite spectral copying over any field. Supply a single shared
    alphabet at the old readers and z. The output includes the copy
    at z and an independent label shared by the old readers. -/
theorem copy_le [Fintype J] (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) (e : Q) (j : J)
    (hz : Not (z = o)) (hz' : Not (Membership.mem R z))
    (hc : forall x, c x <= B) (inj : Function.Injective c)
    (common : forall x : (i : S) -> X i, Not (T x = 0) ->
      forall i, Membership.mem R i -> read i (x i) = read o (x o))
    (width : 2*((R.card+1)*B) < Fintype.card J) :
    f (ofTensor (appendCopy T read o z e)) *
      f (ofTensor (shared F (fun i => i = o \/ Membership.mem R i) e)) <=
    f (ofTensor T) * f (ofTensor (shared F
      (fun i => i = z \/ i = o \/ Membership.mem R i) j)) := by
  let a := fun i x => c (read i x)
  let W := localWeight o z R a c B
  let b := fun i (x : Prod (X i) Q) => x.1
  let d := degree o z R B a c
  let U := extract b d ((R.card+1)*B) T
  let p := fun i => i = z \/ i = o \/ Membership.mem R i
  have quiet (i) (hi : Not (p i)) (x : Prod (X i) Q) : d i x = 0 := by
    have iz : Not (i = z) := fun h => hi (Or.inl h)
    have io : Not (i = o) := fun h => hi (Or.inr (Or.inl h))
    have ir : Not (Membership.mem R i) := fun h => hi (Or.inr (Or.inr h))
    simp [d, degree, iz, io, ir]
  have m := extract_le f hf T b d ((R.card+1)*B) p j o (Or.inr (Or.inl rfl))
    quiet (fun x _ => lt_of_le_of_lt (degree_bound o z R a c x hc) width)
  have k := projected o z R c read T hc inj common
  have l := weightPart_le f hf W 0 U k.1
  rw [show weightPart W 0 U = retained o z R read T from k.2] at l
  rw [<- map_mul]
  exact le_trans (hf (show _ <= ofTensor (retained o z R read T) from
    return_label o z R read T e hz hz')) (le_trans l m)

open Classes

private theorem square_append (e : Q) :
    ofTensor (appendCopy (tensor T T) (fun i x => (read i x.1, read i x.2)) o z (e,e)) =
      ofTensor (appendCopy T read o z e) ^ 2 := by
  classical
  rw [pow_two]
  unfold ofTensor
  rw [ofRep_mul]
  apply ofEquiv (fun i => Equiv.prodProdProdComm (X i) (X i) Q Q)
  intro x
  let G := fun k : Prod Q Q -> Q =>
    forall i, k (x i).2 = if i = z then k (read o (x o).1.1, read o (x o).1.2) else k (e,e)
  have eq : (forall i, (x i).2 =
      if i = z then (read o (x o).1.1, read o (x o).1.2) else (e,e)) <->
      G Prod.fst /\ G Prod.snd := by
    constructor
    case mp =>
      intro h
      constructor <;> intro i <;> rw [h i] <;> split <;> rfl
    case mpr =>
      intro h i
      apply Prod.ext
      next => rw [h.1 i]; split <;> rfl
      next => rw [h.2 i]; split <;> rfl
  change appendCopy (tensor T T) (fun i t => (read i t.1, read i t.2)) o z (e,e) x =
    appendCopy T read o z e (fun i => ((x i).1.1, (x i).2.1)) *
    appendCopy T read o z e (fun i => ((x i).1.2, (x i).2.2))
  unfold appendCopy
  rw [ite_mul, zero_mul, mul_ite, mul_zero, <- ite_and]
  split
  next h =>
    split
    next => rfl
    next hn => exact False.elim (hn (eq.mp h))
  next hn =>
    split
    next h => exact False.elim (hn (eq.mpr h))
    next => rfl

private theorem remove_cost (x y C : NNReal)
    (bound : forall n : Nat, x ^ (2^n : Nat) <= y ^ (2^n : Nat) * C) : x <= y := by
  apply le_of_not_gt
  intro bad
  have yp : 0 < y := by
    by_contra hn
    have t := bound 0
    have yz := le_antisymm (not_lt.mp hn) zero_le
    rw [pow_zero, pow_one, pow_one, yz, zero_mul] at t
    exact bad.not_ge (by rw [yz]; exact t)
  have hi := (one_lt_div yp).mpr bad
  have en := pow_unbounded_of_one_lt C hi
  let n := en.choose
  have k : C < (x/y) ^ (2^n : Nat) := by
    have e : 2^n = n + (2^n-n) := (Nat.add_sub_of_le Nat.lt_two_pow_self.le).symm
    rw [e, pow_add]
    have grow (m : Nat) : 1 <= (x/y)^m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        exact ih.trans (le_mul_of_one_le_right zero_le hi.le)
    exact en.choose_spec.trans_le (le_mul_of_one_le_right zero_le (grow _))
  rw [div_pow] at k
  apply k.not_ge
  calc
    _ <= (y ^ (2^n : Nat) * C) / y ^ (2^n : Nat) :=
      div_le_div_of_nonneg_right (bound n) zero_le
    _ = C := by rw [mul_comm, mul_div_assoc, div_self (pow_pos yp _).ne', mul_one]

private theorem power_bound [Fintype J] (f : RingHom (Classes.{u, v, w} S F) NNReal)
    (hf : Monotone f) (j : J) (hz : Not (z = o)) (hz' : Not (Membership.mem R z))
    (hw : Fintype.card J = 2 * (R.card + 1)) (n : Nat) :
    forall {A : S -> Type v} {K : Type v} [Fintype K] [forall i, Fintype (A i)]
      (e : K) (r : forall i, A i -> K) (V : Tensor F A),
      (forall x : (i : S) -> A i, Not (V x = 0) ->
        forall i, Membership.mem R i -> r i (x i) = r o (x o)) ->
      (f (ofTensor (appendCopy V r o z e)) *
        f (ofTensor (shared F (fun i => i = o \/ Membership.mem R i) e))) ^ (2^n : Nat) <=
      (f (ofTensor V) *
        f (ofTensor (shared F (fun i => i = z \/ i = o \/ Membership.mem R i) e))) ^
          (2^n : Nat) *
        f (ofTensor (shared F (fun i => i = z \/ i = o \/ Membership.mem R i) j)) := by
  induction n with
  | zero =>
    intro A K _ _ e r V h
    let c' := fun a => (Fintype.equivFin K a).val
    have hc (x : K) : c' x <= Fintype.card K - 1 := by
      exact Nat.le_sub_one_of_lt (Fintype.equivFin K x).isLt
    have width : 2*((R.card+1)*(Fintype.card K-1)) < Fintype.card (Prod K J) := by
      rw [Fintype.card_prod, hw, <- Nat.mul_assoc, Nat.mul_comm (Fintype.card K)]
      exact Nat.mul_lt_mul_of_pos_left (by have := (Fintype.equivFin K e).isLt; omega)
        (by omega)
    have h0 := copy_le o z R c' r V f hf e (e,j) hz hz' hc
      (Fin.val_injective.comp (Fintype.equivFin K).injective) h width
    rw [<- tensor_shared] at h0
    rw [pow_zero, pow_one, pow_one, mul_assoc]
    conv_rhs => rhs; rw [<- map_mul]
    exact h0
  | succ n ih =>
    intro A K _ _ e r V h
    let b := fun i (y : Prod (A i) (A i)) => (r i y.1, r i y.2)
    have common (x : (i : S) -> Prod (A i) (A i)) (hx : Not (tensor V V x = 0))
        (i : S) (hi : Membership.mem R i) : b i (x i) = b o (x o) := by
      have k := not_or.mp (mt mul_eq_zero.mpr hx)
      exact Prod.ext (h (fun s => (x s).1) k.1 i hi) (h (fun s => (x s).2) k.2 i hi)
    have u := ih (e,e) b (tensor V V) common
    have val {D : S -> Type v} [forall i, Fintype (D i)] (U : Tensor F D) :
        f (ofTensor (tensor U U)) = f (ofTensor U)^2 := by
      rw [pow_two, <- map_mul]
      rfl
    unfold b at u
    rw [square_append, map_pow, <- tensor_shared, <- tensor_shared, val,
      val, val, <- mul_pow, <- mul_pow, <- pow_mul, <- pow_mul] at u
    rw [pow_succ' (2 : Nat)]
    exact u

/-- The copied tensor times the old label value is bounded by the
    original tensor times the enlarged label value. This form
    also covers a zero input, an empty R and a one-symbol alphabet.
    No extension field or limit hypothesis is required. -/
theorem copy_marginal (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f)
    (e : Q) (hz : Not (z = o)) (hz' : Not (Membership.mem R z))
    (common : forall x : (i : S) -> X i, Not (T x = 0) ->
      forall i, Membership.mem R i -> read i (x i) = read o (x o)) :
    f (ofTensor (appendCopy T read o z e)) *
      f (ofTensor (shared F (fun i => i = o \/ Membership.mem R i) e)) <=
    f (ofTensor T) *
      f (ofTensor (shared F (fun i => i = z \/ i = o \/ Membership.mem R i) e)) := by
  let j : ULift.{v} (Fin (2*(R.card+1))) := ULift.up (Fin.mk 0 (by omega))
  exact remove_cost _ _ _ (fun n => power_bound o z R f hf j hz hz'
    (by rw [Fintype.card_ulift, Fintype.card_fin]) n e read T common)

end CopyWeight

end TensorGeometry

end
