/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedProduct

/-!
# Weighted optimization of two shared labels

Let two proper sets of readers cover all sites and have a common reader.
For alphabet sizes m and n and natural powers a and b, the minimum
spectral value of the product of powers is min (m^a) (n^b). A local
restriction recovers this many symbols and a single cut attains the bound.
The formula includes zero powers, singleton alphabets and ties.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {J K : Type v} {F : Type w}
    [Fintype S] [Fintype J] [Fintype K] [Field F]

/-- Pairing two independent full labels gives a label on the Cartesian product. -/
theorem tensor_diagonal (S : Type u) (F : Type w) (J K : Type v)
    [Field F] [Fintype J] [Fintype K] :
    tensor (diagonal S F J) (diagonal S F K) = diagonal S F (Prod J K) := by
  classical
  funext y
  unfold tensor diagonal
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : (fun _ : S => (i, j)) = y <->
      And ((fun _ : S => i) = (fun s => (y s).1))
        ((fun _ : S => j) = (fun s => (y s).2)) := by
    constructor
    case mp =>
      intro e
      subst y
      exact And.intro rfl rfl
    case mpr =>
      intro e
      exact funext fun s => Prod.ext (congrFun e.1 s) (congrFun e.2 s)
  simp only [h]
  split <;> split <;> simp_all

/-- Grouping at every site also pairs the basis symbols outside the reader set. -/
theorem tensor_shared (p : S -> Prop) (z : J) (w : K) :
    tensor (shared F p z) (shared F p w) = shared F p (z, w) := by
  unfold shared
  rw [<- pushTensor, tensor_diagonal]
  congr 1
  funext s x
  split <;> rfl

/-- A reader can discard all symbols outside a subalphabet. The other
    readers invert the same embedding and nonreaders reset their basis symbol. -/
theorem Restricts.shared_of_card_le (p : S -> Prop) (o : S) (ho : p o) (z : J) (w : K)
    (h : Fintype.card J <= Fintype.card K) : Restricts (shared F p z) (shared F p w) := by
  classical
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le h)
  let g : LocalMap F (fun _ : S => K) (fun _ => J) :=
    fun s y x => if p s then (if e y = x then 1 else 0) else (if z = y then 1 else 0)
  refine Exists.intro g ?_
  funext y
  rw [shared, shared, actPush, actDiagonal, pushDiagonal]
  rw [Finset.sum_eq_single (e (y o)) (fun k _ ne => by
    apply Finset.prod_eq_zero (Finset.mem_univ o)
    simp [g, ho, Ne.symm ne]) (by simp)]
  rw [Finset.sum_eq_single (y o) (fun j _ ne => by
    apply ite_eq_right
    intro hj
    exact ne (by simpa only [ite_eq_left ho] using congrFun hj o)) (by simp)]
  have eq (s : S) :
      g s (y s) (if p s then e (y o) else w) =
        identity F (fun _ => J) s (y s) (if p s then y o else z) := by
    by_cases hs : p s
    case pos => simp [g, hs, identity, e.injective.eq_iff, eq_comm]
    case neg => simp [g, hs, identity]
  unfold kernel
  simp only [eq]
  refine (kernelIdentity F y (fun s => if p s then y o else z)).trans ?_
  split <;> rfl

namespace Classes

/-- Any natural power represents one shared label, with the product
    alphabet. The empty word is a singleton, also for a singleton alphabet. -/
theorem shared_power (F : Type w) [Field F] (p : S -> Prop) (z : J) (a : Nat) :
    Exists fun K : Type v => Exists fun _ : Fintype K => Exists fun w : K =>
      And (Fintype.card K = Fintype.card J ^ a)
        (ofTensor (shared F p z) ^ a = ofTensor (shared F p w)) := by
  classical
  induction a with
  | zero =>
    refine Exists.intro PUnit.{v+1} (Exists.intro inferInstance
      (Exists.intro PUnit.unit (And.intro ?_ ?_)))
    case refine_1 => rw [Fintype.card_punit, pow_zero]
    case refine_2 =>
      have he : shared F p PUnit.unit = diagonal S F PUnit.{v+1} := by
        unfold shared
        have i : (fun s (x : PUnit.{v+1}) => if p s then x else PUnit.unit) =
            (fun _ x => x) := funext fun _ => funext fun _ => Subsingleton.elim _ _
        rw [i, pushId]
      rw [pow_zero, he]
      exact (labelUnit S F).symm
  | succ a ih =>
    let K := ih.choose
    let inst : Fintype K := ih.choose_spec.choose
    have k := ih.choose_spec.choose_spec
    refine Exists.intro (Prod K J) (Exists.intro inferInstance
      (Exists.intro (k.choose, z) (And.intro ?_ ?_)))
    case refine_1 =>
      rw [Fintype.card_prod, pow_succ]
      exact congrArg (fun n => n * Fintype.card J) k.choose_spec.1
    case refine_2 =>
      rw [pow_succ]
      refine (congrArg (fun c => c * ofTensor (shared F p z)) k.choose_spec.2).trans ?_
      exact congrArg ofTensor (tensor_shared p k.choose z)

/-- The smaller alphabet is recoverable even when the other label is larger. -/
theorem min_label_le_product (F : Type w) [Field F]
    (p q : S -> Prop) (z : J) (w : K) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) :
    (min (Fintype.card J) (Fintype.card K) : Nat) <=
      (ofTensor (shared F p z) * ofTensor (shared F q w) : Classes.{u, v, w} S F) := by
  rcases Nat.le_total (Fintype.card J) (Fintype.card K) with h | h
  case inl =>
    rw [min_eq_left h, <- labelCard]
    have l : ofRep (label S F J) <= ofTensor (shared F p z) * ofTensor (shared F q z) :=
      Restricts.diagonal_shared_product p q z o ho ko cover
    have r : ofTensor (shared F q z) <= ofTensor (shared F q w) :=
      Restricts.shared_of_card_le q o ko z w h
    exact l.trans (mulMono le_rfl r)
  case inr =>
    rw [min_eq_right h, <- labelCard]
    have l : ofRep (label S F K) <= ofTensor (shared F p w) * ofTensor (shared F q w) :=
      Restricts.diagonal_shared_product p q w o ho ko cover
    have r : ofTensor (shared F p w) <= ofTensor (shared F p z) :=
      Restricts.shared_of_card_le p o ho w z h
    exact l.trans (mulMono r le_rfl)

/-- Local recovery of the smaller powered alphabet for all powers, including zero. -/
theorem powered_label_recovery (F : Type w) [Field F]
    (p q : S -> Prop) (z : J) (w : K) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (a b : Nat) :
    (min (Fintype.card J ^ a) (Fintype.card K ^ b) : Nat) <=
      (ofTensor (shared F p z) ^ a * ofTensor (shared F q w) ^ b : Classes.{u, v, w} S F) := by
  have l := shared_power F p z a
  have r := shared_power F q w b
  let i : Fintype l.choose := l.choose_spec.choose
  let j : Fintype r.choose := r.choose_spec.choose
  have il := l.choose_spec.choose_spec
  have jr := r.choose_spec.choose_spec
  have k := min_label_le_product F p q il.choose jr.choose o ho ko cover
  rw [<- il.choose_spec.1, <- jr.choose_spec.1]
  conv =>
    rhs
    rw [il.choose_spec.2, jr.choose_spec.2]
  exact k

/-- Every common spectral point pays at least the smaller powered cardinality. -/
theorem weighted_lower (p q : S -> Prop) (z : J) (w : K) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (a b : Nat)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f) :
    (min (Fintype.card J ^ a) (Fintype.card K ^ b) : Nat) <=
      (f (ofTensor (shared F p z)) ^ a * f (ofTensor (shared F q w)) ^ b : NNReal) := by
  have h := hf (powered_label_recovery F p q z w o ho ko cover a b)
  rwa [map_natCast, map_mul, map_pow, map_pow] at h

private theorem upper_power (p : S -> Prop) (z : J) (a : Nat)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f) :
    f (ofTensor (shared F p z)) ^ a <= ((Fintype.card J ^ a : Nat) : NNReal) := by
  have h := hf (shared_le_card p z)
  rw [map_natCast] at h
  rw [Nat.cast_pow]
  exact pow_le_pow_left' h _

/-- For proper overlapping supports covering the sites, the minimum product
    is attained. Select a site outside the larger powered label and cut there. -/
theorem weighted_witness (F : Type w) [Field F] (p q : S -> Prop) (z : J) (w : K)
    (o : S) (ho : p o) (ko : q o) (cover : forall s, Or (p s) (q s))
    (t u : S) (ht : Not (p t)) (hu : Not (q u)) (a b : Nat) :
    Exists fun f : RingHom (Classes.{u, v, w} S F) NNReal =>
      And (Monotone f) (f (ofTensor (shared F p z)) ^ a * f (ofTensor (shared F q w)) ^ b =
        ((min (Fintype.card J ^ a) (Fintype.card K ^ b) : Nat) : NNReal)) := by
  rcases Nat.le_total (Fintype.card J ^ a) (Fintype.card K ^ b) with h | h
  case inl =>
    have e := shared_product_witness F q p w o ko ho (fun s => (cover s).symm) u hu
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (le_antisymm ?_
      (weighted_lower p q z w o ho ko cover a b e.choose e.choose_spec.1)))
    rw [min_eq_left h, e.choose_spec.2.1, one_pow, mul_one]
    exact upper_power p z a e.choose e.choose_spec.1
  case inr =>
    have e := shared_product_witness F p q z o ho ko cover t ht
    refine Exists.intro e.choose (And.intro e.choose_spec.1 (le_antisymm ?_
      (weighted_lower p q z w o ho ko cover a b e.choose e.choose_spec.1)))
    rw [min_eq_right h, e.choose_spec.2.1, one_pow, one_mul]
    exact upper_power q w b e.choose e.choose_spec.1

open MvPolynomial

/-- A cap on the two powered tensor classes. Evaluation at any spectral point
    gives the cap minus the product of the corresponding powered prices. -/
def weightedCap (F : Type w) [Field F] (p q : S -> Prop) (z : J) (w : K)
    (a b : Nat) (r : Real) : MvPolynomial (Classes.{u, v, w} S F) Real :=
  C r - X (ofTensor (shared F p z) ^ a) * X (ofTensor (shared F q w) ^ b)

variable [Nonempty S]

/-- A polynomial refutation for every strict deficit. Additional constraints
    cannot save the cap. The reader sets need not be proper in this direction. -/
theorem weighted_refutation {G : Set (MvPolynomial (Classes.{u, v, w} S F) Real)}
    (p q : S -> Prop) (z : J) (w : K) (o : S) (ho : p o) (ko : q o)
    (cover : forall s, Or (p s) (q s)) (a b : Nat) (r : Real)
    (lt : r < ((min (Fintype.card J ^ a) (Fintype.card K ^ b) : Nat) : Real))
    (cap : G (weightedCap F p q z w a b r)) :
    PositiveDerivation (SpectralConstraint G) (-1) :=
  derive_product_conflict (powered_label_recovery F p q z w o ho ko cover a b) lt cap

/-- An exact test for the singleton cap. At equality a cut witnesses feasibility. -/
theorem weighted_certificate_iff (F : Type w) [Field F] (p q : S -> Prop)
    (z : J) (w : K) (o : S) (ho : p o) (ko : q o) (cover : forall s, Or (p s) (q s))
    (t u : S) (ht : Not (p t)) (hu : Not (q u)) (a b : Nat) (r : Real) :
    PositiveDerivation (SpectralConstraint {weightedCap F p q z w a b r}) (-1) <->
      r < ((min (Fintype.card J ^ a) (Fintype.card K ^ b) : Nat) : Real) := by
  constructor
  case mpr =>
    intro h
    exact weighted_refutation p q z w o ho ko cover a b r h rfl
  case mp =>
    intro h
    apply lt_of_not_ge
    intro le
    have e := weighted_witness F p q z w o ho ko cover t u ht hu a b
    refine (exists_spectral_iff {weightedCap F p q z w a b r}).mp ?_ h
    refine Exists.intro e.choose (And.intro e.choose_spec.1 ?_)
    intro f hf
    change f = weightedCap F p q z w a b r at hf
    rw [hf, weightedCap, map_sub, map_mul, eval_C, eval_X, eval_X, sub_nonneg]
    rw [RingHom.comp_apply, RingHom.comp_apply, <- map_mul, map_pow, map_pow, e.choose_spec.2,
      map_natCast]
    exact le

end Classes

end TensorGeometry

end
