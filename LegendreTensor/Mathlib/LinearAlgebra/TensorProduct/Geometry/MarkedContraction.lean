/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorSplit
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.FinitePrice

/-!
# A two-wire local contraction at a marked index

Each site copies its unmarked coordinates. The old and new readers apply
separate matrices to their own coordinates and the wires they receive.
The output wire has independent endpoints until the two branches are added.
No injectivity of the placement is required.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t

variable {S : Type u} {I : Type t} {A : I -> Type v} {F : Type w}
    [Fintype S] [Field F]

open Classical in
/-- A wire with specified endpoints and a fixed symbol at inactive sites. -/
def pairWire (F : Type w) [Field F] (p q : S) {D : Type*} [Fintype D] (z : D) :
    Tensor F (fun _ : S => D) :=
  shared F (fun s => Or (s = p) (s = q)) z

open Classical in
private theorem peel {D : Type*} [Fintype D] (p q : S) (z : D) (g : (S -> D) -> F) :
    (Finset.univ.sum fun x => g x * pairWire F p q z x) =
      Finset.univ.sum fun j => g (fun s => if Or (s = p) (s = q) then j else z) := by
  simp only [pairWire, shared, pushDiagonal, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  funext s
  split <;> simp_all

open Classical in
private theorem act_pair {X Y : S -> Type v} [forall s, Fintype (X s)]
    {M H : Type v} [Fintype M] [Fintype H]
    (g : LocalMap F (fun s => Prod (Prod (X s) M) H) Y)
    (T : Tensor F X) (p q r : S) (z : M) (w : H) (b : (s : S) -> Y s) :
    act g (tensor (tensor T (pairWire F p q z)) (pairWire F p r w)) b =
      Finset.univ.sum fun x : (s : S) -> X s =>
        Finset.univ.sum fun m : M => Finset.univ.sum fun h : H =>
          kernel g b (fun s => ((x s, if Or (s = p) (s = q) then m else z),
            if Or (s = p) (s = r) then h else w)) * T x := by
  let e := (Equiv.arrowProdEquivProdArrow S (fun s => Prod (X s) M) (fun _ => H)).trans
    (Equiv.prodCongr (Equiv.arrowProdEquivProdArrow S X (fun _ => M)) (Equiv.refl _))
  unfold act
  rw [<- Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (Finset.univ.sum fun a : S -> M => Finset.univ.sum fun d : S -> H =>
    kernel g b (fun s => ((x s, a s), d s)) *
      (T x * pairWire F p q z a * pairWire F p r w d)) = _
  simp only [<- mul_assoc, peel]
  rw [Finset.sum_comm]
  simp only [peel]
  rw [Finset.sum_comm]

open Classical in
private theorem prod_at (p : S) (g : (s : S) -> p = s -> F) :
    (Finset.univ.prod fun s => if e : p = s then g s e else 1) = g p rfl := by
  rw [Finset.prod_eq_single p (fun _ _ ne => dite_eq_right (Ne.symm ne)) (by simp),
    dite_eq_left rfl]

variable {H M : Type (max v t)}

private def copyOff (i : I) (a b : (j : I) -> A j) : Prop :=
  forall j, Not (j = i) -> a j = b j

private def idle {H : Type*} (p q : S) (w : H) (c : S -> H) : Prop :=
  forall s, Not (s = p) -> Not (s = q) -> c s = w

open Classical in
private def readerMap (x y : I -> S) (i : I) (q : S) (w : H)
    (D E : A i -> M -> H -> F) :
    LocalMap F (fun s => Prod (Prod (Bundle A x s) M) H)
      (fun s => Prod (Bundle A y s) H) :=
  fun s b a =>
    (if And (forall j, Not (j = i) -> forall (h : x j = s) (k : y j = s),
        a.1.1 (Subtype.mk j h) = b.1 (Subtype.mk j k))
      (And (Not (s = x i) -> Not (s = q) -> b.2 = w)
        (s = q -> b.2 = a.2)) then 1 else 0) *
    (if e : x i = s then D (a.1.1 (Subtype.mk i e)) a.1.2 b.2 else 1) *
    (if e : y i = s then E (b.1 (Subtype.mk i e)) a.1.2 a.2 else 1)

open Classical in
private theorem reader_kernel (x y : I -> S) (i : I) (q : S) (z : M) (w : H)
    (D E : A i -> M -> H -> F) (same : forall j, Not (j = i) -> x j = y j)
    (a b : (j : I) -> A j) (c : S -> H) (m : M) (h : H) :
    kernel (readerMap x y i q w D E) (fun s => (bundleEquiv A y b s, c s))
      (fun s => ((bundleEquiv A x a s, if Or (s = y i) (s = x i) then m else z),
        if Or (s = y i) (s = q) then h else w)) =
    (if And (copyOff i a b) (And (idle (x i) q w c) (c q = h)) then 1 else 0) *
      D (a i) m (c (x i)) * E (b i) m h := by
  let P := fun s => And (forall j, Not (j = i) -> x j = s -> y j = s -> a j = b j)
    (And (Not (s = x i) -> Not (s = q) -> c s = w)
      (s = q -> c s = if Or (s = y i) (s = q) then h else w))
  have eq : (forall s, P s) <-> And (copyOff i a b) (And (idle (x i) q w c) (c q = h)) := by
    constructor
    case mp =>
      intro e
      exact And.intro (fun j ne => (e (x j)).1 j ne rfl (same j ne).symm)
        (And.intro (fun s => (e s).2.1) (by simpa using (e q).2.2 rfl))
    case mpr =>
      intro e s
      exact And.intro (fun j ne _ _ => e.1 j ne)
        (And.intro (e.2.1 s) (fun r => by subst s; simp [e.2.2]))
  have ok : (Finset.univ.prod fun s => if P s then (1 : F) else 0) =
      if And (copyOff i a b) (And (idle (x i) q w c) (c q = h)) then 1 else 0 := by
    split
    case isTrue e => exact Finset.prod_eq_one (fun s _ => ite_eq_left (eq.mpr e s))
    case isFalse e =>
      have bad := Classical.not_forall.mp (mt eq.mp e)
      exact Finset.prod_eq_zero (Finset.mem_univ bad.choose) (ite_eq_right bad.choose_spec)
  unfold kernel readerMap
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_at, prod_at]
  rw [<- ok]
  refine congr (congrArg (fun a b : F => a * b) ?_) (by simp [bundleEquiv])
  refine congr (congrArg (fun a b : F => a * b) ?_) (by simp [bundleEquiv])
  refine Finset.prod_congr rfl (fun s _ => ?_)
  by_cases e : P s
  case pos => rw [ite_eq_left (show P s from e)]; exact ite_eq_left e
  case neg => rw [ite_eq_right (show Not (P s) from e)]; exact ite_eq_right e

variable [Fintype I] [forall j, Fintype (A j)]

open Classical in
/-- Apply a marked matrix, keeping the two output symbols at p and q.
    If the endpoints coincide the two arguments are already equal. -/
def markedArray (T : Tensor F A) (y : I -> S) (i : I) (p q : S) (w : H)
    (K : A i -> A i -> H -> H -> F) :
    Tensor F (fun s => Prod (Bundle A y s) H) :=
  fun u =>
    let b := (bundleEquiv A y).symm (fun s => (u s).1)
    let c := fun s => (u s).2
    Finset.univ.sum fun a : (j : I) -> A j =>
      if And (copyOff i a b) (idle p q w c) then K (b i) (a i) (c p) (c q) * T a else 0

variable [Fintype H] [Fintype M]

open Classical in
/-- An inner dimension M only needs to connect the two readers of the
    mark. The second wire connects the new reader to the other endpoint. -/
theorem Restricts.marked_contraction (T : Tensor F A) (x y : I -> S) (i : I) (q : S)
    (same : forall j, Not (j = i) -> x j = y j) (z : M) (w : H)
    (D E : A i -> M -> H -> F) (K : A i -> A i -> H -> H -> F)
    (fac : forall l j r s, K l j r s = Finset.univ.sum fun m => D j m r * E l m s) :
    Restricts (markedArray T y i (x i) q w K)
      (tensor (tensor (placed T x) (pairWire F (y i) (x i) z)) (pairWire F (y i) q w)) := by
  refine Exists.intro (readerMap x y i q w D E) ?_
  funext u
  let b := (bundleEquiv A y).symm (fun s => (u s).1)
  let c := fun s => (u s).2
  have eq : (fun s => (bundleEquiv A y b s, c s)) = u := by
    simp [b, c]
  rw [<- eq, act_pair, <- Equiv.sum_comp (bundleEquiv A x)]
  simp only [reader_kernel x y i q z w D E same, placed, Equiv.symm_apply_apply, markedArray]
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : And (copyOff i a b) (idle (x i) q w c)
  case pos =>
    rw [ite_eq_left e, fac, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_eq_single (c q) (fun h _ ne => by
      rw [ite_eq_right (fun h' => ne h'.2.2.symm), zero_mul, zero_mul, zero_mul]) (by simp)]
    rw [ite_eq_left (And.intro e.1 (And.intro e.2 rfl)), one_mul]
  case neg =>
    rw [ite_eq_right e]
    refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => ?_))
    rw [ite_eq_right (fun h => e (And.intro h.1 h.2.1)), zero_mul, zero_mul, zero_mul]

open Classical in
private theorem pair_entry {D : Type*} [Fintype D] (F : Type w) [Field F]
    (p q : S) (w : D) (c : S -> D) :
    pairWire F p q w c = if And (idle p q w c) (c p = c q) then 1 else 0 := by
  rw [pairWire, shared, pushDiagonal]
  rw [Finset.sum_eq_single (c p) (fun d _ ne => ite_eq_right (fun h => ne (by
    simpa using congrFun h p))) (by simp)]
  have eq : (fun s => @ite D (Or (s = p) (s = q)) (Classical.propDecidable _) (c p) w) = c <->
      And (idle p q w c) (c p = c q) := by
    constructor
    case mp =>
      intro e
      refine And.intro (fun s hp hq => ?_) (by simpa using congrFun e q)
      simpa [hp, hq] using (congrFun e s).symm
    case mpr =>
      intro e
      funext s
      by_cases hp : s = p
      case pos => subst s; simp
      case neg =>
        by_cases hq : s = q
        case pos => subst s; simp [e.2]
        case neg => simp [hp, hq, e.1 s hp hq]
  exact if_congr eq rfl rfl

open Classical in
/-- Complementary matrix entries restore the input at its new placement
    and exactly one equality wire, also for a repeated endpoint. -/
theorem markedArray_add (T : Tensor F A) (y : I -> S) (i : I) (p q : S) (w : H)
    (K L : A i -> A i -> H -> H -> F)
    (split : forall l j r s, K l j r s + L l j s r =
      if And (l = j) (r = s) then 1 else 0) :
    markedArray T y i p q w K + markedArray T y i q p w L =
      tensor (placed T y) (pairWire F p q w) := by
  funext u
  let b := (bundleEquiv A y).symm (fun s => (u s).1)
  let c := fun s => (u s).2
  have eq : idle q p w c = idle p q w c :=
    propext (Iff.intro (fun e s hp hq => e s hq hp) (fun e s hq hp => e s hp hq))
  rw [Pi.add_apply, markedArray, markedArray, tensor, pair_entry, <- Finset.sum_add_distrib]
  have one (a : (j : I) -> A j) :
      (if And (copyOff i a b) (idle p q w c) then K (b i) (a i) (c p) (c q) * T a else 0) +
      (if And (copyOff i a b) (idle q p w c) then L (b i) (a i) (c q) (c p) * T a else 0) =
      if a = b then T b * (if And (idle p q w c) (c p = c q) then 1 else 0) else 0 := by
    rw [eq, ite_add_ite, <- add_mul, split]
    by_cases h : a = b
    case pos =>
      subst a
      have hc : copyOff i b b := fun _ _ => rfl
      by_cases e : idle p q w c <;> simp [hc, e]
    case neg =>
      rw [ite_eq_right h]
      split
      case isTrue h' =>
        have ne : Not (b i = a i) := fun e => h (funext (fun j => by
          by_cases k : j = i
          case pos => subst j; exact e.symm
          case neg => exact h'.1 j k))
        simp [ne]
      case isFalse => simp
  exact (Finset.sum_congr rfl (fun a _ => one a)).trans (by simp [b, c, placed])

open Classical in
/-- A test for any pair of factorizations through alphabets M and N.
    Only the marked coordinate may change between the three placements.
    The matrices for the second term see the output wire in reverse order. -/
theorem Restricts.marked_split {N : Type (max v t)} [Fintype N] (T : Tensor F A)
    (x r y : I -> S) (i : I)
    (hx : forall j, Not (j = i) -> x j = y j) (hr : forall j, Not (j = i) -> r j = y j)
    (z : M) (v : N) (w : H)
    (D E : A i -> M -> H -> F) (P Q : A i -> N -> H -> F)
    (split : forall l j b a, (Finset.univ.sum fun m => D j m b * E l m a) +
      (Finset.univ.sum fun n => P j n a * Q l n b) =
        if And (l = j) (b = a) then 1 else 0) :
    Restricts (tensor (placed T y) (pairWire F (x i) (r i) w))
      (direct
        (tensor (tensor (placed T x) (pairWire F (y i) (x i) z)) (pairWire F (y i) (r i) w))
        (tensor (tensor (placed T r) (pairWire F (y i) (r i) v)) (pairWire F (y i) (x i) w))) := by
  let K := fun l j b a => Finset.univ.sum fun m => D j m b * E l m a
  let L := fun l j a b => Finset.univ.sum fun n => P j n a * Q l n b
  have upper := Restricts.marked_contraction T x y i (r i) hx z w D E K (fun _ _ _ _ => rfl)
  have lower := Restricts.marked_contraction T r y i (x i) hr v w P Q L (fun _ _ _ _ => rfl)
  rw [<- markedArray_add T y i (x i) (r i) w K L split]
  exact (Restricts.addDirect _ _).trans (Restricts.directSum upper lower)

open Classical Exterior in
/-- Relocate one arbitrary tensor index through the two adjacent exterior
    degrees. Only the displayed wires and the direct sum are needed.
    The witnesses fix unused basis coordinates at the inactive sites. -/
theorem Restricts.marked_exterior (T : Tensor F A) (x r y : I -> S) (i : I)
    [LinearOrder (A i)] (hx : forall j, Not (j = i) -> x j = y j)
    (hr : forall j, Not (j = i) -> r j = y j)
    (k : Nat) (z : Level (A i) (k+1)) (v : Level (A i) (k-1)) (w : Level (A i) k) :
    Restricts (tensor (placed T y) (pairWire F (x i) (r i) (ULift.up.{t} w)))
      (direct
        (tensor (tensor (placed T x) (pairWire F (y i) (x i) (ULift.up.{t} z)))
          (pairWire F (y i) (r i) (ULift.up.{t} w)))
        (tensor (tensor (placed T r) (pairWire F (y i) (r i) (ULift.up.{t} v)))
          (pairWire F (y i) (x i) (ULift.up.{t} w)))) := by
  refine Restricts.marked_split T x r y i hx hr
    (ULift.up.{t} z) (ULift.up.{t} v) (ULift.up.{t} w)
    (fun j m b => contraction F j (k+1) k b.down m.down)
    (fun l m a => creation F l k (k+1) m.down a.down)
    (fun j n a => contraction F j k (k-1) n.down a.down)
    (fun l n b => creation F l (k-1) k b.down n.down) ?_
  intro l j b a
  have h := congrArg (fun C : Matrix (Level (A i) k) (Level (A i) k) F =>
    C b.down a.down) (split_identity F k l j)
  rw [Matrix.add_apply, upper, lower, Matrix.mul_apply, Matrix.mul_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  focus
    refine congr (congrArg (fun u v : F => u + v) ?_) ?_
    focus exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
    exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => mul_comm _ _)
  by_cases e : l = j
  case neg => simp [e]
  case pos =>
    rw [ite_eq_left e, Matrix.one_apply]
    simp [e, ULift.down_inj]

namespace Classes

universe s

variable {K : Type s} [Fintype K]

/-- Evaluate a tensor after the common grouping at the occupied scale. -/
def outputMass (f : RingHom (Classes.{s, max v u, w} K F) NNReal) (a : Real)
    (p : S -> K) {B : S -> Type v} [forall j, Fintype (B j)] (T : Tensor F B) : NNReal :=
  priceMass (labelPrice f a (Set.range p)) (placedPrice f a p T)

open Classical Exterior in
/-- Evaluate the split with one common point at the occupied output
    scale. The scale is taken after grouping, including collisions.
    Each input wire occurs once. The zero tensor is allowed. -/
theorem marked_exterior_mass
    (f : RingHom (Classes.{s, max u v t, w} K F) NNReal) (hf : Monotone f)
    {a : Real} (ha : 0 < a) (p : S -> K) (pos : 0 < labelPrice f a (Set.range p))
    (T : Tensor F A) (x r y : I -> S) (i : I)
    [LinearOrder (A i)] (hx : forall j, Not (j = i) -> x j = y j)
    (hr : forall j, Not (j = i) -> r j = y j)
    (k : Nat) (z : Level (A i) (k+1)) (v : Level (A i) (k-1)) (w : Level (A i) k) :
    outputMass f a p (placed T y) *
      outputMass f a p (pairWire F (x i) (r i) (ULift.up.{t} w)) <=
    outputMass f a p (placed T x) *
      outputMass f a p (pairWire F (y i) (x i) (ULift.up.{t} z)) *
      outputMass f a p (pairWire F (y i) (r i) (ULift.up.{t} w)) +
    outputMass f a p (placed T r) *
      outputMass f a p (pairWire F (y i) (r i) (ULift.up.{t} v)) *
      outputMass f a p (pairWire F (y i) (x i) (ULift.up.{t} w)) := by
  let : Nonempty S := Nonempty.intro (y i)
  have e := exists_priceMass.{s, max v t, w, u} f hf ha p pos
  have key {B : S -> Type (max v t)} [forall j, Fintype (B j)] (U : Tensor F B) :
      outputMass f a p U = e.choose (ofTensor U) := e.choose_spec.2 B U
  rw [key, key, key, key, key, key, key, key]
  rw [<- map_mul, <- map_mul, <- map_mul, <- map_mul, <- map_mul, <- map_add]
  apply e.choose_spec.1
  exact Restricts.marked_exterior T x r y i hx hr k z v w

end Classes

end TensorGeometry

end
