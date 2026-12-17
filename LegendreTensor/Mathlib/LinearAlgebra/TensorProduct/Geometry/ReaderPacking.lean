/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedLabels

/-!
# Diagonal packing for shared labels with one common reader

A complete-word alphabet projects to a symbol at every site. When one
reader sees every word and the fibers have prescribed bounds, packing
loses at most the number of sites. Tensor powers remove that factor.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {S : Type u} {J K : Type v} {F : Type w}
    [Fintype S] [Fintype J] [Fintype K] [Field F]


open Classical in
/-- All words with the same symbol as j at one site. -/
def collisions (f : J -> J) (j : J) : Finset J :=
  Finset.univ.filter fun k => f k = f j

private theorem collisions_le (f : J -> J) (j : J) :
    (collisions f j).card <= Fintype.card J := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

private def separated (e : S -> J -> J) (C : Finset J) : Prop :=
  forall s i j, Membership.mem C i -> Membership.mem C j -> e s i = e s j -> i = j

omit [Fintype S] [Fintype J] in
private theorem extend {e : S -> J -> J} {C : Finset J} {k : J} [DecidableEq J]
    (h : separated e C) (free : forall s i, Membership.mem C i -> Not (e s k = e s i)) :
    separated e (insert k C) := by
  intro s i j a b eq
  rcases Finset.mem_insert.mp a with p | p
  case inl =>
    subst i
    rcases Finset.mem_insert.mp b with q | q
    case inl => exact q.symm
    case inr => exact (free s j q eq).elim
  case inr =>
    rcases Finset.mem_insert.mp b with q | q
    case inl =>
      subst j
      exact (free s i p eq.symm).elim
    case inr => exact h s i j p q eq

private theorem pack [Nonempty J] (e : S -> J -> J) (o : S) (d : Nat)
    (cap : forall s j, (collisions (e s) j).card * d <= Fintype.card J) :
    Exists fun C : Finset J => And (separated e C) (d <= Fintype.card S * C.card) := by
  classical
  let pool := Finset.univ.filter (separated e)
  have ne : pool.Nonempty := by
    refine Exists.intro Finset.empty (Finset.mem_filter.mpr
      (And.intro (Finset.mem_univ _) ?_))
    intro s i j hi
    exact (Finset.notMem_empty i hi).elim
  have best := Finset.exists_max_image pool Finset.card ne
  let C := best.choose
  have good : separated e C := (Finset.mem_filter.mp best.choose_spec.1).2
  let B (s : S) := C.biUnion (collisions (e s))
  have cover : Finset.univ <= Finset.univ.biUnion B := by
    intro k _
    apply Classical.byContradiction
    intro hn
    have free (s i) (hi : Membership.mem C i) (eq : e s k = e s i) : False := by
      apply hn
      refine Finset.mem_biUnion.mpr (Exists.intro s (And.intro (Finset.mem_univ _) ?_))
      exact Finset.mem_biUnion.mpr (Exists.intro i (And.intro hi
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) eq))))
    have nk : Not (Membership.mem C k) := fun h => free o k h rfl
    have l := best.choose_spec.2 (insert k C) (Finset.mem_filter.mpr
      (And.intro (Finset.mem_univ _) (extend good free)))
    rw [Finset.card_insert_of_notMem nk] at l
    exact Nat.not_succ_le_self _ l
  have per (s : S) : (B s).card * d <= C.card * Fintype.card J := by
    refine (Nat.mul_le_mul_right d (Finset.card_biUnion_le (s := C)
      (t := collisions (e s)))).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (fun j _ => cap s j)).trans_eq ?_
    rw [Finset.sum_const, smul_eq_mul]
  refine Exists.intro C (And.intro good ?_)
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos : 0 < Fintype.card J)
  have h := Nat.mul_le_mul_right d ((Finset.card_le_card cover).trans
    (Finset.card_biUnion_le (t := B)))
  rw [Finset.card_univ, Finset.sum_mul] at h
  refine (h.trans (Finset.sum_le_sum (fun s _ => per s))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ac_rfl

private theorem recover (e : S -> J -> J) (o : S) (he : Function.Injective (e o))
    (C : Finset J) (hc : separated e C) :
    Restricts (diagonal S F C) (push e (diagonal S F J)) := by
  classical
  let g : LocalMap F (fun _ : S => J) (fun _ => C) :=
    fun s i j => if e s i.val = j then 1 else 0
  refine Exists.intro g ?_
  funext y
  rw [actPush, actDiagonal, diagonal]
  rw [Finset.sum_eq_single (y o).val (fun j _ ne => by
    apply Finset.prod_eq_zero (Finset.mem_univ o)
    exact ite_eq_right (fun h => ne (he h).symm)) (by simp)]
  rw [Finset.sum_eq_single (y o) (fun j _ ne => by
    apply ite_eq_right
    intro h
    exact ne (congrFun h o)) (by simp)]
  unfold kernel
  split
  case isTrue hy =>
    apply Finset.prod_eq_one
    intro s _
    exact ite_eq_left (congrArg (fun i : C => e s i.val) (congrFun hy s).symm)
  case isFalse hy =>
    have s := not_forall.mp (fun k : forall s, y o = y s => hy (funext k))
    apply Finset.prod_eq_zero (Finset.mem_univ s.choose)
    apply ite_eq_right
    intro h
    exact s.choose_spec (Subtype.ext (hc s.choose _ _ (y o).property
      (y s.choose).property (Eq.symm h)))

private theorem collisions_prod (f : J -> J) (g : K -> K) (j : J) (k : K) :
    (collisions (fun t : Prod J K => (f t.1, g t.2)) (j,k)).card =
      (collisions f j).card * (collisions g k).card := by
  classical
  rw [<- Finset.card_product]
  apply congrArg Finset.card
  apply Finset.ext
  intro t
  simp [collisions]

namespace Classes

/-- One common reader sees each complete word. A site of width d sees
    symbols with at most a 1/d fraction of the words in each fiber. -/
def ReaderCode (o : S) (a : Classes.{u, v, w} S F) (d : S -> Nat) : Prop :=
  Exists fun J : Type v => Exists fun _ : Fintype J => Exists fun _ : Nonempty J =>
    Exists fun e : S -> J -> J => And (Function.Injective (e o))
      (And (forall s j, (collisions (e s) j).card * d s <= Fintype.card J)
        (a = ofTensor (push e (diagonal S F J))))

variable {o : S} {a b : Classes.{u, v, w} S F} {d h : S -> Nat}

/-- Independent codes with the same complete reader combine multiplicatively. -/
theorem ReaderCode.mul (x : ReaderCode o a d) (y : ReaderCode o b h) :
    ReaderCode o (a*b) (fun s => d s * h s) := by
  cases x
  rename_i U x
  cases x
  rename_i iu x
  cases x
  rename_i nu x
  cases x
  rename_i e x
  cases y
  rename_i V y
  cases y
  rename_i iv y
  cases y
  rename_i nv y
  cases y
  rename_i f y
  let u (s : S) (t : Prod U V) := (e s t.1, f s t.2)
  refine Exists.intro (Prod U V) (Exists.intro inferInstance
    (Exists.intro inferInstance (Exists.intro u (And.intro ?_ (And.intro ?_ ?_)))))
  case refine_1 =>
    intro i j eq
    exact Prod.ext (x.1 (congrArg Prod.fst eq)) (y.1 (congrArg Prod.snd eq))
  case refine_2 =>
    intro s t
    cases t
    rename_i i j
    unfold u
    rw [collisions_prod, mul_mul_mul_comm, Fintype.card_prod]
    exact Nat.mul_le_mul (x.2.1 s i) (y.2.1 s j)
  case refine_3 =>
    rw [x.2.2, y.2.2, <- tensor_diagonal, pushTensor]
    rfl

open Classical in
/-- A label shared on a set containing the common reader is a code. -/
theorem readerCode_shared (F : Type w) [Field F] (P : S -> Prop) (z : J) (ho : P o) :
    ReaderCode o (ofTensor (shared F P z)) (fun s => if P s then Fintype.card J else 1) := by
  let e := fun (s : S) (j : J) => if P s then j else z
  refine Exists.intro J (Exists.intro inferInstance (Exists.intro (Nonempty.intro z)
    (Exists.intro e (And.intro ?_ (And.intro ?_ rfl)))))
  case refine_1 =>
    intro i j eq
    simpa [e, ho] using eq
  case refine_2 =>
    intro s j
    dsimp only
    by_cases hs : P s
    case pos =>
      have eq : collisions (e s) j = {j} := by
        apply Finset.ext
        intro i
        simp [collisions, e, hs]
      rw [eq, Finset.card_singleton, one_mul, ite_eq_left hs]
    case neg =>
      rw [ite_eq_right hs, mul_one]
      exact collisions_le _ _

/-- The empty word has one symbol at every site. -/
theorem readerCode_one (F : Type w) [Field F] (o : S) :
    ReaderCode o (1 : Classes.{u, v, w} S F) (fun _ => 1) := by
  refine Exists.intro PUnit.{v+1} (Exists.intro inferInstance
    (Exists.intro inferInstance (Exists.intro (fun _ x => x)
      (And.intro (fun _ _ e => e) (And.intro ?_ ?_)))))
  case refine_1 =>
    intro s j
    rw [mul_one]
    exact collisions_le _ _
  case refine_2 =>
    rw [pushId]
    exact (labelUnit S F).symm

/-- An arbitrary tensor power retains the same complete reader. -/
theorem ReaderCode.pow (x : ReaderCode o a d) (k : Nat) :
    ReaderCode o (a^k) (fun s => d s ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact readerCode_one F o
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul x

/-- A restriction to a diagonal loses at most a factor of the number of sites. -/
theorem ReaderCode.extract (x : ReaderCode o a d) (D : Nat) (lo : forall s, D <= d s) :
    Exists fun m : Nat => And ((m : Classes.{u, v, w} S F) <= a)
      (D <= Fintype.card S * m) := by
  cases x
  rename_i U x
  cases x
  rename_i iu x
  cases x
  rename_i nu x
  cases x
  rename_i e x
  have t := pack e o D (fun s j =>
    (Nat.mul_le_mul_left _ (lo s)).trans (x.2.1 s j))
  let C := t.choose
  refine Exists.intro C.card (And.intro ?_ t.choose_spec.2)
  have lab := labelCard S F C
  rw [Fintype.card_coe] at lab
  rw [<- lab, x.2.2]
  exact recover e o x.1 C t.choose_spec.1

private theorem remove_loss {a d C : Real} (ha : 0 <= a) (hc : 0 < C)
    (b : forall k : Nat, d^k <= C * a^k) : d <= a := by
  apply le_of_not_gt
  intro lt
  have hd := ha.trans_lt lt
  have e := exists_pow_lt_of_lt_one (div_pos zero_lt_one hc) ((div_lt_one hd).mpr lt)
  have l := mul_lt_mul_of_pos_right e.choose_spec hc
  have u : 1 = 1/C * C := (div_eq_iff hc.ne').mp rfl
  rw [<- u, mul_comm] at l
  have v := mul_lt_mul_of_pos_right l (pow_pos hd e.choose)
  rw [one_mul, mul_assoc, <- mul_pow] at v
  have m : a = a/d * d := (div_eq_iff hd.ne').mp rfl
  rw [<- m] at v
  exact v.not_ge (b _)

/-- The one-time packing loss disappears under powers. Every spectral
    point pays at least the smallest certified width. -/
theorem ReaderCode.lower (x : ReaderCode o a d) (D : Nat) (lo : forall s, D <= d s)
    (f : RingHom (Classes.{u, v, w} S F) NNReal) (hf : Monotone f) :
    (D : NNReal) <= f a := by
  have z : Nonempty S := Nonempty.intro o
  apply NNReal.coe_le_coe.mp
  have pos : (0 : Real) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  apply remove_loss (NNReal.coe_nonneg _) pos
  intro k
  have t := (x.pow k).extract (D^k) (fun s => Nat.pow_le_pow_left (lo s) k)
  have e := hf t.choose_spec.1
  rw [map_natCast, map_pow] at e
  have c : ((D^k : Nat) : NNReal) <= (Fintype.card S : NNReal) * f a ^ k := by
    have l : ((D^k : Nat) : NNReal) <= ((Fintype.card S * t.choose : Nat) : NNReal) :=
      Nat.cast_le.mpr t.choose_spec.2
    rw [Nat.cast_mul] at l
    exact l.trans (mul_le_mul' le_rfl e)
  rw [Nat.cast_pow] at c
  have g := NNReal.coe_le_coe.mpr c
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] at g
  rw [NNReal.coe_natCast]
  exact g

end Classes

end TensorGeometry

end
