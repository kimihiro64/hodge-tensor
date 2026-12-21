/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelNetwork
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionDiagonal
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointTargets

/-!
# Exact subrank of sums of products of shared labels

For an inclusion-minimal network joining all sites, the smallest
alphabet after taking powers gives the subrank of a monomial.
Each monomial may use its own cut. These subranks add exactly on
direct sums, with all repetitions included.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry.Classes

universe u v w

variable {S : Type u} {I : Type*} {F : Type w} [Field F] [Fintype S]

/-- A full diagonal can be recovered at exactly the partition cost. -/
def TightDiagonal (a : Classes.{u, v, w} S F) (d : Nat) : Prop :=
  And ((d : Classes.{u, v, w} S F) <= a) (PartitionBound a d)

variable {a b : Classes.{u, v, w} S F} {m n : Nat}

/-- Direct sums concatenate recoveries and add the two partition bounds. -/
theorem TightDiagonal.add (h : TightDiagonal a m) (k : TightDiagonal b n) :
    TightDiagonal (a+b) (m+n) := by
  rw [TightDiagonal, Nat.cast_add]
  exact And.intro (addMono h.1 k.1) (h.2.add k.2)

variable [Nontrivial S]

/-- At a matched cost no larger recovery using mixed summands is possible. -/
theorem TightDiagonal.iff_le (h : TightDiagonal a m) (n : Nat) :
    (n : Classes.{u, v, w} S F) <= a <-> n <= m := by
  constructor
  next => exact h.2.diagonal_le
  next =>
    intro le
    apply le_trans _ h.1
    have e := Nat.exists_eq_add_of_le le
    rw [e.choose_spec, Nat.cast_add]
    simpa only [add_zero] using addMono (le_refl (n : Classes.{u, v, w} S F))
      (zero_le_class (e.choose : Classes.{u, v, w} S F))

/-- The empty direct sum has cost zero. -/
theorem tightDiagonal_zero : TightDiagonal (0 : Classes.{u, v, w} S F) 0 := by
  have h := (inferInstance : Nontrivial S).exists_pair_ne
  let p := fun s => s = h.choose
  have l : Nonempty (Subtype p) := Nonempty.intro (Subtype.mk _ rfl)
  have r : Nonempty (Subtype (fun i => Not (p i))) :=
    Nonempty.intro (Subtype.mk h.choose_spec.choose h.choose_spec.choose_spec.symm)
  have e : cutRank p (0 : Classes.{u, v, w} S F) = 0 := map_zero (cutNat p l r)
  have cost := partitionBound_cut p l r (0 : Classes.{u, v, w} S F)
  rw [e] at cost
  exact And.intro Nat.cast_zero.le cost

/-- A finite sum of independent matched costs is matched. -/
theorem tightDiagonal_sum {J : Type*} (s : Finset J) (A : J -> Classes.{u, v, w} S F)
    (d : J -> Nat) (h : forall j, TightDiagonal (A j) (d j)) :
    TightDiagonal (s.sum A) (s.sum d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tightDiagonal_zero.{u, v, w} (S := S) (F := F))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih

/-- Arbitrary natural multiplicities, including zero. -/
theorem TightDiagonal.copies (h : TightDiagonal a m) (n : Nat) :
    TightDiagonal ((n : Classes.{u, v, w} S F) * a) (n*m) := by
  induction n with
  | zero => simpa using (tightDiagonal_zero.{u, v, w} (S := S) (F := F))
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact ih.add h

variable [Fintype I] {R : I -> S -> Prop} {K : I -> Type v} [forall i, Fintype (K i)]

/-- Each input is essential for connecting the full set of sites. -/
def MinimalNetwork [DecidableEq I] (R : I -> S -> Prop) : Prop :=
  And (ConnectsReaders (fun _ => True) R Finset.univ)
    (forall i, Not (ConnectsReaders (fun _ => True) R (Finset.univ.erase i)))

omit [Nontrivial S] [Fintype S] in
/-- Choose a proper cut for each index. Only its own label crosses it. -/
theorem MinimalNetwork.cuts [DecidableEq I] (h : MinimalNetwork R) :
    Exists fun c : I -> S -> Prop => forall i,
      And (SplitsReaders (c i) (fun _ => True))
        (forall j, SplitsReaders (c i) (R j) <-> j = i) := by
  have e (i : I) := essential_cut h.1 i (h.2 i)
  refine Exists.intro (fun i => (e i).choose) ?_
  intro i
  have a := (e i).choose_spec
  refine And.intro a.1 ?_
  intro j
  exact Iff.intro (a.2.2 j (Finset.mem_univ _)) (fun eq => by rw [eq]; exact a.2.1)

/-- One monomial on a network. Power zero means an absent factor. -/
def networkRow (F : Type w) [Field F] (R : I -> S -> Prop) (z : (i : I) -> K i)
    (e : I -> Nat) : Classes.{u, v, w} S F :=
  Finset.univ.prod fun i => ofTensor (shared F (R i) (z i)) ^ e i

/-- The smallest powered alphabet, counting an absent factor as width one. -/
def networkWidth [Nonempty I] (K : I -> Type v) [forall i, Fintype (K i)] (e : I -> Nat) :
    Nat := Finset.univ.inf' Finset.univ_nonempty fun i => Fintype.card (K i) ^ e i

private theorem recover_row (F : Type w) [Field F] (ne : forall i, Exists (R i))
    (z : (i : I) -> K i) (e : I -> Nat) (n : Nat)
    (wide : forall d, SplitsReaders d (fun _ : S => True) -> Exists fun i =>
      And (SplitsReaders d (R i)) (n <= Fintype.card (K i) ^ e i)) :
    (n : Classes.{u, v, w} S F) <= networkRow F R z e := by
  classical
  by_cases hn : n = 0
  next => rw [hn, Nat.cast_zero]; exact zero_le_class _
  let L := ULift.{v} (Fin n)
  let l : L := ULift.up (Fin.mk 0 (Nat.pos_of_ne_zero hn))
  have card : Fintype.card L = n := by simp [L]
  have h (i : I) := shared_power F (R i) (z i) (e i)
  let J := fun i => (h i).choose
  let : (i : I) -> Fintype (J i) := fun i => (h i).choose_spec.choose
  let j : (i : I) -> J i := fun i => (h i).choose_spec.choose_spec.choose
  have hj (i : I) := (h i).choose_spec.choose_spec.choose_spec
  have eq : networkRow F R z e =
      Finset.univ.prod fun i => ofTensor (shared F (R i) (j i)) :=
    Finset.prod_congr rfl (fun i _ => (hj i).2)
  have full : ofTensor (shared F (fun _ : S => True) l) = (n : Classes.{u, v, w} S F) := by
    unfold shared
    simp only [ite_true, pushId]
    exact (labelCard S F L).trans (congrArg Nat.cast card)
  rw [<- full, eq]
  refine network_recover F _ R l j _ (Exists.intro (Classical.arbitrary S) trivial)
    (fun i _ => ne i) ?_
  intro d hd
  have q := wide d hd
  refine Exists.intro q.choose (And.intro (Finset.mem_univ _) (And.intro q.choose_spec.1 ?_))
  rw [card]
  exact q.choose_spec.2.trans (hj _).1.ge

omit [Nontrivial S] in
open Classical in
private theorem cut_eval (F : Type w) [Field F] (ne : forall i, Exists (R i))
    (z : (i : I) -> K i) (e : I -> Nat) (c : S -> Prop)
    (hc : SplitsReaders c (fun _ => True)) :
    cutRank c (networkRow F R z e) =
      Finset.univ.prod fun i => if SplitsReaders c (R i) then Fintype.card (K i) ^ e i
        else 1 := by
  classical
  have l : Nonempty (Subtype c) := Nonempty.intro (Subtype.mk _ hc.1.choose_spec.2)
  have r : Nonempty (Subtype (fun s => Not (c s))) :=
    Nonempty.intro (Subtype.mk _ hc.2.choose_spec.2)
  apply Nat.cast_injective (R := NNReal)
  change cutPoint c l r (networkRow F R z e) = _
  rw [networkRow, map_prod, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, cutPoint_shared c l r _ _ (ne i)]
  by_cases h : SplitsReaders c (R i) <;> simp [h]

variable [Nonempty I] [DecidableEq I]

/-- Each product of powered labels has a matching partition bound
and recovery at the smallest powered width. -/
theorem MinimalNetwork.tight (h : MinimalNetwork R) (F : Type w) [Field F]
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i) (e : I -> Nat) :
    TightDiagonal (networkRow F R z e) (networkWidth K e) := by
  classical
  constructor
  next =>
    apply recover_row F ne
    intro d hd
    have t := h.1 d hd
    exact Exists.intro t.choose (And.intro t.choose_spec.2
      (Finset.inf'_le (fun i => Fintype.card (K i) ^ e i) (Finset.mem_univ _)))
  next =>
    have m := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i => Fintype.card (K i) ^ e i)
    let i := m.choose
    let c := h.cuts.choose i
    have t := h.cuts.choose_spec i
    have l : Nonempty (Subtype c) := Nonempty.intro (Subtype.mk _ t.1.1.choose_spec.2)
    have r : Nonempty (Subtype (fun s => Not (c s))) :=
      Nonempty.intro (Subtype.mk _ t.1.2.choose_spec.2)
    have cost := partitionBound_cut c l r (networkRow F R z e)
    rw [cut_eval F ne z e c t.1, Finset.prod_eq_single i
      (fun j _ u => ite_eq_right (fun s => u ((t.2 j).mp s))) (by simp),
      ite_eq_left ((t.2 i).mpr rfl)] at cost
    unfold networkWidth
    rw [m.choose_spec.2]
    exact cost

/-- The exact diagonal threshold for a whole sum, with an arbitrary
finite indexing set and possible repeated or constant monomials. -/
theorem MinimalNetwork.sum_iff (h : MinimalNetwork R) (F : Type w) [Field F]
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i)
    {J : Type*} (s : Finset J) (e : J -> I -> Nat) (n : Nat) :
    (n : Classes.{u, v, w} S F) <= s.sum (fun j => networkRow F R z (e j)) <->
      n <= s.sum (fun j => networkWidth K (e j)) :=
  (tightDiagonal_sum s _ _ (fun j => h.tight F ne z (e j))).iff_le n

/-- For alphabets of size at least two, it suffices to check the full
product and each single deletion at threshold two. These tests are
necessary for the formula even on one summand. -/
theorem minimalNetwork_iff_tests (F : Type w) [Field F] (R : I -> S -> Prop)
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i)
    (two : forall i, 2 <= Fintype.card (K i)) :
    MinimalNetwork R <->
      And (((2 : Nat) : Classes.{u, v, w} S F) <= networkRow F R z (fun _ => 1))
        (forall i, Not (((2 : Nat) : Classes.{u, v, w} S F) <=
          networkRow F R z (fun j => if j = i then 0 else 1))) := by
  classical
  constructor
  next =>
    intro h
    constructor
    next =>
      apply ((h.tight F ne z (fun _ => 1)).iff_le 2).mpr
      exact (Finset.le_inf'_iff _ _).mpr fun i _ => by simpa using two i
    next =>
      intro i can
      have b := ((h.tight F ne z (fun j => if j = i then 0 else 1)).iff_le 2).mp can
      have t := (Finset.le_inf'_iff _ _).mp b i (Finset.mem_univ i)
      simp at t
  next =>
    intro ok
    constructor
    next =>
      intro c hc
      by_contra miss
      have l : Nonempty (Subtype c) := Nonempty.intro (Subtype.mk _ hc.1.choose_spec.2)
      have r : Nonempty (Subtype (fun s => Not (c s))) :=
        Nonempty.intro (Subtype.mk _ hc.2.choose_spec.2)
      have le := cutRank_mono c ok.1
      have cast : cutRank c ((2 : Nat) : Classes.{u, v, w} S F) = 2 :=
        (map_natCast (cutNat c l r) 2).trans (Nat.cast_id _)
      rw [cast, cut_eval F ne _ _ c hc, Finset.prod_eq_one (fun i _ =>
        ite_eq_right (fun h => miss (Exists.intro i (And.intro (Finset.mem_univ i) h))))] at le
      exact (by decide : Not (2 <= (1 : Nat))) le
    next =>
      intro i conn
      apply ok.2 i
      apply recover_row F ne
      intro c hc
      have j := conn c hc
      have hj := (Finset.mem_erase.mp j.choose_spec.1).1
      refine Exists.intro j.choose (And.intro j.choose_spec.2 ?_)
      rw [ite_eq_right hj, pow_one]
      exact two j.choose

/-- For nontrivial alphabets minimal connectivity is also necessary for
the exact width formula on all individual words. -/
theorem minimalNetwork_iff_rows (F : Type w) [Field F] (R : I -> S -> Prop)
    (ne : forall i, Exists (R i)) (z : (i : I) -> K i)
    (two : forall i, 2 <= Fintype.card (K i)) :
    MinimalNetwork R <-> forall (e : I -> Nat) (n : Nat),
      (n : Classes.{u, v, w} S F) <= networkRow F R z e <-> n <= networkWidth K e := by
  constructor
  next => exact fun h e n => (h.tight F ne z e).iff_le n
  next =>
    intro rows
    apply (minimalNetwork_iff_tests F R ne z two).mpr
    constructor
    next =>
      apply (rows _ _).mpr
      exact (Finset.le_inf'_iff _ _).mpr fun i _ => by simpa using two i
    next =>
      intro i le
      have b := (rows _ _).mp le
      have t := (Finset.le_inf'_iff _ _).mp b i (Finset.mem_univ i)
      simp at t

end TensorGeometry.Classes

end
