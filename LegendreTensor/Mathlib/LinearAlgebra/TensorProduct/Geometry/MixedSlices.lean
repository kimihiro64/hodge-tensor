/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutRank

/-!
# A diagonal bound for slices at different sites

Each linear equation at a site excludes at most one new pivot index
for an annihilating vector. Use opposite pivot directions at two sites.
A common surviving pivot would isolate a single nonzero diagonal entry.
This works over finite fields and uses no ordering on the field.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {J : Type v} {F : Type w} [Fintype J] [Field F]

/-- The scalar condition imposed by a slice vector on a local test. -/
def slicePair (f c : J -> F) : F := Finset.univ.sum fun j => f j * c j

private def pivot (idx : J -> Int) (C : Finset (J -> F)) (j : J) : Prop :=
  Exists fun f : J -> F => And (f j = 1)
    (And (forall i, idx i < idx j -> f i = 0)
      (forall c, Membership.mem C c -> slicePair f c = 0))

private theorem eliminate {idx : J -> Int} {C : Finset (J -> F)} {a : J -> F}
    {i j : J} (lt : idx i < idx j) (pi : pivot idx C i) (pj : pivot idx C j)
    [DecidableEq (J -> F)] (lost : Not (pivot idx (insert a C) j)) :
    pivot idx (insert a C) i := by
  cases pi
  rename_i f hf
  cases pj
  rename_i g hg
  have nz : Not (slicePair g a = 0) := by
    intro hz
    apply lost
    refine Exists.intro g (And.intro hg.1 (And.intro hg.2.1 ?_))
    intro c hc
    rcases Finset.mem_insert.mp hc with e | h
    case inl => rwa [e]
    case inr => exact hg.2.2 _ h
  let b := slicePair f a / slicePair g a
  let u : J -> F := fun k => f k - b * g k
  have eq (c : J -> F) : slicePair u c = slicePair f c - b * slicePair g c := by
    simp only [slicePair, u, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  refine Exists.intro u (And.intro ?_ (And.intro ?_ ?_))
  case refine_1 => simp [u, hf.1, hg.2.1 i lt]
  case refine_2 =>
    intro k e
    simp [u, hf.2.1 k e, hg.2.1 k (e.trans lt)]
  case refine_3 =>
    intro c hc
    rw [eq]
    rcases Finset.mem_insert.mp hc with h | h
    case inl =>
      have d : slicePair f a = b * slicePair g a := (div_eq_iff nz).mp rfl
      rw [h, <- d, sub_self]
    case inr => rw [hf.2.2 c h, hg.2.2 c h, mul_zero, sub_zero]

private theorem few_lost (idx : J -> Int) (inj : Function.Injective idx)
    (C : Finset (J -> F)) :
    Exists fun B : Finset J => And (B.card <= C.card)
      (forall i, Not (Membership.mem B i) -> pivot idx C i) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    refine Exists.intro Finset.empty (And.intro (Nat.le_refl 0) ?_)
    intro i _
    refine Exists.intro (fun j => if j = i then 1 else 0) (And.intro (by simp) (And.intro ?_ ?_))
    case refine_1 =>
      intro j lt
      apply ite_eq_right
      intro e
      exact lt.ne (congrArg idx e)
    case refine_2 => simp
  | @insert a C ha ih =>
    cases ih
    rename_i B h
    let lost := Finset.univ.filter fun i => And (Not (pivot idx (insert a C) i))
      (Not (Membership.mem B i))
    rw [Finset.card_insert_of_notMem ha]
    by_cases ne : lost.Nonempty
    case neg =>
      refine Exists.intro B (And.intro (h.1.trans (Nat.le_succ _)) ?_)
      intro i hi
      apply Classical.byContradiction
      intro bad
      exact ne (Exists.intro i (Finset.mem_filter.mpr
        (And.intro (Finset.mem_univ i) (And.intro bad hi))))
    case pos =>
      have ex := Finset.exists_max_image lost idx ne
      let j := ex.choose
      have hj := (Finset.mem_filter.mp ex.choose_spec.1).2
      refine Exists.intro (insert j B)
        (And.intro ((Finset.card_insert_le j B).trans (Nat.succ_le_succ h.1)) ?_)
      intro i hi
      have ni : Not (i = j) := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
      have nb : Not (Membership.mem B i) := fun e => hi (Finset.mem_insert.mpr (Or.inr e))
      apply Classical.byContradiction
      intro bad
      have le : idx i <= idx j := ex.choose_spec.2 i
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (And.intro bad nb)))
      exact bad (eliminate (lt_of_le_of_ne le (fun e => ni (inj e)))
        (h.2 i nb) (h.2 j hj.2) hj.1)

variable {S : Type u} [Fintype S]

/-- Evaluate a tensor on one covector at each site. -/
def contract (w : S -> J -> F) (T : Tensor F (fun _ : S => J)) : F :=
  act (fun s (_ : PUnit.{v+1}) j => w s j) T (fun _ => PUnit.unit)

/-- Local linear conditions that force the multilinear evaluation to vanish. -/
def Kills (C : S -> Finset (J -> F)) (T : Tensor F (fun _ : S => J)) : Prop :=
  forall w : S -> J -> F,
    (forall s c, Membership.mem (C s) c -> slicePair (w s) c = 0) -> contract w T = 0

/-- A diagonal on two or more sites needs at least as many local conditions
    as symbols, even when the conditions are distributed arbitrarily. -/
theorem Kills.diagonal_card [Nontrivial S] {C : S -> Finset (J -> F)}
    (h : Kills C (diagonal S F J)) :
    Fintype.card J <= Finset.univ.sum (fun s => (C s).card) := by
  classical
  have e := exists_pair_ne S
  let l := e.choose
  let r := e.choose_spec.choose
  have ne : Not (r = l) := e.choose_spec.choose_spec.symm
  let f := fun j : J => (((Fintype.equivFin J) j).val : Int)
  have inj : Function.Injective f := by
    intro x y he
    apply (Fintype.equivFin J).injective
    apply Fin.ext
    exact Int.ofNat_inj.mp he
  let idx (s : S) (j : J) := if s = l then f j else -f j
  have hi (s : S) : Function.Injective (idx s) := by
    intro i j he
    by_cases eq : s = l
    case pos => exact inj (by simpa [idx, eq] using he)
    case neg => exact inj (by simpa [idx, eq] using he)
  let d (s) := few_lost (idx s) (hi s) (C s)
  let B (s) := (d s).choose
  have cover : Finset.univ <= Finset.univ.biUnion B := by
    intro j _
    apply Classical.byContradiction
    intro hn
    have ht (s : S) : pivot (idx s) (C s) j := by
      apply (d s).choose_spec.2
      intro k
      exact hn (Finset.mem_biUnion.mpr (Exists.intro s (And.intro (Finset.mem_univ _) k)))
    let w (s) := (ht s).choose
    have test := h w (fun s => (ht s).choose_spec.2.2)
    rw [contract, actDiagonal] at test
    change Finset.univ.sum (fun i => Finset.univ.prod fun s => w s i) = 0 at test
    have off (i : J) (_ : Membership.mem Finset.univ i) (diff : Not (i = j)) :
        (Finset.univ.prod fun s => w s i) = 0 := by
      rcases lt_or_gt_of_ne (fun e : f i = f j => diff (inj e)) with a | a
      case inl =>
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        exact (ht l).choose_spec.2.1 i (by simpa [idx] using a)
      case inr =>
        apply Finset.prod_eq_zero (Finset.mem_univ r)
        exact (ht r).choose_spec.2.1 i (by simpa [idx, ne] using a)
    rw [Finset.sum_eq_single j off (by simp),
      Finset.prod_eq_one (fun s _ => (ht s).choose_spec.1)] at test
    exact one_ne_zero test
  rw [<- Finset.card_univ]
  exact (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => (d s).choose_spec.1))

open Classical in
/-- Combine two systems of slice conditions site by site. -/
theorem Kills.add {C D : S -> Finset (J -> F)} {T U : Tensor F (fun _ : S => J)}
    (h : Kills C T) (k : Kills D U) :
    Kills (fun s => Union.union (C s) (D s)) (T + U) := by
  intro w hw
  have a := h w (fun s c e => hw s c (Finset.mem_union.mpr (Or.inl e)))
  have b := k w (fun s c e => hw s c (Finset.mem_union.mpr (Or.inr e)))
  have eq : contract w (T + U) = contract w T + contract w U := by
    simp only [contract, act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [eq, a, b, add_zero]

open Classical in
private theorem local_conditions (o : S) (p : S -> Prop) (he : forall s, p s <-> s = o)
    (T : Tensor F (fun _ : S => J)) :
    Exists fun B : Finset (J -> F) =>
      And (B.card <= (flatten p T).rank)
        (forall w : S -> J -> F,
          (forall c, Membership.mem B c -> slicePair (w o) c = 0) -> contract w T = 0) := by
  let a : Subtype p := Subtype.mk o ((he o).mpr rfl)
  have all (i : Subtype p) : i = a := Subtype.ext ((he i.val).mp i.property)
  let e : Equiv J (Side p (fun _ => J)) :=
    { toFun := fun j _ => j
      invFun := fun x => x a
      left_inv := fun _ => rfl
      right_inv := fun x => funext fun i => congrArg x (all i).symm }
  let M := flatten p T
  have fact := (Matrix.factorsThrough_rank_identity M).1
  let L := fact.choose
  let R := fact.choose_spec.choose
  have dec : M = L * R := by
    exact fact.choose_spec.choose_spec.trans
      (congrArg (fun M => M * R) (Matrix.mul_one L))
  let col (k : Fin M.rank) (j : J) := L (e j) k
  refine Exists.intro (Finset.univ.image col) (And.intro ?_ ?_)
  case refine_1 =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  case refine_2 =>
    intro w hw
    let g : LocalMap F (fun _ : S => J) (fun _ => PUnit.{v+1}) := fun s _ j => w s j
    have zero : sideMap p g * L = 0 := by
      apply Matrix.ext
      intro i k
      rw [Matrix.mul_apply]
      have b := hw (col k) (Finset.mem_image_of_mem col (Finset.mem_univ k))
      refine Eq.trans (Eq.symm (Fintype.sum_equiv e (fun j => w o j * col k j)
        (fun y => sideMap p g i y * L y k) ?_)) b
      intro j
      rw [sideMap, Matrix.of_apply, Finset.prod_eq_single a
        (fun x _ ne => (ne (all x)).elim) (by simp)]
      rfl
    let x := fun _ : S => PUnit.unit.{v+1}
    change act g T x = 0
    have e0 : sideMap p g * M = 0 := by
      refine (congrArg (fun B => sideMap p g * B) dec).trans ?_
      rw [<- Matrix.mul_assoc, zero, Matrix.zero_mul]
    change sideMap p g * flatten p T = 0 at e0
    rw [<- flatten_split p (act g T) x, flatten_act, e0, Matrix.zero_mul]
    rfl

namespace Classes

/-- Every restriction to uniform alphabets is killed by at most d local
    conditions in total. The conditions may occur at different sites. -/
def SliceBound (a : Classes.{u, v, w} S F) (d : Nat) : Prop :=
  forall (J : Type v) [Fintype J] (T : Tensor F (fun _ : S => J)), ofTensor T <= a ->
    Exists fun C : S -> Finset (J -> F) =>
      And (Finset.univ.sum (fun s => (C s).card) <= d) (Kills C T)

/-- The rank at any single site supplies a slice bound. -/
theorem sliceBound_cut (o : S) (a : Classes.{u, v, w} S F) :
    SliceBound a (cutRank (fun s => s = o) a) := by
  classical
  intro J _ T le
  have k := local_conditions o (fun s => s = o) (fun _ => Iff.rfl) T
  let C := fun s : S => if s = o then k.choose else Finset.empty
  refine Exists.intro C (And.intro ?_ ?_)
  case refine_1 =>
    rw [Finset.sum_eq_single o (fun s _ ne => by
      rw [show C s = Finset.empty by simp [C, ne]]
      rfl) (by simp)]
    have h := k.choose_spec.1.trans (cutRank_mono (fun s => s = o) le)
    simpa only [C, ite_true] using h
  case refine_2 =>
    intro w hw
    apply k.choose_spec.2 w
    intro c e
    exact hw o c (by simpa [C] using e)

/-- Distinct summands can use different, independently chosen sites. -/
theorem SliceBound.add {a b : Classes.{u, v, w} S F} {d e : Nat}
    (ha : SliceBound a d) (hb : SliceBound b e) : SliceBound (a+b) (d+e) := by
  classical
  revert ha hb
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B ha hb J _ T ex
  change Restricts T (direct A.coeff B.coeff) at ex
  let f := ex.choose
  let U := act (fun s j k => f s j (Sum.inl k)) A.coeff
  let V := act (fun s j k => f s j (Sum.inr k)) B.coeff
  have h : U + V = T := (actDirect f A.coeff B.coeff).symm.trans ex.choose_spec
  have l := ha J U (Exists.intro (fun s j k => f s j (Sum.inl k)) rfl)
  have r := hb J V (Exists.intro (fun s j k => f s j (Sum.inr k)) rfl)
  rw [<- h]
  refine Exists.intro _ (And.intro ?_ (l.choose_spec.2.add r.choose_spec.2))
  apply le_trans _ (Nat.add_le_add l.choose_spec.1 r.choose_spec.1)
  rw [<- Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _

/-- Every diagonal extracted from such a sum has size at most the total cost. -/
theorem SliceBound.diagonal_le [Nontrivial S] {a : Classes.{u, v, w} S F}
    {d n : Nat} (h : SliceBound a d) (le : (n : Classes.{u, v, w} S F) <= a) : n <= d := by
  let K := ULift.{v} (Fin n)
  have k := labelCard S F K
  rw [show Fintype.card K = n by simp [K]] at k
  have t := h K (diagonal S F K) (k.le.trans le)
  have v := t.choose_spec.2.diagonal_card.trans t.choose_spec.1
  simpa [K] using v

end Classes

end TensorGeometry

end
