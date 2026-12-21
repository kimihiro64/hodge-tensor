/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedSlices

/-!
# A diagonal lower bound for sums using arbitrary bipartitions

Contract an active site against a covector that kills every term
isolating that site. Each such term costs at most one diagonal entry.
All other terms still split the active set after the contraction.
The argument works over any field and each term may choose its own cut.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w

variable {J : Type v} {F : Type w} [Fintype J] [Field F]

/-- A finite family of scalar equations admits a common annihilator
which is nonzero outside at most one exceptional coordinate per equation.
All coordinates can be kept in the original field. -/
theorem slicePair_annihilator (C : Finset (J -> F)) :
    Exists fun f : J -> F => Exists fun B : Finset J =>
      And (B.card <= C.card) (And (forall j, Not (Membership.mem B j) -> Not (f j = 0))
        (forall c, Membership.mem C c -> slicePair f c = 0)) := by
  classical
  induction heq : C.card using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases all : forall c, Membership.mem C c -> forall i : J, c i = 0
    case pos =>
      refine Exists.intro (fun _ => 1) (Exists.intro Finset.empty
        (And.intro (Nat.zero_le _) (And.intro (fun _ _ => one_ne_zero) ?_)))
      intro c hc
      simp [slicePair, all c hc]
    push Not at all
    let a := all.choose
    have ha : Membership.mem C a := all.choose_spec.1
    let i := all.choose_spec.2.choose
    have nz : Not (a i = 0) := all.choose_spec.2.choose_spec
    let reduce := fun (c : J -> F) j => c j - c i / a i * a j
    let D := (C.erase a).image reduce
    have lt : D.card < C.card :=
      lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem ha)
    have h := ih D.card (lt.trans_eq heq) D rfl
    let g := h.choose
    let B := h.choose_spec.choose
    have k := h.choose_spec.choose_spec
    let b := slicePair g a / a i
    let f := fun j => g j - if j = i then b else 0
    refine Exists.intro f (Exists.intro (insert i B) (And.intro ?_ (And.intro ?_ ?_)))
    next =>
      exact (Finset.card_insert_le i B).trans
        (Nat.succ_le_of_lt (lt_of_le_of_lt k.1 (lt.trans_eq heq)))
    next =>
      intro j hj
      have ne : Not (j = i) := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
      have nb : Not (Membership.mem B j) := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
      simpa [f, ne] using k.2.1 j nb
    next =>
      intro c hc
      have eq : slicePair f c = slicePair g c - b * c i := by
        simp [slicePair, f, sub_mul, Finset.sum_sub_distrib, ite_mul]
      rw [eq]
      by_cases same : c = a
      case pos =>
        rw [same]
        exact sub_eq_zero.mpr ((div_eq_iff nz).mp (show slicePair g a / a i = b from rfl))
      case neg =>
        have z : slicePair g (reduce c) = 0 := k.2.2 _
          (Finset.mem_image_of_mem reduce (Finset.mem_erase.mpr (And.intro same hc)))
        have e : slicePair g (reduce c) = slicePair g c - c i / a i * slicePair g a := by
          simp only [slicePair, reduce, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          exact congrArg (fun x => _ - x)
            (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
        rw [e] at z
        rw [show b * c i = c i / a i * slicePair g a by
          unfold b
          ring]
        exact z

namespace Partition

variable {S : Type u} {U : Finset S}

private def Meets (U : Finset S) (p : S -> Prop) : Prop :=
  Exists fun i => And (Membership.mem U i) (p i)

private def Reads (U : Finset S) (p : S -> Prop) (A : (S -> J) -> F) : Prop :=
  forall x y, (forall i, Membership.mem U i -> p i -> x i = y i) -> A x = A y

/-- The decomposition may use a different bipartition for each term.
Only the two nonempty disjoint sets of active inputs read by a term matter. -/
private inductive Cover (U : Finset S) : ((S -> J) -> F) -> Nat -> Prop
  | zero : Cover U 0 0
  | term {p q : S -> Prop} {A B : (S -> J) -> F} :
      Meets U p -> Meets U q -> (forall s, p s -> Not (q s)) ->
      Reads U p A -> Reads U q B -> Cover U (fun x => A x * B x) 1
  | add {A B : (S -> J) -> F} {d e : Nat} :
      Cover U A d -> Cover U B e -> Cover U (A + B) (d + e)

section

variable [DecidableEq S] (o : S)

private def atSite (f : J -> F) (A : (S -> J) -> F) (x : S -> J) : F :=
  Finset.univ.sum fun j => f j * A (Function.update x o j)

private def Step (U : Finset S) (A : (S -> J) -> F) (n : Nat) : Prop :=
  Exists fun C : Finset (J -> F) => Exists fun d : Nat =>
    And (C.card + d <= n) (forall f, (forall c, Membership.mem C c -> slicePair f c = 0) ->
      Cover (U.erase o) (atSite o f A) d)

private theorem step_one {p q : S -> Prop} {A B : (S -> J) -> F}
    (hq : Meets U q) (sep : forall s, p s -> Not (q s))
    (ha : Reads U p A) (hb : Reads U q B) (ho : Not (q o)) :
    Step o U (fun x => A x * B x) 1 := by
  classical
  have ne (s : S) (hs : q s) : Not (s = o) := fun e => ho (Eq.mp (congrArg q e) hs)
  have eq (x : S -> J) (j : J) : B (Function.update x o j) = B x :=
    hb _ _ (fun s _ hs => Function.update_of_ne (ne s hs) _ _)
  have out (f : J -> F) :
      atSite o f (fun x => A x * B x) = fun x => atSite o f A x * B x := by
    funext x
    simp only [atSite, eq, Finset.sum_mul, mul_assoc]
  by_cases sub : Meets (U.erase o) p
  case pos =>
    refine Exists.intro Finset.empty (Exists.intro 1 (And.intro le_rfl ?_))
    intro f _
    rw [out]
    have right : Meets (U.erase o) q :=
      Exists.intro _ (And.intro (Finset.mem_erase.mpr
        (And.intro (ne _ hq.choose_spec.2) hq.choose_spec.1)) hq.choose_spec.2)
    refine Cover.term sub right sep ?_ ?_
    next =>
      intro x y h
      refine Finset.sum_congr rfl fun j _ => congrArg (fun z => f j * z) (ha _ _ ?_)
      intro s hs hp
      by_cases e : s = o
      case pos => simp [e]
      case neg => simp only [Function.update_of_ne e, h s
        (Finset.mem_erase.mpr (And.intro e hs)) hp]
    next =>
      intro x y h
      exact hb x y fun s hs hq => h s (Finset.mem_erase.mpr (And.intro (ne _ hq) hs)) hq
  case neg =>
    let c := fun j => A (fun _ => j)
    refine Exists.intro {c} (Exists.intro 0 (And.intro (by simp) ?_))
    intro f kill
    have z (x : S -> J) : atSite o f A x = 0 := by
      refine Eq.trans ?_ (kill c (Finset.mem_singleton_self _))
      refine Finset.sum_congr rfl fun j _ => congrArg (fun z => f j * z) (ha _ _ ?_)
      intro s hs hp
      have same : s = o := by
        by_contra bad
        exact sub (Exists.intro s (And.intro (Finset.mem_erase.mpr (And.intro bad hs)) hp))
      simp [same]
    rw [out, show (fun x => atSite o f A x * B x) = 0 from funext fun x => by simp [z]]
    exact Cover.zero

private theorem Cover.step {A : (S -> J) -> F} {n : Nat} (a : Cover U A n) :
    Step o U A n := by
  classical
  induction a with
  | zero =>
    refine Exists.intro Finset.empty (Exists.intro 0 (And.intro le_rfl ?_))
    intro f _
    rw [show atSite o f 0 = 0 from funext fun x => by simp [atSite]]
    exact Cover.zero
  | @term p q A B a b sep ha hb =>
    by_cases h : q o
    case neg => exact step_one o b sep ha hb h
    case pos =>
      simp_rw [mul_comm (A _) (B _)]
      exact step_one o a (fun s hs ht => sep s ht hs) hb ha (fun ht => sep o ht h)
  | @add A B d e _ _ a b =>
    let C := a.choose
    let D := b.choose
    have l := a.choose_spec.choose_spec
    have r := b.choose_spec.choose_spec
    refine Exists.intro (Union.union C D)
      (Exists.intro (a.choose_spec.choose + b.choose_spec.choose) (And.intro ?_ ?_))
    next =>
      have t := Nat.add_le_add l.1 r.1
      rw [Nat.add_add_add_comm] at t
      exact (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans t
    next =>
      intro f h
      have eq : atSite o f (A+B) = atSite o f A + atSite o f B := by
        funext x
        simp only [atSite, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [eq]
      exact Cover.add (l.2 f fun c hc => h c (Finset.mem_union.mpr (Or.inl hc)))
        (r.2 f fun c hc => h c (Finset.mem_union.mpr (Or.inr hc)))

private def Diag (U : Finset S) (A : (S -> J) -> F) : Prop :=
  forall x i j, Membership.mem U i -> Membership.mem U j -> Not (x i = x j) -> A x = 0

private theorem Diag.step {A : (S -> J) -> F} (h : Diag U A) (f : J -> F) :
    Diag (U.erase o) (atSite o f A) := by
  intro x i j hi hj diff
  have a := Finset.mem_erase.mp hi
  have b := Finset.mem_erase.mp hj
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (h _ i j a.2 b.2 ?_)
  simpa only [Function.update_of_ne a.1, Function.update_of_ne b.1] using diff

private theorem Diag.entry {A : (S -> J) -> F} (h : Diag U A)
    (ho : Membership.mem U o) (he : (U.erase o).Nonempty) (f : J -> F) (i : J) :
    atSite o f A (fun _ => i) = f i * A (fun _ => i) := by
  have a := Finset.mem_erase.mp he.choose_spec
  rw [atSite, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  next =>
    have eq : Function.update (fun _ : S => i) o i = (fun _ => i) := by
      funext s
      by_cases hs : s = o <;> simp [hs]
    rw [eq]
  next =>
    intro j _ ne
    refine mul_eq_zero_of_right _ (h _ o he.choose ho a.2 ?_)
    simpa only [Function.update_self, Function.update_of_ne a.1] using ne

omit [DecidableEq S] [Fintype J] in
private theorem Cover.vanish {A : (S -> J) -> F} {n : Nat} (a : Cover U A n)
    (small : forall i, Membership.mem U i -> i = o) : A = 0 := by
  induction a with
  | zero => rfl
  | add _ _ ha hb => rw [ha, hb, add_zero]
  | term h k sep _ _ =>
    have eq := (small _ h.choose_spec.1).trans (small _ k.choose_spec.1).symm
    apply (sep _ h.choose_spec.2).elim
    rw [eq]
    exact k.choose_spec.2

omit [DecidableEq S] in
private theorem Cover.lower {A : (S -> J) -> F} {n : Nat} (a : Cover U A n)
    (h : Diag U A) (h0 : U.Nonempty) (B : Finset J)
    (nz : forall i, Not (Membership.mem B i) -> Not (A (fun _ => i) = 0)) :
    Fintype.card J <= B.card + n := by
  classical
  induction U using Finset.strongInductionOn generalizing A n B
  next U ih =>
    let s := h0.choose
    have hs : Membership.mem U s := h0.choose_spec
    by_cases he : (U.erase s).Nonempty
    case neg =>
      have z := a.vanish s (fun i hi => Classical.byContradiction fun ne =>
        he (Exists.intro _ (Finset.mem_erase.mpr (And.intro ne hi))))
      have all : Finset.univ <= B := by
        intro i _
        by_contra miss
        exact nz i miss (congrFun z _)
      rw [<- Finset.card_univ]
      exact (Finset.card_le_card all).trans (Nat.le_add_right _ _)
    case pos =>
      have d := a.step s
      let C := d.choose
      let k := d.choose_spec.choose
      have step := d.choose_spec.choose_spec
      have ann := slicePair_annihilator C
      let f := ann.choose
      let D := ann.choose_spec.choose
      have lim := ann.choose_spec.choose_spec
      have keep (i : J) (out : Not (Membership.mem (Union.union B D) i)) :
          Not (atSite s f A (fun _ => i) = 0) := by
        rw [h.entry s hs he]
        exact mul_ne_zero
          (lim.2.1 _ (fun e => out (Finset.mem_union.mpr (Or.inr e))))
          (nz i (fun e => out (Finset.mem_union.mpr (Or.inl e))))
      have r := ih (U.erase s) (Finset.erase_ssubset hs)
        (step.2 f lim.2.2) (h.step s f) he (Union.union B D) keep
      refine r.trans ((Nat.add_le_add_right (Finset.card_union_le _ _) k).trans ?_)
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left ((Nat.add_le_add_right lim.1 k).trans step.1) _

end

omit [Fintype J] in
private theorem Cover.sum {I : Type*} (L : Finset I) (A : I -> (S -> J) -> F)
    (h : forall i, Cover U (A i) 1) :
    Cover U (L.sum A) L.card := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty]
    exact Cover.zero
  | insert i L hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_comm]
    exact Cover.add (h i) ih

variable [Fintype S]

open Classical in
private theorem cut (p : S -> Prop) (hl : Nonempty (Subtype p))
    (hr : Nonempty (Subtype (fun s => Not (p s)))) (A : Tensor F (fun _ : S => J)) :
    Cover Finset.univ A (flatten p A).rank := by
  classical
  let M := flatten p A
  have fac := (Matrix.factorsThrough_rank_identity M).1
  let L := fac.choose
  let R := fac.choose_spec.choose
  have dec : M = L * R := fac.choose_spec.choose_spec.trans
    (congrArg (fun B => B * R) (Matrix.mul_one L))
  let l := fun (k : Fin M.rank) (x : S -> J) => L (fun s => x s.val) k
  let r := fun (k : Fin M.rank) (x : S -> J) => R k (fun s => x s.val)
  let terms := fun k x => l k x * r k x
  have eq : A = Finset.univ.sum terms := by
    funext x
    have split : M (fun s => x s.val) (fun s => x s.val) = A x := flatten_split p A x
    rw [dec, Matrix.mul_apply] at split
    rw [Finset.sum_apply]
    exact split.symm
  have one (k : Fin M.rank) : Cover Finset.univ (terms k) 1 := by
    refine Cover.term (p := p) (q := fun s => Not (p s)) (A := l k) (B := r k)
      (Exists.intro _ (And.intro (Finset.mem_univ _) (Classical.choice hl).property))
      (Exists.intro _ (And.intro (Finset.mem_univ _) (Classical.choice hr).property))
      (fun _ hp hn => hn hp) ?_ ?_
    next =>
      intro x y agree
      exact congrArg (fun a => L a k) (funext fun s => agree _ (Finset.mem_univ _) s.property)
    next =>
      intro x y agree
      exact congrArg (fun b => R k b) (funext fun s => agree _ (Finset.mem_univ _) s.property)
  have z := Cover.sum Finset.univ terms one
  rw [Finset.card_univ, Fintype.card_fin, <- eq] at z
  exact z

private theorem diagonal_le [Nonempty S] {n : Nat}
    (h : Cover Finset.univ (diagonal S F J) n) : Fintype.card J <= n := by
  classical
  have diag : Diag Finset.univ (diagonal S F J) := by
    intro x i j _ _ ne
    refine Finset.sum_eq_zero fun b _ => ite_eq_right ?_
    intro e
    exact ne ((congrFun e i).symm.trans (congrFun e j))
  have nz (i : J) (_ : Not (Membership.mem (Finset.empty : Finset J) i)) :
      Not (diagonal S F J (fun _ => i) = 0) := by
    have eq (b : J) : ((fun _ : S => b) = fun _ => i) <-> b = i :=
      Iff.intro (fun e => congrFun e (Classical.arbitrary S)) (fun e => by rw [e])
    simp [diagonal, eq]
  have a := h.lower diag Finset.univ_nonempty Finset.empty nz
  change Fintype.card J <= 0 + n at a
  rwa [zero_add] at a

end Partition

namespace Classes

variable {S : Type u} [Fintype S]

/-- Every restriction to uniform alphabets can be written as a sum of at most
d products, each across some proper cut of its own. -/
def PartitionBound (a : Classes.{u, v, w} S F) (d : Nat) : Prop :=
  forall (J : Type v) [Fintype J] (T : Tensor F (fun _ : S => J)), ofTensor T <= a ->
    Exists fun k => And (k <= d) (Partition.Cover Finset.univ T k)

/-- Any single proper cut gives a valid budget, by matrix rank factorization. -/
theorem partitionBound_cut (p : S -> Prop) (hl : Nonempty (Subtype p))
    (hr : Nonempty (Subtype (fun s => Not (p s)))) (a : Classes.{u, v, w} S F) :
    PartitionBound a (cutRank p a) := by
  intro J _ T le
  exact Exists.intro _ (And.intro (cutRank_mono p le) (Partition.cut p hl hr T))

/-- Restrict a direct sum, then decompose its two restrictions independently. -/
theorem PartitionBound.add {a b : Classes.{u, v, w} S F} {d e : Nat}
    (ha : PartitionBound a d) (hb : PartitionBound b e) : PartitionBound (a+b) (d+e) := by
  classical
  revert ha hb
  refine induction a ?_
  intro A
  refine induction b ?_
  intro B ha hb J _ T ex
  change Restricts T (direct A.coeff B.coeff) at ex
  let f := ex.choose
  let L := act (fun s j k => f s j (Sum.inl k)) A.coeff
  let R := act (fun s j k => f s j (Sum.inr k)) B.coeff
  have eq : L + R = T := (actDirect f A.coeff B.coeff).symm.trans ex.choose_spec
  have l := ha J L (Exists.intro (fun s j k => f s j (Sum.inl k)) rfl)
  have r := hb J R (Exists.intro (fun s j k => f s j (Sum.inr k)) rfl)
  rw [<- eq]
  exact Exists.intro _ (And.intro (Nat.add_le_add l.choose_spec.1 r.choose_spec.1)
    (Partition.Cover.add l.choose_spec.2 r.choose_spec.2))

/-- A diagonal recovered from any such sum has at most d symbols.
The summands need not share any separating pair of sites. -/
theorem PartitionBound.diagonal_le [Nontrivial S] {a : Classes.{u, v, w} S F}
    {d n : Nat} (h : PartitionBound a d) (le : (n : Classes.{u, v, w} S F) <= a) : n <= d := by
  let K := ULift.{v} (Fin n)
  have k := labelCard S F K
  rw [show Fintype.card K = n by simp [K]] at k
  have t := h K (diagonal S F K) (k.le.trans le)
  have v := (Partition.diagonal_le t.choose_spec.2).trans t.choose_spec.1
  simpa [K] using v

end Classes

end TensorGeometry

end
