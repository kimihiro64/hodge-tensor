/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.DyadicClosure
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.TwoErrorRank

/-!
# A finite label test for failure of rational span membership

An exterior vector distinguishes exponentially many labels using fixed
directions, fixed real precision and a constant overhead in dyadic precision.
No spectral point or basis assumption occurs.
-/

set_option autoImplicit false

noncomputable section

namespace Submodule

universe u v

variable {V : Type u} [AddCommGroup V] [Module Rat V] {I : Type v} [Fintype I]

/-- Two labels match if their difference is in the span up to a divisible
error and a small rational error in the given finite directions. -/
def LabelMatch (S : Submodule Rat V) (x : V) (g : I -> V)
    (B d t : Nat) (i j : Fin (2 ^ t)) : Prop :=
  Exists fun z : I -> Int => Exists fun e : I -> Rat =>
    And (forall a, |e a| * (B : Rat) <= 1)
      (Membership.mem S (HSMul.hSMul (((i.val : Int) - j.val : Int) : Rat) x -
        Finset.univ.sum fun a =>
          HSMul.hSMul ((2 : Rat) ^ (t + d) * z a + e a) (g a)))

/-- A single integral observer works at every message length. -/
theorem LabelMatch.eq {S : Submodule Rat V} {x : V} {g : I -> V}
    {f : LinearMap (RingHom.id Rat) V Rat} {D B d t : Nat} {b : I -> Int}
    {i j : Fin (2 ^ t)}
    (ann : S <= LinearMap.ker f) (pos : 0 < D) (fx : f x = (D : Rat))
    (fg : forall a, f (g a) = (b a : Rat))
    (cost : Finset.univ.sum (fun a => |b a|) < (B : Int)) (gap : D < 2 ^ d)
    (hit : S.LabelMatch x g B d t i j) : i = j := by
  refine Exists.elim hit (fun z hz => ?_)
  refine Exists.elim hz (fun e he => ?_)
  let m := (i.val : Int) - j.val
  let Z : Int := Finset.univ.sum fun a => z a * b a
  let r : Int := m * D - 2 ^ (t + d) * Z
  have eqn := LinearMap.mem_ker.mp (ann he.2)
  simp only [map_sub, map_smul, map_sum, smul_eq_mul, fg, fx, add_mul,
    Finset.sum_add_distrib] at eqn
  have res : (r : Rat) = Finset.univ.sum fun a => e a * (b a : Rat) := by
    simp only [r, Z, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Int.cast_sum, Finset.mul_sum, <- mul_assoc, Int.cast_sub, m]
    simp only [Int.cast_sub, Int.cast_natCast] at eqn
    exact sub_eq_iff_eq_add'.mpr (sub_eq_zero.mp eqn)
  have dv : Dvd.dvd ((2 : Int) ^ (t + d)) (m * D) :=
    Exists.intro Z (sub_eq_zero.mp (integer_error_zero cost he.1 res))
  have range : m.natAbs < 2 ^ t := by
    have hi := i.isLt
    have hj := j.isLt
    unfold m
    omega
  have small : (m * D).natAbs < ((2 : Int) ^ (t + d)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
    change m.natAbs * D < 2 ^ t * 2 ^ d
    exact (Nat.mul_lt_mul_of_pos_right range pos).trans_le (Nat.mul_le_mul_left _ gap.le)
  have killed := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv small
  have nz : Not ((D : Int) = 0) := by omega
  exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp killed).resolve_right nz)))

/-- Failure of membership is equivalent to a family of finite equality tests.
The error budget and dyadic overhead precede the message length. -/
theorem notMem_iff_labelMatch (S : Submodule Rat V) (x : V) (g : I -> V) :
    Not (Membership.mem S x) <->
      Exists fun B : Nat => Exists fun d : Nat => forall t : Nat,
        forall i j : Fin (2 ^ t), S.LabelMatch x g B d t i j <-> i = j := by
  constructor
  next =>
    intro hx
    refine Exists.elim (exists_integral_observer hx g) (fun f hf => ?_)
    refine Exists.elim hf (fun D hd => ?_)
    refine Exists.elim hd (fun b hb => ?_)
    let M := Finset.univ.sum fun a => |b a|
    let B := M.natAbs + 1
    have cost : M < (B : Int) := by unfold B; omega
    refine Exists.intro B (Exists.intro D (fun t i j => Iff.intro ?_ ?_))
    next => exact LabelMatch.eq hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 cost Nat.lt_two_pow_self
    next =>
      intro h
      subst j
      refine Exists.intro (fun _ => 0) (Exists.intro (fun _ => 0) (And.intro ?_ ?_))
      next => intro a; simp
      next => simp
  next =>
    intro data hx
    refine Exists.elim data (fun B hb => ?_)
    refine Exists.elim hb (fun d hd => ?_)
    have hit : S.LabelMatch x g B d 1 1 0 := by
      refine Exists.intro (fun _ => 0) (Exists.intro (fun _ => 0) (And.intro ?_ ?_))
      next => intro a; simp
      next => simpa using hx
    exact (show Not ((1 : Fin (2 ^ 1)) = 0) by decide) ((hd 1 1 0).mp hit)

variable {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]

/-- If a nested search never finds x, one fixed tolerance and overhead
separate all labels at all stages, including arbitrarily late stages. -/
theorem never_mem_iff_uniform_labels (S : D -> Submodule Rat V) (mono : Monotone S)
    (x : V) (g : I -> V) :
    (forall n, Not (Membership.mem (S n) x)) <->
      Exists fun B : Nat => Exists fun d : Nat => forall n : D, forall t : Nat,
        forall i j : Fin (2 ^ t), (S n).LabelMatch x g B d t i j -> i = j := by
  constructor
  next =>
    intro miss
    have outside : Not (Membership.mem (iSup S) x) := by
      intro hx
      exact Exists.elim ((Submodule.mem_iSup_of_directed S mono.directed_le).mp hx) miss
    refine Exists.elim ((notMem_iff_labelMatch _ _ g).mp outside) (fun B hb => ?_)
    refine Exists.elim hb (fun d hd => ?_)
    refine Exists.intro B (Exists.intro d (fun n t i j hit => ?_))
    apply (hd t i j).mp
    refine Exists.elim hit (fun z hz => ?_)
    refine Exists.elim hz (fun e he => ?_)
    exact Exists.intro z (Exists.intro e (And.intro he.1 (le_iSup S n he.2)))
  next =>
    intro tests n hx
    refine Exists.elim tests (fun B hb => ?_)
    refine Exists.elim hb (fun d hd => ?_)
    have hit : (S n).LabelMatch x g B d 1 1 0 := by
      refine Exists.intro (fun _ => 0) (Exists.intro (fun _ => 0) (And.intro ?_ ?_))
      next => intro a; simp
      next => simpa using hx
    exact (show Not ((1 : Fin (2 ^ 1)) = 0) by decide) (hd n 1 1 0 hit)

/-- A finite dyadic comparison that beats the identity bound. Every nonzero
off-diagonal coefficient must be justified by a match at the same stage.
This test uses powers and cardinalities only. -/
def HasLabelSaving (S : Submodule Rat V) (x : V) (g : I -> V) (B d t : Nat) : Prop :=
  Exists fun Y : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Real =>
  Exists fun Z : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Real =>
  Exists fun G : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Real =>
  Exists fun b : Nat => Exists fun q : Nat => Exists fun R : Nat => Exists fun e : Real =>
    And (forall i, Y i i = 1)
    (And (forall i j, Not (Y i j = 0) -> S.LabelMatch x g B d t i j)
    (And (forall i j, Exists fun c : Int => (2 : Real)^b * Z i j = c)
    (And (forall i j, Exists fun c : Int => G i j = (2 : Real)^q * c)
    (And (Z.rank <= R) (And (0 <= e)
    (And ((Y - (Z + G)).frobeniusSq <= e^2 * Fintype.card (Fin (2 ^ t)))
      ((2 : Real) ^ ((b + q) * R) * (1 + e) ^ (2 ^ t : Nat) <
        (2 : Real) ^ (q * (Z + G).rank) * 2 ^ ((2 ^ t : Nat) - (Z + G).rank))))))))

/-- Every strict saving requires a collision. This is a finite lower bound. -/
theorem HasLabelSaving.collision {S : Submodule Rat V} {x : V} {g : I -> V} {B d t : Nat}
    (save : S.HasLabelSaving x g B d t) :
    Exists fun i : Fin (2 ^ t) => Exists fun j : Fin (2 ^ t) =>
      And (Not (i = j)) (S.LabelMatch x g B d t i j) := by
  by_contra no
  refine Exists.elim save (fun Y hy => ?_)
  refine Exists.elim hy (fun Z hz => ?_)
  refine Exists.elim hz (fun G hg => ?_)
  refine Exists.elim hg (fun b hb => ?_)
  refine Exists.elim hb (fun q hq => ?_)
  refine Exists.elim hq (fun R hr => ?_)
  refine Exists.elim hr (fun e h => ?_)
  have identity : Y = 1 := by
    apply Matrix.ext
    intro i j
    by_cases eq : i = j
    next => subst j; rw [h.1, Matrix.one_apply_eq]
    next =>
      rw [Matrix.one_apply_ne eq]
      by_contra nz
      exact no (Exists.intro i (Exists.intro j (And.intro eq (h.2.1 i j nz))))
  have p := h.2.2
  have err := p.2.2.2.2.1
  rw [identity] at err
  have cost := (Matrix.two_error_rank_pow (base := 2) (b := b) (q := q) Z G
    (by decide) (by simpa using p.1) (by simpa using p.2.1)
    p.2.2.1 p.2.2.2.1 err).2
  simp only [Fintype.card_fin, Nat.cast_ofNat] at cost
  exact (not_lt_of_ge cost) p.2.2.2.2.2

/-- Exact success gives the rank-one all-ones comparison at every positive length. -/
theorem hasLabelSaving_of_mem {S : Submodule Rat V} {x : V} (hx : Membership.mem S x)
    (g : I -> V) (B d t : Nat) (ht : 0 < t) : S.HasLabelSaving x g B d t := by
  let w : Fin (2 ^ t) -> Real := fun _ => 1
  let Y := Matrix.vecMulVec w w
  have one (i j) : Y i j = 1 := by simp [Y, w, Matrix.vecMulVec_apply]
  refine Exists.intro Y (Exists.intro Y (Exists.intro 0 (Exists.intro 0
    (Exists.intro 1 (Exists.intro 1 (Exists.intro 0 ?_))))))
  refine And.intro (fun i => one i i) (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro (Matrix.rank_vecMulVec_le w w) (And.intro le_rfl (And.intro ?_ ?_))))))
  next =>
    intro i j _
    refine Exists.intro (fun _ => 0) (Exists.intro (fun _ => 0) (And.intro ?_ ?_))
    next => intro a; simp
    next =>
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_zero, mul_zero, add_zero, zero_smul,
        Finset.sum_const_zero, sub_zero]
      exact S.smul_mem _ hx
  next => intro i j; exact Exists.intro 1 (by simp [one])
  next => intro i j; exact Exists.intro 0 (by simp)
  next => simp [Matrix.frobeniusSq]
  next =>
    have r : Y.rank <= 2 ^ t :=
      le_trans (Matrix.rank_vecMulVec_le w w) (Nat.one_le_two_pow)
    have gt : 1 < (2 ^ t : Nat) := lt_of_le_of_lt ht Nat.lt_two_pow_self
    rw [add_zero Y, one_mul Y.rank, <- pow_add, Nat.add_sub_of_le r]
    have hpow : (2 : Real) ^ 2 <= 2 ^ (2 ^ t : Nat) := by
      gcongr
      next => norm_num
      next => exact gt
    norm_num at hpow
    norm_num
    linarith

/-- Exact success at some finite stage is equivalent to finite comparisons
at every precision. Neither the search stage nor the label length needs
a bound in advance. The converse only needs a single length per tolerance. -/
theorem exists_mem_iff_label_saving (S : D -> Submodule Rat V) (mono : Monotone S)
    (x : V) (g : I -> V) :
    (Exists fun n => Membership.mem (S n) x) <->
      forall B d : Nat, Exists fun n : D => Exists fun t : Nat =>
        (S n).HasLabelSaving x g B d t := by
  constructor
  next =>
    intro h B d
    refine Exists.elim h (fun n hn => ?_)
    exact Exists.intro n (Exists.intro 1 (hasLabelSaving_of_mem hn g B d 1 (by decide)))
  next =>
    intro certificate
    by_contra h
    have miss : forall n, Not (Membership.mem (S n) x) :=
      fun n hn => h (Exists.intro n hn)
    refine Exists.elim ((never_mem_iff_uniform_labels S mono x g).mp miss) (fun B hb => ?_)
    refine Exists.elim hb (fun d hd => ?_)
    refine Exists.elim (certificate B d) (fun n hn => ?_)
    refine Exists.elim hn (fun t ht => ?_)
    refine Exists.elim ht.collision (fun i hi => ?_)
    exact Exists.elim hi (fun j hj => hj.1 (hd n t i j hj.2))

/-- Apply the search criterion to a possibly uncountable family of generators.
Each comparison can use only finitely many of them. -/
theorem mem_span_iff_label_saving {K : Type*} (c : K -> V) (x : V) (g : I -> V) :
    Membership.mem (Submodule.span Rat (Set.range c)) x <->
      forall B d : Nat, Exists fun s : Finset K => Exists fun t : Nat =>
        (Submodule.span Rat (Set.image c (s : Set K))).HasLabelSaving x g B d t := by
  classical
  let S : Finset K -> Submodule Rat V :=
    fun s => Submodule.span Rat (Set.image c (s : Set K))
  have mono : Monotone S := by
    intro s t h
    exact Submodule.span_mono (Set.image_mono (show (s : Set K) <= (t : Set K) from h))
  have eq : Submodule.span Rat (Set.range c) = iSup S := by
    apply le_antisymm
    next =>
      apply Submodule.span_le.mpr
      intro y hy
      refine Exists.elim hy (fun k hk => ?_)
      subst y
      apply le_iSup S {k}
      apply Submodule.subset_span
      exact Set.mem_image_of_mem c (show Membership.mem ({k} : Finset K) k by simp)
    next =>
      apply iSup_le
      intro s
      exact Submodule.span_mono (Set.image_subset_range c _)
  rw [eq, Submodule.mem_iSup_of_directed S mono.directed_le]
  exact exists_mem_iff_label_saving S mono x g

end Submodule

end
