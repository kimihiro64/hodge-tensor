/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FilteredBands

/-!
# Independent boundaries from identical ambient periods
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p : Nat) (v : AmbientClass X (2*p))
    (U : Opens (TopCat.of (ComplexPoint X))) (b : PeriodDomain X p)
    (P : Nat -> Opens (TopCat.of (ComplexPoint X)))

variable (s t : FilteredSource X p) (d : Nat -> bandHom X p U P)
    (a : Nat -> bandHigher X p U P) (words : realizesWords X p U b P s t d a)

include words in
/-- Even a nonlinear function of the ambient class sees zero
contrast between the two sides. -/
theorem realizesWords.missed_bit (F : PeriodDomain X p -> Rat) (i : Nat)
    (word : Nat -> Bool) (bit : word i = true)
    (L : Module.Dual Rat (bandHom X p U P)) (read : filteredBandRead X p U P s t word L) :
    L (d (i+1)) - L (d 0) -
      (F (bandPush X p U P (d (i+1))) - F (bandPush X p U P (d 0))) = 1 := by
  have e := ((words.2.2 word).2 L read).2 i
  rw [words.2.1, map_sub, ite_eq_left bit] at e
  rw [e, words.1, words.1, sub_self, sub_zero]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
include words in
/-- The input sequence and its union are fixed before n is chosen.
The reference plus n further bands give n independent boundaries. -/
theorem realizesWords.boundaries (n : Nat) :
    boundaryRoom X p U (bandUnion X U P) le_sup_right n := by
  let Z := bandUnion X U P
  let h : U <= Z := le_sup_right
  let y := fun i : Fin n => windowBoundary X p Z (a i.val)
  let word := fun (i : Fin n) (j : Nat) => decide (i.val = j)
  let L := fun i => (words.2.2 (word i)).1.choose
  have good (i) := (words.2.2 (word i)).1.choose_spec
  have kill (i) (r : OpenGroup (2*p) U) : L i (openHomologyMap (2*p) h r) = 0 :=
    readsBands.base X p _ U P (good i).1 r
  have delta (i j : Fin n) : L i (y j) = if i = j then 1 else 0 := by
    have e := ((words.2.2 (word i)).2 (L i) (good i)).2 j.val
    simpa only [word, decide_eq_true_eq, Fin.val_inj] using e
  let B := Pi.basisFun Rat (Fin n)
  let T := B.constr Rat y
  let proj := (relativeHomologyProjection Rat (nestedPair h) (2*p)).hom
  have read (i : Fin n) : (L i).comp T = LinearMap.proj i := by
    apply B.ext
    intro j
    change L i (T (B j)) = B j i
    rw [show T (B j) = y j from B.constr_basis Rat y j, delta]
    simp [B, Pi.basisFun_apply, Pi.single_apply]
  have inj : Function.Injective (proj.comp T) := by
    intro x u e
    have zero : proj (T x - T u) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr e)
    refine Exists.elim ((relativeProjection_eq_zero_iff (nestedPair h) _ _).mp zero)
      fun d hd => ?_
    funext i
    have eq : L i (T x - T u) = 0 := (congrArg (L i) hd.symm).trans (kill i d)
    rw [map_sub] at eq
    have value (w : Fin n -> Rat) : L i (T w) = w i := DFunLike.congr_fun (read i) w
    rw [value, value] at eq
    exact sub_eq_zero.mp eq
  let D := proj.comp T
  refine Exists.intro (LinearMap.range D) (And.intro ?_
    (And.intro (Module.Finite.range D) ?_))
  next =>
    intro q hq
    refine Exists.elim hq fun w hw => ?_
    let G := B.constr Rat (fun i : Fin n => a i.val)
    have eq : (windowBoundary X p Z).comp G = T := by
      apply B.ext
      intro i
      rw [LinearMap.comp_apply, show G (B i) = a i.val from B.constr_basis Rat (fun k => a k.val) i,
        show T (B i) = y i from B.constr_basis Rat y i]
    refine Exists.intro (G w) ?_
    exact (congrArg proj (DFunLike.congr_fun eq w)).trans hw
  next =>
    change n <= Module.finrank Rat (LinearMap.range (proj.comp T))
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_fin]

/-- Each column asks for one specified band. The selectors may depend
on the column. The observer and the input boundaries do not. -/
def bandTable {n : Nat} (L : Fin n -> Module.Dual Rat (bandHom X p U P)) :
    Matrix (Fin n) (Fin n) Real :=
  Matrix.of fun i j =>
    (L j (windowBoundary X p (bandUnion X U P) (a i.val)) : Real)

def bandPrice {n : Nat} (L : Fin n -> Module.Dual Rat (bandHom X p U P)) : Prop :=
  forall (Z G : Matrix (Fin n) (Fin n) Real) (base k q : Nat) (e : Real),
    2 <= base -> 1 <= q -> 0 <= e ->
    (forall i j, Exists fun z : Int => (base : Real)^k * Z i j = z) ->
    (forall i j, Exists fun z : Int => G i j = (base : Real)^q * z) ->
    (bandTable X p U P a L - (Z + G)).frobeniusSq <= e^2 * n ->
      n * ((q * Real.log base - Real.log 2) * (1-e^2) + Real.log 2 - Real.log (1+e)) <=
        (k + (q : Real)) * Z.rank * Real.log base

set_option maxHeartbeats 1300000 in
include words in
theorem realizesWords.price (n : Nat) :
    Exists fun L : Fin n -> Module.Dual Rat (bandHom X p U P) =>
      (forall j, filteredBandRead X p U P s t (fun i => decide (i = j.val)) (L j)) /\
      bandTable X p U P a L = 1 /\ bandPrice X p U P a L := by
  let f := fun (j : Fin n) (i : Nat) => decide (i = j.val)
  let L := fun j => (words.2.2 (f j)).1.choose
  have read (j) := (words.2.2 (f j)).1.choose_spec
  have eq : bandTable X p U P a L = 1 := by
    ext i j
    rw [bandTable, Matrix.of_apply, ((words.2.2 (f j)).2 (L j) (read j)).2 i.val,
      Matrix.one_apply]
    by_cases h : i = j
    next => subst j; simp [f]
    next => simp [f, h, Fin.val_inj]
  refine Exists.intro L (And.intro read (And.intro eq ?_))
  intro Z G base k q e lo hi pos den div err
  rw [eq] at err
  have test := Matrix.two_error_rank_log Z G lo hi den div (le_refl Z.rank) pos
    (by rw [Fintype.card_fin]; exact err)
  rw [Fintype.card_fin] at test
  exact test

end
end LegendreTensor.Hodge
