/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.QuotientPairing

/-!
# Precision in systems over a parameter ring

Keep the parameters generic modulo each prime. A nonzero polynomial
in the parameters alone that belongs to the equation ideal must pay
the joint cost at every nonzero coefficient. No common choice of
unknowns at different primes is needed.
-/

set_option autoImplicit false

noncomputable section

namespace MvPolynomial

variable {T X I S : Type*} [CommRing S] [IsDomain S]

/-- It is enough to check the parameters at the first residue level.
Cancellability in the target before reduction is important here. -/
theorem parameter_power (q : RingHom (MvPolynomial T Int) S) (p : Nat)
    (reg : Not ((p : S) = 0))
    (faithful : forall b, Dvd.dvd (p : S) (q b) ->
      map (Int.castRingHom (ZMod p)) b = 0)
    (e : Nat) (b : MvPolynomial T Int) (h : Dvd.dvd ((p : S) ^ e) (q b)) :
    Dvd.dvd (C ((p : Int) ^ e)) b := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    rw [pow_succ'] at h
    have zero := faithful b (dvd_of_mul_right_dvd h)
    have first : Dvd.dvd (C (p : Int)) b := by
      apply (C_dvd_iff_dvd_coeff _ _).mpr
      intro j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have cf := congrArg (fun a : MvPolynomial T (ZMod p) => a.coeff j) zero
      rw [coeff_map] at cf
      exact cf
    refine first.elim fun a ha => ?_
    rw [ha, _root_.map_mul, map_natCast, map_natCast] at h
    have tail := ih a ((mul_dvd_mul_iff_left reg).mp h)
    rw [ha, pow_succ', _root_.map_mul]
    exact mul_dvd_mul_left _ tail

/-- Pass from the equations to any parameter-only consequence.
The map on the unknowns can be chosen anew at each place. -/
theorem coefficient_dvd_of_test (P : I -> MvPolynomial X (MvPolynomial T Int))
    (b : MvPolynomial T Int) (cert : Membership.mem (Ideal.span (Set.range P)) (C b))
    (q : RingHom (MvPolynomial X (MvPolynomial T Int)) S)
    (p e : Nat) (reg : Not ((p : S) = 0))
    (faithful : forall a : MvPolynomial T Int, Dvd.dvd (p : S) (q (C a)) ->
      map (Int.castRingHom (ZMod p)) a = 0)
    (test : forall i, Dvd.dvd ((p : S) ^ e) (q (P i))) (j : Finsupp T Nat) :
    Dvd.dvd ((p : Int) ^ e) (b.coeff j) := by
  have sub : Ideal.span (Set.range P) <=
      Ideal.comap q (Ideal.span {((p : S) ^ e)}) := by
    apply Ideal.span_le.mpr
    intro x hx
    refine hx.elim fun i hi => ?_
    rw [<- hi]
    exact Ideal.mem_span_singleton.mpr (test i)
  have div : Dvd.dvd ((p : S) ^ e) (q (C b)) :=
    Ideal.mem_span_singleton.mp (sub cert)
  exact (C_dvd_iff_dvd_coeff _ _).mp
    (parameter_power (q.comp C) p reg faithful e b div) j

/-- Joint lower bound for every nonzero coefficient of the same
eliminant. The targets can be different integral domains. -/
theorem precision_le_coefficient {L : Type*} [Fintype L]
    {A : L -> Type*} [forall l, CommRing (A l)] [forall l, IsDomain (A l)]
    (P : I -> MvPolynomial X (MvPolynomial T Int))
    (b : MvPolynomial T Int) (cert : Membership.mem (Ideal.span (Set.range P)) (C b))
    (p e : L -> Nat) (cop : Pairwise fun a d => (p a).Coprime (p d))
    (q : forall l, RingHom (MvPolynomial X (MvPolynomial T Int)) (A l))
    (reg : forall l, Not ((p l : A l) = 0))
    (faithful : forall l (a : MvPolynomial T Int), Dvd.dvd (p l : A l) (q l (C a)) ->
      map (Int.castRingHom (ZMod (p l))) a = 0)
    (test : forall l i, Dvd.dvd ((p l : A l) ^ e l) (q l (P i)))
    (j : Finsupp T Nat) (nz : Not (b.coeff j = 0)) :
    (Finset.univ.prod fun l => p l ^ e l) <= (b.coeff j).natAbs := by
  have div : Dvd.dvd (Finset.univ.prod fun l => (p l : Int) ^ e l) (b.coeff j) := by
    apply Finset.prod_dvd_of_coprime
    case Hs =>
      intro a _ d _ h
      exact (cop h).isCoprime.pow
    case Hs1 =>
      intro l _
      exact coefficient_dvd_of_test P b cert (q l) _ _ (reg l) (faithful l) (test l) j
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr nz))
  let D := Finset.univ.prod fun l => p l ^ e l
  have d : Dvd.dvd (D : Int) (b.coeff j) := by
    simp only [D, Nat.cast_prod, Nat.cast_pow]
    exact div
  exact Int.natAbs_dvd_natAbs.mpr d

end MvPolynomial

namespace Matrix

/-- A rank can be specified with two nonvanishing conditions.
Use one minor on the matrix and one on a matrix of relations.
Their sizes need only cover the intermediate dimension. -/
theorem rank_of_complementary_minors {m n t K : Type*}
    [Fintype n] [Fintype t] [Field K] {r s : Nat}
    (A : Matrix m n K) (B : Matrix n t K) (rel : A * B = 0)
    (enough : Fintype.card n <= r + s)
    (i : Fin r -> m) (j : Fin r -> n) (u : Fin s -> n) (v : Fin s -> t)
    (a : Not ((A.submatrix i j).det = 0))
    (b : Not ((B.submatrix u v).det = 0)) :
    A.rank = r /\ B.rank = s := by
  have lo := rank_submatrix_le A i j
  have hi := rank_submatrix_le B u v
  rw [rank_of_det_ne_zero a, Fintype.card_fin] at lo
  rw [rank_of_det_ne_zero b, Fintype.card_fin] at hi
  have sub : B.mulVecLin.range <= A.mulVecLin.ker := by
    apply LinearMap.range_le_ker_iff.mpr
    apply LinearMap.ext
    intro x
    funext y
    change (A.mulVec (B.mulVec x)) y = 0
    rw [Matrix.mulVec_mulVec, rel, Matrix.zero_mulVec]
    rfl
  have bound : B.rank <= Module.finrank K A.mulVecLin.ker :=
    Submodule.finrank_mono sub
  have dim : A.rank + Module.finrank K A.mulVecLin.ker = Fintype.card n := by
    change Module.finrank K A.mulVecLin.range + _ = _
    simpa using A.mulVecLin.finrank_range_add_finrank_ker
  omega

end Matrix

end
