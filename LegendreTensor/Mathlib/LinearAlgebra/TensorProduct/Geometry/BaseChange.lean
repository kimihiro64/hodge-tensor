/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointLifting
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Change of coefficients in the tensor semiring

Extend a presentation coefficientwise. Every local restriction is
preserved, including the injections into the direct sum. Over fields
specialize a given restriction to a finite extension. Multiplication
in the latter gives a catalyst over the ground field. This proves the
scalar extension assertion in Arithmetic tensor geometry, Proposition 3.1.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

universe u v w t

variable {S : Type u} {R : Type w} {L : Type t} {X Y : S -> Type v}
    [CommSemiring R] [CommSemiring L] [Fintype S] [forall s, Fintype (X s)]

/-- Changing coefficients preserves any given local map identity. -/
theorem map_act (a : RingHom R L) (g : LocalMap R X Y) (T : Tensor R X) :
    (fun x => a (act g T x)) = act (fun s y x => a (g s y x)) (fun x => a (T x)) := by
  funext y
  simp only [act, kernel, map_sum, map_mul, map_prod]

/-- Map the entries of the witness, at the original sites. -/
theorem Restricts.map (a : RingHom R L) {T : Tensor R X} {U : Tensor R Y}
    (h : Restricts U T) :
    Restricts (fun x => a (U x)) (fun x => a (T x)) := by
  refine Exists.intro (fun s y x => a (h.choose s y x)) ?_
  rw [<- map_act, h.choose_spec]

private theorem map_push (a : RingHom R L) (e : (s : S) -> X s -> Y s) (T : Tensor R X) :
    (fun x => a (push e T x)) = push e (fun x => a (T x)) := by
  classical
  unfold push
  rw [map_act]
  unfold send
  simp only [apply_ite a, map_zero, map_one]

/-- Change the coefficients and keep the original local bases. -/
def Presentation.change (a : RingHom R L) (P : Presentation.{u, v, w} S R) :
    Presentation.{u, v, t} S L where
  alphabet := P.alphabet
  coeff x := a (P.coeff x)

namespace Classes

private def transfer (a : RingHom R L) : Classes.{u, v, w} S R -> Classes.{u, v, t} S L :=
  Quotient.lift (fun P => ofRep (Presentation.change a P)) (by
    intro P Q h
    apply Quotient.sound
    exact And.intro (Restricts.map a h.1) (Restricts.map a h.2))

/-- Entrywise base change descends to the quotient as a unital semiring map. -/
def baseChange (a : RingHom R L) : RingHom (Classes.{u, v, w} S R) (Classes.{u, v, t} S L) where
  toFun := transfer a
  map_zero' := by
    change ofRep (Presentation.change a (Presentation.empty S R)) =
      ofRep (Presentation.empty S L)
    apply ofEquiv (A := Presentation.change a (Presentation.empty S R))
      (B := Presentation.empty S L) (fun _ => Equiv.refl _)
    exact fun _ => map_zero a
  map_one' := by
    change ofRep (Presentation.change a (Presentation.unit S R)) =
      ofRep (Presentation.unit S L)
    apply ofEquiv (A := Presentation.change a (Presentation.unit S R))
      (B := Presentation.unit S L) (fun _ => Equiv.refl _)
    exact fun _ => map_one a
  map_add' := by
    intro x y
    refine induction x ?_
    intro p
    refine induction y ?_
    intro q
    change ofRep (Presentation.change a (p.sum q)) =
      ofRep ((p.change a).sum (q.change a))
    apply ofEquiv (A := Presentation.change a (p.sum q))
      (B := (p.change a).sum (q.change a)) (fun _ => Equiv.refl _)
    intro z
    simp only [Presentation.change, Presentation.sum, direct, Pi.add_apply, map_add]
    rw [congrFun (map_push a (Y := fun s => Sum (p.alphabet s) (q.alphabet s))
      (fun _ => Sum.inl) p.coeff) z, congrFun (map_push a
      (Y := fun s => Sum (p.alphabet s) (q.alphabet s)) (fun _ => Sum.inr) q.coeff) z]
    rfl
  map_mul' := by
    intro x y
    refine induction x ?_
    intro p
    refine induction y ?_
    intro q
    change ofRep (Presentation.change a (p.prod q)) =
      ofRep ((p.change a).prod (q.change a))
    apply ofEquiv (A := Presentation.change a (p.prod q))
      (B := (p.change a).prod (q.change a)) (fun _ => Equiv.refl _)
    exact fun _ => map_mul a _ _

/-- The computation rule on a presentation. -/
theorem baseChange_ofRep (a : RingHom R L) (P : Presentation.{u, v, w} S R) :
    baseChange a (ofRep P) = ofRep (P.change a) := rfl

/-- Every restriction over the ground semiring survives base change. -/
theorem baseChange_mono (a : RingHom R L) :
    Monotone (baseChange.{u, v, w, t} (S := S) a) := by
  intro x y
  refine induction x ?_
  intro p
  refine induction y ?_
  intro q
  rw [baseChange_ofRep, baseChange_ofRep, ofRep_le, ofRep_le]
  exact Restricts.map a

end Classes

variable {F : Type w} {E : Type t} [Field F] [Field E] [Algebra F E]

/-- Only finitely many matrix entries are used in one restriction.
    Pass to a residue field of the subalgebra they generate. -/
theorem Restricts.finite_extension [forall s, Finite (Y s)]
    {T : Tensor F X} {U : Tensor F Y}
    (h : Restricts (fun y => algebraMap F E (U y)) (fun x => algebraMap F E (T x))) :
    Exists fun K : Type t => Exists fun _ : Field K => Exists fun _ : Algebra F K =>
      And (Module.Finite F K)
        (Restricts (fun y => algebraMap F K (U y)) (fun x => algebraMap F K (T x))) := by
  classical
  let values : Sigma (fun s => Prod (Y s) (X s)) -> E :=
    fun p => h.choose p.1 p.2.1 p.2.2
  let entries := (Set.finite_range values).toFinset
  let B := Algebra.adjoin F (entries : Set E)
  let : Algebra.FiniteType F B :=
    (Subalgebra.fg_iff_finiteType B).mp (Subalgebra.fg_adjoin_finset _)
  have mem (s : S) (y : Y s) (x : X s) : Membership.mem B (h.choose s y x) :=
    Algebra.subset_adjoin ((Set.finite_range values).mem_toFinset.mpr
      (Exists.intro (Sigma.mk s (y, x)) rfl))
  let g : LocalMap B X Y := fun s y x => Subtype.mk _ (mem s y x)
  have r : Restricts (fun y => algebraMap F B (U y)) (fun x => algebraMap F B (T x)) := by
    refine Exists.intro g ?_
    funext y
    apply Subtype.ext
    change B.val.toRingHom (act g (fun x => algebraMap F B (T x)) y) =
      B.val (algebraMap F B (U y))
    rw [congrFun (map_act B.val.toRingHom g (fun x => algebraMap F B (T x))) y]
    simp only [AlgHom.commutes]
    exact congrFun h.choose_spec y
  have m := Ideal.exists_maximal B
  let := m.choose_spec
  let := Ideal.Quotient.field m.choose
  refine Exists.intro (HasQuotient.Quotient B m.choose)
    (Exists.intro inferInstance (Exists.intro inferInstance
      (And.intro (finite_of_finite_type_of_isJacobsonRing F _) ?_)))
  have q := Restricts.map (Ideal.Quotient.mk m.choose) r
  simpa only [Ideal.Quotient.mk_algebraMap] using q

variable {J : Type v} [Fintype J]

open Classical in
private theorem basis_expansion (b : Module.Basis J F E) (u : S -> E) :
    Finset.univ.prod u =
      Finset.univ.sum (fun k : S -> J =>
        algebraMap F E (Finset.univ.prod fun s => b.repr (u s) (k s)) *
          Finset.univ.prod (fun s => b (k s))) := by
  classical
  calc
    _ = Finset.univ.prod (fun s => Finset.univ.sum (fun k =>
        algebraMap F E (b.repr (u s) k) * b k)) := by
      refine Finset.prod_congr rfl (fun s _ => ?_)
      simp only [<- Algebra.smul_def, b.sum_repr]
    _ = _ := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib, map_prod]

private def multLabel (b : Module.Basis J F E) (j : J) : Tensor F (fun _ : S => J) :=
  fun k => b.coord j (Finset.univ.prod fun s => b (k s))

open Classical in
private theorem expand_coord (b : Module.Basis J F E) (j : J) (u : S -> E) :
    b.coord j (Finset.univ.prod u) =
      Finset.univ.sum (fun k : S -> J =>
        (Finset.univ.prod fun s => b.repr (u s) (k s)) * multLabel b j k) := by
  classical
  rw [basis_expansion b u, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [<- Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

private def multMatrix (b : Module.Basis J F E) (g : LocalMap E X Y) :
    LocalMap F (fun s => Prod (X s) J) (fun s => Prod (Y s) J) :=
  fun s i k => b.repr (b i.2 * g s i.1 k.1) k.2

private theorem mult_action (b : Module.Basis J F E) (j : J)
    (g : LocalMap E X Y) (T : Tensor F X) (y : (s : S) -> Y s) (i : S -> J) :
    act (multMatrix b g) (tensor T (multLabel b j)) (fun s => (y s, i s)) =
      b.coord j ((Finset.univ.prod fun s => b (i s)) *
        act g (fun x => algebraMap F E (T x)) y) := by
  classical
  let A := fun (x : (s : S) -> X s) (k : S -> J) => (Finset.univ.prod fun s =>
    b.repr (b (i s) * g s (y s) (x s)) (k s)) * multLabel b j k
  calc
    _ = Finset.univ.sum (fun q : Prod ((s : S) -> X s) (S -> J) =>
        T q.1 * A q.1 q.2) := by
      refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S X (fun _ => J)) _ _ ?_
      intro q
      unfold kernel multMatrix tensor A
      rw [mul_left_comm]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold act
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only
      rw [<- Finset.mul_sum, <- mul_assoc, mul_comm _ (algebraMap F E (T x)),
        <- Algebra.smul_def, map_smul, smul_eq_mul]
      unfold kernel
      rw [<- Finset.prod_mul_distrib, expand_coord b j]

private theorem descend_matrix (b : Module.Basis J F E) (j : J)
    {T : Tensor F X} {U : Tensor F Y}
    (h : Restricts (fun y => algebraMap F E (U y)) (fun x => algebraMap F E (T x))) :
    Restricts (tensor U (multLabel b j)) (tensor T (multLabel b j)) := by
  refine Exists.intro (multMatrix b h.choose) ?_
  funext p
  let y := fun s => (p s).1
  let i := fun s => (p s).2
  have step := mult_action b j h.choose T y i
  rw [h.choose_spec, mul_comm, <- Algebra.smul_def, map_smul, smul_eq_mul] at step
  exact step

omit [Fintype J] in
private theorem nonzero_label (b : Module.Basis J F E) (i : S -> J) :
    Exists fun j => IsUnit (multLabel b j i) := by
  let z := Finset.univ.prod fun s => b (i s)
  have hn : Not (z = 0) := Finset.prod_ne_zero_iff.mpr (fun s _ => b.ne_zero (i s))
  apply Classical.byContradiction
  intro neg
  have all (j : J) : b.repr z j = 0 := by
    apply Classical.byContradiction
    intro h
    exact neg (Exists.intro j (isUnit_iff_ne_zero.mpr h))
  apply hn
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext all

namespace Classes

private theorem finite_catalyst [Nonempty S] [Module.Finite F E]
    {P Q : Presentation.{u, v, w} S F}
    (h : Restricts (fun y => algebraMap F E (P.coeff y))
      (fun x => algebraMap F E (Q.coeff x))) :
    Exists fun m : Classes.{u, v, w} S F =>
      And (1 <= m) (ofRep P * m <= ofRep Q * m) := by
  let b := (Module.finBasis F E).reindex (Equiv.ulift.{v}).symm
  let t : Fin (Module.finrank F E) := Fin.mk 0 Module.finrank_pos
  let i := fun _ : S => ULift.up.{v} t
  have hz := nonzero_label b i
  let M : Presentation.{u, v, w} S F := { alphabet := _, coeff := multLabel b hz.choose }
  refine Exists.intro (ofRep M) (And.intro ?_ ?_)
  case refine_1 =>
    change ofRep (Presentation.unit S F) <= ofRep M
    exact ofRep_le.mpr (Restricts.unitOfEntry (Classical.arbitrary S) i hz.choose_spec)
  case refine_2 =>
    rw [ofRep_mul, ofRep_mul]
    exact ofRep_le.mpr (descend_matrix b hz.choose h)

variable [Nonempty S]

/-- A restriction after an arbitrary field extension descends over
    the ground field in the presence of one nonzero tensor factor. -/
theorem baseChange_catalyst (x y : Classes.{u, v, w} S F)
    (h : baseChange (algebraMap F E) x <= baseChange (algebraMap F E) y) :
    Exists fun m => And (1 <= m) (x * m <= y * m) := by
  revert h
  refine induction x ?_
  intro p
  refine induction y ?_
  intro q
  rw [baseChange_ofRep, baseChange_ofRep, ofRep_le]
  intro h
  have e := Restricts.finite_extension (F := F) (E := E) (T := q.coeff) (U := p.coeff) h
  let K := e.choose
  let : Field K := e.choose_spec.choose
  let : Algebra F K := e.choose_spec.choose_spec.choose
  have g := e.choose_spec.choose_spec.choose_spec
  let : Module.Finite F K := g.1
  exact finite_catalyst (E := K) (P := p) (Q := q) g.2

/-- All values of a single point are preserved simultaneously.
    The forward implication constructs a lift across any field
    extension, and the converse restricts a point to ground tensors. -/
theorem scalar_extension_iff (f : RingHom (Classes.{u, v, w} S F) NNReal) :
    Monotone f <->
      Exists fun g : RingHom (Classes.{u, v, t} S E) NNReal =>
        And (Monotone g) (g.comp (baseChange (algebraMap F E)) = f) := by
  rw [lift_iff_mono]
  constructor
  case mp =>
    intro hf x y h
    have a := baseChange_catalyst x y h
    have pos := hf a.choose_spec.1
    rw [map_one] at pos
    have b := hf a.choose_spec.2
    rw [map_mul, map_mul] at b
    exact le_of_mul_le_mul_right b (zero_lt_one.trans_le pos)
  case mpr =>
    intro h x y l
    exact h x y (baseChange_mono (algebraMap F E) l)

end Classes

end TensorGeometry

end
