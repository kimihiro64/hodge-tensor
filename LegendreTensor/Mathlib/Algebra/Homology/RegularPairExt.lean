/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Degree two for modules presented by a regular pair

Compose the actual connecting classes of the two short exact
sequences in a length-two Koszul resolution. Postcomposition with
endomorphisms recovers all degree-two self-extensions.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
universe u
namespace ModuleCat

local macro "extZero" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "linearEquiv\u2080")
local macro "extOf" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080")
local macro "connKernel" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext
    "contravariant_sequence_exact\u2081")
local macro "connSurj" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext
    "contravariant_sequence_exact\u2083")

local macro "ofComp" : term =>
  return Lean.mkIdent (Lean.Name.str `CategoryTheory.Abelian.Ext "mk\u2080_comp_mk\u2080")

variable {R : Type u} [CommRing R]

local macro "middle" t:term:max : term => do
  let name := Lean.mkIdent (Lean.Name.str `CategoryTheory.ShortComplex "X\u2082")
  `($name $t)

private theorem boundary_bijective {S : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) [Projective (middle S)] (N : ModuleCat.{u} R) (n : Nat)
    (kill : forall e : Ext.{u} (middle S) N n, (extOf S.f).comp e (zero_add n) = 0) :
    Function.Bijective (hs.extClass.precomp N (add_comm 1 n)) := by
  constructor
  next =>
    rw [<- AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro a ha
    refine Exists.elim (connKernel hs N a (add_comm 1 n) ha) (fun b hb => ?_)
    exact hb.symm.trans (kill b)
  next =>
    intro a
    exact connSurj hs N a (Ext.eq_zero_of_projective _) (add_comm 1 n)

variable {F M N : Type u} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Postcompose a two-extension with a module map. -/
def extTwoAction (e : Ext.{u} (of R M) (of R F) 2) :
    LinearMap (RingHom.id R) (LinearMap (RingHom.id R) F N) (Ext.{u} (of R M) (of R N) 2) :=
  let f : LinearEquiv (RingHom.id R) (Ext.{u} (of R F) (of R N) 0)
      (Quiver.Hom (of R F) (of R N)) := extZero
  let g : LinearEquiv (RingHom.id R) (Quiver.Hom (of R F) (of R N))
      (LinearMap (RingHom.id R) F N) := homLinearEquiv
  (Ext.bilinearCompOfLinear R (of R M) (of R F) (of R N) 2 0 2 rfl e).comp
    (f.trans g).symm.toLinearMap

theorem extTwoAction_apply (e : Ext.{u} (of R M) (of R F) 2)
    (a : LinearMap (RingHom.id R) F N) :
    extTwoAction e a = e.comp (extOf (ofHom a)) rfl := by
  rfl

private theorem over_projective (N : Type u) [AddCommGroup N] [Module R N]
    (p : LinearMap (RingHom.id R) F M) (onto : Function.Surjective p) [Module.Projective R F] :
    Function.Bijective
      ((LinearMap.shortExact_shortComplexKer onto).extClass.precomp (of R N)
        (show 1 + 1 = 2 from rfl)) := by
  have : Projective (of R F) := projective_of_categoryTheory_projective _
  apply boundary_bijective
  intro e
  rw [Ext.eq_zero_of_projective e, Ext.comp_zero]

/-- The row in the Koszul presentation, with explicit order of the two entries. -/
def pairRow (F : Type u) [AddCommGroup F] [Module R F] (x y : R) :
    LinearMap (RingHom.id R) (Prod F F) F where
  toFun v := HSMul.hSMul x v.1 + HSMul.hSMul y v.2
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]
    rw [smul_comm x c, smul_comm y c]

/-- The column in the Koszul presentation. -/
def pairColumn (F : Type u) [AddCommGroup F] [Module R F] (x y : R) :
    LinearMap (RingHom.id R) F (Prod F F) where
  toFun v := (- HSMul.hSMul y v, HSMul.hSMul x v)
  map_add' u v := by
    apply Prod.ext
    next => change - HSMul.hSMul y (u + v) = _; rw [smul_add, neg_add]; rfl
    next => exact smul_add x u v
  map_smul' c v := by
    apply Prod.ext
    next =>
      change - HSMul.hSMul y (HSMul.hSMul c v) = HSMul.hSMul c (- HSMul.hSMul y v)
      rw [smul_comm y c, smul_neg]
    next => exact smul_comm x c v

variable (x y : R) (p : LinearMap (RingHom.id R) F M)
  (reg : Function.Injective (fun v : F => HSMul.hSMul x v))
  (dvd : forall v w : F, HSMul.hSMul y v = HSMul.hSMul x w ->
    Exists fun z : F => v = HSMul.hSMul x z)
  (row : Function.Exact (pairRow F x y) p)

include row in
private theorem row_zero (v : Prod F F) : p (pairRow F x y v) = 0 :=
  (row _).mpr (Exists.intro v rfl)

include reg dvd row in
private theorem first_short :
    Exists fun g : LinearMap (RingHom.id R) (Prod F F) (LinearMap.ker p) =>
    (forall v, (g v).val = pairRow F x y v) /\
    Exists fun h : g.comp (pairColumn F x y) = 0 =>
      (shortComplexOfCompEqZero (pairColumn F x y) g h).ShortExact := by
  let g := (pairRow F x y).codRestrict (LinearMap.ker p) (row_zero x y p row)
  have cycle (v : F) : g (pairColumn F x y v) = 0 := by
    apply Subtype.ext
    change HSMul.hSMul x (- HSMul.hSMul y v) + HSMul.hSMul y (HSMul.hSMul x v) = 0
    rw [smul_neg, smul_comm x y, neg_add_cancel]
  have h : g.comp (pairColumn F x y) = 0 := LinearMap.ext cycle
  refine Exists.intro g (And.intro (fun _ => rfl) (Exists.intro h ?_))
  apply shortComplex_shortExact
  next =>
    change Function.Exact (pairColumn F x y) g
    intro t
    refine Iff.intro (fun ht => ?_) (fun ht => ?_)
    next =>
      have z : HSMul.hSMul x t.1 + HSMul.hSMul y t.2 = 0 := congrArg Subtype.val ht
      have e : HSMul.hSMul y t.2 = HSMul.hSMul x (-t.1) := by
        rw [smul_neg]
        exact eq_neg_of_add_eq_zero_right z
      refine Exists.elim (dvd t.2 (-t.1) e) (fun v hv => ?_)
      refine Exists.intro v (Prod.ext ?_ hv.symm)
      apply reg
      change HSMul.hSMul x (- HSMul.hSMul y v) = HSMul.hSMul x t.1
      rw [smul_neg, smul_comm x y, <- hv, e, smul_neg, neg_neg]
    next =>
      refine Exists.elim ht (fun v hv => ?_)
      rw [<- hv, cycle]
  next =>
    intro v w h
    exact reg (congrArg Prod.snd h)
  next =>
    intro t
    refine Exists.elim ((row t.val).mp t.property) (fun v hv => ?_)
    exact Exists.intro v (Subtype.ext hv)

private theorem factor_bijective (N : Type u) [AddCommGroup N] [Module R N]
    (p : LinearMap (RingHom.id R) F M) (onto : Function.Surjective p)
    (kill : forall f : LinearMap (RingHom.id R) F N,
      LinearMap.ker p <= LinearMap.ker f) :
    Function.Bijective (LinearMap.lcomp R N p) := by
  constructor
  next =>
    intro f g e
    apply LinearMap.ext
    intro v
    refine Exists.elim (onto v) (fun u hu => ?_)
    rw [<- hu]
    exact DFunLike.congr_fun e u
  next =>
    intro f
    let b : {g : LinearMap (RingHom.id R) F N // LinearMap.ker p <= LinearMap.ker g} :=
      Subtype.mk f (kill f)
    let a : Equiv {g : LinearMap (RingHom.id R) F N // LinearMap.ker p <= LinearMap.ker g}
        (LinearMap (RingHom.id R) M N) := LinearMap.liftOfSurjective onto
    exact Exists.intro (a b) (congrArg Subtype.val (a.symm_apply_apply b))

private theorem column_zero (x y : R)
    (nx : forall v : N, HSMul.hSMul x v = 0) (ny : forall v : N, HSMul.hSMul y v = 0)
    (f : LinearMap (RingHom.id R) (Prod F F) N) :
    f.comp (pairColumn F x y) = 0 := by
  apply LinearMap.ext
  intro v
  have e : pairColumn F x y v =
      HSMul.hSMul x ((0 : F), v) - HSMul.hSMul y (v, (0 : F)) := by
    apply Prod.ext
    next =>
      change - HSMul.hSMul y v = HSMul.hSMul x (0 : F) - HSMul.hSMul y v
      rw [smul_zero, zero_sub]
    next =>
      change HSMul.hSMul x v = HSMul.hSMul x v - HSMul.hSMul y (0 : F)
      rw [smul_zero, sub_zero]
  rw [LinearMap.comp_apply, e, map_sub, map_smul, map_smul, nx, ny, sub_zero,
    LinearMap.zero_apply]

private theorem column_pull_zero (x y : R)
    (nx : forall v : N, HSMul.hSMul x v = 0) (ny : forall v : N, HSMul.hSMul y v = 0)
    (a : Ext.{u} (of R (Prod F F)) (of R N) 0) :
    (extOf (ofHom (pairColumn F x y))).comp a (zero_add 0) = 0 := by
  let e : LinearEquiv (RingHom.id R) (Ext.{u} (of R (Prod F F)) (of R N) 0)
      (Quiver.Hom (of R (Prod F F)) (of R N)) := extZero
  refine Exists.elim (e.symm.surjective a) (fun f hf => ?_)
  rw [<- hf]
  change (extOf (ofHom (pairColumn F x y))).comp (extOf f) (zero_add 0) = 0
  rw [ofComp]
  have h : CategoryStruct.comp (ofHom (pairColumn F x y)) f = 0 :=
    ModuleCat.hom_ext (column_zero x y nx ny f.hom)
  rw [h]
  simp

private theorem koszul_central [Module.Projective R F]
    (x y : R) (p : LinearMap (RingHom.id R) F M) (onto : Function.Surjective p)
    (g : LinearMap (RingHom.id R) (Prod F F) (LinearMap.ker p))
    (hg : forall v, (g v).val = pairRow F x y v)
    (z : g.comp (pairColumn F x y) = 0)
    (hs : (shortComplexOfCompEqZero (pairColumn F x y) g z).ShortExact)
    (f : Module.End R M) :
    let u := (LinearMap.shortExact_shortComplexKer onto).extClass
    let e := (u.comp hs.extClass (show 1 + 1 = 2 from rfl)).comp (extOf (ofHom p)) (add_zero 2)
    (extOf (ofHom f)).comp e (zero_add 2) = extTwoAction e f := by
  intro u e
  refine Exists.elim (Module.projective_lifting_property p (f.comp p) onto) (fun a ha => ?_)
  have preserves : forall v, Membership.mem (LinearMap.ker p) v ->
      Membership.mem (LinearMap.ker p) (a v) := by
    intro v hv
    change p v = 0 at hv
    change p (a v) = 0
    rw [<- LinearMap.comp_apply, ha, LinearMap.comp_apply, hv, map_zero]
  let b : Module.End R (LinearMap.ker p) := a.restrict preserves
  have sq : CategoryStruct.comp (ofHom a) (ofHom p) =
      CategoryStruct.comp (ofHom p) (ofHom f) := by
    rw [<- ofHom_comp, <- ofHom_comp, ha]
  have up : u.comp (extOf (ofHom b)) (add_zero 1) =
      (extOf (ofHom f)).comp u (zero_add 1) := by
    let t : Quiver.Hom p.shortComplexKer p.shortComplexKer :=
      ShortComplex.homMk (ofHom b) (ofHom a) (ofHom f) rfl sq
    exact ShortComplex.ShortExact.extClass_naturality
      (LinearMap.shortExact_shortComplexKer onto) (LinearMap.shortExact_shortComplexKer onto) t
  let d := a.prodMap a
  have left : CategoryStruct.comp (ofHom a) (ofHom (pairColumn F x y)) =
      CategoryStruct.comp (ofHom (pairColumn F x y)) (ofHom d) := by
    apply hom_ext
    apply LinearMap.ext
    intro v
    change (-HSMul.hSMul y (a v), HSMul.hSMul x (a v)) =
      (a (-HSMul.hSMul y v), a (HSMul.hSMul x v))
    rw [map_neg, map_smul, map_smul]
  have right : CategoryStruct.comp (ofHom d) (ofHom g) =
      CategoryStruct.comp (ofHom g) (ofHom b) := by
    apply hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (g (d v)).val = a (g v).val
    rw [hg, hg]
    change HSMul.hSMul x (a v.1) + HSMul.hSMul y (a v.2) =
      a (HSMul.hSMul x v.1 + HSMul.hSMul y v.2)
    rw [map_add, map_smul, map_smul]
  have down : hs.extClass.comp (extOf (ofHom a)) (add_zero 1) =
      (extOf (ofHom b)).comp hs.extClass (zero_add 1) := by
    let T := shortComplexOfCompEqZero (pairColumn F x y) g z
    let t : Quiver.Hom T T := ShortComplex.homMk (ofHom a) (ofHom d) (ofHom b) left right
    exact ShortComplex.ShortExact.extClass_naturality hs hs t
  rw [extTwoAction_apply]
  unfold e
  rw [<- Ext.comp_assoc_of_third_deg_zero, <- Ext.comp_assoc (extOf (ofHom f)) u hs.extClass
    (zero_add 1) rfl (show 0 + 1 + 1 = 2 from rfl), <- up,
    Ext.comp_assoc_of_second_deg_zero, <- down, <- Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, ofComp, sq, <- ofComp,
    <- Ext.comp_assoc_of_third_deg_zero]

include reg dvd row in
/-- The Koszul class generates actual degree-two extensions by
postcomposition, for every target annihilated by the pair. -/
theorem regularPairGenerator_natural [Module.Projective R F] (onto : Function.Surjective p) :
    Exists fun e : Ext.{u} (of R M) (of R M) 2 =>
      (forall f : Module.End R M, (extOf (ofHom f)).comp e (zero_add 2) = extTwoAction e f) /\
      forall (N : Type u) [AddCommGroup N] [Module R N],
      (forall v : N, HSMul.hSMul x v = 0) -> (forall v : N, HSMul.hSMul y v = 0) ->
      Function.Bijective (extTwoAction (N := N) e) := by
  refine Exists.elim (first_short x y p reg dvd row) (fun g h =>
    Exists.elim h.2 (fun z hs => ?_))
  let u := (LinearMap.shortExact_shortComplexKer onto).extClass
  let v := hs.extClass
  let e := (u.comp v (show 1 + 1 = 2 from rfl)).comp (extOf (ofHom p)) (add_zero 2)
  refine Exists.intro e (And.intro (koszul_central x y p onto g h.1 z hs) ?_)
  intro N addN modN nx ny
  have kill (f : LinearMap (RingHom.id R) F N) : LinearMap.ker p <= LinearMap.ker f := by
    intro t ht
    refine Exists.elim ((row t).mp ht) (fun w hw => ?_)
    apply LinearMap.mem_ker.mpr
    rw [<- hw]
    change f (HSMul.hSMul x w.1 + HSMul.hSMul y w.2) = 0
    rw [map_add, map_smul, map_smul, nx, ny, zero_add]
  let a : LinearEquiv (RingHom.id R) (Ext.{u} (of R F) (of R N) 0)
      (Quiver.Hom (of R F) (of R N)) := extZero
  let b : LinearEquiv (RingHom.id R) (Quiver.Hom (of R F) (of R N))
      (LinearMap (RingHom.id R) F N) := homLinearEquiv
  have one : Function.Bijective (v.precomp (of R N) (add_zero 1)) := by
    have : Projective (of R (Prod F F)) := projective_of_categoryTheory_projective _
    exact boundary_bijective hs _ 0 (column_pull_zero x y nx ny)
  have composed := (over_projective N p onto).comp
    (one.comp ((a.trans b).symm.bijective.comp (factor_bijective N p onto kill)))
  have eq : (fun l : LinearMap (RingHom.id R) M N => extTwoAction e l) =
      (fun l => u.comp (v.comp (extOf (ofHom (l.comp p))) (add_zero 1)) rfl) := by
    funext l
    rw [extTwoAction_apply]
    unfold e
    rw [Ext.comp_assoc_of_third_deg_zero, ofComp, Ext.comp_assoc_of_third_deg_zero]
    rfl
  rw [show (extTwoAction (N := N) e : _ -> _) = _ from eq]
  exact composed

include reg dvd row in
/-- The Koszul class generates actual degree-two extensions by
postcomposition, for every target annihilated by the pair. -/
theorem regularPairGenerator [Module.Projective R F] (onto : Function.Surjective p) :
    Exists fun e : Ext.{u} (of R M) (of R M) 2 =>
      forall (N : Type u) [AddCommGroup N] [Module R N],
      (forall v : N, HSMul.hSMul x v = 0) -> (forall v : N, HSMul.hSMul y v = 0) ->
      Function.Bijective (extTwoAction (N := N) e) := by
  refine Exists.elim (regularPairGenerator_natural x y p reg dvd row onto) (fun e he => ?_)
  exact Exists.intro e he.2

variable {S : Type u} [CommRing S] [Algebra R S] (I : Type)

/-- A common central generator for any finite number of copies. -/
theorem regularPairCopies [Finite I]
    (inj : Function.Injective (fun v : R => x * v))
    (divide : forall v w : R, y * v = x * w -> Dvd.dvd x v)
    (h : Function.Exact (pairRow R x y) (Algebra.linearMap R S))
    (onto : Function.Surjective (algebraMap R S)) :
    Exists fun e : Ext.{u} (of R (I -> S)) (of R (I -> S)) 2 =>
      (forall f : Module.End R (I -> S),
        (extOf (ofHom f)).comp e (zero_add 2) = extTwoAction e f) /\
      Function.Bijective (extTwoAction (N := I -> S) e) := by
  classical
  let f : LinearMap (RingHom.id R) (I -> R) (I -> S) :=
    LinearMap.pi (fun i => (Algebra.linearMap R S).comp (LinearMap.proj i))
  have surj : Function.Surjective f := by
    intro v
    choose t ht using fun i => onto (v i)
    exact Exists.intro t (funext ht)
  have link : Function.Exact (pairRow (I -> R) x y) f := by
    intro v
    constructor
    next =>
      intro hv
      choose t ht using fun i => (h (v i)).mp (congrFun hv i)
      exact Exists.intro ((fun i => (t i).1), (fun i => (t i).2)) (funext ht)
    next =>
      intro a
      refine Exists.elim a (fun t ht => ?_)
      exact funext (fun i => (h (v i)).mpr
        (Exists.intro (t.1 i, t.2 i) (congrFun ht i)))
  have regular : Function.Injective (fun v : I -> R => HSMul.hSMul x v) :=
    fun _ _ a => funext (fun i => inj (congrFun a i))
  have divides (v w : I -> R) (a : HSMul.hSMul y v = HSMul.hSMul x w) :
      Exists fun z : I -> R => v = HSMul.hSMul x z := by
    choose t ht using fun i => divide (v i) (w i) (congrFun a i)
    exact Exists.intro t (funext ht)
  refine Exists.elim (regularPairGenerator_natural x y f regular divides link surj) (fun e he => ?_)
  have kill (a : R) (ha : algebraMap R S a = 0) (v : I -> S) : HSMul.hSMul a v = 0 := by
    funext i
    rw [Pi.smul_apply, Algebra.smul_def, ha, zero_mul, Pi.zero_apply]
  refine Exists.intro e (And.intro he.1 (he.2 (I -> S) (kill x ?_) (kill y ?_)))
  next =>
    apply (h x).mpr
    refine Exists.intro (1, 0) ?_
    change x * 1 + y * 0 = x
    rw [mul_one, mul_zero, add_zero]
  next =>
    apply (h y).mpr
    refine Exists.intro (0, 1) ?_
    change x * 0 + y * 1 = y
    rw [mul_zero, mul_one, zero_add]

private theorem scalar_bijective (onto : Function.Surjective (algebraMap R S)) :
    Function.Bijective (LinearMap.restrictScalars R :
      Module.End S (I -> S) -> Module.End R (I -> S)) := by
  refine And.intro (LinearMap.restrictScalars_injective R) ?_
  intro f
  let g : Module.End S (I -> S) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro c v
        refine Exists.elim (onto c) (fun r hr => ?_)
        rw [<- hr, RingHom.id_apply, IsScalarTower.algebraMap_smul,
          IsScalarTower.algebraMap_smul, map_smul] }
  exact Exists.intro g (LinearMap.ext (fun _ => rfl))

variable (K : Type u) [CommRing K] [Algebra K R] [Algebra K S] [IsScalarTower K R S]

/-- A surjective quotient by the regular pair, with any finite number
of copies. Matrix entries over the quotient parametrize self-extensions. -/
theorem regularPairMatrices [Finite I]
    (inj : Function.Injective (fun v : R => x * v))
    (divide : forall v w : R, y * v = x * w -> Dvd.dvd x v)
    (h : Function.Exact (pairRow R x y) (Algebra.linearMap R S))
    (onto : Function.Surjective (algebraMap R S)) :
    Nonempty (LinearEquiv (RingHom.id K) (Matrix I I S)
      (RestrictScalars K R (Ext.{u} (of R (I -> S)) (of R (I -> S)) 2))) := by
  classical
  let := Fintype.ofFinite I
  refine Exists.elim (regularPairCopies x y I inj divide h onto) (fun e he => ?_)
  let f : LinearMap (RingHom.id R) (Module.End S (I -> S)) (Module.End R (I -> S)) :=
    { toFun := LinearMap.restrictScalars R
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let a : LinearEquiv (RingHom.id R) (Matrix I I S) (Module.End S (I -> S)) :=
    Matrix.toLin'.restrictScalars R
  let b := (a.trans (LinearEquiv.ofBijective f (scalar_bijective I onto))).trans
    (LinearEquiv.ofBijective (extTwoAction e) he.2)
  let g := RestrictScalars.addEquiv K R (Ext.{u} (of R (I -> S)) (of R (I -> S)) 2)
  refine Nonempty.intro
    { toAddEquiv := b.toAddEquiv.trans g.symm
      map_smul' := ?_ }
  intro c v
  change g.symm (b (HSMul.hSMul c v)) = HSMul.hSMul c (g.symm (b v))
  rw [RestrictScalars.smul_def, <- IsScalarTower.algebraMap_smul R c v, map_smul]
  rfl

/-- Finite rank over a ground ring, using the scalar action of the base
ring on Yoneda extensions. -/
theorem regularPairExt_finrank [Fintype I] [StrongRankCondition K] [Module.Free K S]
    (inj : Function.Injective (fun v : R => x * v))
    (divide : forall v w : R, y * v = x * w -> Dvd.dvd x v)
    (h : Function.Exact (pairRow R x y) (Algebra.linearMap R S))
    (onto : Function.Surjective (algebraMap R S)) :
    Module.finrank K (RestrictScalars K R (Ext.{u} (of R (I -> S)) (of R (I -> S)) 2)) =
      Fintype.card I * Fintype.card I * Module.finrank K S := by
  refine Nonempty.elim (regularPairMatrices x y I K inj divide h onto) (fun e => ?_)
  rw [<- e.finrank_eq, Module.finrank_matrix]

end ModuleCat
end
