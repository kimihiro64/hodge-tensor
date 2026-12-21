/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FiberSelection
import FlatMaps

/-!
# Testing the difference of the two periods on the self-product
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

section
variable (X B : CycleBase)
/-- The product comes with its given map to either factor. -/
abbrev productSpace : CycleBase :=
  Over.mk (CategoryStruct.comp (pullback.fst X.hom B.hom) X.hom)

def firstProjection : Quiver.Hom (productSpace X B) X :=
  Over.homMk (pullback.fst X.hom B.hom) rfl

def secondProjection : Quiver.Hom (productSpace X B) B :=
  Over.homMk (pullback.snd X.hom B.hom) pullback.condition.symm

theorem product_noetherian [IsProjective X.hom] [IsProjective B.hom] : AlgebraicGeometry.IsNoetherian (productSpace X B).left := by
  let := isNoetherian_of_isProjective X
  let h := pullback.fst X.hom B.hom
  have : CompactSpace (productSpace X B).left := by
    apply isCompact_univ_iff.mp
    exact QuasiCompact.isCompact_preimage (f := h) Set.univ isOpen_univ isCompact_univ
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian h }

theorem product_dim (e d : Nat) [SmoothOfRelativeDimension e X.hom]
    [SmoothOfRelativeDimension d B.hom] :
    SmoothOfRelativeDimension (e+d) (productSpace X B).hom := by
  rw [Nat.add_comm]
  exact smoothOfRelativeDimension_comp d e (pullback.fst X.hom B.hom) X.hom

variable [Smooth B.hom]

def sectionAt (y : B.left) (hy : IsClosed ({y} : Set B.left)) :
    Quiver.Hom X (productSpace X B) :=
  let k := CategoryStruct.comp X.hom (pointOfClosedPoint B.hom y hy)
  let eq : CategoryStruct.comp (CategoryStruct.id X.left) X.hom =
      CategoryStruct.comp k B.hom := by
    unfold k
    rw [Category.assoc, pointOfClosedPoint_comp, Category.comp_id, Category.id_comp]
  Over.homMk (pullback.lift _ _ eq) (by
    change CategoryStruct.comp _ (CategoryStruct.comp (pullback.fst X.hom B.hom) X.hom) = _
    rw [<- Category.assoc, pullback.lift_fst, Category.id_comp])

theorem section_first (y : B.left) (hy : IsClosed ({y} : Set B.left)) :
    CategoryStruct.comp (sectionAt X B y hy) (firstProjection X B) = CategoryStruct.id X := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

theorem section_second (y : B.left) (hy : IsClosed ({y} : Set B.left)) (x : X.left) :
    (secondProjection X B).left ((sectionAt X B y hy).left x) = y := by
  rw [<- Scheme.Hom.comp_apply]
  have eq : CategoryStruct.comp (sectionAt X B y hy).left (secondProjection X B).left =
      CategoryStruct.comp X.hom (pointOfClosedPoint B.hom y hy) := pullback.lift_snd _ _ _
  rw [eq, Scheme.Hom.comp_apply, pointOfClosedPoint_apply]

end

section
variable (X B : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]

theorem good_slice (p : Nat) (Z : Closeds (productSpace X B).left)
    (hz : codimAtLeast (productSpace X B) p Z)
    (V : Set B.left) (oV : IsOpen V) (nonempty : V.Nonempty) :
    Exists fun y : B.left => Exists fun hy : IsClosed ({y} : Set B.left) =>
      Membership.mem V y /\ forall x,
        Membership.mem (Z : Set (productSpace X B).left) ((sectionAt X B y hy).left x) ->
          (p : ENat) <= Order.coheight x := by
  let W := productSpace X B
  let q := firstProjection X B
  let r := secondProjection X B
  let := product_noetherian X B
  refine Exists.elim (Smooth.exists_smoothOfRelativeDimension X.hom) (fun e he => ?_)
  refine Exists.elim (Smooth.exists_smoothOfRelativeDimension B.hom) (fun d hd => ?_)
  let := product_dim X B e d
  refine Exists.elim (good_fiber B (d := d) W r p e Z hz V oV nonempty) (fun y k => ?_)
  let i := sectionAt X B y k.2.1
  have eq : CategoryStruct.comp i.left q.left = CategoryStruct.id X.left :=
    congrArg (fun h : Quiver.Hom X X => h.left) (section_first X B y k.2.1)
  let : IsClosedImmersion (CategoryStruct.comp i.left q.left) := by rw [eq]; infer_instance
  let : IsSeparated q.left := inferInstanceAs (IsSeparated (pullback.fst X.hom B.hom))
  let : IsClosedImmersion i.left := IsClosedImmersion.of_comp i.left q.left
  exact Exists.intro y (Exists.intro k.2.1 (And.intro k.1
    (k.2.2 X i (section_second X B y k.2.1))))

end

section
variable (X B : CycleBase)

abbrev productComplement (Z : Closeds (productSpace X B).left) : TopCat.{0} :=
  TopCat.of (Subtype fun z : ComplexPoint (productSpace X B) =>
    Not (Membership.mem (Z : Set (productSpace X B).left) z.underlying))

def complementProjection (Z : Closeds (productSpace X B).left) (V : CycleBase)
    (q : Quiver.Hom (productSpace X B) V) :
    Quiver.Hom (productComplement X B Z) (supportPair V Top.top).fst :=
  TopCat.ofHom (ContinuousMap.mk
    (fun z : productComplement X B Z => Subtype.mk (Point.map q z.val) trivial)
    (((Point.continuous_map q).comp continuous_subtype_val).subtype_mk _))

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom] in
private theorem constant_zero {A D : TopCat.{0}} (f : Quiver.Hom A D)
    (c : D) (hc : forall x : A, f x = c)
    (n : Nat) (hn : Not (n = 0)) (b : Homology Rat A n) :
    homologyMap Rat n f b = 0 := by
  let T := TopCat.of Unit
  let i : Quiver.Hom A T := TopCat.ofHom (ContinuousMap.const A ())
  let j : Quiver.Hom T D := TopCat.ofHom (ContinuousMap.const Unit c)
  have eq : f = CategoryStruct.comp i j := TopCat.ext hc
  have ex := AlgebraicTopology.singularChainComplex_exactAt_of_contractible Rat Unit n hn
  have z : Limits.IsZero (Homology Rat T n) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex
  have sub := ModuleCat.isZero_iff_subsingleton.mp z
  rw [eq, homologyMap_comp, LinearMap.comp_apply,
    Subsingleton.elim (homologyMap Rat n i b) 0, map_zero]

omit [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral B.left] [IsProjective B.hom] in
private theorem section_const (y : B.left) (hy : IsClosed ({y} : Set B.left))
    (z : ComplexPoint X) :
    Point.map (secondProjection X B) (Point.map (sectionAt X B y hy) z) =
      (Over.homMk (pointOfClosedPoint B.hom y hy)
        (pointOfClosedPoint_comp B.hom y hy) : ComplexPoint B) := by
  have eq : CategoryStruct.comp (sectionAt X B y hy).left (secondProjection X B).left =
      CategoryStruct.comp X.hom (pointOfClosedPoint B.hom y hy) := pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  change CategoryStruct.comp (CategoryStruct.comp z.left (sectionAt X B y hy).left)
    (secondProjection X B).left = pointOfClosedPoint B.hom y hy
  rw [Category.assoc, eq, <- Category.assoc, Over.w]
  exact Category.id_comp _

private def map_slice (Z : Closeds (productSpace X B).left) (y : B.left)
    (hy : IsClosed ({y} : Set B.left)) :
    Quiver.Hom ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj
      (outside X (inverseSupport (sectionAt X B y hy) Z)))
      (productComplement X B Z) := by
  let i := sectionAt X B y hy
  let U := outside X (inverseSupport i Z)
  have h (z : U) :
      Not (Membership.mem (Z : Set (productSpace X B).left) (Point.map i z.val).underlying) := by
    rw [Point.underlying_map]
    exact z.property.2
  exact TopCat.ofHom (ContinuousMap.mk
    (fun z : U => Subtype.mk (Point.map i z.val) (h z))
    (((Point.continuous_map i).comp continuous_subtype_val).subtype_mk h))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3600 in
/-- An observer annihilating all cycles can be lifted to the complement
of each admissible product support. Its second projection vanishes. -/
theorem product_observer (p : Nat) (hp : 0 < p) (b : PeriodDomain X p)
    (hb : liftsEverywhere X p b) (Z : Closeds (productSpace X B).left)
    (hz : codimAtLeast (productSpace X B) p Z) :
    Exists fun c : Homology Rat (productComplement X B Z) (2*p) =>
      homologyMap Rat (2*p) (complementProjection X B Z X (firstProjection X B)) c = b /\
      homologyMap Rat (2*p) (complementProjection X B Z B (secondProjection X B)) c = 0 := by
  refine Exists.elim (good_slice X B p Z hz Set.univ isOpen_univ Set.univ_nonempty)
    (fun y hy => Exists.elim hy (fun closed h => ?_))
  let i := sectionAt X B y closed
  let W := inverseSupport i Z
  have hw : codimAtLeast X p W := h.2
  refine Exists.elim (avoidsClosed_of_lifts X p b hb W hw)
    (fun le hl => Exists.elim hl (fun a ha => ?_))
  let u := map_slice X B Z y closed
  let q := complementProjection X B Z X (firstProjection X B)
  let r := complementProjection X B Z B (secondProjection X B)
  let j := (Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE le)
  refine Exists.intro (homologyMap Rat (2*p) u a) (And.intro ?_ ?_)
  next =>
    have eq : CategoryStruct.comp u q = j := by
      apply TopCat.ext
      intro z
      apply Subtype.ext
      change Point.map (firstProjection X B) (Point.map i z.val) = z.val
      rw [<- Point.map_comp_apply, section_first, Point.map_id]
    have natural := homologyMap_comp Rat (2*p) u q
    rw [eq] at natural
    exact (DFunLike.congr_fun natural a).symm.trans ha
  next =>
    let z : ComplexPoint B := Over.homMk (pointOfClosedPoint B.hom y closed)
      (pointOfClosedPoint_comp B.hom y closed)
    let c : (supportPair B Top.top).fst := Subtype.mk z trivial
    have const : forall x, (CategoryStruct.comp u r) x = c :=
      fun x => Subtype.ext (section_const X B y closed x.val)
    exact (DFunLike.congr_fun (homologyMap_comp Rat (2*p) u r) a).symm.trans
      (constant_zero (CategoryStruct.comp u r) c const (2*p) (by omega) a)

end

section
variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

def differenceVanishes (p : Nat) (v : AmbientClass X (2*p))
    (Z : Closeds (productSpace X X).left) : Prop :=
  forall b : Homology Rat (productComplement X X Z) (2*p),
    rationalPeriod X p v (homologyMap Rat (2*p)
      (complementProjection X X Z X (firstProjection X X)) b) =
    rationalPeriod X p v (homologyMap Rat (2*p)
      (complementProjection X X Z X (secondProjection X X)) b)

private theorem projection_test (p : Nat) (A : Closeds X.left)
    (Z : Closeds (productSpace X X).left)
    (q : Quiver.Hom (productSpace X X) X) (le : inverseSupport q A <= Z)
    (b : Homology Rat (productComplement X X Z) (2*p)) :
    representedIn (2*p) (outside X A) Top.top
      (homologyMap Rat (2*p) (complementProjection X X Z X q) b) := by
  let U := outside X A
  have sub (z : productComplement X X Z) : Membership.mem U (Point.map q z.val) := by
    refine And.intro trivial ?_
    change Not (Membership.mem (A : Set X.left) (Point.map q z.val).underlying)
    rw [Point.underlying_map]
    exact fun h => z.property (le h)
  let i : Quiver.Hom (productComplement X X Z) ((Opens.toTopCat
      (TopCat.of (ComplexPoint X))).obj U) :=
    TopCat.ofHom (ContinuousMap.mk
      (fun z : productComplement X X Z => Subtype.mk (Point.map q z.val) (sub z))
      (((Point.continuous_map q).comp continuous_subtype_val).subtype_mk sub))
  let h : U <= Top.top := le_top
  let j := (Opens.toTopCat (TopCat.of (ComplexPoint X))).map (homOfLE h)
  have eq : CategoryStruct.comp i j = complementProjection X X Z X q :=
    TopCat.ext (fun _ => rfl)
  have m := homologyMap_comp Rat (2*p) i j
  rw [eq] at m
  exact Exists.intro h (Exists.intro (homologyMap Rat (2*p) i b)
    (DFunLike.congr_fun m b).symm)

private def exchange : Quiver.Hom (productSpace X X) (productSpace X X) :=
  Over.homMk (pullbackSymmetry X.hom X.hom).hom (by
    change CategoryStruct.comp _ (CategoryStruct.comp (pullback.fst X.hom X.hom) X.hom) = _
    rw [<- Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.condition.symm)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1900000 in
/-- Both coordinates of the observer can be prescribed at once, even
when the excluded algebraic set does not respect the product structure. -/
theorem joint_observer (p : Nat) (hp : 0 < p) (a b : PeriodDomain X p)
    (ha : liftsEverywhere X p a) (hb : liftsEverywhere X p b)
    (Z : Closeds (productSpace X X).left) (hz : codimAtLeast (productSpace X X) p Z) :
    Exists fun c : Homology Rat (productComplement X X Z) (2*p) =>
      homologyMap Rat (2*p) (complementProjection X X Z X (firstProjection X X)) c = a /\
      homologyMap Rat (2*p) (complementProjection X X Z X (secondProjection X X)) c = b := by
  let q := firstProjection X X
  let r := secondProjection X X
  let t := exchange X
  let W := inverseSupport t Z
  let : Flat t.left := inferInstanceAs (Flat (pullbackSymmetry X.hom X.hom).hom)
  have hw := inverseSupport_codim t p Z hz
  refine Exists.elim (product_observer X X p hp a ha Z hz) (fun u hu => ?_)
  refine Exists.elim (product_observer X X p hp b hb W hw) (fun v hv => ?_)
  have sub (x : productComplement X X W) :
      Not (Membership.mem (Z : Set (productSpace X X).left) (Point.map t x.val).underlying) := by
    rw [Point.underlying_map]
    exact x.property
  let i : Quiver.Hom (productComplement X X W) (productComplement X X Z) :=
    TopCat.ofHom (ContinuousMap.mk
      (fun x : productComplement X X W => Subtype.mk (Point.map t x.val) (sub x))
      (((Point.continuous_map t).comp continuous_subtype_val).subtype_mk sub))
  have transport (f g : Quiver.Hom (productSpace X X) X)
      (eq : CategoryStruct.comp t f = g) :
      homologyMap Rat (2*p) (complementProjection X X Z X f) (homologyMap Rat (2*p) i v) =
        homologyMap Rat (2*p) (complementProjection X X W X g) v := by
    have comp : CategoryStruct.comp i (complementProjection X X Z X f) =
        complementProjection X X W X g := by
      apply TopCat.ext
      intro x
      apply Subtype.ext
      change Point.map f (Point.map t x.val) = Point.map g x.val
      rw [<- Point.map_comp_apply, eq]
    rw [<- LinearMap.comp_apply, <- homologyMap_comp, comp]
  have left : CategoryStruct.comp t q = r :=
    Over.OverMorphism.ext (pullbackSymmetry_hom_comp_fst X.hom X.hom)
  have right : CategoryStruct.comp t r = q :=
    Over.OverMorphism.ext (pullbackSymmetry_hom_comp_snd X.hom X.hom)
  refine Exists.intro (u + homologyMap Rat (2*p) i v) (And.intro ?_ ?_)
  next => rw [map_add, hu.1, transport q r left, hv.2, add_zero]
  next => rw [map_add, hu.2, transport r q right, hv.1, zero_add]

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1800000 in
/-- A single admissible exclusion realizes the least simultaneous image
of the two projections. Its two factors are independent. -/
theorem least_joint_image (p : Nat) (hp : 0 < p) :
    Exists fun Z : Closeds (productSpace X X).left =>
      codimAtLeast (productSpace X X) p Z /\
      forall a b : PeriodDomain X p,
        (Exists fun c : Homology Rat (productComplement X X Z) (2*p) =>
          homologyMap Rat (2*p) (complementProjection X X Z X (firstProjection X X)) c = a /\
          homologyMap Rat (2*p) (complementProjection X X Z X (secondProjection X X)) c = b) <->
        liftsEverywhere X p a /\ liftsEverywhere X p b := by
  refine Exists.elim (least_outside_image X p) (fun A ha => ?_)
  let q := firstProjection X X
  let r := secondProjection X X
  let : Flat q.left := inferInstanceAs (Flat (pullback.fst X.hom X.hom))
  let : Flat r.left := inferInstanceAs (Flat (pullback.snd X.hom X.hom))
  let Z := Max.max (inverseSupport q A) (inverseSupport r A)
  have hz : codimAtLeast (productSpace X X) p Z := fun x hx =>
    Or.elim hx (inverseSupport_codim q p A ha.1 x) (inverseSupport_codim r p A ha.1 x)
  refine Exists.intro Z (And.intro hz ?_)
  intro a b
  refine Iff.intro ?_ (fun h => joint_observer X p hp a b h.1 h.2 Z hz)
  intro h
  refine Exists.elim h (fun c hc => ?_)
  have lift (f : Quiver.Hom (productSpace X X) X) (le : inverseSupport f A <= Z) :
      liftsEverywhere X p (homologyMap Rat (2*p) (complementProjection X X Z X f) c) := by
    intro x hx
    let T : Closeds X.left := Closeds.mk (closure ({x} : Set X.left)) isClosed_closure
    have ht : codimAtLeast X p T := by
      intro y hy
      have lt : y <= x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
      exact hx.ge.trans (Order.coheight_anti lt)
    exact ha.2 T ht (projection_test X p A Z f le c).choose_spec
  rw [<- hc.1, <- hc.2]
  exact And.intro (lift q le_sup_left) (lift r le_sup_right)

private theorem algebraic_at_zero (v : AmbientClass X (2*0)) :
    Membership.mem (algebraicCycleClassSpan X 0) v := by
  apply algebraic_of_closed_support
  refine Exists.intro Top.top (And.intro (fun _ _ => ?_) ?_)
  next => rw [Nat.cast_zero]; exact bot_le
  next =>
    have eq : analyticSupport X Top.top = Top.top := by
      apply Closeds.ext
      exact Set.ext (fun _ => Iff.rfl)
    let covers := fun Z : Closeds (ComplexPoint X) =>
      Exists fun c : SupportedClass X Z (2*0) =>
        AlgebraicGeometry.ComplexPoint.forgetSupport Rat X Z (2*0) c = v
    refine Eq.mpr (congrArg covers eq) ?_
    exact Exists.intro ((fullSupportEquiv X (2*0)).symm v)
      ((fullSupportEquiv X (2*0)).apply_symm_apply v)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3500 in
theorem algebraic_iff_difference (p : Nat) (v : AmbientClass X (2*p)) :
    Membership.mem (algebraicCycleClassSpan X p) v <->
      Exists fun Z : Closeds (productSpace X X).left =>
        codimAtLeast (productSpace X X) p Z /\ differenceVanishes X p v Z := by
  constructor
  next =>
    intro alg
    refine Exists.elim ((algebraic_iff_closed_support X p v).mp alg) (fun A ha => ?_)
    let q := firstProjection X X
    let r := secondProjection X X
    let : Flat q.left := inferInstanceAs (Flat (pullback.fst X.hom X.hom))
    let : Flat r.left := inferInstanceAs (Flat (pullback.snd X.hom X.hom))
    let Z := Max.max (inverseSupport q A) (inverseSupport r A)
    refine Exists.intro Z (And.intro ?_ ?_)
    next =>
      intro x hx
      exact Or.elim hx (inverseSupport_codim q p A ha.1 x) (inverseSupport_codim r p A ha.1 x)
    next =>
      intro b
      have van := (supported_iff_off_periods X p A v).mp ha.2
      exact (van _ (projection_test X p A Z q le_sup_left b)).trans
        (van _ (projection_test X p A Z r le_sup_right b)).symm
  next =>
    intro h
    by_cases zero : p = 0
    next => subst p; exact algebraic_at_zero X v
    refine Exists.elim h (fun Z hz => ?_)
    apply (algebraic_iff_lift_tests X p v).mpr
    intro b hb
    refine Exists.elim (product_observer X X p (Nat.pos_of_ne_zero zero) b hb Z hz.1)
      (fun c hc => ?_)
    have eq := hz.2 c
    rw [hc.1, hc.2, map_zero] at eq
    exact eq

theorem hodge_iff_difference :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (p : Nat) (v : hodgeClasses Rat Y p),
        Exists fun Z : Closeds (productSpace Y Y).left =>
          codimAtLeast (productSpace Y Y) p Z /\ differenceVanishes Y p v.val Z := by
  constructor
  next =>
    intro h Y _ _ _ p v
    exact (algebraic_iff_difference Y p v.val).mp (h Y p v.property)
  next =>
    intro h Y _ _ _ p v hv
    exact (algebraic_iff_difference Y p v).mpr (h Y p (Subtype.mk v hv))

end
end
end LegendreTensor.Hodge
