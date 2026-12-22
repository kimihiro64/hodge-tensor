/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ChartSupport

/-!
# Chart complements in top degree
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section


private theorem transport_zero {X Y : TopCat.{0}} (e : Homeomorph X Y) (n : Nat)
    (sub : Subsingleton (Homology Rat Y n)) : Subsingleton (Homology Rat X n) := by
  let i := TopCat.isoOfHomeo (X := X) (Y := Y) e
  have iso := Functor.mapIso ((singularHomologyFunctor.{0,0,1} (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat)) i
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((ModuleCat.isZero_iff_subsingleton.mpr sub).of_iso iso)

private theorem factor_zero {X Y : TopCat.{0}} (u : Quiver.Hom X Y) (v : Quiver.Hom Y X)
    (h : TopCat.Homotopy (CategoryStruct.id X) (CategoryStruct.comp u v))
    (n : Nat) (sub : Subsingleton (Homology Rat Y n)) :
    Subsingleton (Homology Rat X n) := by
  have same : homologyMap Rat n (CategoryStruct.id X) =
      homologyMap Rat n (CategoryStruct.comp u v) :=
    congrArg ModuleCat.Hom.hom
      (h.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of Rat Rat) n)
  rw [homologyMap_id, homologyMap_comp] at same
  constructor
  intro x y
  exact (DFunLike.congr_fun same x).trans
    ((congrArg (homologyMap Rat n v) (sub.elim (homologyMap Rat n u x)
      (homologyMap Rat n u y))).trans (DFunLike.congr_fun same y).symm)

section Euclidean

variable {d : Nat}

private abbrev Space (d : Nat) := Fin d -> Real

private abbrev minus (A : Set (Space d)) := TopCat.of (Set.compl A)

local macro "normCancel" : term =>
  return Lean.mkIdent (Lean.Name.str .anonymous "div_mul_cancel\u2080")

private def dilate (r : Real) (t : unitInterval) (v : Space d) : Space d :=
  HSMul.hSMul (Max.max (1 : Real) (t.val * r / Norm.norm v)) v

private theorem radial_cont (r : Real) {T : Type} [TopologicalSpace T]
    (t : T -> unitInterval) (v : T -> Space d) (ht : Continuous t) (hv : Continuous v)
    (nz : forall z, Not (v z = 0)) : Continuous (fun z => dilate r (t z) (v z)) :=
  (continuous_const.max (((continuous_subtype_val.comp ht).mul continuous_const).div
    hv.norm (fun z => norm_ne_zero_iff.mpr (nz z)))).smul hv

private theorem puncture (K : Set (Space d)) (compact : IsCompact K)
    (cv : Convex Real K) (zero : Membership.mem K 0) (n : Nat) (hn : d <= n) :
    Subsingleton (Homology Rat (minus K) n) := by
  let W := minus K
  let P := minus ({0} : Set (Space d))
  refine Exists.elim ((Metric.isBounded_iff_subset_ball (0 : Space d)).mp
    compact.isBounded) fun r hr => ?_
  have nz (z : W) : Not (z.val = 0) := by
    intro eq
    apply z.property
    rw [eq]
    exact zero
  have np (z : P) : Not (z.val = 0) := z.property
  have stay (t : unitInterval) (z : W) :
      Not (Membership.mem K (dilate r t z.val)) := by
    let s := Max.max (1 : Real) (t.val * r / Norm.norm z.val)
    have one : 1 <= s := le_max_left _ _
    have pos := zero_lt_one.trans_le one
    intro hit
    have mem := (cv.starConvex zero).smul_mem hit (div_nonneg zero_le_one pos.le)
      ((div_le_one pos).mpr one)
    change Membership.mem K (HSMul.hSMul (1 / s) (HSMul.hSMul s z.val)) at mem
    rw [smul_smul, normCancel _ pos.ne', one_smul] at mem
    exact z.property mem
  have endpt (z : P) : Not (Membership.mem K (dilate r 1 z.val)) := by
    intro hit
    have small := hr hit
    rw [Metric.mem_ball, dist_zero_right] at small
    have pos := norm_pos_iff.mpr (np z)
    apply (not_le_of_gt small)
    unfold dilate
    change r <= Norm.norm (HSMul.hSMul (Max.max (1 : Real)
      (1*r / Norm.norm z.val)) z.val)
    rw [one_mul, norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    have le := mul_le_mul_of_nonneg_right
      (le_max_right (1 : Real) (r / Norm.norm z.val)) pos.le
    rw [normCancel r pos.ne'] at le
    exact le
  let u : Quiver.Hom W P :=
    TopCat.ofHom (ContinuousMap.mk (fun z : W => Subtype.mk z.val (nz z))
      (continuous_subtype_val.subtype_mk _))
  let v : Quiver.Hom P W :=
    TopCat.ofHom (ContinuousMap.mk (fun z : P => Subtype.mk _ (endpt z))
      ((radial_cont r (fun _ => 1) (fun z : P => z.val)
        continuous_const continuous_subtype_val np).subtype_mk _))
  apply factor_zero u v _ n
    (ModuleCat.isZero_iff_subsingleton.mp (standardPuncturedHomology_isZero_of_dimension_le d n hn))
  refine ContinuousMap.Homotopy.mk (ContinuousMap.mk
    (fun z : Prod unitInterval W => Subtype.mk _ (stay z.1 z.2))
    ((radial_cont r Prod.fst (fun z : Prod unitInterval W => z.2.val)
      continuous_fst (continuous_subtype_val.comp continuous_snd)
      (fun a => nz a.2)).subtype_mk _)) ?_ ?_
  next =>
    intro z
    apply Subtype.ext
    change dilate r 0 z.val = z.val
    simp [dilate]
  next => intro a; rfl

private theorem convex_complement (K : Set (Space d)) (compact : IsCompact K)
    (cv : Convex Real K) (n : Nat) (pos : 0 < n) (hn : d <= n) :
    Subsingleton (Homology Rat (minus K) n) := by
  rcases K.eq_empty_or_nonempty with emp | some
  next =>
    have same : Set.compl K = Set.univ := by
      rw [emp]
      exact Set.compl_empty
    rw [minus, same]
    have ex := singularChainComplex_exactAt_of_contractible Rat
      (TopCat.of (Space d)) n (by omega)
    have z : Limits.IsZero (Homology Rat (TopCat.of (Space d)) n) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ex
    exact transport_zero (Y := TopCat.of (Space d)) (Homeomorph.Set.univ (Space d)) n
      (ModuleCat.isZero_iff_subsingleton.mp z)
  next =>
    refine Exists.elim some fun a ha => ?_
    let y := Homeomorph.addLeft (-a)
    let T := Set.image y K
    have hit : Membership.mem T 0 := Exists.intro a (And.intro ha (neg_add_cancel a))
    have h := puncture T (compact.image y.continuous) (cv.translate (-a)) hit n hn
    refine transport_zero (Y := minus T) ?_ n h
    apply y.subtype
    intro z
    exact not_congr (y.injective.mem_set_image.symm)

private def vanishes (K : Set (Space d)) : Prop :=
  forall n : Nat, 0 < n -> d <= n -> Subsingleton (Homology Rat (minus K) n)

private def exterior (K : Set (Space d)) (h : IsCompact K) :
    Opens (TopCat.of (Space d)) := Opens.mk _ h.isClosed.isOpen_compl

private theorem merge {A B : Set (Space d)} (ha : IsCompact A) (hb : IsCompact B)
    (va : vanishes A) (vb : vanishes B) (vi : vanishes (Inter.inter A B)) :
    vanishes (Union.union A B) := by
  let U := exterior A ha
  let V := exterior B hb
  have eq : exterior (Union.union A B) (ha.union hb) = Min.min U V := by
    ext z
    change Not (Membership.mem A z \/ Membership.mem B z) <->
      Not (Membership.mem A z) /\ Not (Membership.mem B z)
    tauto
  have ei : Max.max U V = exterior (Inter.inter A B) (ha.inter hb) := by
    ext z
    change Not (Membership.mem A z) \/ Not (Membership.mem B z) <->
      Not (Membership.mem A z /\ Membership.mem B z)
    tauto
  intro n pos hn
  change Subsingleton (OpenGroup n (exterior _ (ha.union hb)))
  rw [eq]
  have sub : Subsingleton (OpenGroup (n+1) (Max.max U V)) := by
    rw [ei]
    exact vi (n+1) (by omega) (by omega)
  have on : Function.Surjective
      (openHomologyMap (n+1) (show U <= Max.max U V from le_sup_left)) :=
    fun x => Exists.intro 0 (sub.elim _ _)
  have zero (z : OpenGroup n (Min.min U V)) : z = 0 :=
    detect_intersection n U V on z ((va n pos hn).elim _ _) ((vb n pos hn).elim _ _)
  exact Subsingleton.intro (fun z w => (zero z).trans (zero w).symm)

private inductive Blocks : Set (Space d) -> Prop
  | empty : Blocks EmptyCollection.emptyCollection
  | add {A B} : Blocks A -> IsCompact B -> Convex Real B -> Blocks (Union.union A B)

private theorem Blocks.compact {A : Set (Space d)} (ha : Blocks A) : IsCompact A := by
  induction ha with
  | empty => exact isCompact_empty
  | add _ h _ ih => exact ih.union h

private theorem Blocks.union {A B : Set (Space d)} (ha : Blocks A) (hb : Blocks B) :
    Blocks (Union.union A B) := by
  induction hb with
  | empty => rw [Set.union_empty]; exact ha
  | add _ h c ih => rw [<- Set.union_assoc]; exact ih.add h c

private theorem Blocks.cut {A B : Set (Space d)} (ha : Blocks A) (hb : IsCompact B)
    (cb : Convex Real B) : Blocks (Inter.inter A B) := by
  induction ha with
  | empty => rw [Set.empty_inter]; exact Blocks.empty
  | add _ h c ih =>
    rw [Set.union_inter_distrib_right]
    exact ih.add (h.inter hb) (c.inter cb)

private theorem Blocks.inter {A B : Set (Space d)} (ha : Blocks A) (hb : Blocks B) :
    Blocks (Inter.inter A B) := by
  induction hb with
  | empty => rw [Set.inter_empty]; exact Blocks.empty
  | add _ h c ih =>
    rw [Set.inter_union_distrib_left]
    exact ih.union (ha.cut h c)

private theorem Blocks.zero {A : Set (Space d)} (ha : Blocks A) :
    vanishes A /\ forall B : Set (Space d), IsCompact B -> Convex Real B ->
      vanishes (Inter.inter A B) := by
  induction ha with
  | empty =>
    have v : vanishes (EmptyCollection.emptyCollection : Set (Space d)) :=
      convex_complement _ isCompact_empty convex_empty
    exact And.intro v (fun _ _ _ => by rw [Set.empty_inter]; exact v)
  | @add A B a h c ih =>
    refine And.intro (merge a.compact h ih.1 (convex_complement B h c) (ih.2 B h c)) ?_
    intro D hd cd
    rw [Set.union_inter_distrib_right]
    apply merge (a.compact.inter hd) (h.inter hd) (ih.2 D hd cd)
      (convex_complement _ (h.inter hd) (c.inter cd))
    have eq : Inter.inter (Inter.inter A D) (Inter.inter B D) =
        Inter.inter A (Inter.inter B D) := by
      ext z
      simp only [Set.mem_inter_iff]
      tauto
    rw [eq]
    exact ih.2 _ (h.inter hd) (c.inter cd)

private theorem cover_miss {K : Set (Space d)} (h : IsCompact K)
    (z : Space d) (hz : Not (Membership.mem K z)) :
    Exists fun A : Set (Space d) => Blocks A /\ K <= A /\ Not (Membership.mem A z) := by
  classical
  let r (x : K) := dist z x.val / 2
  let V (x : K) := Metric.ball x.val (r x)
  let C (x : K) := Metric.closedBall x.val (r x)
  have pos (x : K) : 0 < dist z x.val := dist_pos.mpr (by
    intro he
    apply hz
    rw [he]
    exact x.property)
  have cover : K <= Set.iUnion V := by
    intro y hy
    let i : K := Subtype.mk y hy
    exact Set.mem_iUnion.mpr (Exists.intro i (Metric.mem_ball_self (half_pos (pos i))))
  refine Exists.elim (h.elim_finite_subcover V (fun _ => Metric.isOpen_ball) cover)
    fun s hs => ?_
  let D := fun t : Finset K => Set.iUnion (fun a : K => Set.iUnion (fun _ : Membership.mem t a => C a))
  have blocks (t : Finset K) : Blocks (D t) := by
    induction t using Finset.induction_on with
    | empty =>
      have emp : D EmptyCollection.emptyCollection = EmptyCollection.emptyCollection := by
        ext y
        simp [D]
      rw [emp]
      exact Blocks.empty
    | @insert a t _ ih =>
      have ins : D (insert a t) = Union.union (D t) (C a) := by
        ext y
        simp only [D, Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
        constructor
        next =>
          intro m
          refine Exists.elim m fun j hj => Exists.elim hj fun h' hC => ?_
          rcases h' with eq | old
          next => subst j; exact Or.inr hC
          next => exact Or.inl (Exists.intro j (Exists.intro old hC))
        next =>
          intro m
          rcases m with old | new
          next =>
            refine Exists.elim old fun j hj => Exists.elim hj fun h' hC => ?_
            exact Exists.intro j (Exists.intro (Or.inr h') hC)
          next => exact Exists.intro a (Exists.intro (Or.inl rfl) new)
      rw [ins]
      exact ih.add (isCompact_closedBall _ _) (convex_closedBall _ _)
  refine Exists.intro (D s) (And.intro (blocks s) (And.intro ?_ ?_))
  next =>
    intro y hy
    refine Exists.elim (Set.mem_iUnion.mp (hs hy)) fun i hi =>
      Exists.elim (Set.mem_iUnion.mp hi) fun m hv => ?_
    exact Set.mem_iUnion.mpr (Exists.intro i (Set.mem_iUnion.mpr
      (Exists.intro m (Metric.ball_subset_closedBall hv))))
  next =>
    intro hit
    refine Exists.elim (Set.mem_iUnion.mp hit) fun i hi =>
      Exists.elim (Set.mem_iUnion.mp hi) fun _ hv => ?_
    exact (not_le_of_gt (half_lt_self (pos i))) (Metric.mem_closedBall.mp hv)

/-- In positive degree at least the real dimension, the complement
of any compact exceptional set has zero rational homology. -/
theorem compact_exterior_zero (K : Set (Fin d -> Real)) (hk : IsCompact K)
    (n : Nat) (pos : 0 < n) (hn : d <= n) :
    Subsingleton (Homology Rat (TopCat.of (Set.compl K)) n) := by
  classical
  let I := Subtype (fun A : Set (Space d) => Blocks A /\ K <= A)
  let V := fun i : I => exterior i.val i.property.1.compact
  let R := exterior K hk
  have sub (i : I) : V i <= R :=
    fun _ h m => h (i.property.2 m)
  have cover (x : Space d) (hx : Membership.mem R x) :
      Exists fun i => Membership.mem (V i) x := by
    refine Exists.elim (cover_miss hk x hx) fun A ha => ?_
    exact Exists.intro (Subtype.mk A (And.intro ha.1 ha.2.1)) ha.2.2
  have directed : Directed (fun P Q : Opens (TopCat.of (Space d)) => P <= Q) V := by
    intro i j
    let k : I := Subtype.mk (Inter.inter i.val j.val)
      (And.intro (i.property.1.inter j.property.1) (fun _ h => And.intro
        (i.property.2 h) (j.property.2 h)))
    exact Exists.intro k (And.intro (fun _ no h => no h.1) (fun _ no h => no h.2))
  refine Exists.elim ((Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp
    hk.isBounded) fun r hr => ?_
  have big : Blocks (Metric.closedBall (0 : Space d) r) := by
    have w := Blocks.empty.add (isCompact_closedBall (0 : Space d) r)
      (convex_closedBall _ _)
    rwa [Set.empty_union] at w
  let j : I := Subtype.mk _ (And.intro big hr)
  let : Nonempty I := Nonempty.intro j
  have zero (x : OpenGroup n R) : x = 0 := by
    refine Exists.elim (finite_open_carrier (sub j) sub
      (fun y hy => Or.inr (cover y hy)) n x) fun s hs => Exists.elim hs fun z hz => ?_
    refine Exists.elim (directed.finset_le (insert j s)) fun i hi => ?_
    have le : addPatches (V j) V s <= V i :=
      sup_le (hi j (Finset.mem_insert_self _ _))
        (Finset.sup_le fun k hk' => hi k (Finset.mem_insert_of_mem hk'))
    have ss : Subsingleton (OpenGroup n (V i)) := i.property.1.zero.1 _ pos hn
    have eq := DFunLike.congr_fun (openHomologyMap_comp n le (sub i)) z
    rw [<- hz]
    exact eq.trans ((congrArg (openHomologyMap n (sub i))
      (ss.elim (openHomologyMap n le z) 0)).trans (map_zero _))
  exact Subsingleton.intro (fun x y => (zero x).trans (zero y).symm)

end Euclidean

variable {X : TopCat.{0}} [CompactSpace X] {d : Nat}

/-- The overlap of a chart with an open containing its exterior is
homeomorphic to Euclidean space minus a compact set. -/
theorem chart_intersection_zero (e : OpenPartialHomeomorph (Fin d -> Real) X)
    (full : e.source = Set.univ) (U : Opens X)
    (cover : Set.compl (U : Set X) <= e.target)
    (n : Nat) (pos : 0 < n) (hn : d <= n) :
    Subsingleton (OpenGroup n (Min.min U (Opens.mk e.target e.open_target))) := by
  let K := Set.image e.symm (Set.compl (U : Set X))
  have compact : IsCompact K :=
    U.isOpen.isClosed_compl.isCompact.image_of_continuousOn (e.continuousOn_symm.mono cover)
  let D := Min.min U (Opens.mk e.target e.open_target)
  have sub : (D : Set X) <= e.symm.source := fun _ h => h.2
  have im : Set.image e.symm (D : Set X) = Set.compl K := by
    ext v
    constructor
    next =>
      intro h bad
      refine Exists.elim h fun a ha => Exists.elim bad fun b hb => ?_
      have eq := (e.right_inv ha.1.2).symm.trans ((congrArg e
        (ha.2.trans hb.2.symm)).trans (e.right_inv (cover hb.1)))
      apply hb.1
      rw [<- eq]
      exact ha.1.1
    next =>
      intro miss
      have z : Membership.mem e.source v := by rw [full]; trivial
      refine Exists.intro (e v) (And.intro (And.intro ?_ (e.map_source z)) (e.left_inv z))
      by_contra no
      exact miss (Exists.intro (e v) (And.intro no (e.left_inv z)))
  exact transport_zero (Y := TopCat.of (Set.compl K))
    (e.symm.homeomorphOfImageSubsetSource sub im) n (compact_exterior_zero K compact n pos hn)

/-- A class supported in an open cannot disappear in the ambient
space in top degree when all omitted points fit in one chart. -/
theorem chart_injective (e : OpenPartialHomeomorph (Fin d -> Real) X)
    (full : e.source = Set.univ) (U : Opens X)
    (cover : Set.compl (U : Set X) <= e.target)
    (n : Nat) (pos : 0 < n) (hn : d <= n) :
    Function.Injective (openHomologyMap n (show U <= Top.top from le_top)) := by
  let V := Opens.mk e.target e.open_target
  have all : Max.max U V = Top.top := by
    apply top_unique
    intro t _
    by_cases h : Membership.mem U t
    next => exact Or.inl h
    next => exact Or.inr (cover h)
  have ss := chart_intersection_zero e full U cover n pos hn
  intro x y he
  have i : U <= Max.max U V := le_sup_left
  have j : V <= Max.max U V := le_sup_right
  have a : openHomologyMap n i (x-y) = openHomologyMap n j 0 := by
    rw [map_zero]
    have vanish : forall W : Opens X, W = Top.top -> forall k : U <= W,
        openHomologyMap n k (x-y) = 0 := by
      intro W hw k
      subst W
      rw [map_sub, he, sub_self]
    exact vanish _ all i
  refine Exists.elim (common_open_lift n U V (x-y) 0 a) fun z hz => ?_
  apply sub_eq_zero.mp
  rw [<- hz.1, ss.elim z 0, map_zero]

end
end LegendreTensor.Hodge
