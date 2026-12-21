/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import FlatMaps

/-!
# Codimension along a choice of fiber
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (T Y : Scheme.{0}) (g : T -> Y) (cg : Continuous g)

include cg in
private theorem depth_step (U : Set Y) (o : IsOpen U) (n : Nat) (x z : T)
    (hx : Membership.mem U (g x) -> (n : ENat) <= Order.coheight x)
    (hz : Membership.mem (closure ({x} : Set T)) z) (ne : Not (z = x))
    (hzU : Membership.mem U (g z)) : ((n+1 : Nat) : ENat) <= Order.coheight z := by
  have s := specializes_iff_mem_closure.mpr hz
  have h : z < x := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr s) ?_
    intro eq
    exact ne ((Scheme.le_iff_specializes.mp eq).antisymm s).eq
  rw [Nat.cast_add, Nat.cast_one]
  exact (add_le_add_left (hx ((s.map cg).mem_open o hzU)) 1).trans
    (Order.coheight_add_one_le h)

include cg in
/-- Remove the projections of components whose generic points do
not lie over y. All surviving strict specializations gain one step. -/
private theorem cutOpen [NoetherianSpace T] (U : Set Y) (o : IsOpen U)
    (y : Y) (uy : Membership.mem U y) (Z : Closeds T) (n : Nat)
    (dep : forall z, Membership.mem (Z : Set T) z -> Membership.mem U (g z) ->
      (n : ENat) <= Order.coheight z)
    (sub : forall z, Membership.mem (Z : Set T) z -> g z <= y) :
    Exists fun V : Set Y => IsOpen V /\ V <= U /\ Membership.mem V y /\
      forall z, Membership.mem (Z : Set T) z -> Membership.mem V (g z) ->
        g z < y -> ((n+1 : Nat) : ENat) <= Order.coheight z := by
  let depth := fun (q : Nat) (z : T) => Membership.mem U (g z) -> (q : ENat) <= Order.coheight z
  let P := fun (A : Closeds T) (q : Nat) =>
    (forall z, Membership.mem (A : Set T) z -> g z <= y) ->
    Exists fun V : Set Y => IsOpen V /\ V <= U /\ Membership.mem V y /\
      forall z, Membership.mem (A : Set T) z -> Membership.mem V (g z) ->
        g z < y -> ((q+1 : Nat) : ENat) <= Order.coheight z
  have h : P Z n := by
    refine support_induction depth (depth_step T Y g cg U o) P ?_ ?_ ?_ Z n dep
    next =>
      intro q _
      exact Exists.intro U (And.intro o (And.intro le_rfl
        (And.intro uy (fun _ h => False.elim h))))
    next =>
      intro A x q hx hd le
      by_cases e : g x = y
      next =>
        refine Exists.intro U (And.intro o (And.intro le_rfl (And.intro uy ?_)))
        intro z hz hu lt
        have mem : Membership.mem (closure ({x} : Set T)) z := by rw [hx.def]; exact hz
        exact depth_step T Y g cg U o q x z hd mem
          (fun eq => lt.ne ((congrArg g eq).trans e)) hu
      next =>
        let V := SDiff.sdiff U (closure ({g x} : Set Y))
        have out : Membership.mem V y := by
          refine And.intro uy ?_
          intro hy
          have s := specializes_iff_mem_closure.mpr hy
          exact e (s.antisymm (Scheme.le_iff_specializes.mp (le x hx.mem))).eq
        refine Exists.intro V (And.intro (o.sdiff isClosed_closure)
          (And.intro (fun _ h => h.1) (And.intro out ?_)))
        intro z hz hu _
        have mem : Membership.mem (closure ({x} : Set T)) z := by rw [hx.def]; exact hz
        exact False.elim (hu.2 (specializes_iff_mem_closure.mp
          ((specializes_iff_mem_closure.mpr mem).map cg)))
    next =>
      intro A B q left right _ le
      refine Exists.elim (left (fun z hz => le z (Or.inl hz))) (fun V hv => ?_)
      refine Exists.elim (right (fun z hz => le z (Or.inr hz))) (fun W hw => ?_)
      refine Exists.intro (Min.min V W) (And.intro (hv.1.inter hw.1)
        (And.intro (fun _ h => hv.2.1 h.1) (And.intro (And.intro hv.2.2.1 hw.2.2.1) ?_)))
      intro z hz h lt
      exact Or.elim hz (fun a => hv.2.2.2 z a h.1 lt) (fun b => hw.2.2.2 z b h.2 lt)
  exact h sub

private theorem choose_closed (W : Scheme.{0}) [JacobsonSpace W] (y : W)
    (U : Set W) (o : IsOpen U) (uy : Membership.mem U y) :
    Exists fun x : W => IsClosed ({x} : Set W) /\ Membership.mem U x /\ x <= y := by
  let S := closure ({y} : Set W)
  have h : Membership.mem (closure (Min.min S (closedPoints W))) y := by
    exact (closure_inter_closedPoints (show IsClosed S from isClosed_closure)).ge
      (show Membership.mem S y from subset_closure (Set.mem_singleton _))
  refine Exists.elim (mem_closure_iff.mp h U o uy) (fun x hx => ?_)
  exact Exists.intro x (And.intro hx.2.2 (And.intro hx.1
    (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx.2.1))))

variable (B : CycleBase) [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
variable {d : Nat} [SmoothOfRelativeDimension d B.hom]

local macro "cycleInc" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry "cycleComponent\u03b9")

include d in
private theorem chain_to_point (y x : B.left) (le : x <= y)
    (hx : IsClosed ({x} : Set B.left)) {i : Nat} (hy : Order.coheight y = i) :
    Exists fun L : LTSeries (cycleComponent B.left y) =>
      (cycleComponentOrderIsoIic B.left y L.head).val = x /\ L.length = d-i := by
  let e := cycleComponentOrderIsoIic B.left y
  let z := e.symm (Subtype.mk x le)
  have eq : (cycleInc B.left y) z = x :=
    congrArg Subtype.val (e.apply_symm_apply (Subtype.mk x le))
  have closed : IsClosed ({z} : Set (cycleComponent B.left y)) := by
    rw [(cycleInc B.left y).isClosedEmbedding.isClosed_iff_image_isClosed,
      Set.image_singleton, eq]
    exact hx
  have ht := cycleComponent_closedPoint_coheight_eq_sub B (d := d) y z hy closed
  rw [<- ENat.natCast_sub] at ht
  refine Exists.elim (Order.exists_series_of_le_coheight z ht.ge) (fun L hL => ?_)
  exact Exists.intro L (And.intro ((congrArg (fun a => (e a).val) hL.1).trans eq) hL.2)

private theorem next_point (y : B.left) (i : Nat) (hy : Order.coheight y = i)
    (lt : i < d) (U : Set B.left) (o : IsOpen U) (uy : Membership.mem U y) :
    Exists fun w : B.left => w < y /\ Membership.mem U w /\
      Order.coheight w = ((i+1 : Nat) : ENat) := by
  let : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
  refine Exists.elim (choose_closed B.left y U o uy) (fun x hx => ?_)
  refine Exists.elim (chain_to_point B (d := d) y x hx.2.2 hx.1 hy) (fun L hL => ?_)
  let e := cycleComponentOrderIsoIic B.left y
  let j : Fin L.length := Fin.mk (d-i-1) (by omega)
  let a := fun z => (e z).val
  have strict : StrictMono a := (Subtype.strictMono_coe _).comp e.strictMono
  let w := a (L j.castSucc)
  have wy : w < y := lt_of_lt_of_le (strict (L.strictMono (Fin.castSucc_lt_last j)))
    (e (L (Fin.last L.length))).property
  have xw : x <= w := by
    rw [<- hL.1]
    exact e.monotone (L.strictMono.monotone (Fin.zero_le j.castSucc))
  refine Exists.intro w (And.intro wy (And.intro
    ((Scheme.le_iff_specializes.mp xw).mem_open o hx.2.1) ?_))
  apply le_antisymm
  next =>
    have low : ((d-i-1 : Nat) : ENat) <= Order.height w :=
      (Order.index_le_height L j.castSucc).trans
        (Order.height_le_height_apply_of_strictMono a strict _)
    have total := SmoothOfRelativeDimension.height_add_coheight_le_complex
      (f := B.hom) (d := d) w
    apply (ENat.add_le_add_iff_left (ENat.natCast_ne_top (d-i-1))).mp
    rw [<- Nat.cast_add, show d - i - 1 + (i+1) = d by omega]
    exact (add_le_add_left low _).trans total
  next =>
    rw [Nat.cast_succ, <- hy]
    exact Order.coheight_add_one_le wy


set_option maxHeartbeats 800000 in
/-- There is a closed fiber on which all points of the support
have gained the full dimension of the base in ambient codimension. -/
theorem fiber_depth (W : CycleBase) [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (f : Quiver.Hom W B) (p : Nat) (Z : Closeds W.left) (hz : codimAtLeast W p Z) :
    forall V : Set B.left, IsOpen V -> V.Nonempty ->
    Exists fun y : B.left => Membership.mem V y /\ IsClosed ({y} : Set B.left) /\
      forall t : W.left, Membership.mem (Z : Set W.left) t -> f.left t = y ->
        ((p+d : Nat) : ENat) <= Order.coheight t := by
  intro V oV nonempty
  let := isNoetherian_of_isProjective W
  let : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
  have choose (i : Nat) (le : i <= d) :
      Exists fun y : B.left => Order.coheight y = i /\ Membership.mem V y /\
        Exists fun U : Set B.left => IsOpen U /\ Membership.mem U y /\
        forall z : W.left, Membership.mem (Z : Set W.left) z ->
          Membership.mem U (f.left z) -> f.left z <= y ->
          ((p+i : Nat) : ENat) <= Order.coheight z := by
    induction i with
    | zero =>
      let y := genericPoint B.left
      have max : IsMax y := fun z _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes z)
      have vy : Membership.mem V y := Exists.elim nonempty (fun x hx =>
        (genericPoint_specializes x).mem_open oV hx)
      refine Exists.intro y (And.intro ?_ (And.intro vy (Exists.intro Set.univ (And.intro
        isOpen_univ (And.intro trivial (fun z h _ _ => hz z h))))))
      rw [Nat.cast_zero]
      exact Order.IsMax.coheight_eq_zero max
    | succ i ih =>
      refine Exists.elim (ih (by omega)) (fun y hy => ?_)
      refine Exists.elim hy.2.2 (fun U hu => ?_)
      let L : Closeds W.left := Closeds.mk (Set.preimage f.left (closure ({y} : Set B.left)))
        (isClosed_closure.preimage f.left.continuous)
      let D := Min.min Z L
      have sub : forall z, Membership.mem (D : Set W.left) z -> f.left z <= y := by
        intro z h
        exact Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h.2)
      have dep := fun z (h : Membership.mem (D : Set W.left) z) u =>
        hu.2.2 z h.1 u (sub z h)
      refine Exists.elim (cutOpen W.left B.left f.left f.left.continuous U hu.1
        y hu.2.1 D (p+i) dep sub) (fun A hv => ?_)
      refine Exists.elim (next_point B (d := d) y i hy.1 le (Min.min A V)
        (hv.1.inter oV) (And.intro hv.2.2.1 hy.2.1)) (fun w hw => ?_)
      refine Exists.intro w (And.intro hw.2.2 (And.intro hw.2.1.2 (Exists.intro A
        (And.intro hv.1 (And.intro hw.2.1.1 ?_)))))
      intro z hz' vz zw
      have zy := lt_of_le_of_lt zw hw.1
      exact hv.2.2.2 z (And.intro hz' (specializes_iff_mem_closure.mp
        (Scheme.le_iff_specializes.mp zy.le))) vz zy
  refine Exists.elim (choose d le_rfl) (fun y hy => ?_)
  refine Exists.elim hy.2.2 (fun U hu => ?_)
  refine Exists.elim (choose_closed B.left y (Min.min U V) (hu.1.inter oV)
    (And.intro hu.2.1 hy.2.1)) (fun x hx => ?_)
  refine Exists.intro x (And.intro hx.2.1.2 (And.intro hx.1 ?_))
  intro t ht h
  apply hu.2.2 t ht
  next => rw [h]; exact hx.2.1.1
  next => rw [h]; exact hx.2.2

/-- A lower bound on height at every point, using a chain inside
its reduced closure ending at a closed point. -/
private theorem lower_height (x : B.left) (m : Nat) (hm : Order.coheight x = m) :
    ((d-m : Nat) : ENat) <= Order.height x := by
  let : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
  refine Exists.elim (choose_closed B.left x Set.univ isOpen_univ trivial) (fun z hz => ?_)
  refine Exists.elim (chain_to_point B (d := d) x z hz.2.2 hz.1 hm) (fun L hL => ?_)
  let e := cycleComponentOrderIsoIic B.left x
  let a := fun w => (e w).val
  have strict : StrictMono a := (Subtype.strictMono_coe _).comp e.strictMono
  rw [<- hL.2]
  have hl : (L.length : ENat) <= Order.height L.last := Order.index_le_height L (Fin.last _)
  exact hl.trans ((Order.height_le_height_apply_of_strictMono a strict L.last).trans
    (Order.height_mono (e L.last).property))

private theorem strict_closed {A C : Scheme.{0}} (i : Quiver.Hom A C)
    [IsClosedImmersion i] : StrictMono i := by
  intro x y h
  have e := i.isClosedEmbedding.isInducing
  refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
    ((Scheme.le_iff_specializes.mp h.le).map i.continuous)) ?_
  intro r
  exact h.not_ge (Scheme.le_iff_specializes.mpr
    (e.specializes_iff.mp (Scheme.le_iff_specializes.mp r)))

include d in
private theorem codim_section (W : CycleBase) [IsIntegral W.left]
    [Smooth W.hom] [IsProjective W.hom] {e : Nat}
    [SmoothOfRelativeDimension (d+e) W.hom]
    (i : Quiver.Hom B W) [IsClosedImmersion i.left] (p : Nat) (x : B.left)
    (big : ((p+e : Nat) : ENat) <= Order.coheight (i.left x)) :
    (p : ENat) <= Order.coheight x := by
  have h := SmoothOfRelativeDimension.coheight_le_complex (f := B.hom) (d := d) x
  refine Exists.elim (ENat.ne_top_iff_exists.mp
    (ne_of_lt (lt_of_le_of_lt h (ENat.natCast_lt_top d)))) (fun m hm => ?_)
  have lo := (lower_height B (d := d) x m hm.symm).trans
    (Order.height_le_height_apply_of_strictMono i.left (strict_closed i.left) x)
  have total := SmoothOfRelativeDimension.height_add_coheight_le_complex
    (f := W.hom) (d := d+e) (i.left x)
  have result := (add_le_add lo big).trans total
  rw [<- Nat.cast_add] at result
  have t := ENat.natCast_le_natCast.mp result
  rw [<- hm]
  exact ENat.natCast_le_natCast.mpr (by omega)

/-- Simultaneous admissibility for the inverse image on the selected
fiber. The immersion, its source and the point on it are chosen last. -/
theorem good_fiber (W : CycleBase) [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (f : Quiver.Hom W B) (p e : Nat) [SmoothOfRelativeDimension (e+d) W.hom]
    (Z : Closeds W.left) (hz : codimAtLeast W p Z) :
    forall V : Set B.left, IsOpen V -> V.Nonempty ->
    Exists fun y : B.left => Membership.mem V y /\ IsClosed ({y} : Set B.left) /\
      forall (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        [SmoothOfRelativeDimension e X.hom] (i : Quiver.Hom X W) [IsClosedImmersion i.left],
        (forall x, f.left (i.left x) = y) ->
        forall x, Membership.mem (Z : Set W.left) (i.left x) ->
          (p : ENat) <= Order.coheight x := by
  intro V oV nonempty
  refine Exists.elim (fiber_depth B (d := d) W f p Z hz V oV nonempty) (fun y hy => ?_)
  refine Exists.intro y (And.intro hy.1 (And.intro hy.2.1 ?_))
  intro X _ _ _ _ i _ hi x hx
  exact codim_section X (d := e) W (e := d) i p x (hy.2.2 _ hx (hi x))

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3600 in
/-- The fiber is chosen before the source of the immersion or the
cohomology classes. Only the dimension of that source is prescribed. -/
theorem common_fiber (W : CycleBase) [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (f : Quiver.Hom W B) (p e : Nat) [SmoothOfRelativeDimension (e+d) W.hom] :
    forall V : Set B.left, IsOpen V -> V.Nonempty ->
    Exists fun y : B.left => Membership.mem V y /\ IsClosed ({y} : Set B.left) /\
      forall (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        [SmoothOfRelativeDimension e X.hom] (i : Quiver.Hom X W) [IsClosedImmersion i.left],
        (forall x, f.left (i.left x) = y) ->
        forall v : AmbientClass W (2*p), Membership.mem (algebraicCycleClassSpan W p) v ->
          Membership.mem (algebraicCycleClassSpan X p) (periodPull i p v) := by
  intro V oV nonempty
  refine Exists.elim (one_complement W p) (fun Z hz => ?_)
  refine Exists.elim (good_fiber B (d := d) W f p e Z hz.1 V oV nonempty) (fun y hy => ?_)
  refine Exists.intro y (And.intro hy.1 (And.intro hy.2.1 ?_))
  intro X _ _ _ _ i _ hi v hv
  have dep : codimAtLeast X p (inverseSupport i Z) := hy.2.2 X i hi
  have h := (patch_zero_iff_supported W p Z v).mp ((hz.2 v).mpr hv)
  exact algebraic_of_closed_support X p _ (Exists.intro (inverseSupport i Z)
    (And.intro dep (supported_periodPull i p Z v h)))

private theorem push_retraction {A C : TopCat.{0}}
    (i : Quiver.Hom A C) (g : Quiver.Hom C A) (n : Nat)
    (h : forall z : A, g (i z) = z) (b : Homology Rat A n) :
    homologyMap Rat n g (homologyMap Rat n i b) = b := by
  have eq : CategoryStruct.comp i g = CategoryStruct.id A := TopCat.ext h
  have m := homologyMap_comp Rat n i g
  rw [eq, homologyMap_id] at m
  exact DFunLike.congr_fun m.symm b

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1200000 in
private theorem pull_retraction {X W : CycleBase}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (i : Quiver.Hom X W) (g : Quiver.Hom W X)
    (h : CategoryStruct.comp i g = CategoryStruct.id X) (p : Nat) (v : AmbientClass X (2*p)) :
    periodPull i p (periodPull g p v) = v := by
  have inj : Function.Injective (rationalPeriod X p) := (periodEquiv X (2*p)).injective
  apply inj
  apply LinearMap.ext
  intro b
  rw [periodPull_apply, periodPull_apply]
  apply congrArg (rationalPeriod X p v)
  unfold periodPush
  apply push_retraction
  intro z
  apply Subtype.ext
  change Point.map g (Point.map i z.val) = z.val
  rw [<- Point.map_comp_apply, h, Point.map_id]

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
/-- For a section through the selected fiber, recover algebraicity
of an ambient class from its pullback along the retraction. -/
theorem common_descent (W : CycleBase) [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (f : Quiver.Hom W B) (p e : Nat) [SmoothOfRelativeDimension (e+d) W.hom]
    (V : Set B.left) (oV : IsOpen V) (nonempty : V.Nonempty) :
    Exists fun y : B.left => Membership.mem V y /\ IsClosed ({y} : Set B.left) /\
      forall (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        [SmoothOfRelativeDimension e X.hom] (i : Quiver.Hom X W) (g : Quiver.Hom W X)
        [IsSeparated g.left], CategoryStruct.comp i g = CategoryStruct.id X ->
        (forall x, f.left (i.left x) = y) ->
        forall v : AmbientClass X (2*p), Membership.mem (algebraicCycleClassSpan W p)
          (periodPull g p v) -> Membership.mem (algebraicCycleClassSpan X p) v := by
  refine Exists.elim (common_fiber B (d := d) W f p e V oV nonempty) (fun y hy => ?_)
  refine Exists.intro y (And.intro hy.1 (And.intro hy.2.1 ?_))
  intro X _ _ _ _ i g _ ret fiber v alg
  have eq : CategoryStruct.comp i.left g.left = CategoryStruct.id X.left :=
    congrArg (fun h : Quiver.Hom X X => h.left) ret
  let : IsClosedImmersion (CategoryStruct.comp i.left g.left) := by rw [eq]; infer_instance
  let : IsClosedImmersion i.left := IsClosedImmersion.of_comp i.left g.left
  have mem := hy.2.2 X i fiber _ alg
  rw [pull_retraction i g ret p v] at mem
  exact mem

end
end LegendreTensor.Hodge
