/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Compactness and optimal joint spectral margins

The ordinary spectrum in Proposition 3.1 of Arithmetic tensor geometry
is compact in the product topology. For a closed family of side conditions
and continuous gains, the best attainable uniform real lower bound is
attained whenever there is any feasible real lower bound and at least
one gain. A finite subfamily rules out each strictly larger threshold.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes

universe u v w t

private theorem closed_forall {A : Type*} [TopologicalSpace A] {I : Sort*}
    {p : A -> I -> Prop} (h : forall i, IsClosed {x | p x i}) :
    IsClosed {x | forall i, p x i} := by
  rw [show {x | forall i, p x i} = Set.iInter (fun i => {x | p x i}) from
    Set.ext (fun x => by simp)]
  exact isClosed_iInter h

/-- The ordinary spectrum viewed in the pointwise topology. -/
def spectralPoints (S : Type u) (R : Type w) [Fintype S] [CommSemiring R] :
    Set (Classes.{u, v, w} S R -> NNReal) :=
  fun g => Exists fun f : RingHom (Classes.{u, v, w} S R) NNReal =>
    And (Monotone f) (g = f)

variable {S : Type u} {R : Type w} [Fintype S] [CommSemiring R] [Nonempty S]

/-- The product of the individual rank intervals contains the entire
    spectrum, which is defined there by closed relations. -/
theorem isCompact_spectralPoints : IsCompact (spectralPoints.{u, v, w} S R) := by
  let A := Classes.{u, v, w} S R
  let box : A -> Set NNReal := fun x => Set.Icc 0 (rank x : NNReal)
  have hb := isCompact_pi_infinite (s := box) (fun _ => isCompact_Icc)
  have ev (x : A) : Continuous (fun f : A -> NNReal => f x) := continuous_apply x
  let laws : Set (A -> NNReal) := fun f =>
    And (f 0 = 0) (And (f 1 = 1)
      (And (forall x y, f (x + y) = f x + f y)
        (And (forall x y, f (x * y) = f x * f y)
          (forall x y, x <= y -> f x <= f y))))
  have eq : spectralPoints.{u, v, w} S R = laws := by
    ext f
    constructor
    case mp =>
      intro h
      rw [h.choose_spec.2]
      exact And.intro (map_zero _) (And.intro (map_one _)
        (And.intro (map_add _) (And.intro (map_mul _) (fun _ _ hxy => h.choose_spec.1 hxy))))
    case mpr =>
      intro h
      let g : RingHom A NNReal :=
        { toFun := f
          map_zero' := h.1
          map_one' := h.2.1
          map_add' := h.2.2.1
          map_mul' := h.2.2.2.1 }
      exact Exists.intro g (And.intro (fun x y => h.2.2.2.2 x y) rfl)
  have cl : IsClosed laws := by
    exact (isClosed_eq (ev 0) (continuous_const (y := 0))).inter
      ((isClosed_eq (ev 1) (continuous_const (y := 1))).inter
        ((closed_forall (fun x => closed_forall (fun y =>
          isClosed_eq (ev (x + y)) ((ev x).add (ev y))))).inter
        ((closed_forall (fun x => closed_forall (fun y =>
          isClosed_eq (ev (x * y)) ((ev x).mul (ev y))))).inter
        (closed_forall (fun x => closed_forall (fun y =>
          closed_forall (fun _ : x <= y => isClosed_le (ev x) (ev y))))))))
  refine hb.of_isClosed_subset (by rw [eq]; exact cl) ?_
  intro f hf x
  rw [hf.choose_spec.2]
  exact And.intro (bot_le : (0 : NNReal) <= _) (map_le_rank _ hf.choose_spec.1 x)

variable {I : Type t} {K : Set (Classes.{u, v, w} S R -> NNReal)}

/-- Feasibility of weak tests on any closed part of the spectrum is
    equivalent to feasibility of all finite systems on that same part. -/
theorem spectral_closed_tests_iff (closed : IsClosed K)
    (sub : Set.Subset K (spectralPoints S R))
    (tests : I -> Set (Classes.{u, v, w} S R -> NNReal)) (hc : forall i, IsClosed (tests i)) :
    (Exists fun f => And (K f) (forall i, tests i f)) <->
      forall s : Finset I, Exists fun f =>
        And (K f) (forall i, Membership.mem s i -> tests i f) := by
  constructor
  case mp =>
    intro h _
    exact Exists.intro h.choose (And.intro h.choose_spec.1 (fun i _ => h.choose_spec.2 i))
  case mpr =>
    intro h
    have k := isCompact_spectralPoints.of_isClosed_subset closed sub
    have hit := k.inter_iInter_nonempty tests hc (fun s =>
      Exists.intro (h s).choose (And.intro (h s).choose_spec.1
        (Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr ((h s).choose_spec.2 i)))))
    exact Exists.intro hit.choose (And.intro hit.choose_spec.1
      (Set.mem_iInter.mp hit.choose_spec.2))

/-- A uniform real floor for a nonempty family of continuous gains
    exists exactly when an optimal one is attained. Every higher
    target already fails on some finite subsystem of the gains. -/
theorem optimal_margin_iff [Nonempty I] (closed : IsClosed K)
    (sub : Set.Subset K (spectralPoints S R))
    (gain : I -> (Classes.{u, v, w} S R -> NNReal) -> Real)
    (cont : forall i, Continuous (gain i)) :
    (Exists fun m : Real => Exists fun f =>
      And (K f) (And (forall i, m <= gain i f)
        (forall t : Real, m < t -> Exists fun s : Finset I =>
          Not (Exists fun g => And (K g) (forall i, Membership.mem s i -> t <= gain i g))))) <->
      Exists fun b : Real => Exists fun f => And (K f) (forall i, b <= gain i f) := by
  constructor
  case mp =>
    intro h
    have e := h.choose_spec
    exact Exists.intro h.choose (Exists.intro e.choose (And.intro e.choose_spec.1
      e.choose_spec.2.1))
  case mpr =>
    intro h
    let b := h.choose
    have e := h.choose_spec
    have k := isCompact_spectralPoints.of_isClosed_subset closed sub
    let j := Classical.arbitrary I
    have upper := k.bddAbove_image (cont j).continuousOn
    let B := upper.choose
    have limit (f) (hf : K f) : gain j f <= B :=
      upper.choose_spec (Set.mem_image_of_mem _ hf)
    let H : Set (Prod (Classes.{u, v, w} S R -> NNReal) Real) :=
      fun p => forall i, p.2 <= gain i p.1
    have cl : IsClosed H :=
      closed_forall (fun i => isClosed_le continuous_snd ((cont i).comp continuous_fst))
    have kh := (k.prod (isCompact_Icc (a := b) (b := B))).inter_right cl
    have lo := (e.choose_spec.2 j).trans (limit _ e.choose_spec.1)
    have mx := kh.exists_isMaxOn (Exists.intro (e.choose, b) (And.intro
      (And.intro e.choose_spec.1 (And.intro le_rfl lo)) e.choose_spec.2))
        continuous_snd.continuousOn
    let p := mx.choose
    have hp := mx.choose_spec.1
    refine Exists.intro p.2 (Exists.intro p.1
      (And.intro hp.1.1 (And.intro hp.2 ?_)))
    intro t ht
    apply Classical.byContradiction
    intro hn
    have all := (spectral_closed_tests_iff closed sub
      (fun i f => t <= gain i f) (fun i => isClosed_le continuous_const (cont i))).mpr
        (fun s => Classical.byContradiction (fun bad => hn (Exists.intro s bad)))
    have low : b <= t := le_trans hp.1.2.1 ht.le
    have hi := (all.choose_spec.2 j).trans (limit _ all.choose_spec.1)
    have maximum := mx.choose_spec.2
    exact ht.not_ge (@maximum (all.choose, t) (And.intro
      (And.intro all.choose_spec.1 (And.intro low hi)) all.choose_spec.2))

/-- With finitely many gains and no further side conditions, the exact
    criterion for an optimal real margin is nontriviality of the sites
    and coefficients. The optimal margin need not be positive. -/
theorem finite_optimal_margin_iff [Nonempty I] [Finite I]
    (gain : I -> (Classes.{u, v, w} S R -> NNReal) -> Real)
    (cont : forall i, Continuous (gain i)) :
    (Exists fun m : Real => Exists fun f =>
      And (spectralPoints S R f) (And (forall i, m <= gain i f)
        (forall t : Real, m < t -> Exists fun s : Finset I =>
          Not (Exists fun g => And (spectralPoints S R g)
            (forall i, Membership.mem s i -> t <= gain i g))))) <->
      And (Nontrivial S) (Nontrivial R) := by
  rw [optimal_margin_iff isCompact_spectralPoints.isClosed (Set.Subset.refl _) gain cont,
    <- exists_point_iff_sites_and_scalars.{u, v, w}]
  constructor
  case mp =>
    intro h
    have e := h.choose_spec.choose_spec.1
    exact Exists.intro e.choose e.choose_spec.1
  case mpr =>
    intro h
    let f : Classes.{u, v, w} S R -> NNReal := h.choose
    have lo := (Set.finite_range (fun i => gain i f)).bddBelow
    exact Exists.intro lo.choose (Exists.intro f (And.intro
      (Exists.intro h.choose (And.intro h.choose_spec rfl))
      (fun i => lo.choose_spec (Set.mem_range_self i))))

/-- For a compact nonempty test space and separately continuous gains,
    positivity at each test for one common point is equivalent to the
    existence of a strictly positive attained optimal uniform margin. -/
theorem positive_optimal_margin_iff [Nonempty I] [TopologicalSpace I] [CompactSpace I]
    (closed : IsClosed K) (sub : Set.Subset K (spectralPoints S R))
    (gain : I -> (Classes.{u, v, w} S R -> NNReal) -> Real)
    (cont : forall i, Continuous (gain i))
    (tests : forall f, K f -> Continuous (fun i => gain i f)) :
    (Exists fun m : Real => And (0 < m) (Exists fun f =>
      And (K f) (And (forall i, m <= gain i f)
        (forall t : Real, m < t -> Exists fun s : Finset I =>
          Not (Exists fun g => And (K g) (forall i, Membership.mem s i -> t <= gain i g)))))) <->
      Exists fun g => And (K g) (forall i, 0 < gain i g) := by
  constructor
  case mp =>
    intro h
    have e := h.choose_spec.2
    exact Exists.intro e.choose (And.intro e.choose_spec.1
      (fun i => h.choose_spec.1.trans_le (e.choose_spec.2.1 i)))
  case mpr =>
    intro h
    let g := h.choose
    have best := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (tests _ h.choose_spec.1).continuousOn
    let b := gain best.choose g
    have low (i : I) : b <= gain i g := best.choose_spec.2 (Set.mem_univ i)
    have mx := (optimal_margin_iff closed sub gain cont).mpr (Exists.intro b
      (Exists.intro g (And.intro h.choose_spec.1 low)))
    refine Exists.intro mx.choose (And.intro ?_ mx.choose_spec)
    apply lt_of_lt_of_le (h.choose_spec.2 best.choose)
    apply le_of_not_gt
    intro bad
    have no := mx.choose_spec.choose_spec.2.2 b bad
    exact no.choose_spec (Exists.intro g (And.intro h.choose_spec.1 (fun i _ => low i)))

end TensorGeometry.Classes
