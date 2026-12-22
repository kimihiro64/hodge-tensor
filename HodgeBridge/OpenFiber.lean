/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import TopPush

/-!
# Closing a fiber over a Zariski open
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

variable (X : CycleBase) (A : Closeds X.left)

/-- The scheme on which the rational map is defined. -/
abbrev mapDomain : CycleBase := openScheme X A.compl

/-- Close just the selected set from the domain. The base locus is
not adjoined to the support. -/
def closeOnX (T : Closeds (mapDomain X A).left) : Closeds X.left :=
  Closeds.mk (closure (Set.image (openInclusion X A.compl).left
    (T : Set (mapDomain X A).left))) isClosed_closure

local macro "domainInclusion" : term =>
  return Lean.mkIdent (Lean.Name.str `AlgebraicGeometry.Scheme.Opens "\u03b9")

private theorem domain_immersion : IsOpenImmersion (openInclusion X A.compl).left := by
  change IsOpenImmersion (domainInclusion (show X.left.Opens from A.compl))
  infer_instance

private theorem specializes_from_domain [IsProjective X.hom]
    (T : Closeds (mapDomain X A).left) (z : X.left)
    (hz : Membership.mem (closeOnX X A T : Set X.left) z) :
    Exists fun u : (mapDomain X A).left =>
      Membership.mem (T : Set (mapDomain X A).left) u /\
      z <= (openInclusion X A.compl).left u := by
  let j := (openInclusion X A.compl).left
  have ji : IsOpenImmersion j := domain_immersion X A
  let := isNoetherian_of_isProjective X
  have inst : NoetherianSpace (mapDomain X A).left :=
    j.isOpenEmbedding.isInducing.noetherianSpace
  let P := fun (K : Closeds (mapDomain X A).left) (_ : Nat) =>
    forall w : X.left, Membership.mem (closeOnX X A K : Set X.left) w ->
      Exists fun u : (mapDomain X A).left =>
        Membership.mem (K : Set (mapDomain X A).left) u /\ w <= j u
  suffices all : P T 0 from all z hz
  refine support_induction (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) P
    ?_ ?_ ?_ T 0 (fun _ _ => trivial)
  next =>
    intro n w hw
    change Membership.mem (closure (Set.image j EmptyCollection.emptyCollection)) w at hw
    rw [Set.image_empty, closure_empty] at hw
    exact False.elim hw
  next =>
    intro K x n gen _ w hw
    refine Exists.intro x (And.intro gen.mem ?_)
    apply Scheme.le_iff_specializes.mpr
    apply specializes_iff_mem_closure.mpr
    suffices le : closure (Set.image j (K : Set (mapDomain X A).left)) <=
        closure ({j x} : Set X.left) from le hw
    apply closure_minimal _ isClosed_closure
    intro y hy
    refine Exists.elim hy fun a ha => ?_
    rw [<- ha.2]
    have spec : Specializes x a :=
      specializes_iff_mem_closure.mpr (by rw [gen.def]; exact ha.1)
    exact specializes_iff_mem_closure.mp (spec.map j.continuous)
  next =>
    intro K L n hK hL _ w hw
    change Membership.mem (closure (Set.image j (Union.union
      (K : Set (mapDomain X A).left) (L : Set (mapDomain X A).left)))) w at hw
    rw [Set.image_union, closure_union] at hw
    rcases hw with a | b
    next =>
      refine Exists.elim (hK w a) fun u h => Exists.intro u
        (And.intro (Or.inl h.1) h.2)
    next =>
      refine Exists.elim (hL w b) fun u h => Exists.intro u
        (And.intro (Or.inr h.1) h.2)

private theorem open_depth (u : (mapDomain X A).left) :
    Order.coheight u <= Order.coheight ((openInclusion X A.compl).left u) := by
  let j := (openInclusion X A.compl).left
  have ji : IsOpenImmersion j := domain_immersion X A
  have mono : StrictMono j := by
    intro a b lt
    apply lt_of_le_not_ge
    next =>
      exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp lt.le).map j.continuous)
    next =>
      intro back
      exact lt.not_ge (Scheme.le_iff_specializes.mpr
        (j.isOpenEmbedding.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp back)))
  exact Order.coheight_le_coheight_apply_of_strictMono j mono u

variable [IsProjective X.hom] (T : Closeds (mapDomain X A).left) (p : Nat)

/-- Passing to the closure in X preserves the proven lower bound. -/
theorem close_depth (depth : codimAtLeast (mapDomain X A) p T) :
    codimAtLeast X p (closeOnX X A T) := by
  intro z hz
  refine Exists.elim (specializes_from_domain X A T z hz) fun u hu => ?_
  exact ((depth u hu.1).trans (open_depth X A u)).trans (Order.coheight_anti hu.2)

/-- A point of exact codimension p in the closure already belongs to
the original set on the open. In particular it cannot come from the base. -/
theorem exact_in_domain (depth : codimAtLeast (mapDomain X A) p T) (z : X.left)
    (hz : Membership.mem (closeOnX X A T : Set X.left) z) (eq : Order.coheight z = p) :
    Exists fun u : (mapDomain X A).left =>
      Membership.mem (T : Set (mapDomain X A).left) u /\
      (openInclusion X A.compl).left u = z := by
  refine Exists.elim (specializes_from_domain X A T z hz) fun u hu =>
    Exists.intro u (And.intro hu.1 ?_)
  by_contra ne
  have bound := ((depth u hu.1).trans (open_depth X A u))
  have strict := lt_of_le_not_ge hu.2 (fun back =>
    ne ((Scheme.le_iff_specializes.mp hu.2).antisymm (Scheme.le_iff_specializes.mp back)).eq)
  have plus := (Order.coheight_add_one_le strict).trans eq.le
  exact (not_le_of_gt (show (p : ENat) < (p : ENat) + 1 by
    rw [<- Nat.cast_succ]
    exact_mod_cast Nat.lt_succ_self p)) ((add_le_add_left bound 1).trans plus)

end
end LegendreTensor.Hodge
