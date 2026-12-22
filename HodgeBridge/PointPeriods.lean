/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import ConstrainedOverlap
import FiniteOverlapPeriods
import PointChains

/-!
# Preserve a specified period down to signed integral point data
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace LegendreTensor.Hodge
noncomputable section

open scoped Classical

section
variable {Y : TopCat.{0}}

def balancedAt : (n : Nat) -> (R : Opens Y) -> Submodule Rat (OpenGroup n R) -> Prop
  | 0, R, K => forall x, Membership.mem K x -> totalH ((Opens.toTopCat Y).obj R) x = 0
  | _+1, _, _ => True

theorem inherited_balance (n : Nat) {R T W : Opens Y} (h : Max.max T W <= R)
    (K : Submodule Rat (OpenGroup (n+1) R)) :
    balancedAt n (Min.min T W) (inheritedSpace n h K) := by
  cases n with
  | succ _ => trivial
  | zero =>
    intro y hy
    let j := (Opens.toTopCat Y).map
      (homOfLE (show Min.min T W <= T from inf_le_left))
    have eq : homologyMap Rat 0 j y = 0 := (killed_both 0 h K y hy).1
    exact (total_natural _ j y).symm.trans
      ((congrArg (totalH ((Opens.toTopCat Y).obj T)) eq).trans (map_zero _))

/-- A compatible chain of boundary classes with an exact reading at
every degree. The child has to come from the parent that is recorded
here, even when the connecting map has a kernel. -/
def descent : (n : Nat) -> (R : Opens Y) -> Submodule Rat (OpenGroup n R) ->
    Module.Dual Rat (OpenGroup n R) -> OpenGroup n R -> Prop
  | 0, R, _, F, x => balancedPoints ((Opens.toTopCat Y).obj R) x F
  | n+1, R, K, F, x => Exists fun T : Opens Y => ContractibleSpace T /\
      Exists fun W : Opens Y => Exists fun h : Max.max T W <= R =>
        silentBefore n h K F /\
        Exists fun G => exactTransfer n h K F G /\
        Exists fun u : compatibleLifts n h K =>
          toParent n h K u = x /\ G (toOverlap n h K u) = 1 /\
          descent n (Min.min T W) (inheritedSpace n h K) G (toOverlap n h K u)

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1600000 in
theorem descend_space (basis : hasPatchBasis Y) (n : Nat) (R : Opens Y)
    (K : Submodule Rat (OpenGroup n R)) (F : Module.Dual Rat (OpenGroup n R))
    (bal : balancedAt n R K)
    (unit : Exists fun x => Membership.mem K x /\ F x = 1) :
    Exists fun x => Membership.mem K x /\ F x = 1 /\ descent n R K F x := by
  induction n generalizing R with
  | zero =>
    refine Exists.elim unit fun x hx => Exists.intro x (And.intro hx.1 (And.intro hx.2 ?_))
    exact balanced_points _ x F (bal x hx.1) hx.2
  | succ n ih =>
    refine Exists.elim (find_step n K F basis unit) fun T ht =>
      Exists.elim ht.2 fun W hw => Exists.elim hw fun h step => ?_
    have ct : ContractibleSpace T := ht.1
    refine Exists.elim (transfer_exists n h K F step.1) fun G eq => ?_
    refine Exists.elim step.2 fun u hu => ?_
    have hit : Exists fun y => Membership.mem (inheritedSpace n h K) y /\ G y = 1 :=
      Exists.intro (toOverlap n h K u) (And.intro (Exists.intro u rfl) ((eq u).trans hu))
    refine Exists.elim (ih _ _ G (inherited_balance n h K) hit) fun y hy => ?_
    refine Exists.elim hy.1 fun w hw => ?_
    subst y
    refine Exists.intro (toParent n h K w) (And.intro (parent_mem n h K w)
      (And.intro ((eq w).symm.trans hy.2.1) ?_))
    exact Exists.intro T (And.intro ct (Exists.intro W (Exists.intro h
      (And.intro step.1 (Exists.intro G (And.intro eq (Exists.intro w
        (And.intro rfl hy.2))))))))

/-- Restrict to the line of the given input. A unit reading on this
line uniquely specifies the vector, so the recursion cannot switch
to a different vector with the same period. -/
theorem descend_specified (basis : hasPatchBasis Y) (n : Nat) (pos : 0 < n)
    (R : Opens Y) (F : Module.Dual Rat (OpenGroup n R)) (x : OpenGroup n R)
    (one : F x = 1) : descent n R (Submodule.span Rat {x}) F x := by
  let K := Submodule.span Rat ({x} : Set (OpenGroup n R))
  have bal : balancedAt n R K := by
    cases n with
    | zero => exact False.elim (lt_irrefl 0 pos)
    | succ _ => trivial
  have mem : Membership.mem K x := Submodule.subset_span (Set.mem_singleton x)
  refine Exists.elim (descend_space basis n R K F bal (Exists.intro x (And.intro mem one)))
    fun y hy => ?_
  refine Exists.elim (Submodule.mem_span_singleton.mp hy.1) fun r hr => ?_
  have eq : r = 1 := by
    have ev := (congrArg F hr).trans hy.2.1
    rwa [map_smul, one, smul_eq_mul, mul_one] at ev
  rw [eq, one_smul] at hr
  have tail := hy.2.2
  rw [<- hr] at tail
  exact tail

end

variable (X : CycleBase) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (p : Nat) (A : Closeds X.left) (z : X.left)
  (c : RelativeCohomology Rat (stratumPair X A z) (2*p))

/-- A common unit period and the original minimal cover together
with a compatible descent of each last overlap to points. -/
def pointWitness (hp : 0 < p) (v : AmbientClass X (2*p)) (x : PeriodDomain X p) : Prop :=
  rationalPeriod X p v x = 1 /\
  Exists fun u : PatchCycles X p A => patchPush X p A u = x /\
  Exists fun s : Finset (Label X p A z c) => 2 <= s.card /\
    (forall t : Finset (Label X p A z c), t.card < s.card ->
      forall d, onOpen X p A v (openHomologyMap (2*p)
        (patches_le (away_le X A z) (piece_le X p A z c) t) d) = 0) /\
    forall i, Membership.mem s i ->
      let W := addPatches (away X A z) (piece X p A z c) (s.erase i)
      let T := piece X p A z c i
      let hw := patches_le (away_le X A z) (piece_le X p A z c) (s.erase i)
      let ht := piece_le X p A z c i
      let j := openHomologyMap (2*p) (sup_le ht hw)
      let G := (onOpen X p A v).comp j
      let k := openHomologyMap (2*p-1) (show Min.min T W <= W from inf_le_right)
      Exists fun b => overlapReading p hp W T G b /\
        Not (Exists fun g : Module.Dual Rat (OpenGroup (2*p-1) W) => forall a, b a = g (k a)) /\
        Exists fun a => Exists fun d => matched p hp W T a d /\
          k a = 0 /\ b a = 1 /\ j d = u /\
          descent (2*p-1) (Min.min T W) (Submodule.span Rat {a}) b a

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem point_witness_iff (hp : 0 < p) (v : AmbientClass X (2*p)) (x : PeriodDomain X p) :
    pointWitness X p A z c hp v x <-> finiteWitness X p A z c hp v x := by
  constructor
  next =>
    intro w
    refine Exists.elim w.2 fun u hu => Exists.elim hu.2 fun s hs => ?_
    refine And.intro w.1 (Exists.intro u (And.intro hu.1
      (Exists.intro s (And.intro hs.1 (And.intro hs.2.1 ?_)))))
    intro i hi W T hw ht j G k
    refine Exists.elim (hs.2.2 i hi) fun b hb => Exists.elim hb.2.2 fun a ha =>
      Exists.elim ha fun d hd => ?_
    exact Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (Exists.intro a (Exists.intro d
      (And.intro hd.1 (And.intro hd.2.1 (And.intro hd.2.2.1 hd.2.2.2.1)))))))
  next =>
    intro w
    refine Exists.elim w.2 fun u hu => Exists.elim hu.2 fun s hs => ?_
    refine And.intro w.1 (Exists.intro u (And.intro hu.1
      (Exists.intro s (And.intro hs.1 (And.intro hs.2.1 ?_)))))
    intro i hi W T hw ht j G k
    refine Exists.elim (hs.2.2 i hi) fun b hb => Exists.elim hb.2.2 fun a ha =>
      Exists.elim ha fun d hd => ?_
    have basis : hasPatchBasis (TopCat.of (ComplexPoint X)) :=
      fun y O hy => exists_contractibleOpen_le X y O hy
    have chain := descend_specified basis (2*p-1) (by omega) (Min.min T W) b a hd.2.2.1
    exact Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (Exists.intro a (Exists.intro d
      (And.intro hd.1 (And.intro hd.2.1 (And.intro hd.2.2.1 (And.intro hd.2.2.2 chain))))))))

theorem failed_gluing_points (hp : 0 < p) (v : hodgeClasses Rat X p)
    (k : Nat) (lt : k < p) (clean : cleanComponent X p k v.val A z)
    (read : stratumReading X p v.val A z c)
    (fail : Not (gluesAfter X p k hp A z c)) :
    Exists fun D => codimAtLeast X (k+1) D /\
      let B := Max.max A D
      let d := relativeCohomologyMap Rat (2*p)
        (stratumMap X (show A <= B from le_sup_left) z) c
      cleanComponent X p k v.val B z /\ stratumReading X p v.val B z d /\
        (Exists fun x => pointWitness X p B z d hp v.val x) /\
        forall x, pointWitness X p B z d hp v.val x -> stratumPrices X p v x := by
  refine Exists.elim (failed_gluing_price X p A z c hp v k lt clean read fail)
    fun D hd => Exists.intro D (And.intro hd.1 ?_)
  intro B d
  refine And.intro hd.2.1 (And.intro hd.2.2.1 (And.intro ?_ ?_))
  next =>
    refine Exists.elim hd.2.2.2.1 fun x hx => Exists.intro x ?_
    exact (point_witness_iff X p B z d hp v.val x).mpr hx
  next =>
    intro x hx
    exact hd.2.2.2.2 x ((point_witness_iff X p B z d hp v.val x).mp hx)

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1600000 in
/-- For the two actual filtered representatives it suffices to save
one rank unit on some shared period with a compatible descent to
points in every last-patch order. -/
theorem hodge_iff_point_descent :
    HodgeConjecture <->
      forall (Y : CycleBase) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        (q : Nat) (hq : 0 < q) (v : AmbientClass Y (2*q)) (s t : FilteredSource Y q),
        filteredToDeRhamCohomology Y q (2*q : Nat) s =
          fieldToDeRhamCohomologyLinear Rat Y (2*q) v ->
        filteredToDeRhamCohomology Y q (2*q : Nat) t =
          deRhamConj Y (2*q : Nat) (fieldToDeRhamCohomologyLinear Rat Y (2*q) v) ->
        forall r, r < q -> forall A z, cleanComponent Y q r v A z ->
        forall c, stratumReading Y q v A z c ->
          (Exists fun x => pointWitness Y q A z c hq v x) ->
            Exists fun x => pointWitness Y q A z c hq v x /\ patchSaving Y q x := by
  constructor
  next =>
    intro h Y _ _ _ q _ v s t hs ht _ _ A z _ c _ witness
    have alg : Membership.mem (algebraicCycleClassSpan Y q) v :=
      h Y q (And.intro (Exists.intro s hs) (Exists.intro t ht))
    refine Exists.elim witness fun x hx => Exists.intro x (And.intro hx ?_)
    apply (patchSaving_iff Y q x).mpr
    intro lift
    exact one_ne_zero (hx.1.symm.trans ((algebraic_iff_lift_tests Y q v).mp alg x lift))
  next =>
    intro save
    apply hodge_iff_neighborhood_gluing.mpr
    intro Y _ _ _ q hq v s t hs ht r lt A z clean c read _
    let w : hodgeClasses Rat Y q :=
      Subtype.mk v (And.intro (Exists.intro s hs) (Exists.intro t ht))
    by_contra fail
    refine Exists.elim (failed_gluing_points Y q A z c hq w r lt clean read fail) fun D hd => ?_
    have hit := save Y q hq v s t hs ht r lt (Max.max A D) z hd.2.1 _
      hd.2.2.1 hd.2.2.2.1
    refine Exists.elim hit fun x hx => ?_
    exact (hd.2.2.2.2 x hx.1).2.2.1 hx.2

end
end LegendreTensor.Hodge
