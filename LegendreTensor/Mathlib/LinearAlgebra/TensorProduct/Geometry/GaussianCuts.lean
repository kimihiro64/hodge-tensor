/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutMaximum
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianChart
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ThresholdCuts

/-!
# Gaussian integration of logarithmic cut ranks

For a finite placement in a real Euclidean space, project onto a standard
Gaussian and integrate over real thresholds. The resulting price is a
finite cut sum, with separating masses exactly the Gaussian widths of
the reader sets. This implements the integral in Section 2 of Arithmetic
tensor geometry (December 11, 2026), using natural logarithms.
-/

set_option autoImplicit false

noncomputable section

namespace TensorGeometry

namespace WeightedCut

open MeasureTheory ProbabilityTheory ProjectionOverlap

universe u v z

variable {S : Type*} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] [MeasurableSpace E] [BorelSpace E]

variable (x : S -> E)

private theorem upper_integrable (I : Finset S) (hi : I.Nonempty) :
    Integrable (fun g => I.sup' hi (fun s => inner Real g (x s))) (stdGaussian E) := by
  classical
  let L := fun g : E => (innerSL Real g).toLinearMap
  have fin := (segment_moments (stdGaussian E) L Classes.gaussian_segment).1
  have a := peak_integrable (stdGaussian E) L fin (I.image x)
  simp only [peak, dite_eq_left (hi.image x), Finset.sup'_image] at a
  exact a

omit [FiniteDimensional Real E] [MeasurableSpace E] [BorelSpace E] in
private theorem lower_reflect (I : Finset S) (hi : I.Nonempty) (g : E) :
    I.inf' hi (fun s => inner Real g (x s)) =
      -(I.sup' hi (fun s => inner Real (-g) (x s))) := by
  simp only [inner_neg_left]
  let f := fun s => inner Real g (x s)
  have lo := Finset.exists_mem_eq_inf' hi f
  have up := Finset.exists_mem_eq_sup' hi (fun s => -f s)
  change I.inf' hi f = -(I.sup' hi (fun s => -f s))
  apply le_antisymm
  next =>
    rw [up.choose_spec.2, neg_neg]
    exact Finset.inf'_le f up.choose_spec.1
  next =>
    rw [lo.choose_spec.2]
    exact neg_le.mpr (Finset.le_sup' (fun s => -f s) lo.choose_spec.1)

private theorem lower_integrable (I : Finset S) (hi : I.Nonempty) :
    Integrable (fun g => I.inf' hi (fun s => inner Real g (x s))) (stdGaussian E) := by
  classical
  let L := fun g : E => (innerSL Real g).toLinearMap
  have fin := (segment_moments (stdGaussian E) L Classes.gaussian_segment).1
  have a := peak_integrable (stdGaussian E) (fun g => -L g) (fun v => (fin v).neg) (I.image x)
  simp only [peak, dite_eq_left (hi.image x), Finset.sup'_image] at a
  simp only [lower_reflect, inner_neg_left]
  exact a.neg

/-- The Gaussian width of a nonempty set of readers, in site coordinates.
Equal positions need not be identified in advance. -/
def gaussianWidth (I : Finset S) (hi : I.Nonempty) : Real :=
  Real.sqrt (2 * Real.pi) * integral (stdGaussian E)
    (fun g => I.sup' hi (fun s => inner Real g (x s)))

/-- Reflection converts the expected projected range into the normalized
expected maximum, including singleton and coincident configurations. -/
theorem gaussian_range (I : Finset S) (hi : I.Nonempty) :
    Real.sqrt (2 * Real.pi) / 2 * integral (stdGaussian E) (fun g =>
      I.sup' hi (fun s => inner Real g (x s)) - I.inf' hi (fun s => inner Real g (x s))) =
      gaussianWidth x I hi := by
  let e := LinearIsometryEquiv.neg Real (E := E)
  let high := fun g => I.sup' hi (fun s => inner Real g (x s))
  have embed : MeasurableEmbedding e := (MeasurableEquiv.neg E).measurableEmbedding
  have eq : integral ((stdGaussian E).map e) high =
      integral (stdGaussian E) (fun g => high (-g)) := embed.integral_map high
  rw [stdGaussian_map e] at eq
  rw [integral_sub (upper_integrable x I hi) (lower_integrable x I hi)]
  simp only [lower_reflect, integral_neg]
  change _ / 2 * (integral (stdGaussian E) high -
    -integral (stdGaussian E) (fun g => high (-g))) = _ * integral (stdGaussian E) high
  rw [<- eq]
  ring

variable [Fintype S] [DecidableEq S]

/-- Length of a cell in the projection specified by g. -/
def projected (g : E) (P : Cut S) : Real :=
  length (fun s => inner Real g (x s)) P

/-- The contribution of one fixed cut is integrable over directions. -/
theorem projected_integrable (P : Cut S) :
    Integrable (fun g => projected x g P) (stdGaussian E) := by
  exact ((lower_integrable x _ P.property.2).sub (upper_integrable x _ P.property.1)).sup
    (integrable_const 0)

/-- The normalized Gaussian average of a threshold cell's length. -/
def gaussianWeight (P : Cut S) : Real :=
  Real.sqrt (2 * Real.pi) / 2 * integral (stdGaussian E) (fun g => projected x g P)

omit [BorelSpace E] in
/-- Gaussian averaging preserves nonnegativity of the cut lengths. -/
theorem gaussianWeight_nonneg (P : Cut S) : 0 <= gaussianWeight x P :=
  mul_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_two)
    (integral_nonneg (fun _ => length_nonneg _ P))

open Classical in
private theorem average (f : Cut S -> Real) :
    let h := fun g => Finset.univ.sum (fun P => projected x g P * f P)
    And (Integrable h (stdGaussian E))
      (Real.sqrt (2 * Real.pi) / 2 * integral (stdGaussian E) h =
        Finset.univ.sum fun P => gaussianWeight x P * f P) := by
  classical
  have good (P : Cut S) (_ : Membership.mem Finset.univ P) :
      Integrable (fun g => projected x g P * f P) (stdGaussian E) :=
    (projected_integrable x P).mul_const (f P)
  refine And.intro (integrable_finsetSum _ good) ?_
  rw [integral_finsetSum _ good, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_mul_const, gaussianWeight, mul_assoc]

open Classical in
/-- The separating weight of any nonempty reader set is its Gaussian
width. This is a statement about actual cuts, independent of any spectrum. -/
theorem gaussian_mass (I : Finset S) (hi : I.Nonempty) :
    mass side (gaussianWeight x) (fun s => Membership.mem I s) = gaussianWidth x I hi := by
  classical
  let f := fun P => if Separates (side P) (fun s => Membership.mem I s) then
    (1 : Real) else 0
  have pair (w : Cut S -> Real) : (Finset.univ.sum fun P => w P * f P) =
      mass side w (fun s => Membership.mem I s) := by
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases h : Separates (side P) (fun s => Membership.mem I s) <;> simp [f, h]
  have eq := (average x f).2
  rw [pair] at eq
  rw [<- eq, <- gaussian_range x I hi]
  have cut (g : E) := (pair (projected x g)).trans
    (length_mass (fun s => inner Real g (x s)) I hi)
  rw [funext cut]

open Classical in
/-- The total cut weight is the width of the ambient placement. -/
theorem gaussian_total [Nonempty S] :
    Finset.univ.sum (gaussianWeight x) = gaussianWidth x Finset.univ Finset.univ_nonempty :=
  (full_mass _).symm.trans (gaussian_mass x _ Finset.univ_nonempty)

variable {X : S -> Type*} [forall s, Fintype (X s)]

/-- The iterated integral, with the Gaussian normalization of the source.
Divide by log 2 to convert to bits. -/
def gaussianPrice (A : Tensor Real X) : Real :=
  Real.sqrt (2 * Real.pi) / 2 * integral (stdGaussian E) (fun g =>
    integral volume (thresholdLog (fun s => inner Real g (x s)) A))

omit [DecidableEq S] in
private theorem linear_price {T : Type*} [Fintype T] (c : T -> S -> Prop)
    (A : Tensor Real X) :
    Exists fun f : T -> Real => forall w,
      price c w A = Finset.univ.sum fun t => w t * f t := by
  classical
  exact Exists.intro (fun t => Real.log (flatten (c t) A).rank) (fun _ => rfl)

open Classical in
/-- Both integrals exist and the iterated price is a single finite cut
price. No interchange of an unverified double integral is needed. -/
theorem gaussian_price (A : Tensor Real X) :
    And (Integrable (fun g =>
      integral volume (thresholdLog (fun s => inner Real g (x s)) A)) (stdGaussian E))
      (gaussianPrice x A = price side (gaussianWeight x) A) := by
  classical
  have ex := linear_price side A
  let f := ex.choose
  have eq (g : E) : integral volume (thresholdLog (fun s => inner Real g (x s)) A) =
      Finset.univ.sum fun P => projected x g P * f P :=
    (threshold_integral _ A).2.trans (ex.choose_spec (projected x g))
  rw [gaussianPrice, funext eq, ex.choose_spec]
  exact average x f

open SharedCut

variable {W : Type*} [Fintype W] {J : W -> Type*}
    [forall j, Fintype (J j)] [forall j, Nonempty (J j)]
    (I : W -> Finset S) (hi : forall j, (I j).Nonempty)

/-- Reader predicates for the family of finite sets. -/
def readers {W S : Type*} (I : W -> Finset S) (j : W) (s : S) : Prop :=
  Membership.mem (I j) s

open Classical in
/-- Each shared label pays its own Gaussian width times the log of
its alphabet size in the iterated integral of log rank. -/
theorem gaussian_product :
    gaussianPrice x (activeProduct (readers I) J) =
      Finset.univ.sum fun j => gaussianWidth x (I j) (hi j) * Real.log (Fintype.card (J j)) := by
  classical
  rw [(gaussian_price _ _).2, product_price side (gaussianWeight x) (readers I) hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun d => d * Real.log (Fintype.card (J j))) (gaussian_mass x _ (hi j))

open Classical in
/-- After both integrations, the uniform log loss is charged once
against the width of the entire placement. The denominator, divisibility
and norm conditions are imposed before flattening. -/
theorem gaussian_robust [Nonempty S] (Z G : Tensor Real (Active (readers I) J))
    {base b q : Nat} {e : Real} (hp : 2 <= base) (hq : 1 <= q)
    (den : forall a, Exists fun k : Int => (base : Real)^b * Z a = k)
    (high : forall a, Exists fun k : Int => G a = (base : Real)^q * k)
    (he : 0 <= e) (hlt : e < 1)
    (err : (Finset.univ.sum fun a => (activeProduct (readers I) J a - (Z a + G a))^2) <=
      e^2 * (Finset.univ.sum fun a => (activeProduct (readers I) J a)^2)) :
    (Finset.univ.sum fun j => gaussianWidth x (I j) (hi j) * Real.log (Fintype.card (J j))) -
      gaussianPrice x Z <= gaussianWidth x Finset.univ Finset.univ_nonempty *
        (Real.log ((b + (q : Real)) * Real.log base) -
          Real.log ((q * Real.log base - Real.log 2) * (1-e^2) +
            Real.log 2 - Real.log (1+e))) := by
  classical
  rw [<- gaussian_product x I hi, (gaussian_price x Z).2, (gaussian_price x _).2,
    product_price side (gaussianWeight x) (readers I) hi, <- gaussian_total x]
  refine robust_price _ _ (readers I) (gaussianWeight_nonneg x) hi Z G hp hq den high he hlt ?_
  let D := (s : S) -> Active (readers I) J s
  have changeIndex (s t : Fintype D) :
      ((@Finset.univ D s).sum fun a => (activeProduct (readers I) J a - (Z a + G a))^2) <=
      e^2 * ((@Finset.univ D s).sum fun a => (activeProduct (readers I) J a)^2) ->
      ((@Finset.univ D t).sum fun a => (activeProduct (readers I) J a - (Z a + G a))^2) <=
      e^2 * ((@Finset.univ D t).sum fun a => (activeProduct (readers I) J a)^2) := by
    rw [Subsingleton.elim t s]
    exact id
  exact changeIndex _ _ err

open Classes in
/-- If a compatible spectral system exists, each reader's separating
mass agrees with its price per bit on any convex isometric chart.
The conclusion only identifies the value on this single label. -/
theorem reader_gaussian_mass [DecidableEq E]
    {Z : Type u} [MetricSpace Z] [DecidableEq Z] {F : Type z} [Field F]
    (L : Type v) [Fintype L] [Nonempty L] {a : Subtype (@IsSiteSet Z) -> Real}
    {P : forall s : Subtype (@IsSiteSet Z), RingHom (Classes.{u, max v u, z} s.val F) NNReal}
    (H : IsSpectralSystem a P)
    (g : E -> Z) {V : Set E} (hd : Convex Real V)
    (iso : forall b, V b -> forall d, V d -> dist (g b) (g d) = dist b d)
    (B : Finset S) (hb : B.Nonempty) (sub : Set.Subset (B.image x : Set E) V) :
    readerCost a P L ((B.image x).image g) =
      mass side (gaussianWeight x) (fun s => Membership.mem B s) *
        (Real.log (Fintype.card L) / Real.log 2) := by
  rw [H.reader_gaussian_alphabet L g hd iso (hb.image x) sub, gaussian_mass x B hb]
  simp only [gaussianWidth, Finset.sup'_image]
  rfl

open Classical in
/-- The mass of cuts separating two sites is their Euclidean distance,
also when the positions coincide. -/
theorem pair_mass (a b : S) :
    mass side (gaussianWeight x) (fun s => Membership.mem ({a, b} : Finset S) s) =
      dist (x a) (x b) := by
  classical
  have pair : ({a, b} : Finset S).Nonempty := Finset.insert_nonempty _ _
  rw [gaussian_mass x _ pair, <- gaussian_range, dist_eq_norm, norm_sub_rev]
  have step (g : E) :
      ({a, b} : Finset S).sup' pair (fun s => inner Real g (x s)) -
        ({a, b} : Finset S).inf' pair (fun s => inner Real g (x s)) =
      abs (inner Real g (x b - x a)) := by
    rw [Finset.sup'_insert (Finset.singleton_nonempty b),
      Finset.inf'_insert (Finset.singleton_nonempty b), Finset.sup'_singleton,
      Finset.inf'_singleton, sup_sub_inf_eq_abs_sub, inner_sub_right]
  simp only [step]
  have m := (segment_moments (stdGaussian E) (fun g => (innerSL Real g).toLinearMap)
    Classes.gaussian_segment).2 (x b - x a)
  change Real.sqrt (2 * Real.pi) *
    integral (stdGaussian E) (fun g => abs (inner Real g (x b - x a))) = _ at m
  linarith

open Classical in
/-- Positive-weight cuts distinguish exactly the distinct positions. -/
theorem positions_iff (a b : S) :
    x a = x b <-> forall P, 0 < gaussianWeight x P -> (side P a <-> side P b) := by
  classical
  let I := fun s => Membership.mem ({a, b} : Finset S) s
  have split (P : Cut S) : Separates (side P) I <-> Not (side P a <-> side P b) := by
    simp only [Separates, I, Finset.mem_insert, Finset.mem_singleton, and_or_left,
      exists_or, exists_eq_right]
    tauto
  have nn (P : Cut S) (_ : Membership.mem Finset.univ P) :
      0 <= if Separates (side P) I then gaussianWeight x P else 0 := by
    split
    next => exact gaussianWeight_nonneg x P
    next => exact le_rfl
  rw [<- dist_eq_zero, <- pair_mass, mass, Finset.sum_eq_zero_iff_of_nonneg nn]
  constructor
  next =>
    intro h P hp
    by_contra bad
    have zero := h P (Finset.mem_univ _)
    rw [ite_eq_left ((split P).mpr bad)] at zero
    exact hp.ne' zero
  next =>
    intro h P _
    rcases eq_or_lt_of_le (gaussianWeight_nonneg x P) with z | pos
    next => simp [<- z]
    next => exact ite_eq_right (fun bad => (split P).mp bad (h P pos))

/-- An indexed placement has at most two distinct positions, even
when several sites occupy a single position. -/
def TwoPositions {S E : Type*} (x : S -> E) : Prop :=
  forall a b d, Or (x a = x b) (Or (x a = x d) (x b = x d))

open Classical in
private theorem from_alignment (h : Aligned side (gaussianWeight x)) : TwoPositions x := by
  classical
  intro a b d
  by_cases he : x a = x b
  case pos => exact Or.inl he
  rw [positions_iff x a b] at he
  push Not at he
  let P := he.choose
  have hp : 0 < gaussianWeight x P := he.choose_spec.1
  have neq : Not (side P a <-> side P b) := by
    have bad := he.choose_spec.2
    unfold P
    tauto
  have same (s t : S) (hs : side P s <-> side P t) : x s = x t := by
    rw [positions_iff x s t]
    intro Q hq
    rcases h P Q hp hq with eq | opp
    next =>
      rw [<- eq]
      exact hs
    next =>
      have ps := opp s
      have pt := opp t
      tauto
  have e : Or (side P a <-> side P d) (side P b <-> side P d) := by tauto
  exact Or.inr (e.imp (same _ _) (same _ _))

open Classical in
private theorem to_alignment (h : TwoPositions x) : Aligned side (gaussianWeight x) := by
  classical
  intro P Q hp hq
  by_contra ne
  have ex := witness (proper_side P).1 (proper_side P).2 ne
  let A := ex.choose
  have l : Exists fun s => And (side P s) (A s) := ex.choose_spec.1.1
  have r : Exists fun s => And (Not (side P s)) (A s) := ex.choose_spec.1.2
  let a := l.choose
  let b := r.choose
  have sep : Not (Separates (side Q) A) := ex.choose_spec.2
  have eq : side Q a <-> side Q b := by
    constructor
    next =>
      intro ha
      by_contra hb
      exact sep (And.intro (Exists.intro a (And.intro ha l.choose_spec.2))
        (Exists.intro b (And.intro hb r.choose_spec.2)))
    next =>
      intro hb
      by_contra ha
      exact sep (And.intro (Exists.intro b (And.intro hb r.choose_spec.2))
        (Exists.intro a (And.intro ha l.choose_spec.2)))
  have diff : Not (x a = x b) :=
    fun e => r.choose_spec.1 (((positions_iff x a b).mp e P hp).mp l.choose_spec.1)
  have all (d : S) : side Q a <-> side Q d := by
    rcases (h a b d).resolve_left diff with e | e
    next => exact (positions_iff x a d).mp e Q hq
    next => exact eq.trans ((positions_iff x b d).mp e Q hq)
  let y := Classical.choice (proper_side Q).1
  let z := Classical.choice (proper_side Q).2
  exact z.property ((all z.val).mp ((all y.val).mpr y.property))

/-- A uniform maximum law for the Gaussian integral on all real tensors
is possible exactly for at most two occupied positions. In that case the
least additive constant is the full Gaussian width times log two. -/
theorem gaussian_maximum_iff [Nonempty S] (K : Real) :
    (forall {U V : S -> Type} [forall s, Fintype (U s)] [forall s, Fintype (V s)]
      (A : Tensor Real U) (B : Tensor Real V),
      gaussianPrice x (direct A B) <= max (gaussianPrice x A) (gaussianPrice x B) + K) <->
    And (TwoPositions x) (gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log 2 <= K) := by
  classical
  have eq : Aligned side (gaussianWeight x) <-> TwoPositions x :=
    Iff.intro (from_alignment x) (to_alignment x)
  rw [<- eq, <- gaussian_total, <- maximum_iff proper_side (gaussianWeight_nonneg x)]
  constructor
  next =>
    intro h U V a b A B
    rw [<- (gaussian_price x (direct A B)).2, <- (gaussian_price x A).2, <- (gaussian_price x B).2]
    exact h A B
  next =>
    intro h U V a b A B
    rw [(gaussian_price x (direct A B)).2, (gaussian_price x A).2, (gaussian_price x B).2]
    exact h A B

/-- The two endpoint readers of an edge. -/
def endpoints {S : Type*} [DecidableEq S] (a b s : S) : Prop :=
  Membership.mem ({a, b} : Finset S) s

open Classical in
/-- A single d-symbol edge costs its Euclidean length times log d. -/
theorem edge_price (a b : S) {d : Nat} (hd : 0 < d) :
    gaussianPrice x (label (endpoints a b) d) = dist (x a) (x b) * Real.log d := by
  have h : Exists (endpoints a b) := Exists.intro a (by simp [endpoints])
  rw [(gaussian_price _ _).2, label_price _ _ h hd, <- pair_mass]
  rfl

open Classical in
/-- Exact direct-sum price of two edges sharing one endpoint. A cut
separating the outer endpoints sees rank d+1. Otherwise the rank is
either two or twice d. Extra sites contribute through the total width. -/
theorem two_edge_price [Nonempty S] (a b c : S) {d : Nat} (hd : 0 < d) :
    gaussianPrice x (direct (label (endpoints a b) d) (label (endpoints b c) d)) =
      gaussianWidth x Finset.univ Finset.univ_nonempty * Real.log 2 +
      (dist (x a) (x b) + dist (x b) (x c)) * (Real.log d / 2) +
      dist (x a) (x c) * (Real.log (d + (1 : Real)) - Real.log 2 - Real.log d / 2) := by
  classical
  have h (i j : S) : Exists (endpoints i j) := Exists.intro i (by simp [endpoints])
  have e (i j : S) : dist (x i) (x j) = mass side (gaussianWeight x) (endpoints i j) :=
    (pair_mass x i j).symm
  rw [(gaussian_price _ _).2, direct_price _ _ proper_side, <- gaussian_total,
    e a b, e b c, e a c]
  simp only [mass, Finset.sum_mul, <- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [label_rank (h a b) hd, label_rank (h b c) hd]
  have split (i j : S) : Separates (side P) (endpoints i j) <->
      Not (side P i <-> side P j) := by
    simp only [Separates, endpoints, Finset.mem_insert, Finset.mem_singleton, and_or_left,
      exists_or, exists_eq_right]
    tauto
  have twice : Real.log ((d : Real) + d) = Real.log 2 + Real.log d := by
    rw [<- two_mul, Real.log_mul (by norm_num) (by positivity)]
  by_cases ha : side P a <;> by_cases hb : side P b <;> by_cases hc : side P c <;>
    simp [split, ha, hb, hc, twice, one_add_one_eq_two, add_comm (1 : Real)] <;> ring

open Classical in
/-- If the missing edge is longest, the excess grows at least as
half the shorter included edge times log d. No choice of other sites
can erase this term. -/
theorem edge_excess [Nonempty S] (a b c : S) {d : Nat} (hd : 0 < d)
    (ha : dist (x a) (x b) <= dist (x a) (x c))
    (hb : dist (x b) (x c) <= dist (x a) (x c)) :
    max (gaussianPrice x (label (endpoints a b) d))
        (gaussianPrice x (label (endpoints b c) d)) +
      min (dist (x a) (x b)) (dist (x b) (x c)) * Real.log d / 2 <=
    gaussianPrice x (direct (label (endpoints a b) d) (label (endpoints b c) d)) := by
  classical
  have wt : dist (x a) (x c) <= gaussianWidth x Finset.univ Finset.univ_nonempty := by
    rw [<- pair_mass, <- gaussian_total, mass]
    refine Finset.sum_le_sum fun P _ => ?_
    split
    next => exact le_rfl
    next => exact gaussianWeight_nonneg x P
  have rem := mul_le_mul_of_nonneg_right wt (Real.log_nonneg (by norm_num : (1 : Real) <= 2))
  have inc := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity : (0 : Real) < d) (le_add_of_nonneg_right zero_le_one))
    (dist_nonneg (x := x a) (y := x c))
  have pos : 0 <= Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  rw [edge_price x a b hd, edge_price x b c hd, two_edge_price x a b c hd, <- max_add_add_right]
  apply max_le
  next =>
    have m := min_le_right (dist (x a) (x b)) (dist (x b) (x c))
    linarith only [rem, inc, mul_le_mul_of_nonneg_right ha pos,
      mul_le_mul_of_nonneg_right m pos]
  next =>
    have m := min_le_left (dist (x a) (x b)) (dist (x b) (x c))
    linarith only [rem, inc, mul_le_mul_of_nonneg_right hb pos,
      mul_le_mul_of_nonneg_right m pos]

end WeightedCut

end TensorGeometry

end
