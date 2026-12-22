/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExchangeRectangle
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectralSpace
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WalkScale
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WidthPrice

/-!
# The exchange from Euclidean pair prices

The eleven points form a single occupied set. A walk along both
horizontal sides and across one vertical side controls the scale.
The correction and the three passes use the very same point.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

variable {S : Type} [Fintype S] {f : RingHom (Classes.{0, 0, 0} S Complex) NNReal}
    {w : Real} {M : Nat} {x : ExchangeSites -> S}

omit [Fintype S] in
private theorem cover_rectangle (onto : Function.Surjective x) (s : S) :
    Membership.mem
      [x (Sum.inl 0), x (Sum.inl 1), x (Sum.inl 2), x (Sum.inl 3), x (Sum.inr 6),
       x (Sum.inr 5), x (Sum.inr 4), x (Sum.inr 3),
       x (Sum.inr 2), x (Sum.inr 1), x (Sum.inr 0)] s := by
  have hit : forall i : ExchangeSites, Membership.mem
      [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 6, Sum.inr 5,
       Sum.inr 4, Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0] i := by decide
  refine Exists.elim (onto s) fun i hi => ?_
  rw [<- hi]
  exact List.mem_map_of_mem (f := x) (hit i)

private theorem scale_rectangle (hf : Monotone f) (hw : 0 < w) (hm : 12 <= M)
    (onto : Function.Surjective x)
    (read : forall i j, wireDist f w (x i) (x j) =
      dist (exchangeRectangle M i) (exchangeRectangle M j)) : w <= 3 := by
  have n : (12:Real) <= M := by exact_mod_cast hm
  have bound := scale_le_walk f hf hw.le _ _ (cover_rectangle onto)
  simp only [walkLength, read, rectangle_top, rectangle_bottom] at bound
  norm_num at bound
  linarith only [bound, rectangle_height n]

private theorem third_rectangle (hm : 12 <= M)
    (read : forall i j, wireDist f w (x i) (x j) =
      dist (exchangeRectangle M i) (exchangeRectangle M j)) :
    thirdDistances f w (x (Sum.inl 0)) (x (Sum.inr 0)) (x (Sum.inl 3)) (x (Sum.inr 6))
      (x (Sum.inr 2)) (x (Sum.inr 4)) M := by
  have n : (0:Real) < M := Nat.cast_pos.mpr (by omega)
  have diag := rectangle_diagonals n
  have first := rectangle_mixed n 0 2
  have last := rectangle_mixed n 3 4
  norm_num at first last
  simp only [thirdDistances, read, rectangle_top, rectangle_bottom]
  rw [dist_comm (exchangeRectangle M (Sum.inr 0)) (exchangeRectangle M (Sum.inl 3)),
    diag.1, diag.2]
  norm_num
  constructor <;> linarith only [first, last]

private theorem pass_rectangle (hm : 12 <= M)
    (read : forall i j, wireDist f w (x i) (x j) =
      dist (exchangeRectangle M i) (exchangeRectangle M j)) :
    passDistances f w (x (Sum.inl 0)) (x (Sum.inr 0)) (x (Sum.inl 3)) (x (Sum.inr 6))
      (x (Sum.inl 1)) (x (Sum.inr 2)) (x (Sum.inl 2)) (x (Sum.inr 4))
      (x (Sum.inr 1)) (x (Sum.inr 3)) (x (Sum.inr 5)) M := by
  have n : (12:Real) <= M := by exact_mod_cast hm
  simp only [passDistances, read, rectangle_top, rectangle_bottom]
  norm_num
  linarith only [rectangle_short n 0 1 (by norm_num), rectangle_short n 1 1 (by norm_num),
    rectangle_short n 1 3 (by norm_num), rectangle_short n 2 3 (by norm_num),
    rectangle_short n 2 5 (by norm_num), rectangle_short n 3 5 (by norm_num)]

/-- Exact pair prices on the occupied points suffice. No independent
normalization bound or price for a larger set of readers is needed. -/
theorem exchange_of_rectangle (hf : Monotone f) (hw : 0 < w) (hm : 12 <= M)
    (onto : Function.Surjective x)
    (read : forall i j, wireDist f w (x i) (x j) =
      dist (exchangeRectangle M i) (exchangeRectangle M j)) :
    exchangePlacement M := by
  refine Exists.intro S (Exists.intro inferInstance (Exists.intro f (And.intro hf
    (Exists.intro w (And.intro hw (And.intro (scale_rectangle hf hw hm onto read) ?_))))))
  refine Exists.intro (x (Sum.inl 0)) (Exists.intro (x (Sum.inr 0)) ?_)
  refine Exists.intro (x (Sum.inl 3)) (Exists.intro (x (Sum.inr 6)) ?_)
  refine Exists.intro (x (Sum.inl 1)) (Exists.intro (x (Sum.inr 2)) ?_)
  refine Exists.intro (x (Sum.inl 2)) (Exists.intro (x (Sum.inr 4)) ?_)
  refine Exists.intro (x (Sum.inr 1)) (Exists.intro (x (Sum.inr 3)) ?_)
  exact Exists.intro (x (Sum.inr 5)) (And.intro (third_rectangle hm read)
    (pass_rectangle hm read))

/-- A spectral plane in the local tensor semiring supplies all the
placements used in the width theorem with a uniform scale bound. -/
theorem IsSpectralSystem.exchange {a : Subtype (@IsSiteSet (EuclideanSpace Real (Fin 2))) -> Real}
    {P : forall s : Subtype (@IsSiteSet (EuclideanSpace Real (Fin 2))),
      RingHom (Classes.{0, 0, 0} s.val Complex) NNReal}
    (H : IsSpectralSystem a P) (hm : 12 <= M) : exchangePlacement M := by
  classical
  let y := exchangeRectangle M
  let s := Finset.univ.image y
  let r : ExchangeSites -> s := fun i =>
    Subtype.mk (y i) (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ i) rfl)))
  have onto : Function.Surjective r := by
    intro t
    refine Exists.elim (Finset.mem_image.mp t.property) fun i hi => ?_
    exact Exists.intro i (Subtype.ext hi.2)
  have big : IsSiteSet s := by
    rw [isSiteSet_iff]
    refine Exists.intro (r (Sum.inl 0)) (Exists.intro (r (Sum.inl 3)) ?_)
    change 0 < dist (exchangeRectangle M (Sum.inl 0)) (exchangeRectangle M (Sum.inl 3))
    rw [rectangle_top]
    norm_num
  let t := Subtype.mk s big
  exact exchange_of_rectangle (H.2.1 t) (H.1 t) hm onto (fun i j => H.2.2.2 t (r i) (r j))

end
end TensorGeometry.Classes
