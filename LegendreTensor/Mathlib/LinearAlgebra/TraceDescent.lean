/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# A trace obstruction to simultaneous lifts

The columns of a square array are restrictions of tensors. There are
two ways to lift a column. The second lift exchanges two inputs. An
alternating observation kills the ambiguity of the lift and changes
sign on exchange. If the first observations are independent, the
coefficients of the second lifts must form the negative identity.

Only the diagonal sum of the restricted array has to vanish. The
obstruction works over a ring whenever the size of the array is
nonzero in that ring.
-/

set_option autoImplicit false

namespace TraceDescent

variable {I K W : Type*} [Fintype I] [Ring K] [AddCommGroup W] [Module K W]

/-- Independence determines every coefficient, including the sign
on the diagonal. No division by the size of the array is needed. -/
theorem negative_identity [DecidableEq I] (x : I -> W) (c : I -> I -> K)
    (ind : LinearIndependent K x)
    (eq : forall j, x j = Finset.univ.sum fun i => HSMul.hSMul (c i j) (-x i)) :
    forall i j, c i j = if j = i then -1 else 0 := by
  intro i j
  have h : Finset.univ.sum (fun t => HSMul.hSMul (c t j) (x t)) = -x j := by
    have e := eq j
    simp only [smul_neg, Finset.sum_neg_distrib] at e
    exact (neg_neg _).symm.trans (congrArg Neg.neg e.symm)
  apply ind.eq_coords_of_eq (f := fun t => c t j)
    (g := fun t => if j = t then -1 else 0) _ i
  rw [h]
  simp [ite_smul]

variable {V R Z B : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup R] [Module K R] [AddCommGroup Z] [Module K Z]
    [AddCommGroup B] [Module K B]

/-- Two lifts with the same restriction have equal observations if
the observation annihilates the image of the restriction kernel. -/
theorem observe_eq (r : LinearMap (RingHom.id K) Z R)
    (q : LinearMap (RingHom.id K) Z B) (obs : LinearMap (RingHom.id K) B W)
    (kill : forall z, r z = 0 -> obs (q z) = 0)
    {y z : Z} (h : r y = r z) : obs (q y) = obs (q z) := by
  have he := kill (y - z) (by rw [map_sub, h, sub_self])
  rw [map_sub, map_sub] at he
  exact sub_eq_zero.mp he

/-- For independent observed columns, at least one entry has no
lift along g. The coefficient functional need only vanish on the
kernel of g. The exchange law is needed only on the given columns. -/
theorem exists_nonliftable_entry
    (g : LinearMap (RingHom.id K) V R) (coeff : LinearMap (RingHom.id K) V K)
    (r : LinearMap (RingHom.id K) Z (I -> R)) (q : LinearMap (RingHom.id K) Z B)
    (swap : B -> B) (obs : LinearMap (RingHom.id K) B W) (y : I -> Z)
    (size : Not ((Fintype.card I : K) = 0))
    (diag : Finset.univ.sum (fun i => r (y i) i) = 0)
    (desc : forall v, g v = 0 -> coeff v = 0)
    (kill : forall z, r z = 0 -> obs (q z) = 0)
    (alt : forall i, obs (swap (q (y i))) = -obs (q (y i)))
    (lift : forall j (v : I -> V), (forall i, g (v i) = r (y j) i) ->
      exists z, And (r z = r (y j))
        (q z = Finset.univ.sum fun i => HSMul.hSMul (coeff (v i)) (swap (q (y i)))))
    (ind : LinearIndependent K (fun i => obs (q (y i)))) :
    exists i j, Not (exists v, g v = r (y j) i) := by
  classical
  by_contra! all
  choose a ha using all
  have tr : Finset.univ.sum (fun i => coeff (a i i)) = 0 := by
    rw [<- map_sum]
    apply desc
    rw [map_sum]
    simpa only [ha] using diag
  have columns (j : I) : obs (q (y j)) =
      Finset.univ.sum fun i => HSMul.hSMul (coeff (a i j)) (-obs (q (y i))) := by
    refine (lift j (fun i => a i j) (fun i => ha i j)).elim fun z hz => ?_
    rw [observe_eq r q obs kill hz.1.symm, hz.2, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, alt]
  have identity := negative_identity _ (fun i j => coeff (a i j)) ind columns
  apply size
  simpa [identity] using tr

end TraceDescent
