/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Regrouping
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WalkScale
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WidthPrice

/-!
# Normalization on the occupied exchange sites

Both paths already visit the tables. Their union covers every site
used by the exchange. Discard any unused sites by regrouping to the
occupied subset, with its own normalization, preserving all pair prices.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

variable {S : Type} [Fintype S] {f : RingHom (Classes.{0, 0, 0} S Complex) NNReal}
    {w : Real} {M : Nat} {a b c d e p h q z u v : S}

private def usedSites (a b c d e p h q z u v : S) (s : S) : Prop :=
  Or (Membership.mem [a,z,e,u,h,v,c] s) (Membership.mem [b,z,p,u,q,v,d] s)

private theorem used_scale (hf : Monotone f) (hw : 0 < w) (hm : 780 <= M)
    (path : passDistances f w a b c d e p h q z u v M) :
    labelPrice f w (usedSites a b c d e p h q z u v) <= 21/10 := by
  let P := fun s => Membership.mem [a,z,e,u,h,v,c] s
  let Q := fun s => Membership.mem [b,z,p,u,q,v,d] s
  have join := labelPrice_union f hf hw.le P Q z (by simp [P]) (by simp [Q])
  have top := labelPrice_walk f hf hw.le a [z,e,u,h,v,c]
  have low := labelPrice_walk f hf hw.le b [z,p,u,q,v,d]
  refine (join.trans (add_le_add top low)).trans ?_
  have sym (i j : S) : wireDist f w i j = wireDist f w j i :=
    (wirePseudoMetric f hf hw.le).dist_comm _ _
  simp only [walkLength]
  rw [sym z e, sym u h, sym v c, sym z p, sym u q, sym v d]
  have n : (780:Real) <= M := by exact_mod_cast hm
  have cap := path.2.2.2.2
  let D := wireDist f w
  have bound : (D a z + D e z) + (D e u + D h u) + (D h v + D c v) - 1 <= 1/10 := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:Real) < M)
    exact cap.trans (by linarith only [n])
  dsimp only [D] at bound
  linarith only [bound, path.2.2.2.1]

/-- The two overlapping paths give a scale bound at the original
bit count without assuming the original site set was minimal. -/
def tightPlacement (M : Nat) : Prop :=
  Exists fun S : Type => Exists fun inst : Fintype S =>
    letI := inst
    Exists fun f : RingHom (Classes.{0, 0, 0} S Complex) NNReal =>
    Monotone f /\ Exists fun w : Real => 0 < w /\ w <= 21/10 /\
    Exists fun a : S => Exists fun b : S => Exists fun c : S => Exists fun d : S =>
    Exists fun e : S => Exists fun p : S => Exists fun h : S => Exists fun q : S =>
    Exists fun z : S => Exists fun u : S => Exists fun v : S =>
      thirdDistances f w a b c d p q M /\ passDistances f w a b c d e p h q z u v M

set_option maxHeartbeats 1400000 in
-- Carry all eleven port equalities through the same regrouping.
theorem exchangePlacement.tight (place : exchangePlacement M) (hm : 780 <= M) :
    tightPlacement M := by
  classical
  refine Exists.elim place fun U hs => Exists.elim hs fun fin H => ?_
  let _ : Fintype U := fin
  refine Exists.elim H fun F hF => Exists.elim hF.2 fun W hw => ?_
  refine Exists.elim hw.2.2 fun A ha => Exists.elim ha fun B hb => ?_
  refine Exists.elim hb fun C hc => Exists.elim hc fun D hd => ?_
  refine Exists.elim hd fun E he => Exists.elim he fun P hp => ?_
  refine Exists.elim hp fun H hh => Exists.elim hh fun Q hq => ?_
  refine Exists.elim hq fun Z hz => Exists.elim hz fun V hv => Exists.elim hv fun X data => ?_
  let sub := usedSites A B C D E P H Q Z V X
  let R := Subtype sub
  let _ : Fintype R := inferInstanceAs (Fintype (Subtype sub))
  let i : R -> U := Subtype.val
  have im : Set.range i = sub := by
    funext s
    apply propext
    constructor
    next =>
      intro mem
      rw [<- mem.choose_spec]
      exact mem.choose.property
    next => exact fun mem => Exists.intro (Subtype.mk s mem) rfl
  have l : 0 < labelPrice F W (Set.range i) := by
    rw [im]
    have one := data.1.1
    exact lt_of_lt_of_le (by rw [one]; norm_num : 0 < wireDist F W A C)
      (wireDist_le_labelPrice F hF.1 hw.1.le sub (by simp [sub, usedSites])
        (by simp [sub, usedSites]))
  have hi : labelPrice F W (Set.range i) <= 21/10 := by
    rw [im]
    exact used_scale hF.1 hw.1 hm data.2
  let _ : Nonempty R := Nonempty.intro (Subtype.mk A (by simp [sub, usedSites]))
  refine Exists.elim (exists_matches.{0,0,0,0} F i hF.1 hw.1 l) fun g lift => ?_
  refine Exists.intro R (Exists.intro inferInstance (Exists.intro g (And.intro lift.1
    (Exists.intro _ (And.intro l (And.intro hi ?_))))))
  refine Exists.intro (Subtype.mk A (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk B (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk C (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk D (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk E (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk P (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk H (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk Q (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk Z (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk V (by simp [sub, usedSites])) ?_
  refine Exists.intro (Subtype.mk X (by simp [sub, usedSites])) ?_
  have change_site := lift.wire hF.1
  simp only [thirdDistances, passDistances, <- change_site]
  exact data

end
end TensorGeometry.Classes
