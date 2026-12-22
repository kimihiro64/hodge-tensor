/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireRouting

/-!
# Matrices implemented by a tensor with local endpoint maps

A port has an external label and a controller label. Each is available
only at its own site. Keep the four arguments separate while composing
matrices, even if some of their sites coincide.
-/

set_option autoImplicit false

namespace TensorGeometry.Classes
noncomputable section

variable {S A B X Y : Type} [Fintype S] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y]

open Classical in
/-- A site reads the active symbol only at its port. -/
def port (a : S) (x i : X) (s : S) := if s = a then i else x

open Classical in
/-- Read both input symbols at their respective sites and do the same for outputs. -/
def Routed (T : Tensor Complex (fun _ : S => A)) (a b c d : S) (x : X) (y : Y)
    (M : Matrix (Prod X Y) (Prod X Y) Complex) : Prop :=
  Exists fun g : S -> A -> X -> Y -> X -> Y -> Complex =>
    forall i j k l, M (i,j) (k,l) = Finset.univ.sum fun u : S -> A =>
      (Finset.univ.prod fun s =>
        g s (u s) (port b x i s) (port a y j s) (port d x k s) (port c y l s)) * T u

open Classical in
/-- Sum a shared variable at its only active site. -/
def sumAtPort (a : S) (x : X) (s : S) (f : X -> Complex) :=
  if s = a then Finset.univ.sum f else f x

theorem prod_sumAtPort (a : S) (x : X) (f : S -> X -> Complex) :
    (Finset.univ.prod fun s => sumAtPort a x s (f s)) =
      Finset.univ.sum fun i => Finset.univ.prod fun s => f s (port a x i s) := by
  classical
  rw [<- Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  simp only [sumAtPort, ite_true, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [<- Finset.mul_prod_erase _ (fun s => f s (port a x i s)) (Finset.mem_univ a)]
  simp only [port, ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro s hs
  simp [(Finset.mem_erase.mp hs).1]

private theorem prod_join (a b : S) (x : X) (y : Y) (f g : S -> X -> Y -> Complex) :
    (Finset.univ.prod fun s => sumAtPort b x s fun i =>
      sumAtPort a y s fun j => f s i j * g s i j) =
      Finset.univ.sum fun ij : Prod X Y =>
        (Finset.univ.prod fun s => f s (port b x ij.1 s) (port a y ij.2 s)) *
          (Finset.univ.prod fun s => g s (port b x ij.1 s) (port a y ij.2 s)) := by
  rw [Fintype.sum_prod_type, prod_sumAtPort b x
    (fun s i => sumAtPort a y s fun j => f s i j * g s i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [prod_sumAtPort a y (fun s j => f s (port b x i s) j * g s (port b x i s) j)]
  simp only [Finset.prod_mul_distrib]

variable {a b c d e h : S} {x : X} {y : Y}
  {T : Tensor Complex (fun _ : S => A)} {U : Tensor Complex (fun _ : S => B)}
  {M N : Matrix (Prod X Y) (Prod X Y) Complex}

set_option maxHeartbeats 1000000 in
-- Composition reindexes the two full assignment sums and contracts both registers.
/-- Glue two registers by summing at their endpoints. No further wire
or global summation index is charged for the composition. -/
theorem Routed.mul (m : Routed T a b c d x y M) (n : Routed U c d e h x y N) :
    Routed (tensor T U) a b e h x y (M * N) := by
  classical
  refine Exists.elim m fun f hf => Exists.elim n fun g hg => ?_
  refine Exists.intro (fun s u i j k l => sumAtPort d x s fun v =>
    sumAtPort c y s fun w => f s u.1 i j v w * g s u.2 v w k l) ?_
  intro i j k l
  let F := fun (u : S -> A) (s : S) => f s (u s) (port b x i s) (port a y j s)
  let G := fun (v : S -> B) (s : S) p q =>
    g s (v s) p q (port h x k s) (port e y l s)
  rw [Matrix.mul_apply]
  symm
  rw [<- Equiv.sum_comp (Equiv.arrowProdEquivProdArrow S (fun _ => A) (fun _ => B)).symm,
    Fintype.sum_prod_type]
  change (Finset.univ.sum fun u => Finset.univ.sum fun v =>
    (Finset.univ.prod fun s => sumAtPort d x s fun p =>
      sumAtPort c y s fun q => F u s p q * G v s p q) * (T u * U v)) = _
  simp only [prod_join c d x y (F _) (G _), Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  cases z
  rw [hf, hg]
  simp only [Finset.sum_mul, Finset.mul_sum, F, G]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact mul_mul_mul_comm _ _ _ _

open Classical in
private def absent [DecidableEq X] (a b : S) (x : X) (v : X) (s : S) : Complex :=
  if Not (s = a) -> Not (s = b) -> v = x then 1 else 0

omit [Fintype X] in
private theorem absent_prod [DecidableEq X] (a b : S) (x : X) (v : S -> X) :
    (Finset.univ.prod fun s => absent a b x (v s) s) = idle a b x v := by
  classical
  simp [absent, Finset.prod_ite_zero, idle]

omit [Fintype S] [Fintype X] in
private theorem port_read (a : S) (x : X) (v : S -> X) (s : S) :
    port a x (v s) s = port a x (v a) s := by
  classical
  by_cases he : s = a
  next => rw [he]
  next => simp [port, he]

set_option maxHeartbeats 800000 in
-- Reading four ports simultaneously expands the three masks at every site.
omit [Fintype X] [Fintype Y] in
/-- Read the final matrix at the original crossed ports. Only unused
coordinates carry masks, so arbitrary intermediate matrices are allowed. -/
theorem Routed.corners [DecidableEq X] [DecidableEq Y]
    {P : Matrix (Prod X (Prod Y X)) (Prod X (Prod Y X)) Complex}
    (r : Routed T a b c d x (y, x) P) :
    Restricts (Classes.corners a b c d x y P) T := by
  classical
  refine Exists.elim r fun g hg => ?_
  refine Exists.intro (fun s z i =>
    (absent b c x z.1 s * absent a c y z.2.1 s * absent a d x z.2.2 s) *
      g s i (port b x z.1 s) (port a (y,x) z.2 s)
        (port d x z.2.2 s) (port c (y,x) (z.2.1,z.1) s)) ?_
  funext z
  simp only [act, kernel, Finset.prod_mul_distrib, Classes.corners, displayEntry, hg,
    Finset.mul_sum, mul_assoc]
  rw [absent_prod b c x (fun s => (z s).1), absent_prod a c y (fun s => (z s).2.1),
    absent_prod a d x (fun s => (z s).2.2)]
  simp only [port_read b x (fun s => (z s).1), port_read a (y,x) (fun s => (z s).2),
    port_read d x (fun s => (z s).2.2), port_read c (y,x) (fun s => ((z s).2.1,(z s).1))]

/-- An empty network, used for two independent local basis changes. -/
def localUnit (S : Type) : Tensor Complex (fun _ : S => PUnit.{1}) := fun _ => 1

theorem localUnit_class (S : Type) [Fintype S] :
    ofTensor (localUnit S) = 1 := rfl

omit [Fintype X] [Fintype Y] in
/-- Local register transformations have a unit implementation, also
when both registers occupy the same site. -/
theorem routed_kronecker (a b : S) (x : X) (y : Y)
    (D : Matrix X X Complex) (E : Matrix Y Y Complex) :
    Routed (localUnit S) a b a b x y (Matrix.kronecker D E) := by
  classical
  refine Exists.intro (fun s _ i j k l =>
    (if s = b then D i k else 1) * (if s = a then E j l else 1)) ?_
  intro i j k l
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp [localUnit, port, Matrix.kronecker, Matrix.kroneckerMap_apply]

end
end TensorGeometry.Classes
