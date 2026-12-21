/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Degree-two self-extensions of a presentation kernel

Use both long exact sequences of a short exact presentation.
The compatibility criterion needs fewer vanishings than the full sequence.
Paired products in degree one reduce to a common factorization in degrees zero and two.
-/

open CategoryTheory CategoryTheory.Abelian

set_option autoImplicit false
noncomputable section
universe w v u
namespace CategoryTheory.Abelian.Ext
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A T D : C} {i : Quiver.Hom A T} {p : Quiver.Hom T D}
  {z : CategoryStruct.comp i p = 0} (hs : (ShortComplex.mk i p z).ShortExact)

/-- Covariant action in the second variable of Ext. -/
def pushAlong (n : Nat) (X : C) (f : Quiver.Hom A T) :
    AddMonoidHom (Ext.{w} X A n) (Ext.{w} X T n) :=
  ((extFunctorObj.{w} X n).map f).hom

/-- Contravariant action in the first variable of Ext. -/
def pullAlong (n : Nat) (f : Quiver.Hom A T) (Y : C) :
    AddMonoidHom (Ext.{w} T Y n) (Ext.{w} A Y n) :=
  (((extFunctor.{w} (C := C) n).map f.op).app Y).hom

include hs in
private theorem res_inj (dt : Subsingleton (Ext.{w} D T 2)) :
    Function.Injective (pullAlong 2 i T) := by
  rw [<- AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro a ha
  have ex := (contravariantSequence_exact hs T 2 3 rfl).exact 0
  rw [ShortComplex.ab_exact_iff] at ex
  refine (ex a ha).elim fun b hb => ?_
  rw [<- hb, show b = 0 from dt.elim _ _]
  exact map_zero (pullAlong 2 p T)

include hs in
private theorem res_surj (dt : Subsingleton (Ext.{w} D T 3)) :
    Function.Surjective (pullAlong 2 i T) := by
  intro a
  have ex := (contravariantSequence_exact hs T 2 3 rfl).exact 1
  rw [ShortComplex.ab_exact_iff] at ex
  exact ex a (dt.elim _ _)

include hs in
private theorem push_surj (dt : Subsingleton (Ext.{w} D T 3))
    (td : Subsingleton (Ext.{w} T D 2)) :
    Function.Surjective (pushAlong 2 A i) := by
  intro a
  refine (res_surj hs dt a).elim fun b hb => ?_
  have ex := (covariantSequence_exact A hs 2 3 rfl).exact 0
  rw [ShortComplex.ab_exact_iff] at ex
  apply ex a
  change pushAlong 2 A p a = 0
  rw [<- hb]
  have eq : pushAlong 2 A p (pullAlong 2 i T b) = pullAlong 2 i D (pushAlong 2 T p b) := by
    have e := ((extFunctor.{w} (C := C) 2).map i.op).naturality p
    have he := ConcreteCategory.congr_hom e b
    exact he.symm
  rw [eq, td.elim (pushAlong 2 T p b) 0, map_zero]

include hs in
private theorem at_zero (t : Subsingleton (Ext.{w} T T 1))
    (dt : Subsingleton (Ext.{w} D T 2)) : Subsingleton (Ext.{w} A T 1) := by
  have triv (a : Ext A T 1) : a = 0 := by
    have ex := (contravariantSequence_exact hs T 1 2 rfl).exact 1
    rw [ShortComplex.ab_exact_iff] at ex
    refine (ex a (dt.elim _ _)).elim fun b hb => ?_
    rw [<- hb, t.elim b 0]
    exact map_zero (pullAlong 1 i T)
  exact Subsingleton.intro fun x y => (triv x).trans (triv y).symm

/-- Dimension shifting through a presentation, with vanishings only in
the two degrees used. -/
theorem presentation_shift_bijective {K : C}
    {r s : Nat} (h : 1 + r = s)
    (tr : Subsingleton (Ext.{w} T K r)) (ts : Subsingleton (Ext.{w} T K s)) :
    Function.Bijective (hs.extClass.precomp K h) := by
  constructor
  next =>
    rw [<- AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro a ha
    have ex := (contravariantSequence_exact hs K r s h).exact 1
    rw [ShortComplex.ab_exact_iff] at ex
    refine (ex a ha).elim fun b hb => ?_
    rw [<- hb, tr.elim b 0]
    exact map_zero (pullAlong r i K)
  next =>
    intro a
    have ex := (contravariantSequence_exact hs K r s h).exact 2
    rw [ShortComplex.ab_exact_iff] at ex
    exact ex a (ts.elim _ _)

private theorem comp_intertwine {J D' K : C}
    (x : Ext.{w} D A 1) (y : Ext.{w} D' J 1)
    {f : Ext.{w} A J 0} {k : Ext.{w} D D' 0}
    (eq : x.comp f (add_zero 1) = k.comp y (zero_add 1))
    (u : Ext.{w} J K 1) :
    x.comp (f.comp u (zero_add 1)) (show 1 + 1 = 2 from rfl) =
      k.comp (y.comp u (show 1 + 1 = 2 from rfl)) (zero_add 2) := by
  rw [<- comp_assoc_of_second_deg_zero, eq]
  exact comp_assoc k y u rfl rfl rfl

/-- Pull back an extension by a map of presentation kernels.
After dimension shifting, the result is the Yoneda product
pulled back along the map of quotients. -/
theorem presentation_pullback {J M D' K : C}
    {j : Quiver.Hom J M} {q : Quiver.Hom M D'} {zero : CategoryStruct.comp j q = 0}
    (ht : (ShortComplex.mk j q zero).ShortExact)
    (f : Quiver.Hom A J) (g : Quiver.Hom T M) (k : Quiver.Hom D D')
    (left : CategoryStruct.comp f j = CategoryStruct.comp i g)
    (right : CategoryStruct.comp g q = CategoryStruct.comp p k)
    (u : Ext.{w} J K 1) :
    hs.extClass.comp (pullAlong 1 f K u) (show 1 + 1 = 2 from rfl) =
      pullAlong 2 k K (ht.extClass.comp u (show 1 + 1 = 2 from rfl)) := by
  have e := ShortComplex.ShortExact.extClass_naturality hs ht
    (ShortComplex.homMk f g k left right)
  exact comp_intertwine hs.extClass ht.extClass e u

include hs in
private theorem delta_inj (t : Subsingleton (Ext.{w} T T 1))
    (dt : Subsingleton (Ext.{w} D T 2)) :
    Function.Injective (hs.extClass.postcomp A (show 1 + 1 = 2 from rfl)) := by
  rw [<- AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro a ha
  have ex := (covariantSequence_exact A hs 1 2 rfl).exact 1
  rw [ShortComplex.ab_exact_iff] at ex
  refine (ex a ha).elim fun b hb => ?_
  rw [<- hb, (at_zero hs t dt).elim b 0]
  exact map_zero (pushAlong 1 A p)

private theorem comp_twice_zero {a : Ext.{w} D A 1} {b : Ext.{w} A T 0}
    (hab : a.comp b (add_zero 1) = 0) (u : Ext.{w} A D 1) :
    (u.comp a (show 1 + 1 = 2 from rfl)).comp b (add_zero 2) = 0 := by
  rw [comp_assoc_of_third_deg_zero, hab, comp_zero]

include hs in
private theorem delta_exact :
    Function.Exact (hs.extClass.postcomp A (show 1 + 1 = 2 from rfl)) (pushAlong 2 A i) := by
  intro a
  constructor
  next =>
    have ex := (covariantSequence_exact A hs 1 2 rfl).exact 2
    rw [ShortComplex.ab_exact_iff] at ex
    exact ex a
  next =>
    intro ha
    refine ha.elim fun b hb => ?_
    rw [<- hb]
    have e := comp_twice_zero hs.extClass_comp (show Ext A D 1 from b)
    exact e

/-- For a short exact presentation A -> T -> D with the indicated
Ext vanishings, the degree-two self-extensions of A form an
extension of those of T by those of D. The inclusion is described
by the two connecting homomorphisms. The projection is characterized
by compatibility with the presentation map. -/
theorem presentation_exact
    (t : Subsingleton (Ext.{w} T T 1))
    (dt2 : Subsingleton (Ext.{w} D T 2)) (dt3 : Subsingleton (Ext.{w} D T 3))
    (td1 : Subsingleton (Ext.{w} T D 1)) (td2 : Subsingleton (Ext.{w} T D 2)) :
    exists incl : AddMonoidHom (Ext.{w} D D 2) (Ext.{w} A A 2),
    exists proj : AddMonoidHom (Ext.{w} A A 2) (Ext.{w} T T 2),
      Function.Injective incl /\ Function.Exact incl proj /\ Function.Surjective proj /\
      (forall b : Ext.{w} A D 1,
        incl (hs.extClass.comp b rfl) = b.comp hs.extClass rfl) /\
      (forall a, pullAlong 2 i T (proj a) = pushAlong 2 A i a) := by
  let f := hs.extClass.postcomp A (show 1 + 1 = 2 from rfl)
  let e := AddEquiv.ofBijective (hs.extClass.precomp D (show 1 + 1 = 2 from rfl))
    (presentation_shift_bijective hs rfl td1 td2)
  let q := AddEquiv.ofBijective (pullAlong 2 i T)
    (And.intro (res_inj hs dt2) (res_surj hs dt3))
  refine Exists.intro (f.comp e.symm.toAddMonoidHom)
    (Exists.intro (q.symm.toAddMonoidHom.comp (pushAlong 2 A i)) ?_)
  refine And.intro ((delta_inj hs t dt2).comp e.symm.injective) ?_
  refine And.intro ?_ (And.intro (q.symm.surjective.comp (push_surj hs dt3 td2))
    (And.intro ?_ ?_))
  next =>
    intro a
    change q.symm (pushAlong 2 A i a) = 0 <-> _
    have hz : q.symm (pushAlong 2 A i a) = 0 <-> pushAlong 2 A i a = 0 := by
      rw [show pushAlong 2 A i a = 0 <-> q.symm (pushAlong 2 A i a) = q.symm 0 from
        q.symm.injective.eq_iff.symm, map_zero]
    rw [hz, delta_exact hs a]
    constructor
    next =>
      intro ha
      refine ha.elim fun b hb => Exists.intro (e b) ?_
      change f (e.symm (e b)) = a
      rw [e.symm_apply_apply]
      exact hb
    next =>
      intro ha
      exact ha.elim fun b hb => Exists.intro (e.symm b) hb
  next =>
    intro b
    change f (e.symm (e b)) = f b
    rw [e.symm_apply_apply]
  next =>
    intro a
    exact q.apply_symm_apply _

/-- For compatible degree-two classes the same degree-one extension
recovers them on the two sides of the presentation. -/
theorem presentation_pair_iff
    (dt : Subsingleton (Ext.{w} D T 2)) (td : Subsingleton (Ext.{w} T D 1))
    (a : Ext.{w} A A 2) (d : Ext.{w} D D 2) (ha : pushAlong 2 A i a = 0)
    (comm : hs.extClass.comp a (show 1 + 2 = 3 from rfl) =
      d.comp hs.extClass (show 2 + 1 = 3 from rfl)) (b : Ext.{w} A D 1) :
    b.comp hs.extClass (show 1 + 1 = 2 from rfl) = a <->
      hs.extClass.comp b (show 1 + 1 = 2 from rfl) = d := by
  have cancel : Function.Injective (hs.extClass.postcomp D (show 2 + 1 = 3 from rfl)) := by
    rw [<- AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro y hy
    have ex := (covariantSequence_exact D hs 2 3 rfl).exact 1
    rw [ShortComplex.ab_exact_iff] at ex
    refine (ex y hy).elim fun u hu => ?_
    rw [<- hu, dt.elim u 0]
    exact map_zero (pushAlong 2 D p)
  have detect : Function.Injective (hs.extClass.precomp D (show 1 + 1 = 2 from rfl)) := by
    rw [<- AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro y hy
    have ex := (contravariantSequence_exact hs D 1 2 rfl).exact 1
    rw [ShortComplex.ab_exact_iff] at ex
    refine (ex y hy).elim fun u hu => ?_
    rw [<- hu, td.elim u 0]
    exact map_zero (pullAlong 1 i D)
  have forward (c : Ext A D 1) (hc : c.comp hs.extClass (show 1 + 1 = 2 from rfl) = a) :
      hs.extClass.comp c (show 1 + 1 = 2 from rfl) = d := by
    apply cancel
    rw [<- hc] at comm
    exact (comp_assoc hs.extClass c hs.extClass rfl rfl rfl).trans comm
  refine Iff.intro (forward b) ?_
  intro hb
  refine ((delta_exact hs a).mp ha).elim fun c hc => ?_
  have he : b = c := detect (hb.trans (forward c hc).symm)
  rw [he]
  exact hc

/-- Two degree-two classes compatible with the inclusion and the
connecting class vanish together. No assumption on the dimension of
the ambient self-extension group of T is needed. -/
theorem presentation_vanishing_iff
    (dt : Subsingleton (Ext.{w} D T 2)) (td : Subsingleton (Ext.{w} T D 1))
    (a : Ext.{w} A A 2) (d : Ext.{w} D D 2) (ha : pushAlong 2 A i a = 0)
    (comm : hs.extClass.comp a (show 1 + 2 = 3 from rfl) =
      d.comp hs.extClass (show 2 + 1 = 3 from rfl)) :
    a = 0 <-> d = 0 := by
  have eq := presentation_pair_iff hs dt td a d ha comm 0
  rw [zero_comp, comp_zero] at eq
  exact Iff.intro (fun h => (eq.mp h.symm).symm) (fun h => (eq.mpr h.symm).symm)

/-- Given a fixed degree-zero map, keep that map when lifting the
mixed products back to degree one. -/
theorem presentation_mixed_fixed {B : C}
    (dt : Subsingleton (Ext.{w} D T 2)) (td : Subsingleton (Ext.{w} T D 1))
    (tb : Subsingleton (Ext.{w} T B 2))
    (a : Ext.{w} A A 2) (d : Ext.{w} D D 2) (e : Ext.{w} B B 2)
    (ha : pushAlong 2 A i a = 0)
    (comm : hs.extClass.comp a (show 1 + 2 = 3 from rfl) =
      d.comp hs.extClass (show 2 + 1 = 3 from rfl))
    (f : Ext.{w} B D 0) (y : Ext.{w} D B 2)
    (hd : y.comp f (add_zero 2) = d) (he : f.comp y (zero_add 2) = e) :
    exists v : Ext.{w} A B 1,
      v.comp (f.comp hs.extClass (zero_add 1)) (show 1 + 1 = 2 from rfl) = a /\
      (f.comp hs.extClass (zero_add 1)).comp v (show 1 + 1 = 2 from rfl) = e := by
  have ex := (contravariantSequence_exact hs B 1 2 rfl).exact 2
  rw [ShortComplex.ab_exact_iff] at ex
  refine (ex y (tb.elim _ _)).elim fun v hv => Exists.intro v ?_
  change hs.extClass.comp v (show 1 + 1 = 2 from rfl) = y at hv
  constructor
  next =>
    rw [<- comp_assoc v f hs.extClass rfl rfl rfl]
    apply (presentation_pair_iff hs dt td a d ha comm _).mpr
    rw [<- comp_assoc hs.extClass v f rfl rfl rfl, hv, hd]
  next => rw [comp_assoc f hs.extClass v rfl rfl rfl, hv, he]

/-- Two ordered products of mixed extensions must use the same pair.
Across a presentation, their joint realization is equivalent to
factoring the two original classes, in opposite orders, through one
degree-zero morphism and one degree-two extension. -/
theorem presentation_mixed_iff {B : C}
    (dt : Subsingleton (Ext.{w} D T 2)) (td : Subsingleton (Ext.{w} T D 1))
    (bt : Subsingleton (Ext.{w} B T 1)) (tb : Subsingleton (Ext.{w} T B 2))
    (a : Ext.{w} A A 2) (d : Ext.{w} D D 2) (e : Ext.{w} B B 2)
    (ha : pushAlong 2 A i a = 0)
    (comm : hs.extClass.comp a (show 1 + 2 = 3 from rfl) =
      d.comp hs.extClass (show 2 + 1 = 3 from rfl)) :
    (exists u : Ext.{w} B A 1, exists v : Ext.{w} A B 1,
      v.comp u (show 1 + 1 = 2 from rfl) = a /\ u.comp v (show 1 + 1 = 2 from rfl) = e) <->
    (exists f : Ext.{w} B D 0, exists y : Ext.{w} D B 2,
      y.comp f (add_zero 2) = d /\ f.comp y (zero_add 2) = e) := by
  constructor
  next =>
    intro h
    refine h.elim fun u hu => hu.elim fun v hv => ?_
    have ex := (covariantSequence_exact B hs 0 1 rfl).exact 2
    rw [ShortComplex.ab_exact_iff] at ex
    refine (ex u (bt.elim _ _)).elim fun f hf => ?_
    change f.comp hs.extClass (zero_add 1) = u at hf
    rw [<- hf, <- comp_assoc v f hs.extClass rfl rfl rfl,
      comp_assoc f hs.extClass v rfl rfl rfl] at hv
    refine Exists.intro f (Exists.intro (hs.extClass.comp v rfl) (And.intro ?_ hv.2))
    rw [comp_assoc hs.extClass v f rfl rfl rfl]
    exact (presentation_pair_iff hs dt td a d ha comm (v.comp f rfl)).mp hv.1
  next =>
    intro h
    refine h.elim fun f hf => hf.elim fun y hy => ?_
    exact Exists.intro (f.comp hs.extClass rfl)
      (presentation_mixed_fixed hs dt td tb a d e ha comm f y hy.1 hy.2)

/-- Complete two prescribed restrictions of a degree-two class.
The sections only need to split the actions on the two Ext groups.
The overlap of the two prescriptions is the exact obstruction. -/
theorem joint_completion_iff {B W : C} (q : Ext.{w} B W 0) (j : Ext.{w} W D 0)
    (s : Ext.{w} W B 0) (r : Ext.{w} D W 0)
    (hsq : forall c : Ext.{w} D W 2, (c.comp s rfl).comp q rfl = c)
    (hjr : forall c : Ext.{w} W B 2, j.comp (r.comp c rfl) rfl = c)
    (x : Ext.{w} D W 2) (y : Ext.{w} W B 2) :
    (exists b : Ext.{w} D B 2, b.comp q rfl = x /\ j.comp b rfl = y) <->
      j.comp x rfl = y.comp q rfl := by
  constructor
  next =>
    intro h
    refine h.elim fun b hb => ?_
    rw [<- hb.1, <- hb.2]
    exact (comp_assoc j b q rfl rfl rfl).symm
  next =>
    intro hc
    let c : Ext D B 2 := x.comp s rfl
    let z : Ext W B 2 := y + -(j.comp c rfl)
    have hq : c.comp q (add_zero 2) = x := hsq x
    have hz : z.comp q (add_zero 2) = 0 := by
      unfold z
      rw [add_comp, neg_comp, comp_assoc j c q rfl rfl rfl, hq, hc, add_neg_cancel]
    refine Exists.intro (c + r.comp z rfl) (And.intro ?_ ?_)
    next => rw [add_comp, hq, comp_assoc r z q rfl rfl rfl, hz, comp_zero, add_zero x]
    next =>
      rw [comp_add, hjr z]
      unfold z
      rw [add_comm y, <- add_assoc, add_neg_cancel, zero_add y]

/-- Construct the two mixed products with the prescribed first factor
q followed by j and the presentation class. It suffices to match the
two prescribed errors on their common component W. -/
theorem presentation_mixed_of_overlap {B W : C}
    (dt : Subsingleton (Ext.{w} D T 2)) (td : Subsingleton (Ext.{w} T D 1))
    (tb : Subsingleton (Ext.{w} T B 2))
    (q : Ext.{w} B W 0) (j : Ext.{w} W D 0)
    (s : Ext.{w} W B 0) (r : Ext.{w} D W 0)
    (hsq : forall c : Ext.{w} D W 2, (c.comp s rfl).comp q rfl = c)
    (hjr : forall c : Ext.{w} W B 2, j.comp (r.comp c rfl) rfl = c)
    (x : Ext.{w} D W 2) (y : Ext.{w} W B 2)
    (agree : j.comp x rfl = y.comp q rfl)
    (a : Ext.{w} A A 2) (ha : pushAlong 2 A i a = 0)
    (comm : hs.extClass.comp a (show 1 + 2 = 3 from rfl) =
      (x.comp j rfl).comp hs.extClass (show 2 + 1 = 3 from rfl)) :
    let u := (q.comp j rfl).comp hs.extClass (zero_add 1)
    exists v : Ext.{w} A B 1,
      v.comp u (show 1 + 1 = 2 from rfl) = a /\
      u.comp v (show 1 + 1 = 2 from rfl) = q.comp y rfl := by
  refine ((joint_completion_iff q j s r hsq hjr x y).mpr agree).elim fun b hb => ?_
  apply presentation_mixed_fixed hs dt td tb a (x.comp j rfl) (q.comp y rfl)
    ha comm (q.comp j rfl) b
  next => rw [<- comp_assoc b q j rfl rfl rfl, hb.1]
  next => rw [comp_assoc q j b rfl rfl rfl, hb.2]

end CategoryTheory.Abelian.Ext
