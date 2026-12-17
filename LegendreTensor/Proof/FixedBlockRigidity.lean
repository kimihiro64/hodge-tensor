/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankDivisor
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Fixed-block modular rigidity

The scaled numerator is integral. Small replacement determinants force the
inactive columns of the first unfolding to vanish. The diagonal block in
a different unfolding is then invertible by reduction at the prime.
-/

set_option autoImplicit false

namespace LegendreTensor.FixedBlock

open Matrix

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]

/-- Three sites suffice: in higher order one can restrict the grouped tail
to the constant multi-indices at sites three and later. -/
abbrev Block (ι : Type*) := ι → ι → ι → ℤ

/-- The first flattening, with its second and third sites grouped. -/
def firstCut (T : Block ι) : Matrix ι (ι × ι) ℤ :=
  fun i j => T i j.1 j.2

/-- The columns of the first flattening with a shared label on sites 2 and 3. -/
def mainBlock (T : Block ι) : Matrix ι ι ℤ :=
  fun i j => T i j j

/-- The corresponding square block of the second flattening. -/
def otherBlock (T : Block ι) : Matrix ι ι ℤ :=
  fun i j => T j i j

omit [Fintype ι] in
private theorem replacing_eq_sample (T : Block ι) (j k c : ι) :
    (mainBlock T).updateCol c (fun i => T i j k) =
      (firstCut T).submatrix id (fun t => if t = c then (j, k) else (t, t)) := by
  ext i t
  by_cases h : t = c
  · subst t
    simp [firstCut]
  · simp [mainBlock, firstCut, h]

/-- A mixed column vanishes if its replacement minors lie strictly inside
their divisibility lattice and the main block is nonsingular. -/
theorem mixed_column_eq_zero (C G : Block ι) (M : ℤ) (r : ℕ)
    (hr : ((firstCut C).map (Int.castRingHom F)).rank ≤ r)
    (hmain : (mainBlock (fun i j k => C i j k + M * G i j k)).det ≠ 0)
    (j k : ι)
    (hsmall : ∀ c : ι,
      |((mainBlock (fun i j k => C i j k + M * G i j k)).updateCol c
        (fun i => C i j k + M * G i j k)).det| < |M ^ (Fintype.card ι - r)|) :
    ∀ i : ι, C i j k + M * G i j k = 0 := by
  let T : Block ι := fun i j k => C i j k + M * G i j k
  let B := mainBlock T
  let w : ι → ℤ := fun i => T i j k
  have hz (c : ι) : (B.updateCol c w).det = 0 := by
    let f : ι → ι × ι := fun t => if t = c then (j, k) else (t, t)
    have hsub : (((firstCut C).submatrix id f).map (Int.castRingHom F)).rank ≤ r := by
      exact (Matrix.rank_submatrix_le ((firstCut C).map (Int.castRingHom F)) id f).trans hr
    have hdiv : M ^ (Fintype.card ι - r) ∣ (B.updateCol c w).det := by
      change M ^ (Fintype.card ι - r) ∣ ((mainBlock T).updateCol c (fun i => T i j k)).det
      rw [replacing_eq_sample]
      exact Matrix.pow_dvd_det_add_smul (Int.castRingHom F) Int.cast_injective
        ((firstCut C).submatrix id f) ((firstCut G).submatrix id f) M hsub
    by_contra hn
    obtain ⟨z, hz⟩ := hdiv
    have hz0 : z ≠ 0 := by
      intro h
      exact hn (by simp [hz, h])
    have hz1 : 1 ≤ |z| := (Int.add_one_le_iff).mpr (abs_pos.mpr hz0)
    have hh : |M ^ (Fintype.card ι - r)| ≤ |(B.updateCol c w).det| := by
      rw [hz, abs_mul]
      nlinarith [abs_nonneg (M ^ (Fintype.card ι - r))]
    exact (not_lt_of_ge hh) (hsmall c)
  have hc : B.cramer w = 0 := by
    funext c
    exact (Matrix.cramer_apply B w c).trans (hz c)
  intro i
  have h := congrFun (Matrix.mulVec_cramer B w) i
  rw [hc, Matrix.mulVec_zero] at h
  exact (zero_eq_mul.mp h).resolve_left hmain


/-- Prime-adic diagonal dominance over integral numerators. Each row can
be divided by the prime-power valuation of its diagonal entry. -/
theorem otherBlock_det_ne_zero {p d q : ℕ} [Fact p.Prime] (hq : 0 < q)
    (C G : Block ι)
    (hz : ∀ i j k : ι, j ≠ k → C i j k + (p : ℤ) ^ (d + q) * G i j k = 0)
    (hdiag : ∀ i : ι,
      |C i i i + (p : ℤ) ^ (d + q) * G i i i - (p : ℤ) ^ d| < (p : ℤ) ^ d) :
    (otherBlock C).det ≠ 0 := by
  have hp : (2 : ℤ) ≤ (p : ℤ) := by
    exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp0
  have hp_pow : (0 : ℤ) < (p : ℤ) ^ d := pow_pos hp0 _
  have hle (i : ι) : ¬ (p : ℤ) ^ (d + 1) ∣ C i i i := by
    intro h
    let a := C i i i + (p : ℤ) ^ (d + q) * G i i i
    have hb := abs_lt.mp (hdiag i)
    have ha0 : 0 < a := by dsimp [a]; omega
    have ha1 : a < 2 * (p : ℤ) ^ d := by dsimp [a]; omega
    have hP : (p : ℤ) ^ (d + 1) ∣ (p : ℤ) ^ (d + q) :=
      pow_dvd_pow _ (by omega)
    have hh := Int.le_of_dvd ha0 (dvd_add h (dvd_mul_of_dvd_left hP _))
    have hp' : 2 * (p : ℤ) ^ d ≤ (p : ℤ) ^ (d + 1) := by
      rw [pow_succ, mul_comm ((p : ℤ) ^ d) (p : ℤ)]
      exact mul_le_mul_of_nonneg_right hp hp_pow.le
    exact (not_lt_of_ge (hp'.trans hh)) ha1
  have hval (i : ι) : padicValInt p (C i i i) ≤ d := by
    by_contra! h
    exact hle i ((padicValInt_dvd_iff (d + 1) (C i i i)).mpr (Or.inr (by omega)))
  let v (i : ι) := padicValInt p (C i i i)
  let B := otherBlock C
  have hstrong (i j : ι) (h : i ≠ j) : (p : ℤ) ^ (v i + 1) ∣ B i j := by
    have hEq := hz j i j h
    change (p : ℤ) ^ (v i + 1) ∣ C j i j
    have hP : (p : ℤ) ^ (v i + 1) ∣ (p : ℤ) ^ (d + q) :=
      pow_dvd_pow _ (by have hh := hval i; change v i ≤ d at hh; omega)
    refine ⟨-( (p : ℤ) ^ (d + q - (v i + 1)) * G j i j), ?_⟩
    have hh : v i + 1 + (d + q - (v i + 1)) = d + q := by
      have hv := hval i
      change v i ≤ d at hv
      omega
    rw [mul_neg, ← mul_assoc, ← pow_add, hh]
    exact eq_neg_of_add_eq_zero_left hEq
  have hdiv (i j : ι) : (p : ℤ) ^ v i ∣ B i j := by
    by_cases h : i = j
    · subst j
      exact padicValInt_dvd (C i i i)
    · exact (pow_dvd_pow _ (Nat.le_succ _)).trans (hstrong i j h)
  choose D hD using hdiv
  let B' : Matrix ι ι ℤ := fun i j => D i j
  have hfac : B = Matrix.diagonal (fun i => (p : ℤ) ^ v i) * B' := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact hD i j
  have hoff (i j : ι) (h : i ≠ j) : (p : ℤ) ∣ B' i j := by
    obtain ⟨t, ht⟩ := hstrong i j h
    refine ⟨t, mul_left_cancel₀ (pow_ne_zero (v i) hp_ne) ?_⟩
    change (p : ℤ) ^ v i * D i j = (p : ℤ) ^ v i * ((p : ℤ) * t)
    rw [← hD i j, ← mul_assoc, ← pow_succ]
    exact ht
  have hunit (i : ι) : ¬ (p : ℤ) ∣ B' i i := by
    rintro ⟨t, ht⟩
    have hnew : (p : ℤ) ^ (v i + 1) ∣ C i i i := by
      refine ⟨t, ?_⟩
      change B i i = _
      rw [hD i i, show D i i = (p : ℤ) * t from ht, ← mul_assoc, ← pow_succ]
    rcases (padicValInt_dvd_iff (v i + 1) (C i i i)).mp hnew with hc | hc
    · exact hle i (by rw [hc]; exact dvd_zero _)
    · exact Nat.not_succ_le_self (v i) hc
  let zm := Int.castRingHom (ZMod p)
  have hred : B'.map zm = Matrix.diagonal (fun i => zm (B' i i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.map_apply]
    · simp only [Matrix.map_apply, Matrix.diagonal_apply_ne _ h]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (B' i j) p).mpr (hoff i j h)
  have hred_det : (B'.map zm).det ≠ 0 := by
    rw [hred, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ hh =>
      hunit i ((ZMod.intCast_zmod_eq_zero_iff_dvd (B' i i) p).mp hh)
  have hdet : B'.det ≠ 0 := by
    intro h
    apply hred_det
    change (B'.map fun x => (x : ZMod p)).det = 0
    rw [← Int.cast_det, h, Int.cast_zero]
  change B.det ≠ 0
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hp_ne) hdet

/-- Fixed-block obstruction at the common determinant lattice spacing. -/
theorem two_cut_obstruction {p d q : ℕ} [Fact p.Prime] (hq : 0 < q)
    (C G : Block ι) (r : ℕ) (hrlt : r < Fintype.card ι)
    (hr : ((firstCut C).map (Int.castRingHom F)).rank ≤ r)
    (hmain : (mainBlock (fun i j k => C i j k + (p : ℤ) ^ (q + d) * G i j k)).det ≠ 0)
    (hsmall : ∀ j k : ι, j ≠ k → ∀ c : ι,
      |((mainBlock (fun i j k => C i j k + (p : ℤ) ^ (q + d) * G i j k)).updateCol c
        (fun i => C i j k + (p : ℤ) ^ (q + d) * G i j k)).det| <
          |((p : ℤ) ^ (q + d)) ^ (Fintype.card ι - r)|)
    (hdiag : ∀ i : ι,
      |C i i i + (p : ℤ) ^ (q + d) * G i i i - (p : ℤ) ^ d| < (p : ℤ) ^ d) :
    r < ((otherBlock C).map (Int.castRingHom F)).rank := by
  have hz (i j k : ι) (hjk : j ≠ k) :
      C i j k + (p : ℤ) ^ (q + d) * G i j k = 0 :=
    mixed_column_eq_zero C G ((p : ℤ) ^ (q + d)) r hr hmain j k (hsmall j k hjk) i
  have hdet : (otherBlock C).det ≠ 0 :=
    otherBlock_det_ne_zero (p := p) (d := d) hq C G (by simpa [Nat.add_comm] using hz)
      (by simpa [Nat.add_comm] using hdiag)
  have hdet' : ((otherBlock C).map (Int.castRingHom F)).det ≠ 0 := by
    change ((otherBlock C).map fun x => (x : F)).det ≠ 0
    rw [← Int.cast_det]
    exact fun h => hdet (by exact_mod_cast h)
  rw [Matrix.rank_of_det_ne_zero hdet']
  exact hrlt


omit [DecidableEq ι] [CharZero F] in
/-- The two rank hypotheses follow from a characteristic-zero CP decomposition
with r terms. A scalar coefficient can be absorbed in the first factor. -/
theorem cut_ranks_of_cp (C : Block ι) (r : ℕ)
    (u v w : ι → Fin r → F)
    (h : ∀ i j k : ι, (C i j k : F) = ∑ a, u i a * v j a * w k a) :
    ((firstCut C).map (Int.castRingHom F)).rank ≤ r ∧
      ((otherBlock C).map (Int.castRingHom F)).rank ≤ r := by
  let U : Matrix ι (Fin r) F := u
  let V : Matrix ι (Fin r) F := v
  let D : Matrix (Fin r) (ι × ι) F := fun a j => v j.1 a * w j.2 a
  let D' : Matrix (Fin r) ι F := fun a j => u j a * w j a
  have h₁ : (firstCut C).map (Int.castRingHom F) = U * D := by
    ext i j
    change (C i j.1 j.2 : F) = _
    rw [h, Matrix.mul_apply]
    simp only [U, D, mul_assoc]
  have h₂ : (otherBlock C).map (Int.castRingHom F) = V * D' := by
    ext i j
    change (C j i j : F) = _
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change u j a * v i a * w j a = v i a * (u j a * w j a)
    ring
  constructor
  · rw [h₁]
    exact (Matrix.rank_mul_le_left U D).trans (by simpa using U.rank_le_card_width)
  · rw [h₂]
    exact (Matrix.rank_mul_le_left V D').trans (by simpa using V.rank_le_card_width)


section Convergence

open Filter Topology

private theorem det_normalized (s : ℝ) (B : Matrix ι ι ℤ) :
    ((s⁻¹ • B.map (fun a : ℤ => (a : ℝ))) : Matrix ι ι ℝ).det =
      (B.det : ℝ) / s ^ Fintype.card ι := by
  rw [Matrix.det_smul, inv_pow, ← Int.cast_det, div_eq_mul_inv, mul_comm]

/-- With bounded excess, entrywise convergence to the common diagonal
is incompatible with keeping both cuts at rank at most the fixed budget.

The budget is given in lattice-spacing units. For denominator exponent
d and precision q, its value is p to the power (K-r)q-rd. -/
theorem not_tendsto_diagonal_of_bounded_budget {p : ℕ} [Fact p.Prime]
    (d q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (C G : ℕ → Block ι) (r : ℕ) (hrlt : r < Fintype.card ι)
    (hr₁ : ∀ n, ((firstCut (C n)).map (Int.castRingHom F)).rank ≤ r)
    (hr₂ : ∀ n, ((otherBlock (C n)).map (Int.castRingHom F)).rank ≤ r)
    (δ : ℝ) (hδ : 0 < δ)
    (hbudget : ∃ᶠ n in atTop, δ ≤
      (p : ℝ) ^ ((q n + d n) * (Fintype.card ι - r)) /
        ((p : ℝ) ^ d n) ^ Fintype.card ι)
    (hconv : ∀ i j k : ι,
      Tendsto (fun n : ℕ =>
        ((C n i j k + (p : ℤ) ^ (q n + d n) * G n i j k : ℤ) : ℝ) /
          (p : ℝ) ^ d n) atTop (𝓝 (if i = j ∧ j = k then (1 : ℝ) else 0))) :
    False := by
  let A (n : ℕ) : Block ι := fun i j k => C n i j k + (p : ℤ) ^ (q n + d n) * G n i j k
  let s (n : ℕ) : ℝ := (p : ℝ) ^ d n
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs (n : ℕ) : 0 < s n := pow_pos hp _
  let B (n : ℕ) : Matrix ι ι ℝ := (s n)⁻¹ • (mainBlock (A n)).map fun x => (x : ℝ)
  have hb : Tendsto B atTop (𝓝 (1 : Matrix ι ι ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [B, mainBlock, A, s, div_eq_mul_inv, mul_comm, Matrix.one_apply] using hconv i j j
  have hc_det : Continuous (fun M : Matrix ι ι ℝ => M.det) := continuous_id.matrix_det
  have hbd : Tendsto (fun n => (B n).det) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, Matrix.det_one] using hc_det.continuousAt.tendsto.comp hb
  have hmain : ∀ᶠ n in atTop, (mainBlock (A n)).det ≠ 0 := by
    filter_upwards [(tendsto_order.mp hbd).1 0 zero_lt_one] with n hn hnz
    have he := det_normalized (s n) (mainBlock (A n))
    change (B n).det = _ at he
    rw [hnz, Int.cast_zero, zero_div] at he
    linarith
  have hdiag : ∀ᶠ n in atTop, ∀ i,
      |A n i i i - (p : ℤ) ^ d n| < (p : ℤ) ^ d n := by
    rw [Filter.eventually_all]
    intro i
    have hh : Tendsto (fun n => (A n i i i : ℝ) / s n) atTop (𝓝 1) := by
      simpa [A, s] using hconv i i i
    filter_upwards [(tendsto_order.mp hh).1 0 zero_lt_one,
      (tendsto_order.mp hh).2 2 (by norm_num)] with n hlo hhi
    have hlo' := (lt_div_iff₀ (hs n)).mp hlo
    have hhi' := (div_lt_iff₀ (hs n)).mp hhi
    have hpos : 0 < A n i i i := by
      exact_mod_cast (show 0 < (A n i i i : ℝ) by simpa using hlo')
    have hup : A n i i i < 2 * (p : ℤ) ^ d n := by
      exact_mod_cast (show (A n i i i : ℝ) < 2 * (p : ℝ) ^ d n from hhi')
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hsmall : ∀ᶠ n in atTop, ∀ j k : ι, j ≠ k → ∀ c : ι,
      δ ≤ (p : ℝ) ^ ((q n + d n) * (Fintype.card ι - r)) / (s n) ^ Fintype.card ι →
      |((mainBlock (A n)).updateCol c (fun i => A n i j k)).det| <
        |((p : ℤ) ^ (q n + d n)) ^ (Fintype.card ι - r)| := by
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro k
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun _ h => (h hjk).elim
    suffices hall : ∀ᶠ n in atTop, ∀ c : ι,
        δ ≤ (p : ℝ) ^ ((q n + d n) * (Fintype.card ι - r)) / (s n) ^ Fintype.card ι →
        |((mainBlock (A n)).updateCol c (fun i => A n i j k)).det| <
          |((p : ℤ) ^ (q n + d n)) ^ (Fintype.card ι - r)| from
      hall.mono (fun _ h _ => h)
    rw [Filter.eventually_all]
    intro c
    let X (n : ℕ) := (mainBlock (A n)).updateCol c (fun i => A n i j k)
    let V (n : ℕ) : Matrix ι ι ℝ := (s n)⁻¹ • (X n).map fun x => (x : ℝ)
    let B₀ : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ).updateCol c 0
    have hv : Tendsto V atTop (𝓝 B₀) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro t
      by_cases ht : t = c
      · subst t
        simpa [V, X, B₀, s, A, Matrix.updateCol_apply, div_eq_mul_inv, mul_comm, hjk]
          using hconv i j k
      · simpa [V, X, B₀, s, A, Matrix.updateCol_apply, mainBlock, div_eq_mul_inv,
          mul_comm, ht, Matrix.one_apply] using hconv i t t
    have hzero : B₀.det = 0 := Matrix.det_eq_zero_of_column_eq_zero c (by simp [B₀])
    have hvd : Tendsto (fun n => |(V n).det|) atTop (𝓝 0) := by
      have h := hc_det.continuousAt.tendsto.comp hv
      simpa [Function.comp_def, hzero] using h.abs
    filter_upwards [(tendsto_order.mp hvd).2 δ hδ] with n hn hbn
    have he := det_normalized (s n) (X n)
    change (V n).det = _ at he
    rw [he, abs_div, abs_of_pos (pow_pos (hs n) _), ← Int.cast_abs] at hn
    have hh := (div_lt_iff₀ (pow_pos (hs n) (Fintype.card ι))).mp
      (lt_of_lt_of_le hn hbn)
    rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos (hs n) _))] at hh
    have hpos : 0 ≤ ((p : ℤ) ^ (q n + d n)) ^ (Fintype.card ι - r) := by positivity
    rw [abs_of_nonneg hpos]
    have hcast : ((|(X n).det| : ℤ) : ℝ) <
        ((p : ℝ) ^ (q n + d n)) ^ (Fintype.card ι - r) := by rw [← pow_mul]; exact hh
    exact_mod_cast hcast
  apply hbudget
  filter_upwards [hmain, hsmall, hdiag] with n hm hsm hd hbn
  exact (not_lt_of_ge (hr₂ n))
    (two_cut_obstruction (p := p) (d := d n) (hq n) (C n) (G n) r hrlt (hr₁ n) hm
      (fun j k hjk c => hsm j k hjk c hbn) hd)

/-- An upper bound on the precision excess gives a positive lower bound
on the normalized determinant lattice spacing. -/
theorem spacing_lower_bound {p k r d q e : ℕ} (hp : 1 ≤ p) (hr : r ≤ k)
    (h : r * d ≤ (k - r) * q + e) :
    ((p : ℝ) ^ e)⁻¹ ≤ (p : ℝ) ^ ((q + d) * (k - r)) / ((p : ℝ) ^ d) ^ k := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  apply (le_div_iff₀ (pow_pos (pow_pos hp0 d) k)).mpr
  rw [inv_mul_le_iff₀ (pow_pos hp0 e), ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ hp1
  have hk : r + (k - r) = k := by omega
  calc
    d * k = d * r + d * (k - r) := by rw [← Nat.mul_add, hk]
    _ ≤ (k - r) * q + e + d * (k - r) := Nat.add_le_add_right
      (by simpa [Nat.mul_comm d r] using h) _
    _ = e + (q + d) * (k - r) := by rw [Nat.add_mul]; ac_rfl

/-- The fixed-block excess must tend to infinity when the two unfoldings
stay below the rank budget and the common numerator converges entrywise. -/
theorem excess_eventually_gt {p : ℕ} [Fact p.Prime]
    (d q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (C G : ℕ → Block ι) (r : ℕ) (hrlt : r < Fintype.card ι)
    (hr₁ : ∀ n, ((firstCut (C n)).map (Int.castRingHom F)).rank ≤ r)
    (hr₂ : ∀ n, ((otherBlock (C n)).map (Int.castRingHom F)).rank ≤ r)
    (hconv : ∀ i j k : ι,
      Tendsto (fun n : ℕ =>
        ((C n i j k + (p : ℤ) ^ (q n + d n) * G n i j k : ℤ) : ℝ) /
          (p : ℝ) ^ d n) atTop (𝓝 (if i = j ∧ j = k then (1 : ℝ) else 0)))
    (e : ℕ) :
    ∀ᶠ n in atTop, (Fintype.card ι - r) * q n + e < r * d n := by
  by_contra h
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply not_tendsto_diagonal_of_bounded_budget d q hq C G r hrlt hr₁ hr₂
    (((p : ℝ) ^ e)⁻¹) (inv_pos.mpr (pow_pos hp _)) _ hconv
  apply Filter.Frequently.mono (p := fun n => ¬ (Fintype.card ι - r) * q n + e < r * d n)
    (Filter.not_eventually.mp h)
  intro n hn
  exact spacing_lower_bound (Fact.out : p.Prime).one_lt.le hrlt.le (le_of_not_gt hn)


/-- Restrict the last sites to their constant multi-indices. -/
def groupedCoords (m : ℕ) (i j k : ι) : Fin (m + 1 + 1 + 1) → ι :=
  Fin.cons i (Fin.cons j (fun _ => k))

omit [Fintype ι] [DecidableEq ι] in
private theorem groupedCoords_diagonal (m : ℕ) (i j k : ι) :
    (∀ t, groupedCoords m i j k t = i) ↔ i = j ∧ j = k := by
  constructor
  · intro h
    have hj : j = i := h (Fin.succ 0)
    have hk : k = i := h (Fin.succ (Fin.succ 0))
    exact ⟨hj.symm, hj.trans hk.symm⟩
  · rintro ⟨rfl, rfl⟩ t
    refine Fin.cases rfl (fun u => ?_) t
    refine Fin.cases rfl (fun v => ?_) u
    rfl

/-- Necessity for arbitrary tensor order at least three with a characteristic-zero CP
decomposition: restrict the tail to constant multi-indices, then use the
two-cut obstruction. The convergence hypothesis is entrywise. -/
theorem excess_eventually_gt_of_cp {p : ℕ} [Fact p.Prime]
    (m : ℕ) (d q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (C G : ℕ → (Fin (m + 1 + 1 + 1) → ι) → ℤ) (r : ℕ) (hrlt : r < Fintype.card ι)
    (v : ℕ → Fin r → Fin (m + 1 + 1 + 1) → ι → F)
    (hCP : ∀ n I, (C n I : F) = ∑ a, ∏ t, v n a t (I t))
    (hconv : ∀ I : Fin (m + 1 + 1 + 1) → ι,
      Tendsto (fun n : ℕ =>
        ((C n I + (p : ℤ) ^ (q n + d n) * G n I : ℤ) : ℝ) / (p : ℝ) ^ d n)
          atTop (𝓝 (if ∀ t, I t = I 0 then (1 : ℝ) else 0))) (e : ℕ) :
    ∀ᶠ n in atTop, (Fintype.card ι - r) * q n + e < r * d n := by
  let C' (n : ℕ) : Block ι := fun i j k => C n (groupedCoords m i j k)
  let G' (n : ℕ) : Block ι := fun i j k => G n (groupedCoords m i j k)
  have hr (n : ℕ) :
      ((firstCut (C' n)).map (Int.castRingHom F)).rank ≤ r ∧
        ((otherBlock (C' n)).map (Int.castRingHom F)).rank ≤ r := by
    refine cut_ranks_of_cp (C' n) r (fun i a => v n a 0 i)
      (fun j a => v n a (Fin.succ 0) j)
      (fun k a => ∏ t : Fin (m + 1), v n a t.succ.succ k) ?_
    intro i j k
    change (C n (groupedCoords m i j k) : F) = _
    rw [hCP]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [groupedCoords, mul_assoc]
  refine excess_eventually_gt (p := p) d q hq C' G' r hrlt (fun n => (hr n).1)
    (fun n => (hr n).2) ?_ e
  intro i j k
  have hg : groupedCoords m i j k 0 = i := rfl
  simpa only [C', G', hg, groupedCoords_diagonal] using hconv (groupedCoords m i j k)


end Convergence

end LegendreTensor.FixedBlock
