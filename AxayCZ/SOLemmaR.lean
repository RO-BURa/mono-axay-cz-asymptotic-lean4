/-
  AxayCZ.SOLemmaR — the case split of Lemma R, as a certified inequality.

  Lemma R (§4.11–§4.17 of the proof draft) pays the slope term of `T1_bad_shift`,
  `8 (Y_h − d/8)₊²` with `Y_h = 2n/a`, `d = (2γ − 1)₊`, from
  * half of the packing share `κ ∫ ν (s − G̃)` (`κ = 2/a`), bounded below class by class with
    `pack_gap` (`∫ ν_i (s − G̃) ≥ n_i²/2 − ℓ n_i`) and summed with Cauchy–Schwarz,
  * half of the high-blue gain of `T1_bad_hb` (`≥ Z²/(96k²)`, `hb_gain_lip`),
  * and two constants: the small-window constant `32 (24 k A)²/a²` (case (a)) and the case (c)
    constant `8 (1024 k κ/a)²` of `caseC_slope`.
  The uncovered length is split as `ℓ ≤ A + 8 δ₊ + 2 Z` (a constant part, the threshold shift
  `δ = b − ½` and the high blue). Case (b) (`n ≥ 8kℓ`) needs only `3a ≥ 256k`.
-/
import AxayCZ.AllCOddCaseC
import AxayCZ.SOPack

open MeasureTheory Set Finset

noncomputable section

namespace AxayCO

/-- the slope term of `T1_bad_shift` with `Y_h = 2n/a` and `d = (2γ − 1)₊` -/
def slopeR (a n γ : ℝ) : ℝ := 8 * (max (2 * n / a - max (2 * γ - 1) 0 / 8) 0) ^ 2

lemma slopeR_nonneg (a n γ : ℝ) : 0 ≤ slopeR a n γ := by unfold slopeR; positivity

lemma slopeR_le {a n γ : ℝ} (ha : 0 < a) (hn : 0 ≤ n) : slopeR a n γ ≤ 32 * n ^ 2 / a ^ 2 := by
  unfold slopeR
  have h1 : max (2 * n / a - max (2 * γ - 1) 0 / 8) 0 ≤ 2 * n / a := by
    apply max_le
    · have := le_max_right (2 * γ - 1) 0; linarith
    · positivity
  have h0 : 0 ≤ max (2 * n / a - max (2 * γ - 1) 0 / 8) 0 := le_max_right _ _
  have := pow_le_pow_left₀ h0 h1 2
  have e : 8 * (2 * n / a) ^ 2 = 32 * n ^ 2 / a ^ 2 := by field_simp; ring
  linarith

/-- **Lemma R, scalar form.** -/
theorem lemmaR_scalar {a k n ℓ A δ Z PK HB γ b κ : ℝ} (hk : 1 ≤ k) (ha : 8192 * k ^ 2 ≤ a)
    (hn0 : 0 ≤ n) (hκ0 : 0 ≤ κ)
    (hδ : δ = b - 1 / 2) (hγb : b - κ ≤ γ)
    (hℓ : ℓ ≤ A + 2 * n / a + 8 * max δ 0 + 2 * Z)
    (hPK0 : 0 ≤ PK) (hPK : n ^ 2 / (2 * k) - ℓ * n ≤ PK)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) :
    slopeR a n γ ≤ PK / a + HB / 2 + 32 * (27 * k * A) ^ 2 / a ^ 2
      + 8 * (1024 * k * κ / a) ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hkk : k ≤ k ^ 2 := by nlinarith
  have ha0 : 0 < a := by nlinarith
  have hS := slopeR_le (γ := γ) ha0 hn0
  have hS0 := slopeR_nonneg a n γ
  have hPKa : 0 ≤ PK / a := div_nonneg hPK0 ha0.le
  have hHB0 : 0 ≤ HB := le_trans (by positivity) hHB
  have hR1 : 0 ≤ 32 * (27 * k * A) ^ 2 / a ^ 2 := by positivity
  have hR2 : 0 ≤ 8 * (1024 * k * κ / a) ^ 2 := by positivity
  by_cases hb : 8 * k * ℓ ≤ n
  · -- case (b): the packing share pays
    have hℓn : ℓ * n ≤ n ^ 2 / (8 * k) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hb hn0
      nlinarith
    have hP : 3 * n ^ 2 / (8 * k) ≤ PK := by
      have e : n ^ 2 / (2 * k) - n ^ 2 / (8 * k) = 3 * n ^ 2 / (8 * k) := by field_simp; ring
      linarith
    have hPa : 3 * n ^ 2 / (8 * k) / a ≤ PK / a := div_le_div_of_nonneg_right hP ha0.le
    have h3 : 32 * n ^ 2 / a ^ 2 ≤ 3 * n ^ 2 / (8 * k) / a := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ n ^ 2 * a * (3 * a - 256 * k) :=
        mul_nonneg (mul_nonneg (sq_nonneg n) ha0.le) (by nlinarith)
      nlinarith
    linarith
  · push Not at hb
    have hδ0 : 0 ≤ max δ 0 := le_max_right _ _
    have hkn : 8 * k * (2 * n / a) ≤ n / 512 := by
      rw [show 8 * k * (2 * n / a) = 16 * k * n / a by ring, div_le_div_iff₀ ha0 (by norm_num)]
      have : 0 ≤ n * (a - 8192 * k) := mul_nonneg hn0 (by nlinarith)
      nlinarith
    have hsum : 511 * n < 512 * (8 * k * A + 64 * k * max δ 0 + 16 * k * Z) := by
      have := mul_le_mul_of_nonneg_left hℓ (by positivity : (0:ℝ) ≤ 8 * k)
      nlinarith
    rcases le_or_gt n (27 * k * A) with hn1 | hn1
    · -- case (a): small window mass
      have := pow_le_pow_left₀ hn0 hn1 2
      have : 32 * n ^ 2 / a ^ 2 ≤ 32 * (27 * k * A) ^ 2 / a ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      linarith
    rcases le_or_gt n (216 * k * max δ 0) with hn2 | hn2
    · -- case (c): the uncovered length comes from the threshold shift
      rcases le_or_gt δ 0 with hd | hd
      · have : max δ 0 = 0 := max_eq_right hd
        rw [this] at hn2
        have hn00 : n = 0 := by linarith
        have : 32 * n ^ 2 / a ^ 2 = 0 := by rw [hn00]; ring
        linarith
      · have hm : max δ 0 = δ := max_eq_left hd.le
        rw [hm] at hn2
        have hc := caseC_slope (a := a) (k := 4 * k) (n := n) (γ := γ) (by nlinarith) (by linarith) hn0 hδ
          (by nlinarith) hκ0 hγb
        have e : 256 * (4 * k) * κ / a = 1024 * k * κ / a := by ring
        rw [e] at hc
        unfold slopeR
        linarith [hc.1]
    · -- case (d): the uncovered length comes from the high blue
      have hn3 : n ≤ 54 * k * Z := by nlinarith
      have := pow_le_pow_left₀ hn0 hn3 2
      have h4 : 32 * n ^ 2 / a ^ 2 ≤ 32 * (54 * k * Z) ^ 2 / a ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      have ha2 : 67108864 * k ^ 4 ≤ a ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) ha 2; nlinarith
      have h5 : 32 * (54 * k * Z) ^ 2 / a ^ 2 ≤ Z ^ 2 / (96 * k ^ 2) / 2 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg Z)
        have hk4 : 0 ≤ k ^ 4 * Z ^ 2 := by positivity
        nlinarith
      linarith

/-- class-by-class packing summed with Cauchy–Schwarz -/
theorem pack_sum {ι : Type*} (s : Finset ι) (n P : ι → ℝ) {ℓ k : ℝ} (hk : 0 < k)
    (hcard : (s.card : ℝ) ≤ k) (hP : ∀ i ∈ s, n i ^ 2 / 2 - ℓ * n i ≤ P i) :
    (∑ i ∈ s, n i) ^ 2 / (2 * k) - ℓ * ∑ i ∈ s, n i ≤ ∑ i ∈ s, P i := by
  have hCS := sq_sum_le_card_mul_sum_sq (s := s) (f := n)
  have hsq : 0 ≤ ∑ i ∈ s, n i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h1 : (∑ i ∈ s, n i) ^ 2 ≤ k * ∑ i ∈ s, n i ^ 2 := by
    have := mul_le_mul_of_nonneg_right hcard hsq; linarith
  have h2 : (∑ i ∈ s, n i) ^ 2 / (2 * k) ≤ (∑ i ∈ s, n i ^ 2) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h3 : ∑ i ∈ s, (n i ^ 2 / 2 - ℓ * n i) ≤ ∑ i ∈ s, P i := Finset.sum_le_sum hP
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at h3
  linarith

/-- **Lemma R with the windows.** For each surplus class `i ∈ s` (at most `k` of them) the
  window multiples have density `0 ≤ ν_i ≤ 1` on `[0, D]` and the unpaid red `G̃_i` satisfies
  `0 ≤ G̃_i ≤ min(s, ℓ)`. Then the slope term is paid by half the packing share
  `(1/a) Σ ∫ ν_i (s − G̃_i)`, half the high-blue gain and the two constants. The uncovered length may contain the
  term `2n/a` (`n` the total window mass). -/
theorem lemmaR_windows {ι : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    {a k ℓ A δ Z HB γ b κ D : ℝ} (hk : 1 ≤ k) (ha : 8192 * k ^ 2 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t) (hGℓ : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ ℓ)
    (hκ0 : 0 ≤ κ) (hδ : δ = b - 1 / 2) (hγb : b - κ ≤ γ)
    (hℓ : ℓ ≤ A + 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) / a + 8 * max δ 0 + 2 * Z)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      ≤ (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a + HB / 2
        + 32 * (27 * k * A) ^ 2 / a ^ 2 + 8 * (1024 * k * κ / a) ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hn0 : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t :=
    Finset.sum_nonneg (fun i hi => intervalIntegral.integral_nonneg hD (h0 i hi))
  have hP0 : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t) := by
    apply Finset.sum_nonneg
    intro i hi
    apply intervalIntegral.integral_nonneg hD
    intro t ht
    exact mul_nonneg (h0 i hi t ht) (by linarith [hGs i hi t ht])
  have hP := pack_sum s (fun i => ∫ t in (0:ℝ)..D, ν i t)
    (fun i => ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) (ℓ := ℓ) hk0 hcard
    (fun i hi => AxaySO.pack_gap hD (hν i hi) (iG i hi) (h0 i hi) (h1 i hi) (hGℓ i hi))
  exact lemmaR_scalar hk ha hn0 hκ0 hδ hγb hℓ hP0 hP hHB

end AxayCO
