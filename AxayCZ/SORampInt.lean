/-
  AxayCZ.SORampInt — elementary integral bounds used to keep part of the self deficit.
  * `blue_pt`: `k·x₊ − (1/c)·min(x₊, e) ≤ k·(x − e)₊` for `0 ≤ k ≤ 1/c`, `e ≥ 0`.
  * `ramp_up`, `ramp_down`: `∫ (ω − z)₊`, `∫ (z − ω)₊` from below by the triangle.
  * `min_int_bound`: if `F ≤ ω − v` and `E ≤ 2A + (c − 1)(v + 2δ − ω)` on `[v, v + 2δ]`, then
    `∫ min(F, E) ≤ 2δ² − 2·((δ − A)₊)²/c`.
  * `ramp_int_ge`: `φ ≥ 0` and `φ ≥ 2(B − k(ω − 1))` on `[1, 5/4]`, `B/k ≤ 1/4` give `∫₁^{5/4} φ ≥ B²/k`.
-/
import Mathlib

open MeasureTheory Set intervalIntegral

noncomputable section

namespace AxayCO

lemma blue_pt {k x e c : ℝ} (hk0 : 0 ≤ k) (hkc : k ≤ 1 / c) (he : 0 ≤ e) :
    k * max x 0 - (1 / c) * min (max x 0) e ≤ k * max (x - e) 0 := by
  have hm0 : 0 ≤ min (max x 0) e := le_min (le_max_right _ _) he
  have h1 : max x 0 - min (max x 0) e ≤ max (x - e) 0 := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, min_eq_left he]; simp
    · rw [max_eq_left hx]
      rcases le_total x e with hxe | hxe
      · rw [min_eq_left hxe]; simp
      · rw [min_eq_right hxe]; exact le_max_left _ _
  have h2 : k * min (max x 0) e ≤ (1 / c) * min (max x 0) e := mul_le_mul_of_nonneg_right hkc hm0
  have h3 := mul_le_mul_of_nonneg_left h1 hk0
  nlinarith

lemma int_lin_up (z p q : ℝ) : ∫ ω in p..q, (ω - z) = ((q - z) ^ 2 - (p - z) ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const]
  simp; ring

lemma int_lin_down (z p q : ℝ) : ∫ ω in p..q, (z - ω) = ((z - p) ^ 2 - (z - q) ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const]
  simp; ring

lemma ramp_up {v w z : ℝ} (hvz : v ≤ z) (hvw : v ≤ w) :
    (max (w - z) 0) ^ 2 / 2 ≤ ∫ ω in v..w, max (ω - z) 0 := by
  have cM : Continuous fun ω : ℝ => max (ω - z) 0 := by fun_prop
  rcases le_total w z with hwz | hzw
  · rw [max_eq_right (by linarith)]
    have := intervalIntegral.integral_nonneg (μ := volume) hvw (fun ω _ => le_max_right (ω - z) 0)
    simpa using this
  · rw [max_eq_left (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (cM.intervalIntegrable v z)
        (cM.intervalIntegrable z w)]
    have h1 := intervalIntegral.integral_nonneg (μ := volume) hvz (fun ω _ => le_max_right (ω - z) 0)
    have h2 : ∫ ω in z..w, max (ω - z) 0 = ∫ ω in z..w, (ω - z) := by
      apply intervalIntegral.integral_congr; intro ω hω
      rw [uIcc_of_le hzw] at hω
      simp only; rw [max_eq_left (by linarith [hω.1])]
    rw [h2, int_lin_up]
    nlinarith

lemma ramp_down {v w z : ℝ} (hzw : z ≤ w) (hvw : v ≤ w) :
    (max (z - v) 0) ^ 2 / 2 ≤ ∫ ω in v..w, max (z - ω) 0 := by
  have cM : Continuous fun ω : ℝ => max (z - ω) 0 := by fun_prop
  rcases le_total z v with hzv | hvz
  · rw [max_eq_right (by linarith)]
    have := intervalIntegral.integral_nonneg (μ := volume) hvw (fun ω _ => le_max_right (z - ω) 0)
    simpa using this
  · rw [max_eq_left (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (cM.intervalIntegrable v z)
        (cM.intervalIntegrable z w)]
    have h1 := intervalIntegral.integral_nonneg (μ := volume) hzw (fun ω _ => le_max_right (z - ω) 0)
    have h2 : ∫ ω in v..z, max (z - ω) 0 = ∫ ω in v..z, (z - ω) := by
      apply intervalIntegral.integral_congr; intro ω hω
      rw [uIcc_of_le hvz] at hω
      simp only; rw [max_eq_left (by linarith [hω.2])]
    rw [h2, int_lin_down]
    nlinarith

/-- **the min integral.** -/
lemma min_int_bound {F E : ℝ → ℝ} {v δ A c : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hc : 1 ≤ c)
    (iM : IntervalIntegrable (fun ω => min (F ω) (E ω)) volume v (v + 2 * δ))
    (hF : ∀ ω ∈ Icc v (v + 2 * δ), F ω ≤ ω - v)
    (hE : ∀ ω ∈ Icc v (v + 2 * δ), E ω ≤ 2 * A + (c - 1) * (v + 2 * δ - ω)) :
    ∫ ω in v..(v + 2 * δ), min (F ω) (E ω) ≤ 2 * δ ^ 2 - 2 * (max (δ - A) 0) ^ 2 / c := by
  have hc0 : 0 < c := by linarith
  set z : ℝ := v + (2 * A + 2 * (c - 1) * δ) / c with hz
  have hvz : v ≤ z := by
    have : 0 ≤ (2 * A + 2 * (c - 1) * δ) / c := by
      apply div_nonneg _ hc0.le; nlinarith
    linarith
  have hvw : v ≤ v + 2 * δ := by linarith
  have cR : Continuous fun ω : ℝ => (ω - v) - c * max (ω - z) 0 := by fun_prop
  have hpt : ∀ ω ∈ Icc v (v + 2 * δ), min (F ω) (E ω) ≤ (ω - v) - c * max (ω - z) 0 := by
    intro ω hω
    rcases le_total (ω - z) 0 with h | h
    · rw [max_eq_right h, mul_zero, sub_zero]; exact (min_le_left _ _).trans (hF ω hω)
    · rw [max_eq_left h]
      refine (min_le_right _ _).trans ((hE ω hω).trans (le_of_eq ?_))
      rw [hz]; first | (field_simp; ring) | field_simp
  have h1 := intervalIntegral.integral_mono_on hvw iM (cR.intervalIntegrable _ _) hpt
  have cM : Continuous fun ω : ℝ => max (ω - z) 0 := by fun_prop
  have e1 : ∫ ω in v..(v + 2 * δ), ((ω - v) - c * max (ω - z) 0)
      = (∫ ω in v..(v + 2 * δ), (ω - v)) - c * ∫ ω in v..(v + 2 * δ), max (ω - z) 0 := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun ω : ℝ => ω - v).intervalIntegrable _ _)
      ((cM.intervalIntegrable _ _).const_mul c), intervalIntegral.integral_const_mul]
  rw [e1, int_lin_up] at h1
  have h2 := ramp_up hvz hvw (z := z)
  have e2 : v + 2 * δ - z = 2 * (δ - A) / c := by rw [hz]; first | (field_simp; ring) | field_simp
  rw [e2] at h2
  have e3 : max (2 * (δ - A) / c) 0 = 2 * max (δ - A) 0 / c := by
    rcases le_total (δ - A) 0 with h | h
    · rw [max_eq_right h, max_eq_right]
      · simp
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc0.le
    · rw [max_eq_left h, max_eq_left]; positivity
  rw [e3] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hc0.le
  have e4 : c * ((2 * max (δ - A) 0 / c) ^ 2 / 2) = 2 * (max (δ - A) 0) ^ 2 / c := by
    first | (field_simp; ring) | field_simp
  rw [e4] at h3
  have e5 : ((v + 2 * δ - v) ^ 2 - (v - v) ^ 2) / 2 = 2 * δ ^ 2 := by ring
  rw [e5] at h1
  linarith

/-- **the ramp at `1`.** -/
lemma ramp_int_ge {φ : ℝ → ℝ} {B k : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (hBk : B / k ≤ 1 / 4)
    (iφ : IntervalIntegrable φ volume 1 (5 / 4))
    (h1 : ∀ ω ∈ Icc (1:ℝ) (5 / 4), 2 * k * max ((1 + B / k) - ω) 0 ≤ φ ω) :
    B ^ 2 / k ≤ ∫ ω in (1:ℝ)..(5 / 4), φ ω := by
  have cM : Continuous fun ω : ℝ => 2 * k * max ((1 + B / k) - ω) 0 := by fun_prop
  have hm := intervalIntegral.integral_mono_on (by norm_num) (cM.intervalIntegrable _ _) iφ h1
  rw [intervalIntegral.integral_const_mul] at hm
  have hr := ramp_down (v := 1) (w := 5 / 4) (z := 1 + B / k) (by linarith) (by norm_num)
  have e : max (1 + B / k - 1) 0 = B / k := by
    rw [show 1 + B / k - 1 = B / k by ring, max_eq_left (by positivity)]
  rw [e] at hr
  have h2 := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2 * k)
  have e2 : 2 * k * ((B / k) ^ 2 / 2) = B ^ 2 / k := by first | (field_simp; ring) | field_simp
  rw [e2] at h2
  linarith

/-- the pointwise form used for `ramp_int_ge`: `φ ≥ 0` and `φ ≥ 2(B − k(ω − 1))`. -/
lemma ramp_pt {φ B k ω : ℝ} (hk : 0 < k) (h0 : 0 ≤ φ) (h1 : 2 * (B - k * (ω - 1)) ≤ φ) :
    2 * k * max ((1 + B / k) - ω) 0 ≤ φ := by
  rcases le_total ((1 + B / k) - ω) 0 with h | h
  · rw [max_eq_right h]; simpa using h0
  · rw [max_eq_left h]
    have : 2 * k * (1 + B / k - ω) = 2 * (B - k * (ω - 1)) := by first | (field_simp; ring) | field_simp
    linarith

end AxayCO
