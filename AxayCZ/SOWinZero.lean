/-
  AxayCZ.SOWinZero — the window accounting at depth `t₀ = 0` pays the net high ramp.

  With `t₀ = 0` the shared window red is `G(s) = Q₋(min(s, ξ*))` (`winRedN_zero`), `loss₀ = 0`,
  and `win_link_net` reads (`win_zero`, one pair, `ν = 1 − μ₊`):
    `(2/a)·shareP + (2/a)∫₀^{m−¾} ν(m − s) Q₋(min(s, ξ*)) ≤ ακ ∫_{¾}^m ν(x)(m − x)`.
  `ramp_win_zero` (all pairs): the net ramp of `T1_pairs_net`, `(64k/a²)Σ shareP`, plus the
  window losses are paid by the window surplus once `32k ≤ a`.
-/
import AxayCZ.SOT1PairsNet
import AxayCZ.SOWinRedNet

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

lemma winRedN_zero {f : ℝ → ℝ} (hf : Col f) {ξs s : ℝ} (hs : 0 ≤ s) (hξ : 0 ≤ ξs) :
    AxaySO.winRedN f ξs 0 s = Q f (min s ξs) := by
  unfold AxaySO.winRedN
  have h0 : min s 0 = 0 := min_eq_right hs
  rw [h0]
  have hq0 : Q f 0 = 0 := by simp [Q]
  rw [hq0, sub_zero, max_eq_left (Q_nonneg hf (le_min hs hξ)), zero_add]

theorem win_zero {μ f : ℝ → ℝ} (hμ : Col μ) (hf : Col f) {m ακ a ξs : ℝ} (hm : 3 / 4 ≤ m)
    (ha : 0 < a) (hακ : 2 / a ≤ ακ) (hξ : 0 ≤ ξs) :
    2 / a * shareP μ f m ξs
      + 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μ (m - s)) * Q f (min s ξs)) / a
      ≤ ακ * (∫ x in (3 / 4 : ℝ)..m, (1 - μ x) * (m - x)) := by
  have h := AxaySO.win_link_net (ν := fun x => 1 - μ x) hμ.compl hf (m := m) (ts := m) (t₀ := 0)
    (ακ := ακ) (a := a) (ξs := ξs) (by ring) le_rfl hm ha hακ
  have hD : (0:ℝ) ≤ m - 3 / 4 := by linarith
  have e1 : (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μ (m - s)) * (s - AxaySO.winRedN f ξs 0 s))
      = shareP μ f m ξs := by
    unfold shareP
    apply intervalIntegral.integral_congr
    intro s hs; rw [uIcc_of_le hD] at hs
    simp only; rw [winRedN_zero hf hs.1 hξ]
  have e2 : (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μ (m - s)) * Q f (min s 0)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
    intro s hs; rw [uIcc_of_le hD] at hs
    simp only; rw [min_eq_right hs.1]; simp [Q]
  rw [e1, e2] at h
  have : 2 / a * shareP μ f m ξs = 2 * shareP μ f m ξs / a := by ring
  rw [this]; simp only [mul_zero, zero_div, add_zero] at h; linarith

/-- **all pairs**: net ramp + window losses ≤ window surplus. -/
theorem ramp_win_zero {κ : Type*} (S : Finset κ) (μp fm : κ → ℝ → ℝ) (hμ : ∀ j ∈ S, Col (μp j))
    (hf : ∀ j ∈ S, Col (fm j)) (ξs : κ → ℝ) {m ακ a k : ℝ} (hm : 3 / 4 ≤ m) (ha : 0 < a)
    (hακ : 2 / a ≤ ακ) (hξ : ∀ j ∈ S, 0 ≤ ξs j) (hka : 32 * k ≤ a) :
    64 * k / a ^ 2 * (∑ j ∈ S, shareP (μp j) (fm j) m (ξs j))
      + ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a
      ≤ ακ * ∑ j ∈ S, (∫ x in (3 / 4 : ℝ)..m, (1 - μp j x) * (m - x)) := by
  have each : ∀ j ∈ S, 64 * k / a ^ 2 * shareP (μp j) (fm j) m (ξs j)
      + 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a
      ≤ ακ * (∫ x in (3 / 4 : ℝ)..m, (1 - μp j x) * (m - x)) := by
    intro j hj
    have hw := win_zero (hμ j hj) (hf j hj) hm ha hακ (hξ j hj)
    have hP0 := shareP_nonneg (hμ j hj) (hf j hj) hm (hξ j hj)
    have hc : 64 * k / a ^ 2 ≤ 2 / a := by
      rw [div_le_div_iff₀ (by positivity) ha]; nlinarith
    have := mul_le_mul_of_nonneg_right hc hP0
    linarith
  have := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  exact this

end AxayCO
