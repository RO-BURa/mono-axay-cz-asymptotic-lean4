/-
  AxayCZ.AllCOddNear — **near-optimal colourings for odd c have the coarse structure.**
  `pair_coarse_struct`: the coarse pair structure (`PairCoarse`) at the parameters of the
  class-c threshold structure (`e = 5εB + B/a`, `t = τ/10`, `δ = τ/8`, `γ = 3τ`), with
  `d = D + 12ε + τ/4` where `2B ≤ 1 + D`.
  `near_arith`: a near-optimal ledger forces each pair to pay at most `1/2 + (ζK + τ + 48hτ)/8`
  and the class-c share at most `(1 + ζK + 48hτ)/(8Λ²)`.
-/
import AxayCZ.PairCoarse
import AxayCZ.CKStructB
import AxayCZ.AllCOdd

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μj μk ν μ q qj qk : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
theorem pair_coarse_struct (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj)
    (hqk : Col qk) (hμ : Col μ) (hq : Col q) {a Λ c τ ε B D : ℝ} (hc2 : 2 ≤ c)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 64) (hε0 : 0 ≤ ε) (hετ : ε ≤ τ / 4000)
    (ha12 : 12 ≤ a) (haτ : 4000 ≤ τ * a) (hΛτ : 160 ≤ τ * Λ) (hs3 : 14 * a ≤ τ * Λ ^ 2)
    (hB1 : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B) (hBD : 2 * B ≤ 1 + D) (hD0 : 0 ≤ D)
    (hD : D ≤ 1 / 20) (hBS : (B - Q q B) + (Q q (2 * B) - Q q B) ≤ 5 * ε * B)
    (hPi : Λ ^ 2 * (c * LP Λ c μj μk ν (rd a μ q) (rd a μj qj) (rd a μk qk)) ≤ 11 / 20) :
    (1 / (96 * Λ) ≤ 2 * B / Λ - Q (rd a μk qk) (2 * B / Λ)
      ∧ 3 / 4 - Q (rd a μj qj) (3 / 4)
          ≤ 2 * (2 * B / Λ) + 2 * (5 * ε * B + B / a) + 24 * (11 / 20) / Λ
      ∧ Q (rd a μk qk) 1 ≤ 2 * (D + 12 * ε + τ / 4) + 4 * (5 * ε * B + B / a)
          + 5 * (2 * B / Λ) + (5 / 2 + 24 * (11 / 20)) / Λ)
    ∨ (1 / (96 * Λ) ≤ 2 * B / Λ - Q (rd a μj qj) (2 * B / Λ)
      ∧ 3 / 4 - Q (rd a μk qk) (3 / 4)
          ≤ 2 * (2 * B / Λ) + 2 * (5 * ε * B + B / a) + 24 * (11 / 20) / Λ
      ∧ Q (rd a μj qj) 1 ≤ 2 * (D + 12 * ε + τ / 4) + 4 * (5 * ε * B + B / a)
          + 5 * (2 * B / Λ) + (5 / 2 + 24 * (11 / 20)) / Λ) := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hΛ0 : (0:ℝ) < Λ := by
    by_contra h; push Not at h; nlinarith
  have hB48 : 12 / 25 ≤ B := by nlinarith
  have hB0 : 0 < B := by linarith
  have hB34 : B ≤ 3 / 4 := by linarith
  have hrc := Col.rd ha1 hμ hq
  set e := 5 * ε * B + B / a with he_def
  have hBa : B / a ≤ τ / 4000 := by
    rw [div_le_iff₀ ha0]; nlinarith
  have hεB : 5 * ε * B ≤ 4 * (τ / 4000) := by nlinarith
  have he : 0 ≤ e := by positivity
  have he1 : e ≤ 5 * (τ / 4000) := by linarith
  have hb1 := blue_rd_le ha1 hμ hq hB0.le
  have hr1 := red_rd_le ha1 hμ hq (show B ≤ 2 * B by linarith)
  have hqB := blue_mono hq (show 0 ≤ B by linarith)
  have hqB2 := Q_mono hq (show B ≤ 2 * B by linarith)
  have hq0 : 0 ≤ B - Q q B := by have := Q_le hq hB0.le; linarith
  have hq1 : 0 ≤ Q q (2 * B) - Q q B := by linarith
  have hS1 : B - Q (rd a μ q) B ≤ e := by linarith
  have hS2 : Q (rd a μ q) (2 * B) - Q (rd a μ q) B ≤ e := by
    have e2 : (2 * B - B) / a = B / a := by ring
    rw [e2] at hr1; linarith
  have hiΛ : 1 / Λ ≤ τ / 160 := by
    rw [div_le_iff₀ hΛ0]; nlinarith
  have hσ : 2 * B / Λ ≤ τ / 80 := by
    have : 2 * B / Λ = 2 * B * (1 / Λ) := by ring
    rw [this]; nlinarith
  have hσ0 : 0 ≤ 2 * B / Λ := by positivity
  have h2Λ : 2 / Λ = 2 * (1 / Λ) := by ring
  have hBa16 : 16 * B / a = 16 * (B / a) := by ring
  have hw : 11 / 12 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) ha12; linarith
  have h4 : 3 * (2 * B / Λ) ≤ 4 * (1 / a) * (1 - 1 / a) * (τ / 8) * Λ := by
    have l : 3 * (2 * B / Λ) = 6 * B / Λ := by ring
    have r : 4 * (1 / a) * (1 - 1 / a) * (τ / 8) * Λ = (1 - 1 / a) * τ * Λ / (2 * a) := by
      field_simp; ring
    rw [l, r, div_le_div_iff₀ hΛ0 (by positivity)]
    have k1 : 14 * B * a ≤ τ * Λ ^ 2 := le_trans (by nlinarith) hs3
    have k2 : 11 / 12 * (τ * Λ ^ 2) ≤ (1 - 1 / a) * (τ * Λ ^ 2) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    nlinarith
  have hΛbig : 10240 ≤ Λ := by nlinarith
  have hd2 : 1 - 2 * B ≤ D + 12 * ε + τ / 4 := by nlinarith
  exact pair_coarse (δ := τ / 8) (γ := 3 * τ) (t := τ / 10) hμj hμk hν hqj hqk hrc ha12 hc2
    (by linarith) hB0 he hS1 hS2 (by linarith) (by rw [hBa16]; linarith) (by linarith) h4
    (by linarith) (by positivity) (by positivity) (by linarith) (by linarith) (by linarith)
    (by nlinarith) (by linarith) (by nlinarith) hB34 hPi le_rfl (by linarith) hd2
    (by linarith) (by linarith) (by rw [h2Λ]; linarith) (by rw [h2Λ]; linarith) (by linarith)

/-- the arithmetic of near-optimality -/
lemma near_arith {K h c Λ τ ζ J0 S L : ℝ} (hK : K = 4 * h + 1) (hc : 0 < c) (hΛ : 0 < Λ)
    (hh : 1 ≤ h) (hτ0 : 0 ≤ τ) (_hτ : τ ≤ 1 / 12)
    (hN : (1 / c) * J0 + S ≤ (1 + ζ) * K / (8 * c * Λ ^ 2))
    (hJ0 : (1 - τ) / (8 * Λ ^ 2) ≤ J0)
    (hS : h * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)) ≤ S)
    (hSL : L + (h - 1) * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)) ≤ S) :
    J0 ≤ (1 + ζ * K + 48 * h * τ) / (8 * Λ ^ 2)
      ∧ Λ ^ 2 * (c * L) ≤ 1 / 2 + (ζ * K + τ + 48 * h * τ) / 8 := by
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have h6 : 1 - 12 * τ ≤ (1 - 6 * τ) ^ 2 := by nlinarith
  constructor
  · have k : (1 / c) * J0 ≤ (1 + ζ) * K / (8 * c * Λ ^ 2)
        - h * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)) := by linarith
    have e1 : c * ((1 / c) * J0) = J0 := by field_simp
    have e2 : c * ((1 + ζ) * K / (8 * c * Λ ^ 2) - h * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)))
        = ((1 + ζ) * K - 4 * h * (1 - 6 * τ) ^ 2) / (8 * Λ ^ 2) := by field_simp; ring
    have k2 := mul_le_mul_of_nonneg_left k hc.le
    rw [e1, e2] at k2
    refine le_trans k2 ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hK]; nlinarith
  · have k : L ≤ (1 + ζ) * K / (8 * c * Λ ^ 2) - (1 / c) * ((1 - τ) / (8 * Λ ^ 2))
        - (h - 1) * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hJ0 (show (0:ℝ) ≤ 1 / c by positivity)
      linarith
    have k2 := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ Λ ^ 2 * c by positivity)
    have e2 : Λ ^ 2 * c * ((1 + ζ) * K / (8 * c * Λ ^ 2) - (1 / c) * ((1 - τ) / (8 * Λ ^ 2))
        - (h - 1) * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)))
        = ((1 + ζ) * K - (1 - τ) - 4 * (h - 1) * (1 - 6 * τ) ^ 2) / 8 := by field_simp; ring
    rw [e2] at k2
    have e3 : Λ ^ 2 * c * L = Λ ^ 2 * (c * L) := by ring
    rw [e3] at k2
    refine le_trans k2 ?_
    rw [hK]; nlinarith

end AxayCO
