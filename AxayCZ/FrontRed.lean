/-
  AxayCZ.FrontRed — the front red mass of a red-first class is small.

  * `front_red` : `RedFirst q Y b e`, `a ≥ 1` give `Q (rd a μ q) Y ≤ Y/a + b + e`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanBracket

open MeasureTheory Set Asym

noncomputable section

namespace AxayBath

variable {μ q : ℝ → ℝ}

lemma Q_rd_le {a : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {Y : ℝ} (hY : 0 ≤ Y) :
    Q (rd a μ q) Y ≤ Y / a + Q q Y := by
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have ha0 : 0 < a := by linarith
  have hle : Q (rd a μ q) Y ≤ ∫ ξ in (0:ℝ)..Y, (μ ξ / a + q ξ) :=
    intervalIntegral.integral_mono_on hY (ii_col hr 0 Y)
      (((ii_col hμ 0 Y).div_const a).add (ii_col hq 0 Y))
      (fun ξ _ => by
        unfold rd
        have h0 := hq.nonneg ξ
        have : 0 ≤ 1 / a * q ξ := by positivity
        linarith)
  rw [intervalIntegral.integral_add ((ii_col hμ 0 Y).div_const a) (ii_col hq 0 Y),
    intervalIntegral.integral_div] at hle
  have hμY : ∫ ξ in (0:ℝ)..Y, μ ξ ≤ Y := Q_le hμ hY
  have : (∫ ξ in (0:ℝ)..Y, μ ξ) / a ≤ Y / a := by gcongr
  unfold Q at *
  linarith

/-- **front red mass** -/
theorem front_red {a : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {Y b e : ℝ}
    (h : RedFirst q Y b e) : Q (rd a μ q) Y ≤ Y / a + b + e := by
  obtain ⟨hb0, hbY, herr⟩ := h
  have hY : 0 ≤ Y := le_trans hb0 hbY
  have h1 := Q_rd_le ha hμ hq hY
  have h2 : Q q b ≤ b := Q_le hq hb0
  linarith

end AxayBath
