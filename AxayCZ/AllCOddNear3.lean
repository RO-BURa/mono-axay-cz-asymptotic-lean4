/-
  AxayCZ.AllCOddNear3 — the generic branch step: from a small self ledger and a local
  red-first threshold `B ≈ ½`, the self colour is red-first on all of `[0, Λ/2]` near `B`,
  and its balance point `γ` lies in `[2/5, 3/5]` (so (P5) `γ ≤ 1` holds).
-/
import AxayCZ.AllCOddSelf

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

theorem branch_struct (ha : 4000 ≤ a) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) {Λ M B δ : ℝ}
    (hΛ : 8 ≤ Λ) (hM : 1 ≤ M) (hMΛ : 2 * M / Λ ≤ 1 / 1000)
    (hJ : AxayCK.JK a Λ μ q μ q ρ ≤ M / (8 * Λ ^ 2))
    (hB1 : 49 / 100 ≤ B) (hB2 : 2 * B ≤ 21 / 20) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hS : (B - Q q B) + (Q q (2 * B) - Q q B) ≤ δ) :
    ∃ b γ, RedFirst q (Λ / 2) b (2 * M / Λ)
      ∧ b - B ≤ δ + 2 * M / Λ ∧ B - b ≤ δ + 2 * M / Λ
      ∧ Q (rd a μ q) (2 * γ) = γ ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5 := by
  have hΛ0 : 0 < Λ := by linarith
  have ha4 : 4 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have he0 : 0 ≤ 2 * M / Λ := by positivity
  obtain ⟨b, hb⟩ := self_global ha4 hμ hq hρ hΛ0 hM hJ
  have h2BY : 2 * B ≤ Λ / 2 := by linarith
  have hBig : δ + 2 * M / Λ < B := by linarith
  rcases hb with hRF | hBF
  · obtain ⟨hc1, hc2⟩ := orient_red_close hq (by linarith) h2BY hS hRF hBig
    have hb1 : 48 / 100 ≤ b := by linarith
    have hb2 : b ≤ 53 / 100 := by linarith
    have hba : b / a ≤ 1 / 4000 := by
      rw [div_le_iff₀ ha0]; nlinarith
    have hκb : 2 * (2 * (2 * M / Λ) + 2 * b / a) ≤ b := by
      have : 2 * b / a = 2 * (b / a) := by ring
      linarith
    have hκY : 2 * (b + (2 * (2 * M / Λ) + 2 * b / a)) ≤ Λ / 2 := by
      have : 2 * b / a = 2 * (b / a) := by ring
      linarith
    obtain ⟨γ, hγ, hγ1, hγ2⟩ := balance_point ha4 hμ hq hRF hκb hκY
    have : 2 * b / a = 2 * (b / a) := by ring
    exact ⟨b, γ, hRF, hc1, hc2, hγ, by linarith, by linarith⟩
  · exact (orient_blue_false hq (by linarith) h2BY hS hBF hBig).elim

end AxayCO
