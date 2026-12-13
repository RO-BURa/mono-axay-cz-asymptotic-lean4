/-
  AxayCZ.SOLedgerEdge — the ledger when `ε₁` is not small.

  `lemmaRT_selfg` needs the first shell `ξ = max(16nk/a, 4ε₁)` to fit below `1/6`. When
  `4ε₁ ≥ 1/6`, i.e. `(2γ − 1)₊ + 2F ≥ 1/24`, no shell is needed:
  * if `(2γ − 1)₊ ≥ 1/48`, the slope term is `0` (`2n/a ≤ k/(2a) ≤ (2γ − 1)₊/8` for `a ≥ 192k`);
  * otherwise `2F > 1/48`, so the far red `g ≥ 1/192`, and the kept far-red term
    `(γ/2)·g ≥ 1/960` pays the whole slope term `≤ 32n²/a² ≤ 2k²/a²`.
  The window loss is paid by the window excess as in the bathtub path (`G ≤ t`).
-/
import AxayCZ.SOLedgerG

open MeasureTheory Set Finset

noncomputable section

namespace AxayCO

theorem slope_edge {a k n γ F U g : ℝ} (hk : 1 ≤ k) (ha : 192 * k ≤ a)
    (hn0 : 0 ≤ n) (hn : n ≤ k / 4) (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g)
    (hε : 1 / 24 ≤ max (2 * γ - 1) 0 + 2 * F)
    (hF : F ≤ (U - 2 * γ) / a + g) (hU : U - 2 * γ ≤ 1 / 2) :
    slopeR a n γ ≤ γ / 2 * g := by
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have hgγ : 0 ≤ γ / 2 * g := by positivity
  rcases le_or_gt (1 / 48) (max (2 * γ - 1) 0) with h | h
  · have h2n : 2 * n / a ≤ max (2 * γ - 1) 0 / 8 := by
      rw [div_le_iff₀ ha0]
      have : 2 * n ≤ k / 2 := by linarith
      nlinarith
    have : max (2 * n / a - max (2 * γ - 1) 0 / 8) 0 = 0 := max_eq_right (by linarith)
    unfold slopeR; rw [this]; simp; exact hgγ
  · have hF1 : 1 / 96 < F := by linarith
    have hUa : (U - 2 * γ) / a ≤ 1 / 384 := by
      rw [div_le_iff₀ ha0]; nlinarith
    have hg1 : 1 / 192 ≤ g := by linarith
    have hS := slopeR_le (γ := γ) ha0 hn0
    have hn2 : n ^ 2 ≤ k ^ 2 / 16 := by nlinarith
    have hka : 32 * n ^ 2 / a ^ 2 ≤ 1 / 960 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have : 1 / 960 ≤ γ / 2 * g := by nlinarith
    linarith

/-- **window form.** -/
theorem lemmaRT_edge {ι : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    {a k γ F U g D : ℝ} (hk : 1 ≤ k) (ha : 192 * k ≤ a) (hD : 0 ≤ D)
    (_iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * (t - G i t)) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hn0 : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) (hn : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g)
    (hε : 1 / 24 ≤ max (2 * γ - 1) 0 + 2 * F)
    (hF : F ≤ (U - 2 * γ) / a + g) (hU : U - 2 * γ ≤ 1 / 2) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a + γ / 2 * g := by
  have ha0 : 0 < a := by linarith
  have hW : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t) := by
    apply Finset.sum_nonneg
    intro i hi
    apply intervalIntegral.integral_nonneg hD
    intro t ht
    exact mul_nonneg (h0 i hi t ht) (by linarith [hGs i hi t ht])
  have h1 := slope_edge hk ha hn0 hn hγ hg0 hε hF hU
  have : 0 ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a := by positivity
  linarith

end AxayCO
