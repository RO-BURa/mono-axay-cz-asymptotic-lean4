/-
  AxayCZ.HeadC — the head lemma 12.6″ of the c ≥ 3 lower-bound notes, for every c.

  With `s = gcd(2, c)` self classes (here any `s > 0`) and any `c > 0` (here `k`), the multiples'
  trade-off on `[0, γ]` (here `g`) in the units of J (with its factor `1/c`):
    `(s/c²)·(∫₀^γ (μ x·x·(s c/a²) + (2/a)(1 − μ x)(γ − x)) + N(γ)²/(a(a − 1)))
        ≥ κ_c γ²,  κ_c = s²/(c(2a² + s c(a − 1)))`.
  It is `phi5L_excess` (C2X2) at the length `L = a/√(s c)` with `T₁ = 0`.
-/
import AxayCZ.C2X2

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ : ℝ → ℝ} {a : ℝ}

theorem head_tradeoff_c (hμ : Col μ) (ha : 1 < a) {s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    {g : ℝ} (hg : 0 ≤ g) :
    s ^ 2 * g ^ 2 / (k * (2 * a ^ 2 + s * k * (a - 1)))
      ≤ s / k ^ 2 * ((∫ x in (0:ℝ)..g, (μ x * x * (s * k / a ^ 2) + 2 / a * (1 - μ x) * (g - x)))
        + (∫ x in (0:ℝ)..g, (1 - μ x)) ^ 2 / (a * (a - 1))) := by
  have ha0 : 0 < a := by linarith
  have hsk : 0 < s * k := mul_pos hs hk
  set L := a / Real.sqrt (s * k) with hLdef
  have hsq : 0 < Real.sqrt (s * k) := Real.sqrt_pos.mpr hsk
  have hL : 0 < L := div_pos ha0 hsq
  have hL2 : L ^ 2 = a ^ 2 / (s * k) := by
    rw [hLdef, div_pow, Real.sq_sqrt hsk.le]
  have h := phi5L_excess hμ ha hL hg (le_refl 0) hg
  simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h
  have hint : (∫ x in (0:ℝ)..g, (μ x * x / L ^ 2 + 2 / a * (1 - μ x) * (g - x)))
      = ∫ x in (0:ℝ)..g, (μ x * x * (s * k / a ^ 2) + 2 / a * (1 - μ x) * (g - x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    rw [hL2]; field_simp
  rw [hint] at h
  have hD : 0 < 2 * a ^ 2 + s * k * (a - 1) := by nlinarith
  have hlhs : s ^ 2 * g ^ 2 / (k * (2 * a ^ 2 + s * k * (a - 1)))
      = s / k ^ 2 * (g ^ 2 / (2 * L ^ 2 + a - 1)) := by
    have hden : 2 * L ^ 2 + a - 1 = (2 * a ^ 2 + s * k * (a - 1)) / (s * k) := by
      rw [hL2]; field_simp; ring
    rw [hden, div_div_eq_mul_div]
    have hk2 : k ^ 2 ≠ 0 := by positivity
    have hD0 : (2 * a ^ 2 + s * k * (a - 1)) ≠ 0 := hD.ne'
    field_simp
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Asym
