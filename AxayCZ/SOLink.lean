/-
  AxayCZ.SOLink — the self-class bound in the form that decomposition (A) supplies.

  In c²J ≥ T₀ + T₁ + T₂ + T₃ (odd c) the self class contributes T₀ = E_λ(r₀) and, through
  cc ≥ μ₀/c and 1 − cc ≥ ν₀/c, the weight 1/c = λ/a on its tied red multiples near 0 and on its
  tied blue multiples beyond 2γ. With the c = 1 lemma W0_bound at length λ this gives the
  self-class Proposition G′ with exactly these three quantities on the right.
-/
import AxayCZ.SOSelfFar

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- the red-near-0 term of `self_G_lt` is paid by the weighted tied red multiples (W0_bound at
  length `L`, weight `L/a ≤ 1`) -/
lemma self_W0 (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {L c : ℝ} (hL : 1 ≤ L) (hLa : L ≤ a)
    (hc : 0 ≤ c) :
    (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x) - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L))
      ≤ (L / a) * ∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0 := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hW := W0_bound (a := L) hμ hr hL hc
  have hLa0 : 0 ≤ L / a := by positivity
  have hLa1 : L / a ≤ 1 := by rw [div_le_one ha0]; exact hLa
  have hW' := mul_le_mul_of_nonneg_left hW hLa0
  have e1 : ∫ x in (0:ℝ)..c, μ x * (x / L) = (1 / L) * ∫ x in (0:ℝ)..c, μ x * x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _; simp only; ring
  rw [e1] at hW'
  have hβ0 : 0 ≤ c / L - Q (rd a μ q) (c / L) := by
    have := Q_le hr (show (0:ℝ) ≤ c / L by positivity); linarith
  set B := 2 * (c / L) * (c / L - Q (rd a μ q) (c / L)) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBL : L / a * B ≤ B := by have := mul_le_mul_of_nonneg_right hLa1 hB0; linarith
  have e2 : L / a * (1 / L * (1 / L * ∫ x in (0:ℝ)..c, μ x * x) - B)
      = (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x) - L / a * B := by
    field_simp
  rw [e2] at hW'
  linarith

/-- **Self-class link.** The self-class Proposition G′ (`c < 1/2`) with its right side written
  through the three quantities that decomposition (A) gives the self class: `E_L`, the
  weighted tied red multiples on `[0, c/L]` and the weighted tied blue multiples on `[2c, 1]`. -/
theorem self_G_lt_link (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 200 ≤ L)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    (hG : Q (rd a μ q) (L / 2) ≤ c + 1) (hE : E L (rd a μ q) ≤ 1) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
      ≤ E L (rd a μ q)
        + (L / a) * (∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0)
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  have h1 := self_G_lt_far hμ hq ha hL hLa hc hc2 hδ hbal hY hβ hg hG hE
  have h2 := self_W0 hμ hq (by linarith) (by linarith) hLa (by linarith : (0:ℝ) ≤ c)
  linarith

/-- the same for `c ≥ 1/2` (no deficit term) -/
theorem self_G_ge_link (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 12 ≤ L)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) :
    c ^ 2 / (a * (2 * L + 1))
      ≤ E L (rd a μ q) + (L / a) * ∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0 := by
  have h1 := self_G_ge hμ hq ha hL hc hbal hY hβ hg
  have h2 := self_W0 hμ hq (by linarith) (by linarith) hLa (by linarith : (0:ℝ) ≤ c)
  linarith

/-- **Pointwise allocation in T₃.** If the tied colour is the average `cc = (m₀ + S)/k` of `k ≥ 1`
  class colours (`m₀` the self class, `S` the sum of the others, all in `[0, 1]`) and the
  linear part satisfies `X ≥ P − e` (`e ≥ 0`), then the self class receives
  `(m₀/k)(P₊ − e)` and the others keep `(S/k)·X₊`; likewise for the blue side with `X ≤ P + e`. -/
lemma T3_alloc_red {k m₀ S X P e : ℝ} (hk : 0 < k) (hm₀ : 0 ≤ m₀) (hS : 0 ≤ S)
    (he : 0 ≤ e) (hXP : P - e ≤ X) :
    (m₀ / k) * (max P 0 - e) + (S / k) * max X 0 ≤ ((m₀ + S) / k) * max X 0 := by
  have h1 : max P 0 - e ≤ max X 0 := by
    rcases le_total P 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right X 0]
    · rw [max_eq_left h]; linarith [le_max_left X 0]
  have hm : 0 ≤ m₀ / k := by positivity
  have := mul_le_mul_of_nonneg_left h1 hm
  have e : ((m₀ + S) / k) * max X 0 = (m₀ / k) * max X 0 + (S / k) * max X 0 := by ring
  linarith

lemma T3_alloc_blue {k n₀ S X P e : ℝ} (hk : 0 < k) (hn₀ : 0 ≤ n₀) (hS : 0 ≤ S)
    (he : 0 ≤ e) (hXP : X ≤ P + e) :
    (n₀ / k) * (max (-P) 0 - e) + (S / k) * max (-X) 0 ≤ ((n₀ + S) / k) * max (-X) 0 :=
  T3_alloc_red (P := -P) (X := -X) hk hn₀ hS he (by linarith)

end Asym
