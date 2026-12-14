/-
  c = 2, case A closed: the minimum of the case-A bound is exactly `a/(2 D₂)`.
-/
import AxayCZ.C2X4
import AxayCZ.C2StarJ

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {a : ℝ} {μ0 q0 μ1 q1 ρ : ℝ → ℝ}

/-- `min_c [c²/p + K(1 − 2c)²/q] = K/(q + 4Kp)`; the difference times `pq(q + 4Kp)` is
  `(c(q + 4Kp) − 2Kp)²` -/
lemma min_quad {p q K : ℝ} (hp : 0 < p) (hq : 0 < q) (hK : 0 < K) (c : ℝ) :
    K / (q + 4 * K * p) ≤ c ^ 2 / p + K * (1 - 2 * c) ^ 2 / q := by
  have hD : 0 < q + 4 * K * p := by positivity
  rw [div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ hD (by positivity)]
  nlinarith [sq_nonneg (c * (q + 4 * K * p) - 2 * K * p), mul_pos hp hq, mul_pos hK hp]

lemma D2_eq (a : ℝ) :
    D2 a = 2 * (a / 2 + 1) + 4 * (a / 2) * (2 * (a / 2) ^ 2 + a - 1) := by unfold D2; ring

lemma D2_pos (ha : 1 ≤ a) : 0 < D2 a := by unfold D2; nlinarith

/-- case-A minimum, `c < 1/2` branch -/
lemma caseA_lt_arith_two (ha : 2 ≤ a) (c : ℝ) :
    a / (2 * D2 a) ≤ c ^ 2 / (2 * (a / 2) ^ 2 + a - 1) + a / 2 * (1 - 2 * c) ^ 2 / (2 * (a / 2 + 1)) := by
  have hp : 0 < 2 * (a / 2) ^ 2 + a - 1 := by nlinarith
  have h := min_quad hp (by positivity : (0:ℝ) < 2 * (a / 2 + 1)) (by positivity : (0:ℝ) < a / 2) c
  rw [← D2_eq] at h
  have e : a / (2 * D2 a) = a / 2 / D2 a := by
    have := D2_pos (by linarith : (1:ℝ) ≤ a); field_simp
  rw [e]; exact h

/-- case-A minimum, `c ≥ 1/2` branch -/
lemma caseA_ge_arith_two (ha : 2 ≤ a) {c : ℝ} (hc : 1 / 2 ≤ c) :
    a / (2 * D2 a) ≤ c ^ 2 / (2 * (a / 2) ^ 2 + a - 1) := by
  have hp : 0 < 2 * (a / 2) ^ 2 + a - 1 := by nlinarith
  have hD := D2_pos (by linarith : (1:ℝ) ≤ a)
  rw [div_le_div_iff₀ (by positivity) hp]
  unfold D2 at hD ⊢
  nlinarith [mul_le_mul hc hc (by norm_num) (by linarith)]

/-- **Case A for c = 2 (two classes): `J2 ≥ a/(2 D₂)`.** -/
theorem caseA_two (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c)
    (hδ : c < 1 / 2 → 1 / 2 - c ≤ c / (2 * a))
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ5 : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8)
    (hext : c < 1 / 2 → ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) :
    a / (2 * D2 a) ≤ J2 a μ0 q0 μ1 q1 ρ := by
  rcases le_or_gt (1 / 2) c with h | h
  · exact (caseA_ge_arith_two (by linarith) h).trans
      (prop_G5_two_ge hμ0 hq0 hμ1 hq1 hρ ha h hbal hY hβ5 hg)
  · exact (caseA_lt_arith_two (by linarith) c).trans
      (prop_G5_two_lt hμ0 hq0 hμ1 hq1 hρ ha hc h (hδ h) hbal hY hβ5 hg (hext h))

end AxayC2
