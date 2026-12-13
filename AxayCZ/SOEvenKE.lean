/-
  AxayCZ.SOEvenKE — `self_G_lt_link_evenK_g` without the hypothesis `E₂ L r₀ r₁ ≤ 1`.
  If `E₂ > 1` the inequality holds outright: its left side is below `1/2` and the other terms on
  its right side are nonnegative (as `Asym.self_G_lt_link_gE` for one class).
-/
import AxayCZ.SOEvenK
import AxayCZ.SOSelfGE

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 1000000 in
/-- **even c, γ < ½, link form, weight `k`, with no hypothesis on `E₂`.** -/
theorem self_G_lt_link_evenK_gE (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c k : ℝ} (hL : 200 ≤ L) (hk0 : 0 < k) (hk2 : k ≤ 2)
    (hLa : L ≤ a)
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8)
    (hG : Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) ≤ c + 1) :
    k * c ^ 2 / (a * (2 * L + k)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a (avg μ0 μ1) (avg q0 q1) c + BlueOne a L (avg μ0 μ1) (avg q0 q1)
        + (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1)
        + k * (L / a) * (∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
            * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + (L / a) * ∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
  by_cases hE : E2 L (rd a μ0 q0) (rd a μ1 q1) ≤ 1
  · exact self_G_lt_link_evenK_g hμ0 hq0 hμ1 hq1 ha hL hk0 hk2 hLa hc hc2 hδ hbal hY hβ hg hG hE
  push Not at hE
  have hμ := Col.avg hμ0 hμ1
  have hq := Col.avg hq0 hq1
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have hc0 : 0 ≤ c := by linarith
  have hLa0 : 0 ≤ L / a := by positivity
  have I1 : 0 ≤ ∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
      * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 :=
    intervalIntegral.integral_nonneg (by positivity)
      (fun ω _ => mul_nonneg (hμ.nonneg _) (le_max_right _ _))
  have I2 : 0 ≤ ∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω))
      * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun ω _ => mul_nonneg (by linarith [hμ.le_one (L * ω)]) (le_max_right _ _))
  have R1 : 0 ≤ k * (L / a) * (∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
      * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0) := by positivity
  have R2 : 0 ≤ (L / a) * ∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω))
      * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := mul_nonneg hLa0 I2
  have t1 : k * c ^ 2 / (a * (2 * L + k)) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hLa1 : L / a ≤ 1 := by rw [div_le_one ha0]; exact hLa
  have hk0' : 0 ≤ 1 - 2 / a := by
    have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  have hk1 : 1 - 2 / a ≤ 1 := by linarith [show 0 ≤ 2 / a by positivity]
  set d := 2 * (1 / 2 - c) - (1 / 2 - c) / L with hd
  have hdL : 0 ≤ (1 / 2 - c) / L := div_nonneg (by linarith) hL0.le
  have hdL1 : (1 / 2 - c) / L ≤ 1 / 2 - c := by
    rw [div_le_iff₀ hL0]; nlinarith
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d ≤ 1 / 5 := by rw [hd]; linarith
  have hd2 : d ^ 2 ≤ 1 / 25 := by nlinarith
  have t2 : (L / a) * ((1 - 2 / a) * d ^ 2 / 2) ≤ 1 / 50 := by
    have e1 : (1 - 2 / a) * d ^ 2 / 2 ≤ 1 / 50 := by nlinarith [sq_nonneg d]
    have e0 : 0 ≤ (1 - 2 / a) * d ^ 2 / 2 := by positivity
    nlinarith
  have hμI := int_mul_sub_le hμ hc0
  have hqI := int_mul_sub_le hq hc0
  have hqI0 : 0 ≤ ∫ s in c..(2 * c), avg q0 q1 s * (s - c) :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun s hs => mul_nonneg (hq.nonneg s) (by linarith [hs.1]))
  have hμI0 : 0 ≤ ∫ s in c..(2 * c), avg μ0 μ1 s * (s - c) :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun s hs => mul_nonneg (hμ.nonneg s) (by linarith [hs.1]))
  have t3 : RedLin a (avg μ0 μ1) (avg q0 q1) c ≤ 2 / 5 := by
    unfold RedLin
    have e2a : 2 / a ≤ 1 / 6 := by rw [div_le_iff₀ ha0]; linarith
    have e2 : 2 / a * (∫ s in c..(2 * c), avg μ0 μ1 s * (s - c)) ≤ 1 / 6 * (c * c) := by
      have : 0 ≤ 2 / a := by positivity
      nlinarith
    have e3k1 : 1 - 1 / a ≤ 1 := by linarith [show 0 ≤ 1 / a by positivity]
    have e3m : (1 - 1 / a) * (∫ s in c..(2 * c), avg q0 q1 s * (s - c))
        ≤ ∫ s in c..(2 * c), avg q0 q1 s * (s - c) := mul_le_of_le_one_left hqI0 e3k1
    have e3 : 2 * (1 - 1 / a) * (∫ s in c..(2 * c), avg q0 q1 s * (s - c)) ≤ 2 * (c * c) := by
      have : 2 * (1 - 1 / a) * (∫ s in c..(2 * c), avg q0 q1 s * (s - c))
          = 2 * ((1 - 1 / a) * (∫ s in c..(2 * c), avg q0 q1 s * (s - c))) := by ring
      linarith
    have hcc : c * c ≤ 1 / 4 := by nlinarith
    linarith only [e2, e3, hcc]
  have t4 : BlueOne a L (avg μ0 μ1) (avg q0 q1) ≤ 1 / 100 := by
    unfold BlueOne
    have hQ0 : 0 ≤ Q (rd a (avg μ0 μ1) (avg q0 q1)) (1 / L) := Q_nonneg hr (by positivity)
    have h1L : 1 / L ≤ 1 / 200 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have h1L0 : 0 ≤ 1 / L := by positivity
    nlinarith
  have t5 : (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ 1 / 50 := by
    have g0 : 0 ≤ (1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s := by
      apply mul_nonneg
      · have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
        linarith
      · exact intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s)
    have : (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ (c / 2) * (c / 8) :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    nlinarith
  linarith only [t1, t2, t3, t4, t5, R1, R2, hE]

end AxayC2
