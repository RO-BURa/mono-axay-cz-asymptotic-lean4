/-
  AxayCZ.SOSelfGE — `self_G_lt_link_g` without the hypothesis `E L r ≤ 1`.
  If `E L r > 1` the inequality holds outright: its left side is below `1/2` and every other term
  on its right side is nonnegative.
-/
import AxayCZ.SOSelfG

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

lemma int_mul_sub_le (hμ : Col μ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ s in c..(2 * c), μ s * (s - c) ≤ c * c := by
  have hle : c ≤ 2 * c := by linarith
  have hi : IntervalIntegrable (fun s => μ s * (s - c)) volume c (2 * c) := by
    apply ii_of_bound_on (hμ.meas.mul (measurable_id.sub measurable_const)) hle (C := c)
    intro x hx
    have h0 := hμ.nonneg x
    have h1 := hμ.le_one x
    show |μ x * (x - c)| ≤ c
    rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
  have := intervalIntegral.integral_mono_on hle hi intervalIntegrable_const
    (fun x hx => show μ x * (x - c) ≤ c by nlinarith [hμ.nonneg x, hμ.le_one x, hx.1, hx.2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

set_option maxHeartbeats 1000000 in
theorem self_G_lt_link_gE (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 200 ≤ L)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    (hG : Q (rd a μ q) (L / 2) ≤ c + 1) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a μ q c + BlueOne a L μ q
        + (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ E L (rd a μ q)
        + (L / a) * (∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0)
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  by_cases hE : E L (rd a μ q) ≤ 1
  · exact self_G_lt_link_g hμ hq ha hL hLa hc hc2 hδ hbal hY hβ hg hG hE
  push Not at hE
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hc0 : 0 ≤ c := by linarith
  -- right side extras are nonnegative
  have hLa0 : 0 ≤ L / a := by positivity
  have I1 : 0 ≤ ∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0 :=
    intervalIntegral.integral_nonneg (by positivity)
      (fun ω _ => mul_nonneg (hμ.nonneg _) (le_max_right _ _))
  have I2 : 0 ≤ ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun ω _ => mul_nonneg (by linarith [hμ.le_one (L * ω)]) (le_max_right _ _))
  have R1 : 0 ≤ (L / a) * (∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0) :=
    mul_nonneg hLa0 I1
  have R2 : 0 ≤ (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 :=
    mul_nonneg hLa0 I2
  -- left side is small
  have t1 : c ^ 2 / (a * (2 * L + 1)) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hLa1 : L / a ≤ 1 := by rw [div_le_one ha0]; exact hLa
  have hk0 : 0 ≤ 1 - 2 / a := by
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
  have hμI0 : 0 ≤ ∫ s in c..(2 * c), μ s * (s - c) :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun s hs => mul_nonneg (hμ.nonneg s) (by linarith [hs.1]))
  have hqI0 : 0 ≤ ∫ s in c..(2 * c), q s * (s - c) :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun s hs => mul_nonneg (hq.nonneg s) (by linarith [hs.1]))
  have t3 : RedLin a μ q c ≤ 2 / 5 := by
    unfold RedLin
    have e2a : 2 / a ≤ 1 / 6 := by rw [div_le_iff₀ ha0]; linarith
    have e2 : 2 / a * (∫ s in c..(2 * c), μ s * (s - c)) ≤ 1 / 6 * (c * c) := by
      have : 0 ≤ 2 / a := by positivity
      nlinarith
    have e3k1 : 1 - 1 / a ≤ 1 := by linarith [show 0 ≤ 1 / a by positivity]
    have e3m : (1 - 1 / a) * (∫ s in c..(2 * c), q s * (s - c)) ≤ ∫ s in c..(2 * c), q s * (s - c) :=
      mul_le_of_le_one_left hqI0 e3k1
    have e3 : 2 * (1 - 1 / a) * (∫ s in c..(2 * c), q s * (s - c)) ≤ 2 * (c * c) := by
      have : 2 * (1 - 1 / a) * (∫ s in c..(2 * c), q s * (s - c))
          = 2 * ((1 - 1 / a) * (∫ s in c..(2 * c), q s * (s - c))) := by ring
      linarith
    have hcc : c * c ≤ 1 / 4 := by nlinarith
    linarith only [e2, e3, hcc]
  have t4 : BlueOne a L μ q ≤ 1 / 100 := by
    unfold BlueOne
    have hQ0 : 0 ≤ Q (rd a μ q) (1 / L) := Q_nonneg hr (by positivity)
    have h1L : 1 / L ≤ 1 / 200 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have h1L0 : 0 ≤ 1 / L := by positivity
    nlinarith
  have t5 : (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s) ≤ 1 / 50 := by
    have g0 : 0 ≤ (1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s := by
      apply mul_nonneg
      · have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
        linarith
      · exact intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s)
    have : (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s) ≤ (c / 2) * (c / 8) :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    nlinarith
  linarith only [t1, t2, t3, t4, t5, R1, R2, hE]

end Asym
