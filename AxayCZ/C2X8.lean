/-
  AxayCZ.C2X8 — the exact lower bound for c = 2: case C, the arithmetic of cases B and C, and
  the three cases combined into `J2 ≥ a/(2 D₂)` at a balanced point (localisation hypotheses
  still assumed).
-/
import AxayCZ.C2X7

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a : ℝ}

/-- **case C for c = 2** (`c < 1/2`, any `β ≤ c/8`):
  `J ≥ 2c²/(a(a + 2)) + β² + (1 − 1/a)²δ² − 4(1 − 1/a)δ²/a` -/
theorem prop_GC_two (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) :
    c ^ 2 / (2 * (a / 2) ^ 2 + a) + (c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c) ^ 2
        + (1 - 1 / a) ^ 2 * (1 / 2 - c) ^ 2 - 4 * (1 - 1 / a) * (1 / 2 - c) ^ 2 / a
      ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hk2 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                 linarith
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have hv0 : c / (a / 2) ≤ 2 * c := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcore := bal_coreB_two hμ0 hq0 hμ1 hq1 hρ ha (c := c) (v := 2 * c) hc hbal hY hβ hg hv0
    (by linarith)
  have hH := Hc_two hμ0 hq0 hμ1 hq1 (by linarith) hc hc2 hbal hext
  set μ := avg μ0 μ1 with hμd
  set q := avg q0 q1 with hqd
  set M := ∫ s in (2 * c)..1, μ s with hM
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(a / 2 / 2), q s with hgdef
  set δ := 1 / 2 - c with hδd
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  have hδ0 : 0 < δ := by linarith
  have hM1 : M ≤ 2 * δ := by
    have := intervalIntegral.integral_mono_on (by linarith : 2 * c ≤ 1) (ii_col hμ _ _)
      intervalIntegrable_const (fun s _ => hμ.le_one s)
    have e : 1 - 2 * c = 2 * δ := by rw [hδd]; ring
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    rw [hM]; linarith
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s)
  have h2c : 2 * c ≤ a / 2 / 2 := by
    have := Q_nonneg hr (show (0:ℝ) ≤ a / 2 / 2 by positivity); linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  have hBdc : Bd ≤ Bc := mul_le_mul_of_nonneg_left
    (int_sub_le (μ := fun s => 1 - q s) hq.compl le_rfl hδ0.le (by linarith)) hk1
  have hw : 0 ≤ 2 * (1 - 1 / a) * δ := by positivity
  have hw2 : 2 * (1 - 1 / a) * δ ≤ c / 6 := by
    have := mul_le_mul_of_nonneg_right hk2 (show 0 ≤ 2 * δ by linarith)
    linarith
  have k1 : 2 * (1 - 1 / a) * δ * ((1 / a) * M) ≤ 4 * (1 - 1 / a) * δ ^ 2 / a := by
    have : (1 / a) * M ≤ (1 / a) * (2 * δ) := mul_le_mul_of_nonneg_left hM1 (by positivity)
    have := mul_le_mul_of_nonneg_left this hw
    have e : 2 * (1 - 1 / a) * δ * ((1 / a) * (2 * δ)) = 4 * (1 - 1 / a) * δ ^ 2 / a := by ring
    linarith
  have k2 : 2 * (1 - 1 / a) * δ * g ≤ c * g := mul_le_mul_of_nonneg_right (by linarith) hg0
  have k3 : 2 * (1 - 1 / a) * δ * Bd ≤ c / 3 * Bc := by
    have := mul_le_mul hw2 hBdc hBd0 (by positivity)
    have hBc0 : 0 ≤ Bc := le_trans hBd0 hBdc
    nlinarith
  have e : 2 * (1 - 1 / a) * δ * ((1 / a) * M + g + Bd)
      = 2 * (1 - 1 / a) * δ * ((1 / a) * M) + 2 * (1 - 1 / a) * δ * g
        + 2 * (1 - 1 / a) * δ * Bd := by ring
  linarith

/-! ## The arithmetic -/

lemma P_ge (ha : 2 ≤ a) : a ^ 2 / 2 ≤ 2 * (a / 2) ^ 2 + a - 1 := by nlinarith

lemma D2_le_P (ha : 2 ≤ a) : a / (2 * D2 a) ≤ 1 / (4 * (2 * (a / 2) ^ 2 + a - 1)) := by
  have hD := D2_pos (by linarith : (1:ℝ) ≤ a)
  have hP : 0 < 2 * (a / 2) ^ 2 + a - 1 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold D2 at hD ⊢
  nlinarith

/-- `1/(4P) ≤ 1/(4(P + k)) + k/(4P²)` -/
lemma inv_shift {P k : ℝ} (hP : 0 < P) (hk : 0 ≤ k) :
    1 / (4 * P) ≤ 1 / (4 * (P + k)) + k / (4 * P ^ 2) := by
  have e : 1 / (4 * P) - 1 / (4 * (P + k)) = k / (4 * P * (P + k)) := by
    field_simp; ring
  have : k / (4 * P * (P + k)) ≤ k / (4 * P ^ 2) :=
    div_le_div_of_nonneg_left hk (by positivity) (by nlinarith)
  linarith

/-- case B, `c ≥ 1/2` -/
lemma caseB_ge_two (ha : 24 ≤ a) {c β : ℝ} (hc : 1 / 2 ≤ c) (hβ : c / (5 * a) < β) :
    a / (2 * D2 a) ≤ c ^ 2 / (2 * (a / 2) ^ 2 + a) + β ^ 2 := by
  have ha0 : 0 < a := by linarith
  set P := 2 * (a / 2) ^ 2 + a - 1 with hPd
  have hPa := P_ge (by linarith : (2:ℝ) ≤ a)
  rw [← hPd] at hPa
  have hP0 : 0 < P := by nlinarith
  have hDP := D2_le_P (by linarith : (2:ℝ) ≤ a)
  rw [← hPd] at hDP
  have e : 2 * (a / 2) ^ 2 + a = P + 1 := by rw [hPd]; ring
  rw [e]
  have h1 : 1 / (4 * (P + 1)) ≤ c ^ 2 / (P + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; have hc4 : 1 / 4 ≤ c ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc4 (show (0:ℝ) ≤ P + 1 by linarith)]
  have hb0 : 1 / (10 * a) ≤ β := by
    have : 1 / (10 * a) ≤ c / (5 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have h2 : 1 / (100 * a ^ 2) ≤ β ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hb0 2
    have e : (1 / (10 * a)) ^ 2 = 1 / (100 * a ^ 2) := by field_simp; try ring
    linarith
  have h3 := inv_shift hP0 (zero_le_one)
  have h4 : 1 / (4 * P ^ 2) ≤ 1 / (100 * a ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : a ^ 4 / 4 ≤ P ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hPa 2
      have e : (a ^ 2 / 2) ^ 2 = a ^ 4 / 4 := by ring
      linarith
    have ha2 : 100 ≤ a ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
    have e4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    nlinarith
  linarith

/-- case B, `c < 1/2` -/
lemma caseB_lt_two (ha : 100 ≤ a) {c β : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hβ : c / (5 * a) < β) :
    a / (2 * D2 a) ≤ c ^ 2 / (2 * (a / 2) ^ 2 + a) + β ^ 2
        + a / 2 * (1 - 2 * c) ^ 2 / (2 * (a / 2 + 1)) - 2 * (1 - 2 * c) ^ 2 / a - (1 - 2 * c) * β := by
  have ha0 : 0 < a := by linarith
  set P := 2 * (a / 2) ^ 2 + a - 1 with hPd
  have hPa := P_ge (by linarith : (2:ℝ) ≤ a)
  rw [← hPd] at hPa
  have hP0 : 0 < P := by nlinarith
  have hDP := D2_le_P (by linarith : (2:ℝ) ≤ a)
  rw [← hPd] at hDP
  have e : 2 * (a / 2) ^ 2 + a = P + 1 := by rw [hPd]; ring
  rw [e]
  set δ := 1 / 2 - c with hδd
  have hcδ : 1 - 2 * c = 2 * δ := by rw [hδd]; ring
  rw [hcδ]
  -- the δ² coefficient
  have hH : a / 2 * (2 * δ) ^ 2 / (2 * (a / 2 + 1)) - 2 * (2 * δ) ^ 2 / a ≥ 3 / 2 * δ ^ 2 := by
    have e1 : a / 2 * (2 * δ) ^ 2 / (2 * (a / 2 + 1)) = 2 * a / (a + 2) * δ ^ 2 := by
      field_simp; try ring
    have e2 : 2 * (2 * δ) ^ 2 / a = 8 / a * δ ^ 2 := by ring
    have k1 : 19 / 10 ≤ 2 * a / (a + 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    have k2 : 8 / a ≤ 1 / 10 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right k1 (sq_nonneg δ)
    have := mul_le_mul_of_nonneg_right k2 (sq_nonneg δ)
    nlinarith [sq_nonneg δ]
  -- `β² − 2δβ + (3/2)δ² ≥ β²/10 + δ²/3`
  have hq : β ^ 2 / 10 + δ ^ 2 / 3 ≤ β ^ 2 - 2 * δ * β + 3 / 2 * δ ^ 2 := by
    nlinarith [sq_nonneg (9 / 10 * β - δ)]
  -- `c²/(P + 1) + δ²/3 ≥ 1/(4(P + 4))`
  have hm := min_quad (p := P + 1) (q := 12) (K := 1) (by linarith) (by norm_num) one_pos c
  have e3 : (1:ℝ) / (12 + 4 * 1 * (P + 1)) = 1 / (4 * (P + 4)) := by ring_nf
  rw [e3] at hm
  have e4 : 1 * (1 - 2 * c) ^ 2 / 12 = δ ^ 2 / 3 := by rw [hcδ]; ring
  rw [e4] at hm
  -- the β² slack beats the shift
  have hb0 : 2 / (25 * a) ≤ β := by
    have : 2 / (25 * a) ≤ c / (5 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have h2 : 4 / (625 * a ^ 2) ≤ β ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hb0 2
    have e : (2 / (25 * a)) ^ 2 = 4 / (625 * a ^ 2) := by field_simp; try ring
    linarith
  have h3 := inv_shift hP0 (show (0:ℝ) ≤ 4 by norm_num)
  have h4 : 4 / (4 * P ^ 2) ≤ 4 / (6250 * a ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : a ^ 4 / 4 ≤ P ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hPa 2
      have e : (a ^ 2 / 2) ^ 2 = a ^ 4 / 4 := by ring
      linarith
    have ha2 : 6250 ≤ a ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
    have e4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    nlinarith
  have e5 : 4 / (6250 * a ^ 2) = (4 / (625 * a ^ 2)) / 10 := by field_simp; try ring
  linarith

/-- case C -/
lemma caseC_two (ha : 100 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hδ : c / (2 * a) < 1 / 2 - c) :
    a / (2 * D2 a) ≤ c ^ 2 / (2 * (a / 2) ^ 2 + a)
        + (1 - 1 / a) ^ 2 * (1 / 2 - c) ^ 2 - 4 * (1 - 1 / a) * (1 / 2 - c) ^ 2 / a := by
  have ha0 : 0 < a := by linarith
  set P := 2 * (a / 2) ^ 2 + a - 1 with hPd
  have hPa := P_ge (by linarith : (2:ℝ) ≤ a)
  rw [← hPd] at hPa
  have hP0 : 0 < P := by nlinarith
  have hDP := D2_le_P (by linarith : (2:ℝ) ≤ a)
  rw [← hPd] at hDP
  have e : 2 * (a / 2) ^ 2 + a = P + 1 := by rw [hPd]; ring
  rw [e]
  set δ := 1 / 2 - c with hδd
  have hcδ : c = 1 / 2 - δ := by rw [hδd]; ring
  have hδ0 : 0 < δ := by linarith
  -- the δ² coefficient is at least 1/2
  have hH : δ ^ 2 / 2 ≤ (1 - 1 / a) ^ 2 * δ ^ 2 - 4 * (1 - 1 / a) * δ ^ 2 / a := by
    set t := 1 / a with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 100 := by rw [ht, div_le_div_iff₀ ha0 (by norm_num)]; linarith
    have e1 : 4 * (1 - t) * δ ^ 2 / a = 4 * t * (1 - t) * δ ^ 2 := by rw [ht]; ring
    rw [e1]
    have : 1 / 2 ≤ (1 - t) ^ 2 - 4 * t * (1 - t) := by nlinarith
    nlinarith [sq_nonneg δ]
  -- `δ > 1/(5a)`
  have hδa : 1 / (5 * a) ≤ δ := by
    have : 1 / (5 * a) ≤ c / (2 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hP1 : 1 / (P + 1) ≤ 1 / (20 * a) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hcsq : (1 / 4 - δ) / (P + 1) ≤ c ^ 2 / (P + 1) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [hcδ]; nlinarith [sq_nonneg δ]
  have h3 := inv_shift hP0 (zero_le_one)
  have h4 : 1 / (4 * P ^ 2) ≤ 1 / (100 * a ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : a ^ 4 / 4 ≤ P ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hPa 2
      have e : (a ^ 2 / 2) ^ 2 = a ^ 4 / 4 := by ring
      linarith
    have ha2 : 100 ≤ a ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
    have e4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    nlinarith
  -- `δ²/2 − δ/(P + 1) ≥ δ/(20a) ≥ 1/(100a²)`
  have e2 : (1 / 4 - δ) / (P + 1) = 1 / (4 * (P + 1)) - δ * (1 / (P + 1)) := by
    field_simp; try ring
  have k1 : δ * (1 / (P + 1)) ≤ δ * (1 / (20 * a)) := mul_le_mul_of_nonneg_left hP1 hδ0.le
  have k2 : δ * (1 / (20 * a)) + 1 / (100 * a ^ 2) ≤ δ ^ 2 / 2 := by
    have e3 : 1 / (100 * a ^ 2) = (1 / (5 * a)) * (1 / (20 * a)) := by field_simp; try ring
    have e4 : 1 / (20 * a) = (1 / (5 * a)) / 4 := by field_simp; try ring
    rw [e3, e4]
    set u := 1 / (5 * a) with hu
    have hu0 : 0 ≤ u := by positivity
    nlinarith
  linarith

/-- **the exact bound at a balanced point, c = 2**: given the localisation of a balanced point
  `c` of the mean (`hY`, `hβ`, `hg`, `δ ≤ c/12` and `RRe2 ≤ BBe2` on `[ac, a/2]` when `c < 1/2`),
  `J2 ≥ a/(2 D₂)`; cases A, B and C. -/
theorem J2_ge_of_bal (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 100 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hca : c ≤ a / 2)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8)
    (hδ : c < 1 / 2 → 1 / 2 - c ≤ c / 12)
    (hext : c < 1 / 2 → ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) :
    a / (2 * D2 a) ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha24 : 24 ≤ a := by linarith
  set β := c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c with hβd
  rcases le_or_gt (1 / 2) c with hc2 | hc2
  · rcases le_or_gt β (c / (5 * a)) with hb | hb
    · exact caseA_two hμ0 hq0 hμ1 hq1 hρ ha24 hc (fun h => absurd h (not_lt.mpr hc2)) hbal hY hb hg
        (fun h => absurd h (not_lt.mpr hc2))
    · exact (caseB_ge_two ha24 hc2 hb).trans
        (prop_GB_two_ge hμ0 hq0 hμ1 hq1 hρ ha24 hc2 hca hbal hY hβ hg)
  · rcases le_or_gt (1 / 2 - c) (c / (2 * a)) with hd | hd
    · rcases le_or_gt β (c / (5 * a)) with hb | hb
      · exact caseA_two hμ0 hq0 hμ1 hq1 hρ ha24 hc (fun _ => hd) hbal hY hb hg hext
      · exact (caseB_lt_two ha hc hc2 hb).trans
          (prop_GB_two_lt hμ0 hq0 hμ1 hq1 hρ ha24 hc hc2 hd hbal hY hβ hg (hext hc2))
    · have h1 := caseC_two ha hc hc2 hd
      have h2 := prop_GC_two hμ0 hq0 hμ1 hq1 hρ ha24 hc hc2 (hδ hc2) hbal hY hβ hg (hext hc2)
      have h3 : 0 ≤ β ^ 2 := sq_nonneg _
      linarith

end AxayC2
