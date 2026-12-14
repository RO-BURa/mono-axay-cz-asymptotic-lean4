/-
  AxayCZ.C2X4 — the exact lower bound for c = 2, part 4: Proposition G‴ for two classes (case A)
  and its minimum.

    prop_G5_two_ge : `c ≥ 1/2`  ⟹  J2 ≥ c²/(2(a/2)² + a − 1)
    prop_G5_two_lt : `c < 1/2`, `1/2 − c ≤ c/(2a)`, `RRe2 ≤ BBe2` on `[ac, a/2]`
                      ⟹  J2 ≥ c²/(2(a/2)² + a − 1) + (a/2)(1 − 2c)²/(2(a/2 + 1))
  (`c²/(2(a/2)² + a − 1) = 2c²/(a² + 2a − 2)` and `(a/2)(1 − 2c)²/(2(a/2 + 1)) = a(1 − 2c)²/(2(a + 2))`.)
-/
import AxayCZ.C2X3

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a : ℝ}

/-- **Proposition G‴ for c = 2, `c ≥ 1/2`** -/
theorem prop_G5_two_ge (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c : ℝ} (hc : 1 / 2 ≤ c)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ5 : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8) :
    c ^ 2 / (2 * (a / 2) ^ 2 + a - 1) ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have hY0 : 0 ≤ a / 2 / 2 := by positivity
  have h2c : 2 * c ≤ a / 2 / 2 := by have := Q_nonneg hr hY0; linarith
  have htop2 : 2 * c / (a / 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hcore := bal_core5_two hμ0 hq0 hμ1 hq1 hρ ha (c := c) (v := 1) (top := 2 * c) (by linarith)
    hbal hY hβ5 hg le_rfl htop2 le_rfl
  have hext := int_min_RRe2_nonneg (Col.rd ha1 hμ0 hq0) (Col.rd ha1 hμ1 hq1) hY0
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - avg q0 q1 s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  have hb2 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  have hb3 : 0 ≤ c / (2 * a) * (∫ s in (0:ℝ)..(c / 2), (1 - avg μ0 μ1 s)) :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hμ.le_one s]))
  simp only [intervalIntegral.integral_same, add_zero, mul_zero] at hcore
  linarith

/-- **Proposition G‴ for c = 2, `c < 1/2`** -/
theorem prop_G5_two_lt (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / (2 * a))
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ5 : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) :
    c ^ 2 / (2 * (a / 2) ^ 2 + a - 1) + a / 2 * (1 - 2 * c) ^ 2 / (2 * (a / 2 + 1))
      ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have htop2 : 1 / (a / 2) ≤ 2 * c := by
    have : 1 / (a / 2) = 2 / a := by field_simp
    rw [this, div_le_iff₀ ha0]; nlinarith
  have hcore := bal_core5_two hμ0 hq0 hμ1 hq1 hρ ha (c := c) (v := 2 * c) (top := 1) hc
    hbal hY hβ5 hg (by linarith) htop2 (by linarith)
  have hH := H5_two hμ0 hq0 hμ1 hq1 (by linarith) hc hc2 hbal hext
  set μ := avg μ0 μ1 with hμd
  set q := avg q0 q1 with hqd
  set r := rd a μ q with hrdef
  set M := ∫ s in (2 * c)..1, μ s with hM
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(a / 2 / 2), q s with hgdef
  set β₂ := a / 2 * (1 - 2 * c) - Q r (a / 2 * (1 - 2 * c)) with hβ₂
  set β₁ := 1 / (a / 2) - Q r (1 / (a / 2)) with hβ₁
  set N2 := ∫ s in (0:ℝ)..(c / 2), (1 - μ s) with hN2
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s)
  have h2c : 2 * c ≤ a / 2 / 2 := by
    have := Q_nonneg hr (show (0:ℝ) ≤ a / 2 / 2 by positivity); linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hN20 : 0 ≤ N2 := intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hμ.le_one s])
  have hBc0 : 0 ≤ Bc := mul_nonneg hk1
    (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s]))
  have hw : 2 * (1 - 2 * c) ≤ 2 * c / a := by
    have : c / (2 * a) * 4 = 2 * c / a := by field_simp; ring
    linarith
  -- the multiples in `[2c, 1]`: `W₀` on `[2c/L, 1/L]` pays `2(1 − 2c)(1/a)M`
  have hβ₁le : β₁ ≤ c / (5 * a) := by
    have := blue_mono hr (show 1 / (a / 2) ≤ c by
      have : 1 / (a / 2) = 2 / a := by field_simp
      rw [this, div_le_iff₀ ha0]; nlinarith)
    rw [hβ₁]; linarith
  have k1 : 2 * (1 - 2 * c) * ((1 / a) * M)
      ≤ (2 * c / (a / 2) - 2 * β₁) * ((1 / (a / 2)) * M) := by
    have e1 : (2 * c / (a / 2) - 2 * β₁) * ((1 / (a / 2)) * M) = (4 * c / a - 2 * β₁) * (2 / a) * M := by
      field_simp; ring
    have e2 : 2 * (1 - 2 * c) * ((1 / a) * M) = (1 - 2 * c) * (2 / a) * M := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hM0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hw1 : 1 - 2 * c ≤ c / a := by
      have : 2 * c / a = 2 * (c / a) := by ring
      linarith
    have h5 : c / (5 * a) ≤ c / a := div_le_div_of_nonneg_left hc0.le ha0 (by linarith)
    have e4 : 4 * c / a = 4 * (c / a) := by ring
    have hca : 0 ≤ c / a := by positivity
    linarith
  -- far red non-multiples
  have k2 : 2 * (1 - 2 * c) * g ≤ c * g := by
    apply mul_le_mul_of_nonneg_right _ hg0
    have : 2 * c / a ≤ c := by rw [div_le_iff₀ ha0]; nlinarith
    linarith
  -- the blue mass below `(a/2)(1 − 2c) ≤ c/2`
  have hβ₂le : β₂ ≤ (1 / a) * N2 + Bc := by
    have hb := blue_mono hr (show a / 2 * (1 - 2 * c) ≤ c / 2 by
      have : a / 2 * (1 - 2 * c) ≤ a / 2 * (c / a) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : c / (2 * a) * 2 = c / a := by field_simp
        linarith
      have e : a / 2 * (c / a) = c / 2 := by field_simp
      linarith)
    have hs := blue_split hμ hq (c / 2) (a := a)
    rw [← hrdef] at hs
    rw [hβ₂, hN2, hBc]; linarith
  have k3 : (1 - 2 * c) * β₂ ≤ c / 3 * Bc + c / (2 * a) * N2 := by
    have hw1 : (1 - 2 * c) ≤ c / a := by
      have : c / (2 * a) * 2 = c / a := by field_simp
      linarith
    have h1 : (1 - 2 * c) * β₂ ≤ c / a * ((1 / a) * N2 + Bc) := by
      have hw0 : 0 ≤ 1 - 2 * c := by linarith
      calc (1 - 2 * c) * β₂ ≤ (1 - 2 * c) * ((1 / a) * N2 + Bc) :=
            mul_le_mul_of_nonneg_left hβ₂le hw0
        _ ≤ c / a * ((1 / a) * N2 + Bc) :=
            mul_le_mul_of_nonneg_right hw1 (by positivity)
    have h2 : c / a * Bc ≤ c / 3 * Bc := by
      apply mul_le_mul_of_nonneg_right _ hBc0
      exact div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith)
    have h3 : c / a * ((1 / a) * N2) ≤ c / (2 * a) * N2 := by
      have e : c / a * ((1 / a) * N2) = (c / a ^ 2) * N2 := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_right _ hN20
      exact div_le_div_of_nonneg_left hc0.le (by positivity) (by nlinarith only [ha])
    have e : c / a * ((1 / a) * N2 + Bc) = c / a * ((1 / a) * N2) + c / a * Bc := by ring
    linarith
  have e : 2 * (1 - 2 * c) * ((1 / a) * M + g)
      = 2 * (1 - 2 * c) * ((1 / a) * M) + 2 * (1 - 2 * c) * g := by ring
  have e2 : (2 * c / (a / 2) - 2 * β₁) * ((1 / (a / 2)) * M)
      = (2 * c / (a / 2) - 2 * (1 / (a / 2) - Q r (1 / (a / 2)))) * ((1 / (a / 2)) * M) := by rw [hβ₁]
  linarith

end AxayC2
