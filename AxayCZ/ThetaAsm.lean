/-
  AxayCZ.ThetaAsm — Proposition 12.8″ (Case A, c ≥ 3): the head and the blue part together.
  Prepared with an AI Assistant.

  `prop128_two` joins `ThetaCoef.prop128_core` (the head, with `top = 1`) and `ThetaBlue.H5θ`
  (the blue part) exactly as `C2X4.prop_G5_two_lt` joins `bal_core5_two` and `H5_two` for c = 2.
  With `L = a/c`, `θ = s/c`, `K = 2L²/a = 2a/c²` and the Case-A conditions
  `β(γ) ≤ scγ/(2a(2 + s))` and `δ = 1/2 − γ ≤ cγ/(4a)` (for c = 2 this is the condition
  `δ ≤ γ/(2a)` of `prop_G5_two_lt`), every error of the blue part is paid by a credit of the head:
    J ≥ scγ²/(2a² + sc(a − 1)) + θK(1 − 2γ)²/(2(K + θ)) + Out.
  `X`, `Out`, `J` stay abstract, as in `prop128_core`: the self-class inputs `hX`, `hJ` are the
  next step.
-/
import AxayCZ.ThetaBlue
import AxayCZ.ThetaCoef

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Proposition 12.8″, Case A, for the self classes (head + blue part)** -/
theorem prop128_two (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a c s γ : ℝ}
    (hc1 : 1 ≤ c) (hs0 : 0 < s) (hsc : s ≤ c) (ha12 : 12 * c ≤ a) (has : 2 * s * (c + 4) ≤ a)
    (ha24 : 24 ≤ a) (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / c / 2) - γ) ≤ a / c / 2)
    (hβA : γ - Q (rd a (avg μ0 μ1) (avg q0 q1)) γ ≤ s * c * γ / (2 * a * (2 + s)))
    (hg : (1 - 1 / a) * (∫ x in (2 * γ)..(a / c / 2), avg q0 q1 x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * (a / c) * γ) (2 * (a / c / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω)
    {X Out J : ℝ}
    (hX : Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / c / 2) ^ 2
      - (∫ t in (0:ℝ)..(a / c / 2), max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) t) 0)
      - (∫ t in (0:ℝ)..(a / c / 2), max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) (a / c / 2)
          - Pf (rd a (avg μ0 μ1) (avg q0 q1)) t) 0) + Out ≤ X)
    (hJ : X + s / c * (∫ ω in (0:ℝ)..(1 / (a / c)),
          avg μ0 μ1 (a / c * ω) * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
      + (s / c * (∫ ω in (2 * γ)..1, (1 - avg μ0 μ1 (a / c * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + ∫ ω in (a / c / 2)..(2 * (a / c / 2)),
            min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω)
              (BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω)) ≤ J) :
    s * c * γ ^ 2 / (2 * a ^ 2 + s * c * (a - 1))
      + s / c * (2 * (a / c) ^ 2 / a) * (1 - 2 * γ) ^ 2 / (2 * (2 * (a / c) ^ 2 / a + s / c))
      + Out ≤ J := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hγ0 : 0 < γ := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have hL12 : 12 ≤ a / c := by rw [le_div_iff₀ hc0]; linarith
  have hθ0 : 0 < s / c := div_pos hs0 hc0
  have hθ1 : s / c ≤ 1 := by rw [div_le_one hc0]; exact hsc
  have hcore := prop128_core hμ hq hc1 hs0 hsc ha12 has ha24 hγ hbal hY hβA hg
    (top := 1) (by linarith) hX hJ
  have hH := H5θ hμ0 hq0 hμ1 hq1 ha1 (L := a / c) (θ := s / c) (by linarith) hθ0 hγ hγ2 hbal hext
  set μ := avg μ0 μ1 with hμd
  set q := avg q0 q1 with hqd
  set r := rd a μ q with hrdef
  set L := a / c with hLd
  set θ := s / c with hθd
  set M := ∫ x in (2 * γ)..1, μ x with hM
  set g := (1 - 1 / a) * ∫ x in (2 * γ)..(L / 2), q x with hgdef
  set β := γ - Q r γ with hβd
  set β₂ := L * (1 - 2 * γ) - Q r (L * (1 - 2 * γ)) with hβ₂
  set β₁ := 1 / L - Q r (1 / L) with hβ₁
  set N2 := ∫ x in (0:ℝ)..(γ / 2), (1 - μ x) with hN2
  set Bc := (1 - 1 / a) * ∫ x in (0:ℝ)..(γ / 2), (1 - q x) with hBc
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) (fun x _ => hμ.nonneg x)
  have hL2 : 2 * γ ≤ L / 2 := by have := Q_nonneg hr (show (0:ℝ) ≤ L / 2 by positivity); linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg hL2 (fun x _ => hq.nonneg x))
  have hN20 : 0 ≤ N2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by linarith [hμ.le_one x])
  have hBc0 : 0 ≤ Bc := mul_nonneg hk1
    (intervalIntegral.integral_nonneg (by linarith) (fun x _ => by linarith [hq.le_one x]))
  have hL1 : 1 / L = c / a := by rw [hLd]; field_simp
  have hw0 : 0 ≤ 1 - 2 * γ := by linarith
  have hw : 1 - 2 * γ ≤ c * γ / (2 * a) := by
    have : c * γ / (4 * a) * 2 = c * γ / (2 * a) := by field_simp; ring
    linarith
  -- `β ≤ cγ/(2a)`
  have hβc : β ≤ c * γ / (2 * a) := by
    have h1 : s * c * γ / (2 * a * (2 + s)) ≤ c * γ / (2 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ c * γ * (2 * a) := by positivity
      nlinarith
    linarith
  -- (1) the `M` part: `θ·2(1 − 2γ)(1/a)M ≤ θ(2γ/L − 2β₁)(1/L)M`
  have hβ₁le : β₁ ≤ β := by
    apply blue_mono hr
    rw [hL1, div_le_iff₀ ha0]; nlinarith
  have k1 : θ * (2 * (1 - 2 * γ) * ((1 / a) * M))
      ≤ θ * ((2 * γ / L - 2 * β₁) * ((1 / L) * M)) := by
    apply mul_le_mul_of_nonneg_left _ hθ0.le
    have e1 : (2 * γ / L - 2 * β₁) * ((1 / L) * M) = (2 * γ * (c / a) - 2 * β₁) * (c / a) * M := by
      rw [show 2 * γ / L = 2 * γ * (1 / L) by ring, hL1]; ring
    have e2 : 2 * (1 - 2 * γ) * ((1 / a) * M) = 2 * (1 - 2 * γ) * (1 / a) * M := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hM0
    -- `2w/a ≤ (2γc/a − 2β₁)c/a`, from `w ≤ cγ/(2a)` and `β₁ ≤ cγ/(2a)`, `c ≥ 1`
    have hca : 0 ≤ c / a := by positivity
    have hA : 2 * (1 - 2 * γ) * (1 / a) ≤ c * γ / a * (1 / a) := by
      have : 2 * (1 - 2 * γ) ≤ c * γ / a := by
        have e : c * γ / (2 * a) * 2 = c * γ / a := by field_simp
        linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hB : c * γ / a * (1 / a) ≤ (2 * γ * (c / a) - 2 * β₁) * (c / a) := by
      have h3 : c * γ / a ≤ 2 * γ * (c / a) - 2 * β₁ := by
        have e : c * γ / (2 * a) * 2 = c * γ / a := by field_simp
        have e' : 2 * γ * (c / a) = 2 * (c * γ / a) := by ring
        linarith
      have h4 : 1 / a ≤ c / a := div_le_div_of_nonneg_right hc1 ha0.le
      have h5 : 0 ≤ c * γ / a := by positivity
      calc c * γ / a * (1 / a) ≤ c * γ / a * (c / a) := mul_le_mul_of_nonneg_left h4 h5
        _ ≤ (2 * γ * (c / a) - 2 * β₁) * (c / a) := mul_le_mul_of_nonneg_right h3 hca
    linarith
  -- (2) the far red non-multiples: `θ·2(1 − 2γ)g ≤ γg`
  have k2 : θ * (2 * (1 - 2 * γ) * g) ≤ γ * g := by
    have h2 : c * γ / (2 * a) ≤ γ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hw2 : 2 * (1 - 2 * γ) ≤ γ := by linarith only [hw, h2, hγ0]
    have h1 : θ * (2 * (1 - 2 * γ)) ≤ 2 * (1 - 2 * γ) :=
      mul_le_of_le_one_left (by linarith only [hw0]) hθ1
    calc θ * (2 * (1 - 2 * γ) * g) = (θ * (2 * (1 - 2 * γ))) * g := by ring
      _ ≤ γ * g := mul_le_mul_of_nonneg_right (le_trans h1 hw2) hg0
  -- (3) the blue mass below `L(1 − 2γ) ≤ γ/2`
  have hLw : L * (1 - 2 * γ) ≤ γ / 2 := by
    have : L * (1 - 2 * γ) ≤ L * (c * γ / (2 * a)) := mul_le_mul_of_nonneg_left hw (by positivity)
    have e : L * (c * γ / (2 * a)) = γ / 2 := by rw [hLd]; field_simp
    linarith
  have hβ₂le : β₂ ≤ (1 / a) * N2 + Bc := by
    have hb := blue_mono hr hLw
    have hs := blue_split hμ hq (γ / 2) (a := a)
    rw [← hrdef] at hs
    rw [hβ₂, hN2, hBc]; linarith
  have k3 : 2 * L / a * (1 - 2 * γ) * β₂ ≤ γ / 3 * Bc + γ / (2 * a) * N2 := by
    have hβ₂0 : 0 ≤ β₂ := by have := Q_le hr (show 0 ≤ L * (1 - 2 * γ) by positivity); rw [hβ₂]; linarith
    have h2L : 2 * L / a = 2 / c := by rw [hLd]; field_simp
    have hcoef : 2 * L / a * (1 - 2 * γ) ≤ γ / a := by
      rw [h2L]
      have : 2 / c * (1 - 2 * γ) ≤ 2 / c * (c * γ / (2 * a)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      have e : 2 / c * (c * γ / (2 * a)) = γ / a := by field_simp
      linarith
    have h1 : 2 * L / a * (1 - 2 * γ) * β₂ ≤ γ / a * ((1 / a) * N2 + Bc) :=
      le_trans (mul_le_mul_of_nonneg_right hcoef hβ₂0)
        (mul_le_mul_of_nonneg_left hβ₂le (by positivity))
    have h2 : γ / a * Bc ≤ γ / 3 * Bc :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hγ0.le (by norm_num) (by linarith)) hBc0
    have h3 : γ / a * ((1 / a) * N2) ≤ γ / (2 * a) * N2 := by
      have e : γ / a * ((1 / a) * N2) = (γ / a ^ 2) * N2 := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_right _ hN20
      exact div_le_div_of_nonneg_left hγ0.le (by positivity) (by nlinarith only [ha24])
    have e : γ / a * ((1 / a) * N2 + Bc) = γ / a * ((1 / a) * N2) + γ / a * Bc := by ring
    linarith
  have e : θ * (2 * (1 - 2 * γ) * ((1 / a) * M + g))
      = θ * (2 * (1 - 2 * γ) * ((1 / a) * M)) + θ * (2 * (1 - 2 * γ) * g) := by ring
  have e1 : (1 : ℝ) / L = 1 / (a / c) := by rw [hLd]
  linarith
