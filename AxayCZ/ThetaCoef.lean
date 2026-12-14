/-
  AxayCZ.ThetaCoef — the coefficient conditions of `ThetaCore.bal_core5Lθ` at `L = a/c`, `θ = s/c`.
  Prepared with an AI Assistant.

  * `coef5θ`: `θ·2(γ/L)/a + 4β/a + γ/(2a) ≤ γ/a − θγ/(2L²)` when `β ≤ γ/16` and
    `8θ/L + 2θa/L² ≤ 1`.
  * `coefMθ`: `2(a/(a − 1))β/a ≤ θ(γ/L − 2β)/L` when `β(2/(a − 1) + 2θ/L) ≤ θγ/L²`.
  * `prop128_core`: for `L = a/c`, `θ = s/c` (`0 < s ≤ c`, `c ≥ 1`), `a ≥ max(12c, 2s(c + 4))` and
    `β ≤ scγ/(2a(2 + s))` (the Case-A condition of section 23), the θ-core gives
    `J ≥ scγ²/(2a² + sc(a − 1)) + W₁ + Out + …`, the head constant of Proposition 12.8″.
-/
import AxayCZ.ThetaCore

open MeasureTheory Set

noncomputable section

namespace Asym

lemma coef5θ {a L θ γ β : ℝ} (ha : 0 < a) (hL : 0 < L) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ)
    (hβ : β ≤ γ / 16) (hcond : 8 * (θ / L) + 2 * a * (θ / L ^ 2) ≤ 1) :
    θ * (2 * (γ / L) * (1 / a)) + 2 * (2 * β) * (1 / a) + γ / (2 * a)
      ≤ 2 / a * (γ - γ / 2) - θ * (γ / 2 / L ^ 2) := by
  set u := θ / L with hu
  set v := θ / L ^ 2 with hv
  have e1 : θ * (2 * (γ / L) * (1 / a)) = 2 * γ * u / a := by rw [hu]; field_simp
  have e2 : θ * (γ / 2 / L ^ 2) = γ * v / 2 := by rw [hv]; field_simp
  rw [e1, e2]
  have h1 : γ * (2 * a * v) ≤ γ * (1 - 8 * u) := mul_le_mul_of_nonneg_left (by linarith) hγ
  have key : 2 * γ * u + 4 * β + γ / 2 + a * (γ * v / 2) ≤ γ := by nlinarith
  have e3 : 2 / a * (γ - γ / 2) - γ * v / 2 - (2 * γ * u / a + 2 * (2 * β) * (1 / a) + γ / (2 * a))
      = (γ - (2 * γ * u + 4 * β + γ / 2 + a * (γ * v / 2))) / a := by field_simp; ring
  have : 0 ≤ (γ - (2 * γ * u + 4 * β + γ / 2 + a * (γ * v / 2))) / a :=
    div_nonneg (by linarith) ha.le
  linarith

lemma coefMθ {a L θ γ β : ℝ} (ha : 1 < a) (hL : 0 < L)
    (hcond : β * (2 / (a - 1) + 2 * (θ / L)) ≤ θ * γ / L ^ 2) :
    2 * (a / (a - 1)) * β * (1 / a) ≤ θ * ((γ / L - 2 * β) * (1 / L)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  have e1 : 2 * (a / (a - 1)) * β * (1 / a) = β * (2 / (a - 1)) := by field_simp
  have e2 : θ * ((γ / L - 2 * β) * (1 / L)) = θ * γ / L ^ 2 - β * (2 * (θ / L)) := by
    field_simp
  rw [e1, e2]; nlinarith

set_option maxHeartbeats 1000000 in
/-- **Proposition 12.8″, core** at `L = a/c`, `θ = s/c` -/
theorem prop128_core {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) {a c s γ top : ℝ}
    (hc1 : 1 ≤ c) (hs0 : 0 < s) (hsc : s ≤ c) (ha12 : 12 * c ≤ a) (has : 2 * s * (c + 4) ≤ a)
    (ha24 : 24 ≤ a) (hγ : 2 / 5 ≤ γ) (hbal : Q (rd a μ q) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd a μ q) (a / c / 2) - γ) ≤ a / c / 2)
    (hβA : γ - Q (rd a μ q) γ ≤ s * c * γ / (2 * a * (2 + s)))
    (hg : (1 - 1 / a) * (∫ x in (2 * γ)..(a / c / 2), q x) ≤ γ / 8)
    (htop1 : 2 * γ ≤ top) {X Out W1 J : ℝ}
    (hX : Q (rd a μ q) (a / c / 2) ^ 2 - (∫ t in (0:ℝ)..(a / c / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(a / c / 2), max (Pf (rd a μ q) (a / c / 2) - Pf (rd a μ q) t) 0) + Out ≤ X)
    (hJ : X + s / c * (∫ ω in (0:ℝ)..(top / (a / c)), μ (a / c * ω) * max (Pf (rd a μ q) ω) 0)
      + W1 ≤ J) :
    s * c * γ ^ 2 / (2 * a ^ 2 + s * c * (a - 1)) + W1 + Out
        + (γ / 3) * ((1 - 1 / a) * ∫ x in (0:ℝ)..(γ / 2), (1 - q x))
        + γ * ((1 - 1 / a) * ∫ x in (2 * γ)..(a / c / 2), q x)
        + γ / (2 * a) * (∫ x in (0:ℝ)..(γ / 2), (1 - μ x))
        + s / c * ((2 * γ / (a / c) - 2 * (top / (a / c) - Q (rd a μ q) (top / (a / c))))
            * ((1 / (a / c)) * ∫ x in (2 * γ)..top, μ x))
      ≤ J := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hγ0 : 0 < γ := by linarith
  set L := a / c with hLdef
  set θ := s / c with hθdef
  have hL12 : 12 ≤ L := by rw [hLdef, le_div_iff₀ hc0]; linarith
  have hL0 : 0 < L := by linarith
  have hθ0 : 0 < θ := div_pos hs0 hc0
  have hθ1 : θ ≤ 1 := by rw [hθdef, div_le_one hc0]; exact hsc
  set β := γ - Q (rd a μ q) γ with hβdef
  have hr : Col (rd a μ q) := Col.rd (by linarith) hμ hq
  have hβ0 : 0 ≤ β := by have := Q_le hr hγ0.le; rw [hβdef]; linarith
  -- `scγ/(2a(2+s)) ≤ γ/16`
  have hD : 0 < 2 * a * (2 + s) := by positivity
  have hβ16 : β ≤ γ / 16 := by
    have : s * c * γ / (2 * a * (2 + s)) ≤ γ / 16 := by
      rw [div_le_div_iff₀ hD (by norm_num)]
      have h1 : 8 * s * c ≤ a * (2 + s) := by nlinarith
      nlinarith
    linarith
  have hβ8 : β ≤ γ / 8 := by linarith
  -- the two conditions at `L = a/c`, `θ = s/c`
  have hu : θ / L = s / a := by rw [hθdef, hLdef]; field_simp
  have hv : θ / L ^ 2 = s * c / a ^ 2 := by rw [hθdef, hLdef]; field_simp
  have hcond5 : 8 * (θ / L) + 2 * a * (θ / L ^ 2) ≤ 1 := by
    rw [hu, hv]
    have e : 8 * (s / a) + 2 * a * (s * c / a ^ 2) = 2 * s * (c + 4) / a := by field_simp; ring
    rw [e, div_le_one ha0]; exact has
  have hcondM : β * (2 / (a - 1) + 2 * (θ / L)) ≤ θ * γ / L ^ 2 := by
    have e : θ * γ / L ^ 2 = γ * (θ / L ^ 2) := by ring
    rw [e, hu, hv]
    have h21 : 2 / (a - 1) ≤ 4 / a := by
      rw [div_le_div_iff₀ (by linarith) ha0]; linarith
    have hsum : 2 / (a - 1) + 2 * (s / a) ≤ 2 * (2 + s) / a := by
      have : 4 / a + 2 * (s / a) = 2 * (2 + s) / a := by field_simp; ring
      linarith
    have hb : β * (2 * (2 + s) / a) ≤ γ * (s * c / a ^ 2) := by
      have e2 : γ * (s * c / a ^ 2) = (s * c * γ / (2 * a * (2 + s))) * (2 * (2 + s) / a) := by
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right hβA (by positivity)
    have := mul_le_mul_of_nonneg_left hsum hβ0
    linarith
  have h5 := coef5θ ha0 hL0 hθ0.le hγ0.le hβ16 hcond5
  have hM := coefMθ (by linarith) hL0 hcondM
  have hcore := bal_core5Lθ hμ hq ha24 hL12 hθ0 hθ1 hγ hbal hY hβ8 h5 hM hg htop1 hX hJ
  have hconst : θ * γ ^ 2 / (2 * L ^ 2 + θ * (a - 1)) = s * c * γ ^ 2 / (2 * a ^ 2 + s * c * (a - 1)) := by
    rw [hθdef, hLdef]
    have h1 : 0 < 2 * a ^ 2 + s * c * (a - 1) := by nlinarith
    field_simp
  rw [hconst] at hcore
  exact hcore

end Asym
