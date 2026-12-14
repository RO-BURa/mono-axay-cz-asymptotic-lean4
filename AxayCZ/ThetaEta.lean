/-
  AxayCZ.ThetaEta — Proposition 12.8″ (Case A, c ≥ 3) with the z colour of the pair multiples
  (section 24, the coupling C(η)).
  Prepared with an AI Assistant.

  * `prop128_ext_cr`, `prop128_self_cr`: `prop128_ext`, `prop128_self` with the leftover blue
    credits `(γ/3 − γ/a)B_q + (γ/(2a) − γ/a²)N₂` (on `[0, γ/2]`) kept in the conclusion.
  * `costK_eta_split`: for `χ = θμ̄ + (1 − θ)η`,
      ∫₀^Λ costK χ = ∫₀^Λ costK (θμ̄) + (1 − θ)∫₀¹ η(Λω)P̄(ω)   (exact).
  * `prop128_self_eta`: with `x₀ = X₀/Λ`, `X₀ ≤ Λγ/8` (the pair multiples' front),
      ∫₀^{a/c} costK (θμ̄ + (1 − θ)η) ≥ head + blue
         + (1 − θ)[∫₀^{x₀} η(Λω)ω + ∫_{x₀}^1 η(Λω)P̄(ω)],
    the front being paid from the leftover credits.
-/
import AxayCZ.ThetaSelf

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- `prop128_ext` with the leftover blue credits kept in the conclusion: the
  outer-pair term `Ext` of the half-square bound `hX` pays the blue part -/
theorem prop128_ext_cr (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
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
          - Pf (rd a (avg μ0 μ1) (avg q0 q1)) t) 0)
      + ((∫ ω in (a / c / 2)..(2 * (a / c / 2)),
            min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω)
              (BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω)) + Out) ≤ X)
    (hJ : X + s / c * (∫ ω in (0:ℝ)..(1 / (a / c)),
          avg μ0 μ1 (a / c * ω) * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
      + s / c * (∫ ω in (2 * γ)..1, (1 - avg μ0 μ1 (a / c * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0) ≤ J) :
    s * c * γ ^ 2 / (2 * a ^ 2 + s * c * (a - 1))
      + s / c * (2 * (a / c) ^ 2 / a) * (1 - 2 * γ) ^ 2 / (2 * (2 * (a / c) ^ 2 / a + s / c))
      + ((γ / 3 - γ / a) * ((1 - 1 / a) * ∫ x in (0:ℝ)..(γ / 2), (1 - avg q0 q1 x))
        + (γ / (2 * a) - γ / a ^ 2) * ∫ x in (0:ℝ)..(γ / 2), (1 - avg μ0 μ1 x))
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
  have k3 : 2 * L / a * (1 - 2 * γ) * β₂ ≤ γ / a * ((1 / a) * N2 + Bc) := by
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
    exact h1
  have eK : γ / a * ((1 / a) * N2 + Bc) = γ / a ^ 2 * N2 + γ / a * Bc := by ring
  have eL : (γ / 3 - γ / a) * Bc + (γ / (2 * a) - γ / a ^ 2) * N2
      = γ / 3 * Bc + γ / (2 * a) * N2 - (γ / a ^ 2 * N2 + γ / a * Bc) := by ring
  have e : θ * (2 * (1 - 2 * γ) * ((1 / a) * M + g))
      = θ * (2 * (1 - 2 * γ) * ((1 / a) * M)) + θ * (2 * (1 - 2 * γ) * g) := by ring
  have e1 : (1 : ℝ) / L = 1 / (a / c) := by rw [hLd]
  linarith

set_option maxHeartbeats 4000000 in
/-- `prop128_self` with the leftover blue credits kept in the conclusion -/
theorem prop128_self_cr (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {χ ρ : ℝ → ℝ} (hχ : Col χ) (hρ : Col ρ) {a c s γ : ℝ}
    (hc1 : 1 ≤ c) (hs0 : 0 < s) (hsc : s ≤ c) (ha12 : 12 * c ≤ a) (has : 2 * s * (c + 4) ≤ a)
    (ha24 : 24 ≤ a)
    (hχlo : ∀ x, s / c * avg μ0 μ1 x ≤ χ x)
    (hχhi : ∀ x, χ x ≤ s / c * avg μ0 μ1 x + (1 - s / c))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / c / 2) - γ) ≤ a / c / 2)
    (hβA : γ - Q (rd a (avg μ0 μ1) (avg q0 q1)) γ ≤ s * c * γ / (2 * a * (2 + s)))
    (hg : (1 - 1 / a) * (∫ x in (2 * γ)..(a / c / 2), avg q0 q1 x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * (a / c) * γ) (2 * (a / c / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω) :
    s * c * γ ^ 2 / (2 * a ^ 2 + s * c * (a - 1))
      + s / c * (2 * (a / c) ^ 2 / a) * (1 - 2 * γ) ^ 2 / (2 * (2 * (a / c) ^ 2 / a + s / c))
      + ((γ / 3 - γ / a) * ((1 - 1 / a) * ∫ x in (0:ℝ)..(γ / 2), (1 - avg q0 q1 x))
        + (γ / (2 * a) - γ / a ^ 2) * ∫ x in (0:ℝ)..(γ / 2), (1 - avg μ0 μ1 x))
      ≤ ∫ ω in (0:ℝ)..(a / c), AxayCK.costK (a / c) χ ρ (rd a μ0 q0) (rd a μ1 q1) ω := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have h0 : Col (rd a μ0 q0) := Col.rd ha1 hμ0 hq0
  have h1 : Col (rd a μ1 q1) := Col.rd ha1 hμ1 hq1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ (Col.avg hq0 hq1)
  have hL1 : 1 ≤ a / c := by rw [le_div_iff₀ hc0]; linarith
  have hθ0 : 0 ≤ s / c := (div_pos hs0 hc0).le
  -- the half-square bound (B2)
  have hX := E2_ge_half_ext h0 h1 (Y := a / c / 2) (by positivity)
  rw [avg_rd] at hX
  -- (B1)
  have hu : 1 / (a / c) ≤ 2 * γ := by
    have : 1 / (a / c) = c / a := by field_simp
    rw [this, div_le_iff₀ ha0]; nlinarith
  have hsplit := JKχ_ge_split hχ hρ h0 h1 hL1 (u := 1 / (a / c)) (v := 2 * γ) (by positivity) hu
    (by linarith)
  rw [avg_rd] at hsplit
  have hP1 : s / c * (∫ ω in (0:ℝ)..(1 / (a / c)),
        avg μ0 μ1 (a / c * ω) * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
      ≤ ∫ ω in (0:ℝ)..(1 / (a / c)), χ (a / c * ω) * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by positivity)
      ((ii_mu_pos (a := a / c) hμ hr _ _).const_mul _) (ii_mu_pos (a := a / c) hχ hr _ _)
    intro ω _
    have := hχlo (a / c * ω)
    have hp : 0 ≤ max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := le_max_right _ _
    nlinarith
  have hP2 : s / c * (∫ ω in (2 * γ)..1, (1 - avg μ0 μ1 (a / c * ω))
        * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
      ≤ ∫ ω in (2 * γ)..1, (1 - χ (a / c * ω)) * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((ii_nu_neg (a := a / c) hμ hr _ _).const_mul _) (ii_nu_neg (a := a / c) hχ hr _ _)
    intro ω _
    have := hχhi (a / c * ω)
    have hp : 0 ≤ max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := le_max_right _ _
    nlinarith
  have h := prop128_ext_cr hμ0 hq0 hμ1 hq1 hc1 hs0 hsc ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext
    (X := E2 (2 * (a / c / 2)) (rd a μ0 q0) (rd a μ1 q1)) (Out := 0)
    (J := ∫ ω in (0:ℝ)..(a / c), AxayCK.costK (a / c) χ ρ (rd a μ0 q0) (rd a μ1 q1) ω)
    (by rw [add_zero]; exact hX) (by rw [show 2 * (a / c / 2) = a / c by ring]; linarith)
  linarith


/-- a mix of two colours is a colour -/
lemma Col.mixθ {f g : ℝ → ℝ} (hf : Col f) (hg : Col g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Col (fun x => θ * f x + (1 - θ) * g x) :=
  ⟨(hf.meas.const_mul θ).add (hg.meas.const_mul (1 - θ)),
    fun x => add_nonneg (mul_nonneg h0 (hf.nonneg x)) (mul_nonneg (by linarith) (hg.nonneg x)),
    fun x => by
      have := mul_le_mul_of_nonneg_left (hf.le_one x) h0
      have := mul_le_mul_of_nonneg_left (hg.le_one x) (show 0 ≤ 1 - θ by linarith)
      linarith⟩

/-- the z colour enters `costK` linearly: `χ = θμ̄ + (1 − θ)η` gives the coupling term
  `(1 − θ)∫₀¹ η(Λω)P̄(ω)` exactly -/
theorem costK_eta_split {μ η ρ r0 r1 : ℝ → ℝ} (hμ : Col μ) (hη : Col η) (hρ : Col ρ)
    (h0 : Col r0) (h1 : Col r1) {θ Λ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hL1 : 1 ≤ Λ) :
    (∫ ω in (0:ℝ)..Λ, AxayCK.costK Λ (fun x => θ * μ x + (1 - θ) * η x) ρ r0 r1 ω)
      = (∫ ω in (0:ℝ)..Λ, AxayCK.costK Λ (fun x => θ * μ x) ρ r0 r1 ω)
        + (1 - θ) * ∫ ω in (0:ℝ)..1, η (Λ * ω) * Pf (avg r0 r1) ω := by
  have hχ := Col.mixθ hμ hη hθ0 hθ1
  have hχ0 : Col (fun x => θ * μ x) := by
    have := Col.mixθ hμ (show Col (fun _ : ℝ => (0:ℝ)) from
      ⟨measurable_const, fun _ => le_rfl, fun _ => zero_le_one⟩) hθ0 hθ1
    simpa using this
  have hr : Col (avg r0 r1) := Col.avg h0 h1
  have iA : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (AxayCK.costK Λ (fun x => θ * μ x + (1 - θ) * η x) ρ r0 r1) volume u v :=
    fun u v hu huv => AxayCK.ii_cost2K hχ hρ h0 h1 hu huv
  have iB : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (AxayCK.costK Λ (fun x => θ * μ x) ρ r0 r1) volume u v :=
    fun u v hu huv => AxayCK.ii_cost2K hχ0 hρ h0 h1 hu huv
  have hηm : Measurable (fun ω => η (Λ * ω)) := hη.meas.comp (measurable_const_mul Λ)
  have iC : IntervalIntegrable (fun ω => η (Λ * ω) * Pf (avg r0 r1) ω) volume 0 1 :=
    (ii_of_bound (C := 1) hηm (fun _ => hη.abs_le _) 0 1).mul_continuousOn
      (continuous_Pf hr).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (iA 0 1 le_rfl zero_le_one)
      (iA 1 Λ zero_le_one hL1),
    ← intervalIntegral.integral_add_adjacent_intervals (iB 0 1 le_rfl zero_le_one)
      (iB 1 Λ zero_le_one hL1)]
  have hfar : (∫ ω in (1:ℝ)..Λ, AxayCK.costK Λ (fun x => θ * μ x + (1 - θ) * η x) ρ r0 r1 ω)
      = ∫ ω in (1:ℝ)..Λ, AxayCK.costK Λ (fun x => θ * μ x) ρ r0 r1 ω := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [uIoc_of_le hL1] at hω
    unfold AxayCK.costK
    rw [if_neg (by linarith [hω.1]), if_neg (by linarith [hω.1])]
  have hnear : (∫ ω in (0:ℝ)..1, AxayCK.costK Λ (fun x => θ * μ x + (1 - θ) * η x) ρ r0 r1 ω)
      = (∫ ω in (0:ℝ)..1, AxayCK.costK Λ (fun x => θ * μ x) ρ r0 r1 ω)
        + ∫ ω in (0:ℝ)..1, (1 - θ) * (η (Λ * ω) * Pf (avg r0 r1) ω) := by
    rw [← intervalIntegral.integral_add (iB 0 1 le_rfl zero_le_one) (iC.const_mul _)]
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [uIcc_of_le zero_le_one] at hω
    have hP : Pf (avg r0 r1) ω = RR2 r0 r1 ω - BB2 r0 r1 ω := by
      have h := RR2_sub_BB2 h0 h1 ω; unfold Pf; linarith
    simp only
    unfold AxayCK.costK
    rw [if_pos hω.2, if_pos hω.2, hP]
    ring
  rw [hfar, hnear, intervalIntegral.integral_const_mul]
  ring

set_option maxHeartbeats 4000000 in
/-- **Proposition 12.8″ for the self classes with the coupling term**: for the z colour
  `χ = θμ̄ + (1 − θ)η` (η the colour of the pair multiples), the self functional is at least the
  bound of `prop128_self` plus the coupling `(1 − θ)∫₀¹ η(Λω)P̄`, where on the front `[0, X₀/Λ]`
  (`X₀ ≤ Λγ/8`) the coupling is paid in full at `P̄ = ω`, i.e. as if the self classes were red
  there: the self colour on the front no longer enters the pair side. -/
theorem prop128_self_eta (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {η ρ : ℝ → ℝ} (hη : Col η) (hρ : Col ρ) {a c s γ X₀ : ℝ}
    (hc1 : 1 ≤ c) (hs0 : 0 < s) (hsc : s ≤ c) (ha12 : 12 * c ≤ a) (has : 2 * s * (c + 4) ≤ a)
    (ha24 : 24 ≤ a)
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / c / 2) - γ) ≤ a / c / 2)
    (hβA : γ - Q (rd a (avg μ0 μ1) (avg q0 q1)) γ ≤ s * c * γ / (2 * a * (2 + s)))
    (hg : (1 - 1 / a) * (∫ x in (2 * γ)..(a / c / 2), avg q0 q1 x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * (a / c) * γ) (2 * (a / c / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ a / c * γ / 8) :
    s * c * γ ^ 2 / (2 * a ^ 2 + s * c * (a - 1))
      + s / c * (2 * (a / c) ^ 2 / a) * (1 - 2 * γ) ^ 2 / (2 * (2 * (a / c) ^ 2 / a + s / c))
      + (1 - s / c) * ((∫ ω in (0:ℝ)..(X₀ / (a / c)), η (a / c * ω) * ω)
          + ∫ ω in (X₀ / (a / c))..1, η (a / c * ω) * Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω)
      ≤ ∫ ω in (0:ℝ)..(a / c), AxayCK.costK (a / c)
          (fun x => s / c * avg μ0 μ1 x + (1 - s / c) * η x) ρ (rd a μ0 q0) (rd a μ1 q1) ω := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hγ0 : 0 < γ := by linarith
  have h0 : Col (rd a μ0 q0) := Col.rd ha1 hμ0 hq0
  have h1 : Col (rd a μ1 q1) := Col.rd ha1 hμ1 hq1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have hL1 : 1 ≤ a / c := by rw [le_div_iff₀ hc0]; linarith
  have hθ0 : 0 ≤ s / c := (div_pos hs0 hc0).le
  have hθ1 : s / c ≤ 1 := by rw [div_le_one hc0]; exact hsc
  have hχ0 : Col (fun x => s / c * avg μ0 μ1 x) := by
    have := Col.mixθ hμ (show Col (fun _ : ℝ => (0:ℝ)) from
      ⟨measurable_const, fun _ => le_rfl, fun _ => zero_le_one⟩) hθ0 hθ1
    simpa using this
  -- the self functional at `χ₀ = θμ̄`, with the leftover credits
  have hself := prop128_self_cr hμ0 hq0 hμ1 hq1 hχ0 hρ hc1 hs0 hsc ha12 has ha24
    (fun x => le_rfl) (fun x => le_add_of_nonneg_right (by linarith)) hγ hγ2 hδ hbal hY hβA hg hext
  have hsplit := costK_eta_split hμ hη hρ h0 h1 hθ0 hθ1 hL1
  rw [avg_rd] at hsplit
  set L := a / c with hLd
  set θ := s / c with hθd
  set r := rd a (avg μ0 μ1) (avg q0 q1) with hrd
  set x0 := X₀ / L with hx0d
  set N2 := ∫ x in (0:ℝ)..(γ / 2), (1 - avg μ0 μ1 x) with hN2
  set Bc := (1 - 1 / a) * ∫ x in (0:ℝ)..(γ / 2), (1 - avg q0 q1 x) with hBc
  have hL0 : 0 < L := by linarith
  have hx00 : 0 ≤ x0 := div_nonneg hX0 hL0.le
  have hx0γ : x0 ≤ γ / 8 := by
    rw [hx0d, div_le_iff₀ hL0]; linarith
  have hx01 : x0 ≤ 1 := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hN20 : 0 ≤ N2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by linarith [hμ.le_one x])
  have hBc0 : 0 ≤ Bc := mul_nonneg hk1
    (intervalIntegral.integral_nonneg (by linarith) (fun x _ => by linarith [hq.le_one x]))
  -- the blue mass on the front: `β(ω) ≤ N2/a + Bc` for `ω ≤ γ/2`
  have hβfront : ∀ ω, ω ≤ γ / 2 → ω - Q r ω ≤ (1 / a) * N2 + Bc := by
    intro ω hω
    have hb := blue_mono hr hω
    have hs := blue_split hμ hq (γ / 2) (a := a)
    rw [← hrd] at hs
    rw [hN2, hBc]; linarith
  have hηm : Measurable (fun ω => η (L * ω)) := hη.meas.comp (measurable_const_mul L)
  have iP : ∀ u v : ℝ, IntervalIntegrable (fun ω => η (L * ω) * Pf r ω) volume u v :=
    fun u v => (ii_of_bound (C := 1) hηm (fun _ => hη.abs_le _) u v).mul_continuousOn
      (continuous_Pf hr).continuousOn
  have iW : ∀ u v : ℝ, IntervalIntegrable (fun ω => η (L * ω) * ω) volume u v :=
    fun u v => (ii_of_bound (C := 1) hηm (fun _ => hη.abs_le _) u v).mul_continuousOn
      continuous_id.continuousOn
  set b := (1 / a) * N2 + Bc with hbd
  have hb0 : 0 ≤ b := by rw [hbd]; positivity
  -- the front: `∫₀^{x0} η P̄ ≥ ∫₀^{x0} η ω − 2 x0 b`
  have hfront : (∫ ω in (0:ℝ)..x0, η (L * ω) * ω) - 2 * x0 * b
      ≤ ∫ ω in (0:ℝ)..x0, η (L * ω) * Pf r ω := by
    have hconst : ∫ ω in (0:ℝ)..x0, (2 * b) = 2 * x0 * b := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst, ← intervalIntegral.integral_sub (iW 0 x0) intervalIntegrable_const]
    apply intervalIntegral.integral_mono_on hx00 ((iW 0 x0).sub intervalIntegrable_const) (iP 0 x0)
    intro ω hω
    have hβ := hβfront ω (by linarith [hω.2])
    have hη0 := hη.nonneg (L * ω)
    have hη1 := hη.le_one (L * ω)
    have hPe : Pf r ω = ω - 2 * (ω - Q r ω) := by unfold Pf; ring
    rw [hPe]
    have hβ0 : 0 ≤ ω - Q r ω := by have := Q_le hr hω.1; linarith
    nlinarith
  have hcut : (∫ ω in (0:ℝ)..1, η (L * ω) * Pf r ω)
      = (∫ ω in (0:ℝ)..x0, η (L * ω) * Pf r ω) + ∫ ω in x0..1, η (L * ω) * Pf r ω :=
    (intervalIntegral.integral_add_adjacent_intervals (iP 0 x0) (iP x0 1)).symm
  -- the payment: `(1 − θ)·2 x0 b ≤ (γ/3 − γ/a)Bc + (γ/(2a) − γ/a²)N2`
  have hpay : (1 - θ) * (2 * x0 * b)
      ≤ (γ / 3 - γ / a) * Bc + (γ / (2 * a) - γ / a ^ 2) * N2 := by
    have h1 : (1 - θ) * (2 * x0 * b) ≤ 2 * x0 * b := by
      have : 0 ≤ 2 * x0 * b := by positivity
      nlinarith
    have h2 : 2 * x0 * b ≤ γ / 4 * b := mul_le_mul_of_nonneg_right (by linarith) hb0
    have h3 : γ / 4 ≤ γ / 3 - γ / a := by
      have : γ / a ≤ γ / 12 := div_le_div_of_nonneg_left hγ0.le (by norm_num) (by linarith)
      linarith
    have h4 : γ / 4 * (1 / a) ≤ γ / (2 * a) - γ / a ^ 2 := by
      have e1 : γ / 4 * (1 / a) = γ / (4 * a) := by field_simp
      have e2 : γ / (2 * a) - γ / a ^ 2 = γ * (a - 2) / (2 * a ^ 2) := by field_simp
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ γ * a := by positivity
      nlinarith
    have e : γ / 4 * b = γ / 4 * (1 / a) * N2 + γ / 4 * Bc := by rw [hbd]; ring
    have h5 := mul_le_mul_of_nonneg_right h3 hBc0
    have h6 := mul_le_mul_of_nonneg_right h4 hN20
    linarith
  have hθ1' : 0 ≤ 1 - θ := by linarith
  have hfront' := mul_le_mul_of_nonneg_left hfront hθ1'
  rw [hsplit, hcut]
  nlinarith [hself, hfront', hpay]

end AxayC2
