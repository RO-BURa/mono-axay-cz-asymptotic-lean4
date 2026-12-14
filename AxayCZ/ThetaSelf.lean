/-
  AxayCZ.ThetaSelf — Proposition 12.8″ (Case A, c ≥ 3) for the self classes, with the inputs
  (B1) and the half-square bound proved.
  Prepared with an AI Assistant.

  * `prop128_ext`: as `ThetaAsm.prop128_two`, but the outer-pair term `Ext` is the one that the
    half-square bound `hX` already carries (as in `C2X4.prop_G5_two_lt`), so it is counted once.
  * `costK_split_le1`, `JKχ_ge_split`: (B1) for the two-class model `costK` at any scale Λ ≥ 1 and
    any z colour χ: `∫₀^Λ costK ≥ E2_Λ + ∫₀^u χ(Λω)P̄₊ + ∫_v^1 (1 − χ(Λω))P̄₋`.
  * `prop128_self`: for a z colour with `θμ̄ ≤ χ ≤ θμ̄ + (1 − θ)` (θ = s/c; the self part of the
    z colour, section 23.1), Λ = a/c and the Case-A conditions,
      ∫₀^{a/c} costK (a/c) χ ρ r₀ r₁ ≥ scγ²/(2a² + sc(a − 1)) + θK(1 − 2γ)²/(2(K + θ)),
    K = 2a/c².  No input is left as a hypothesis.
-/
import AxayCZ.ThetaBlue
import AxayCZ.ThetaCoef
import AxayCZ.CKDefs

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Proposition 12.8″, Case A (head + blue part), with the outer pairs counted once**: the
  outer-pair term `Ext` of the half-square bound `hX` pays the blue part -/
theorem prop128_ext (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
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

/-- (B1) for `costK` -/
lemma costK_split_le1 {χ ρ r0 r1 : ℝ → ℝ} {Λ : ℝ} (h0 : Col r0) (h1 : Col r1) {ω : ℝ} (hω : ω ≤ 1) :
    AxayCK.costK Λ χ ρ r0 r1 ω = min (RR2 r0 r1 ω) (BB2 r0 r1 ω)
      + χ (Λ * ω) * max (Pf (avg r0 r1) ω) 0
      + (1 - χ (Λ * ω)) * max (-Pf (avg r0 r1) ω) 0 := by
  have hP : Pf (avg r0 r1) ω = RR2 r0 r1 ω - BB2 r0 r1 ω := by
    have h := RR2_sub_BB2 h0 h1 ω; unfold Pf; linarith
  unfold AxayCK.costK; rw [if_pos hω, hP]
  rcases le_total (RR2 r0 r1 ω) (BB2 r0 r1 ω) with hle | hle
  · rw [min_eq_left hle, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right hle, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- (B1) integrated: `∫₀^Λ costK ≥ E2_Λ + ∫₀^u χ(Λω)P̄₊ + ∫_v^1 (1 − χ(Λω))P̄₋` -/
theorem JKχ_ge_split {χ ρ r0 r1 : ℝ → ℝ} {Λ : ℝ} (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0)
    (h1 : Col r1) (hL1 : 1 ≤ Λ) {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    E2 Λ r0 r1
      + (∫ ω in (0:ℝ)..u, χ (Λ * ω) * max (Pf (avg r0 r1) ω) 0)
      + (∫ ω in v..1, (1 - χ (Λ * ω)) * max (-Pf (avg r0 r1) ω) 0)
      ≤ ∫ ω in (0:ℝ)..Λ, AxayCK.costK Λ χ ρ r0 r1 ω := by
  have hr : Col (avg r0 r1) := Col.avg h0 h1
  have iic : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable (AxayCK.costK Λ χ ρ r0 r1) volume x y :=
    fun x y hx hxy => AxayCK.ii_cost2K hχ hρ h0 h1 hx hxy
  have iim : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) volume x y :=
    fun x y hx hxy => ii_min2 h0 h1 hx hxy
  have hv0 : 0 ≤ v := hu0.trans huv
  have hJ : (∫ ω in (0:ℝ)..Λ, AxayCK.costK Λ χ ρ r0 r1 ω)
      = (∫ ω in (0:ℝ)..u, AxayCK.costK Λ χ ρ r0 r1 ω)
      + (∫ ω in u..v, AxayCK.costK Λ χ ρ r0 r1 ω)
      + (∫ ω in v..1, AxayCK.costK Λ χ ρ r0 r1 ω)
      + ∫ ω in (1:ℝ)..Λ, AxayCK.costK Λ χ ρ r0 r1 ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iic 0 u le_rfl hu0)
        (iic u Λ hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iic u v hu0 huv)
        (iic v Λ hv0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iic v 1 hv0 hv1)
        (iic 1 Λ (by norm_num) hL1)]
    ring
  have hE : E2 Λ r0 r1 = (∫ ω in (0:ℝ)..u, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in u..v, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in v..1, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + ∫ ω in (1:ℝ)..Λ, min (RR2 r0 r1 ω) (BB2 r0 r1 ω) := by
    unfold E2
    rw [← intervalIntegral.integral_add_adjacent_intervals (iim 0 u le_rfl hu0)
        (iim u Λ hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iim u v hu0 huv)
        (iim v Λ hv0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iim v 1 hv0 hv1)
        (iim 1 Λ (by norm_num) hL1)]
    ring
  have hpos := ii_mu_pos (a := Λ) hχ hr 0 u
  have hneg := ii_nu_neg (a := Λ) hχ hr v 1
  have h1' : (∫ ω in (0:ℝ)..u, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in (0:ℝ)..u, χ (Λ * ω) * max (Pf (avg r0 r1) ω) 0)
      ≤ ∫ ω in (0:ℝ)..u, AxayCK.costK Λ χ ρ r0 r1 ω := by
    rw [← intervalIntegral.integral_add (iim 0 u le_rfl hu0) hpos]
    apply intervalIntegral.integral_mono_on hu0 ((iim 0 u le_rfl hu0).add hpos)
      (iic 0 u le_rfl hu0)
    intro ω hω
    rw [costK_split_le1 h0 h1 (by linarith [hω.2])]
    have : 0 ≤ (1 - χ (Λ * ω)) * max (-Pf (avg r0 r1) ω) 0 :=
      mul_nonneg (by linarith [hχ.le_one (Λ * ω)]) (le_max_right _ _)
    linarith
  have h2' : (∫ ω in u..v, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      ≤ ∫ ω in u..v, AxayCK.costK Λ χ ρ r0 r1 ω :=
    intervalIntegral.integral_mono_on huv (iim u v hu0 huv) (iic u v hu0 huv)
      (fun ω _ => AxayCK.cost2_ge_minK hχ hρ ω)
  have h3' : (∫ ω in v..1, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in v..1, (1 - χ (Λ * ω)) * max (-Pf (avg r0 r1) ω) 0)
      ≤ ∫ ω in v..1, AxayCK.costK Λ χ ρ r0 r1 ω := by
    rw [← intervalIntegral.integral_add (iim v 1 hv0 hv1) hneg]
    apply intervalIntegral.integral_mono_on hv1 ((iim v 1 hv0 hv1).add hneg) (iic v 1 hv0 hv1)
    intro ω hω
    rw [costK_split_le1 h0 h1 hω.2]
    have : 0 ≤ χ (Λ * ω) * max (Pf (avg r0 r1) ω) 0 := mul_nonneg (hχ.nonneg _) (le_max_right _ _)
    linarith
  have h4' : (∫ ω in (1:ℝ)..Λ, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      ≤ ∫ ω in (1:ℝ)..Λ, AxayCK.costK Λ χ ρ r0 r1 ω :=
    intervalIntegral.integral_mono_on hL1 (iim 1 Λ (by norm_num) hL1) (iic 1 Λ (by norm_num) hL1)
      (fun ω _ => AxayCK.cost2_ge_minK hχ hρ ω)
  rw [hJ, hE]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Proposition 12.8″, Case A, for the self classes, with no open input** -/
theorem prop128_self (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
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
  have h := prop128_ext hμ0 hq0 hμ1 hq1 hc1 hs0 hsc ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext
    (X := E2 (2 * (a / c / 2)) (rd a μ0 q0) (rd a μ1 q1)) (Out := 0)
    (J := ∫ ω in (0:ℝ)..(a / c), AxayCK.costK (a / c) χ ρ (rd a μ0 q0) (rd a μ1 q1) ω)
    (by rw [add_zero]; exact hX) (by rw [show 2 * (a / c / 2) = a / c by ring]; linarith)
  linarith

end AxayC2
