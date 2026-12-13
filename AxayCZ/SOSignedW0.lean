/-
  AxayCZ.SOSignedW0 — the red side of T₃ in signed form keeps the J₋ red.

  `W0_bound` (c = 1) bounds `∫ μ(aω)·max(P, 0)` from below, but its proof only uses the signed
  integrand `μ(aω)·P`. So the same bound holds for `∫ μ(aω)·P` (`W0_signed`). This lets the red
  side of T₃ on `[0, 1/λ]` be split linearly: with `cP̄ ≥ P₀ − 2E + 2F`, `E = Σβ₊` (J₊ blue,
  the L1 cost) and `F = ΣQ₋` (J₋ red, which L1 drops),
    `∫ μ̄(λω)(cP̄)₊ ≥ [the old W0 bound] − (2/λ)E(1/λ) + 2∫ μ̄(λω)F(ω)`  (`T3_red_signed`).
  The last term is the T₃ gain that `loss0_by_T3` spends (there `cc(ω) = μ̄(λω)`).
-/
import AxayCZ.SOLink

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ r : ℝ → ℝ} {a : ℝ}

lemma ii_mu_cont (hμ : Col μ) {g : ℝ → ℝ} (hg : Continuous g) (u v : ℝ) :
    IntervalIntegrable (fun ω => μ (a * ω) * g ω) volume u v := by
  have hm : Measurable (fun ω => μ (a * ω)) := hμ.meas.comp (measurable_const_mul a)
  exact (ii_of_bound (C := 1) hm (fun _ => hμ.abs_le _) u v).mul_continuousOn hg.continuousOn

/-- **W0 in signed form.** -/
theorem W0_signed (hμ : Col μ) (hr : Col r) (ha : 1 ≤ a) {c : ℝ} (hc : 0 ≤ c) :
    (1 / a) * (∫ x in (0:ℝ)..c, μ x * (x / a)) - 2 * (c / a) * (c / a - Q r (c / a))
      ≤ ∫ ω in (0:ℝ)..(c / a), μ (a * ω) * Pf r ω := by
  have ha0 : 0 < a := by linarith
  have hca : 0 ≤ c / a := by positivity
  set β := c / a - Q r (c / a) with hβ
  have hW := int_W1 hμ ha0 hca (2 * β)
  rw [show a * (c / a) = c by field_simp] at hW
  rw [show 2 * (c / a) * β = c / a * (2 * β) by ring, ← hW]
  apply intervalIntegral.integral_mono_on hca
  · exact (ii_mu_mul_id hμ hca).sub intervalIntegrable_const
  · exact ii_mu_cont hμ (continuous_Pf hr) 0 (c / a)
  intro ω hω
  have hb : ω - Q r ω ≤ β := blue_mono hr hω.2
  have hP : Pf r ω = ω - 2 * (ω - Q r ω) := by unfold Pf; ring
  have hm0 := hμ.nonneg (a * ω)
  have hm1 := hμ.le_one (a * ω)
  have hbl0 : 0 ≤ ω - Q r ω := by linarith [Q_le hr hω.1]
  have : μ (a * ω) * (ω - Q r ω) ≤ β := by nlinarith
  rw [hP]
  nlinarith

/-- **the red side of T₃, signed, with the J₋ red kept.** `a` is the length `λ`, the position
  range is `[0, 1]`, so `ω ∈ [0, 1/λ]`. -/
theorem T3_red_signed (hμ : Col μ) (hr : Col r) (ha : 1 ≤ a) {E F X : ℝ → ℝ}
    (hE : Continuous E) (hF : Continuous F) (hX : Continuous X)
    (hE0 : ∀ ω ∈ Icc (0:ℝ) (1 / a), 0 ≤ E ω) (hEm : ∀ ω ∈ Icc (0:ℝ) (1 / a), E ω ≤ E (1 / a))
    (hPX : ∀ ω ∈ Icc (0:ℝ) (1 / a), Pf r ω - 2 * E ω + 2 * F ω ≤ X ω) :
    (1 / a) * (∫ x in (0:ℝ)..1, μ x * (x / a)) - 2 * (1 / a) * (1 / a - Q r (1 / a))
        - 2 * (1 / a) * E (1 / a) + 2 * (∫ ω in (0:ℝ)..(1 / a), μ (a * ω) * F ω)
      ≤ ∫ ω in (0:ℝ)..(1 / a), μ (a * ω) * max (X ω) 0 := by
  have ha0 : 0 < a := by linarith
  have h1a : (0:ℝ) ≤ 1 / a := by positivity
  have hW := W0_signed hμ hr ha (c := 1) zero_le_one
  have iP := ii_mu_cont (a := a) hμ (continuous_Pf hr) 0 (1 / a)
  have iF := ii_mu_cont (a := a) hμ hF 0 (1 / a)
  have iX := ii_mu_cont (a := a) hμ (g := fun ω => max (X ω) 0) (hX.max continuous_const) 0 (1 / a)
  have iR : IntervalIntegrable (fun ω => μ (a * ω) * Pf r ω - 2 * E (1 / a) + 2 * (μ (a * ω) * F ω))
      volume 0 (1 / a) := (iP.sub intervalIntegrable_const).add (iF.const_mul 2)
  have hmono : ∫ ω in (0:ℝ)..(1 / a), (μ (a * ω) * Pf r ω - 2 * E (1 / a) + 2 * (μ (a * ω) * F ω))
      ≤ ∫ ω in (0:ℝ)..(1 / a), μ (a * ω) * max (X ω) 0 := by
    apply intervalIntegral.integral_mono_on h1a iR iX
    intro ω hω
    have hm0 := hμ.nonneg (a * ω)
    have hm1 := hμ.le_one (a * ω)
    have h1 : μ (a * ω) * X ω ≤ μ (a * ω) * max (X ω) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hm0
    have h2 : μ (a * ω) * (Pf r ω - 2 * E ω + 2 * F ω) ≤ μ (a * ω) * X ω :=
      mul_le_mul_of_nonneg_left (hPX ω hω) hm0
    have h3 : μ (a * ω) * E ω ≤ E (1 / a) := by
      have := hE0 ω hω; have := hEm ω hω; nlinarith
    nlinarith
  rw [intervalIntegral.integral_add (iP.sub intervalIntegrable_const) (iF.const_mul 2),
    intervalIntegral.integral_sub iP intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at hmono
  simp only [smul_eq_mul, sub_zero] at hmono
  simp only [div_self ha0.ne', one_div] at hW
  have e1 : (1 / a) * (2 * E (1 / a)) = 2 * (1 / a) * E (1 / a) := by ring
  rw [one_div] at e1
  simp only [one_div] at hmono ⊢
  linarith

end Asym
