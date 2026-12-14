/-
  AxayCZ.FarSimple — the far red mass is paid by the blue part of the z-colour.

  Pair every far sum `ω ∈ [u, v]` with the red front `[0, β]` (`RR r ω ≥ 2∫₀^β r(y) r(ω − y)`)
  and swap the order (Fubini).  For each `y ∈ [0, β]`,
  `∫ᵤᵛ ρ(ω) r(ω − y) ≥ (Q r (v − β) − Q r u) − ∫ᵤᵛ (1 − ρ)`, hence
  * `far_simple` : `2·Q r β·((Q r (v − β) − Q r u) − ∫ᵤᵛ (1 − ρ)) ≤ ∫ᵤᵛ ρ·RR r`.
  The blue part `∫(1 − ρ)` enters with coefficient one.
  Prepared with an AI Assistant.
-/
import Asym.Bal4
import Asym.Ident

open MeasureTheory Set Asym

noncomputable section

namespace AxayBath

variable {r ρ : ℝ → ℝ}

lemma rrho_swap (hr : Col r) (hρ : Col ρ) (u v c d : ℝ) :
    ∫ ω in u..v, ∫ y in c..d, ρ ω * (r y * r (ω - y))
      = ∫ y in c..d, ∫ ω in u..v, ρ ω * (r y * r (ω - y)) := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact ((hρ.meas.comp measurable_fst).mul ((hr.meas.comp measurable_snd).mul
      (hr.meas.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simp only [Function.uncurry, Real.norm_eq_abs]
      rw [abs_mul, abs_mul]
      have h1 := hρ.abs_le p.1
      have h2 := hr.abs_le p.2
      have h3 := hr.abs_le (p.1 - p.2)
      have := mul_le_one₀ h2 (abs_nonneg _) h3
      exact mul_le_one₀ h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) this)

/-- **far red mass, blue part with coefficient one** -/
theorem far_simple (hr : Col r) (hρ : Col ρ) {β u v : ℝ} (hβ : 0 ≤ β) (hu : 2 * β ≤ u)
    (huv : u ≤ v) :
    2 * Q r β * ((Q r (v - β) - Q r u) - ∫ ω in u..v, (1 - ρ ω))
      ≤ ∫ ω in u..v, ρ ω * RR r ω := by
  have hu0 : 0 ≤ u := by linarith
  set D := (Q r (v - β) - Q r u) - ∫ ω in u..v, (1 - ρ ω) with hD
  -- step 1: pointwise pairing with the front
  have mI : Measurable (fun ω => ∫ y in (0:ℝ)..β, r y * r (ω - y)) := measurable_int_rmu hr hr 0 β
  have iA : IntervalIntegrable (fun ω => ρ ω * (2 * ∫ y in (0:ℝ)..β, r y * r (ω - y))) volume u v := by
    apply ii_of_bound_on (hρ.meas.mul (measurable_const.mul mI)) huv (C := 2 * β)
    intro ω _
    have h0 : 0 ≤ ∫ y in (0:ℝ)..β, r y * r (ω - y) :=
      intervalIntegral.integral_nonneg hβ (fun y _ => mul_nonneg (hr.nonneg _) (hr.nonneg _))
    have h1 : ∫ y in (0:ℝ)..β, r y * r (ω - y) ≤ β := by
      have : ∫ y in (0:ℝ)..β, r y * r (ω - y) ≤ ∫ y in (0:ℝ)..β, (1:ℝ) :=
        intervalIntegral.integral_mono_on hβ (ii_conv hr ω 0 β) intervalIntegrable_const
          (fun y _ => mul_le_one₀ (hr.le_one _) (hr.nonneg _) (hr.le_one _))
      simpa using this
    show |ρ ω * (2 * ∫ y in (0:ℝ)..β, r y * r (ω - y))| ≤ 2 * β
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) (by linarith))]
    nlinarith [hρ.le_one ω, hρ.nonneg ω]
  have iB : IntervalIntegrable (fun ω => ρ ω * RR r ω) volume u v := by
    apply ii_of_bound_on (hρ.meas.mul (measurable_RR hr)) huv (C := |v|)
    intro ω hω
    have h0 := RR_nonneg hr (show 0 ≤ ω by linarith [hω.1])
    have h1 := RR_le hr (show 0 ≤ ω by linarith [hω.1])
    show |ρ ω * RR r ω| ≤ |v|
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    have : ω ≤ |v| := le_trans hω.2 (le_abs_self v)
    nlinarith [hρ.le_one ω, hρ.nonneg ω]
  have s1 := intervalIntegral.integral_mono_on huv iA iB (fun ω hω => by
    have := RR_ge_two hr hβ (show 2 * β ≤ ω by linarith [hω.1])
    exact mul_le_mul_of_nonneg_left this (hρ.nonneg ω))
  have e1 : ∫ ω in u..v, ρ ω * (2 * ∫ y in (0:ℝ)..β, r y * r (ω - y))
      = 2 * ∫ y in (0:ℝ)..β, ∫ ω in u..v, ρ ω * (r y * r (ω - y)) := by
    rw [← rrho_swap hr hρ, ← intervalIntegral.integral_const_mul]
    congr 1; funext ω
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; funext y; ring
  rw [e1] at s1
  -- step 2: each inner integral is at least `r y * D`
  have hin : ∀ y, ∫ ω in u..v, ρ ω * (r y * r (ω - y)) = r y * ∫ ω in u..v, ρ ω * r (ω - y) := by
    intro y; rw [← intervalIntegral.integral_const_mul]; congr 1; funext ω; ring
  have mK : Measurable (fun y => ∫ ω in u..v, ρ ω * r (ω - y)) :=
    measurable_int_const (F := fun y ω => ρ ω * r (ω - y))
      ((hρ.meas.comp measurable_snd).mul (hr.meas.comp (measurable_snd.sub measurable_fst))) u v
  have iRK : IntervalIntegrable (fun y => r y * ∫ ω in u..v, ρ ω * r (ω - y)) volume 0 β := by
    apply ii_of_bound_on (hr.meas.mul mK) hβ (C := v - u)
    intro y _
    have h0 : 0 ≤ ∫ ω in u..v, ρ ω * r (ω - y) :=
      intervalIntegral.integral_nonneg huv (fun ω _ => mul_nonneg (hρ.nonneg _) (hr.nonneg _))
    have h1 : ∫ ω in u..v, ρ ω * r (ω - y) ≤ v - u := by
      have : ∫ ω in u..v, ρ ω * r (ω - y) ≤ ∫ ω in u..v, (1:ℝ) :=
        intervalIntegral.integral_mono_on huv
          (ii_of_bound_on (hρ.meas.mul (hr.meas.comp (measurable_id.sub measurable_const))) huv
            (C := 1) (fun ω _ => by
              show |ρ ω * r (ω - y)| ≤ 1
              rw [abs_of_nonneg (mul_nonneg (hρ.nonneg _) (hr.nonneg _))]
              exact mul_le_one₀ (hρ.le_one _) (hr.nonneg _) (hr.le_one _)))
          intervalIntegrable_const
          (fun ω _ => mul_le_one₀ (hρ.le_one _) (hr.nonneg _) (hr.le_one _))
      simpa using this
    show |r y * ∫ ω in u..v, ρ ω * r (ω - y)| ≤ v - u
    rw [abs_of_nonneg (mul_nonneg (hr.nonneg y) h0)]
    nlinarith [hr.le_one y, hr.nonneg y]
  have hK : ∀ y ∈ Icc (0:ℝ) β, D ≤ ∫ ω in u..v, ρ ω * r (ω - y) := by
    intro y hy
    have i1 : IntervalIntegrable (fun ω => r (ω - y)) volume u v :=
      ii_of_bound_on (hr.meas.comp (measurable_id.sub measurable_const)) huv (C := 1)
        (fun ω _ => hr.abs_le _)
    have i2 : IntervalIntegrable (fun ω => 1 - ρ ω) volume u v := ii_col hρ.compl u v
    have i3 : IntervalIntegrable (fun ω => ρ ω * r (ω - y)) volume u v :=
      ii_of_bound_on (hρ.meas.mul (hr.meas.comp (measurable_id.sub measurable_const))) huv
        (C := 1) (fun ω _ => by
          show |ρ ω * r (ω - y)| ≤ 1
          rw [abs_of_nonneg (mul_nonneg (hρ.nonneg _) (hr.nonneg _))]
          exact mul_le_one₀ (hρ.le_one _) (hr.nonneg _) (hr.le_one _))
    have pw : ∫ ω in u..v, (r (ω - y) - (1 - ρ ω)) ≤ ∫ ω in u..v, ρ ω * r (ω - y) :=
      intervalIntegral.integral_mono_on huv (i1.sub i2) i3 (fun ω _ => by
        have h1 := hr.le_one (ω - y); have h2 := hρ.le_one ω
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)])
    rw [intervalIntegral.integral_sub i1 i2] at pw
    have ev : ∫ ω in u..v, r (ω - y) = Q r (v - y) - Q r (u - y) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => r x), Q_sub hr]
    have m1 := Q_mono hr (show v - β ≤ v - y by linarith [hy.2])
    have m2 := Q_mono hr (show u - y ≤ u by linarith [hy.1])
    rw [hD]; linarith
  have s2 := intervalIntegral.integral_mono_on hβ ((ii_col hr 0 β).mul_const D) iRK
    (fun y hy => mul_le_mul_of_nonneg_left (hK y hy) (hr.nonneg y))
  rw [intervalIntegral.integral_mul_const] at s2
  rw [intervalIntegral.integral_congr (fun y _ => hin y)] at s1
  have hQ : ∫ y in (0:ℝ)..β, r y = Q r β := rfl
  rw [hQ] at s2
  linarith

end AxayBath
