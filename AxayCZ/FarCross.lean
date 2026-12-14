/-
  AxayCZ.FarCross — the far red mass of one class is paid by the blue z-colour, using the red
  front of another class.

  For two colourings `r, s` and the cross convolution `∫₀^ω r(ξ) s(ω − ξ)`, pair every far sum
  `ω ∈ [u, v]` with the front `[0, β]` of `r` and swap the order (Fubini):
  * `far_cross` : `Q r β·((Q s (v − β) − Q s u) − ∫ᵤᵛ (1 − ρ)) ≤ ∫ᵤᵛ ρ(ω)·∫₀^ω r(ξ) s(ω − ξ)`.
  Prepared with an AI Assistant.
-/
import Asym.Bal4
import Asym.Ident

open MeasureTheory Set Asym

noncomputable section

namespace AxayBath

variable {r s ρ : ℝ → ℝ}

lemma rsrho_swap (hr : Col r) (hs : Col s) (hρ : Col ρ) (u v c d : ℝ) :
    ∫ ω in u..v, ∫ y in c..d, ρ ω * (r y * s (ω - y))
      = ∫ y in c..d, ∫ ω in u..v, ρ ω * (r y * s (ω - y)) := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact ((hρ.meas.comp measurable_fst).mul ((hr.meas.comp measurable_snd).mul
      (hs.meas.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simp only [Function.uncurry, Real.norm_eq_abs]
      rw [abs_mul, abs_mul]
      have h1 := hρ.abs_le p.1
      have h2 := hr.abs_le p.2
      have h3 := hs.abs_le (p.1 - p.2)
      have := mul_le_one₀ h2 (abs_nonneg _) h3
      exact mul_le_one₀ h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) this)

lemma ii_rs (hr : Col r) (hs : Col s) (ω u v : ℝ) :
    IntervalIntegrable (fun ξ => r ξ * s (ω - ξ)) volume u v :=
  ii_of_bound (hr.meas.mul (hs.meas.comp (measurable_const.sub measurable_id)))
    (fun ξ => by
      show |r ξ * s (ω - ξ)| ≤ 1
      rw [abs_mul]; exact mul_le_one₀ (hr.abs_le _) (abs_nonneg _) (hs.abs_le _)) u v

/-- the cross convolution dominates its front part -/
lemma cross_ge_front (hr : Col r) (hs : Col s) {β ω : ℝ} (hβ : 0 ≤ β) (hβω : β ≤ ω) :
    ∫ y in (0:ℝ)..β, r y * s (ω - y) ≤ ∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_rs hr hs ω 0 β) (ii_rs hr hs ω β ω)]
  have : 0 ≤ ∫ ξ in β..ω, r ξ * s (ω - ξ) :=
    intervalIntegral.integral_nonneg hβω (fun _ _ => mul_nonneg (hr.nonneg _) (hs.nonneg _))
  linarith

/-- **far red mass of `s`, paid with the front of `r`** -/
theorem far_cross (hr : Col r) (hs : Col s) (hρ : Col ρ) {β u v : ℝ} (hβ : 0 ≤ β)
    (hu : β ≤ u) (huv : u ≤ v)
    (hB : IntervalIntegrable (fun ω => ρ ω * ∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ)) volume u v) :
    Q r β * ((Q s (v - β) - Q s u) - ∫ ω in u..v, (1 - ρ ω))
      ≤ ∫ ω in u..v, ρ ω * ∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ) := by
  set D := (Q s (v - β) - Q s u) - ∫ ω in u..v, (1 - ρ ω) with hD
  have mI : Measurable (fun ω => ∫ y in (0:ℝ)..β, r y * s (ω - y)) := measurable_int_rmu hr hs 0 β
  have iA : IntervalIntegrable (fun ω => ρ ω * ∫ y in (0:ℝ)..β, r y * s (ω - y)) volume u v := by
    apply ii_of_bound_on (hρ.meas.mul mI) huv (C := β)
    intro ω _
    have h0 : 0 ≤ ∫ y in (0:ℝ)..β, r y * s (ω - y) :=
      intervalIntegral.integral_nonneg hβ (fun y _ => mul_nonneg (hr.nonneg _) (hs.nonneg _))
    have h1 : ∫ y in (0:ℝ)..β, r y * s (ω - y) ≤ β := by
      have : ∫ y in (0:ℝ)..β, r y * s (ω - y) ≤ ∫ y in (0:ℝ)..β, (1:ℝ) :=
        intervalIntegral.integral_mono_on hβ (ii_rs hr hs ω 0 β) intervalIntegrable_const
          (fun y _ => mul_le_one₀ (hr.le_one _) (hs.nonneg _) (hs.le_one _))
      simpa using this
    show |ρ ω * ∫ y in (0:ℝ)..β, r y * s (ω - y)| ≤ β
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    nlinarith [hρ.le_one ω, hρ.nonneg ω]
  have s1 := intervalIntegral.integral_mono_on huv iA hB (fun ω hω =>
    mul_le_mul_of_nonneg_left (cross_ge_front hr hs hβ (le_trans hu hω.1)) (hρ.nonneg ω))
  have e1 : ∫ ω in u..v, ρ ω * ∫ y in (0:ℝ)..β, r y * s (ω - y)
      = ∫ y in (0:ℝ)..β, ∫ ω in u..v, ρ ω * (r y * s (ω - y)) := by
    rw [← rsrho_swap hr hs hρ]
    congr 1; funext ω
    rw [← intervalIntegral.integral_const_mul]
  rw [e1] at s1
  have hin : ∀ y, ∫ ω in u..v, ρ ω * (r y * s (ω - y)) = r y * ∫ ω in u..v, ρ ω * s (ω - y) := by
    intro y; rw [← intervalIntegral.integral_const_mul]; congr 1; funext ω; ring
  have mK : Measurable (fun y => ∫ ω in u..v, ρ ω * s (ω - y)) :=
    measurable_int_const (F := fun y ω => ρ ω * s (ω - y))
      ((hρ.meas.comp measurable_snd).mul (hs.meas.comp (measurable_snd.sub measurable_fst))) u v
  have iRK : IntervalIntegrable (fun y => r y * ∫ ω in u..v, ρ ω * s (ω - y)) volume 0 β := by
    apply ii_of_bound_on (hr.meas.mul mK) hβ (C := v - u)
    intro y _
    have h0 : 0 ≤ ∫ ω in u..v, ρ ω * s (ω - y) :=
      intervalIntegral.integral_nonneg huv (fun ω _ => mul_nonneg (hρ.nonneg _) (hs.nonneg _))
    have h1 : ∫ ω in u..v, ρ ω * s (ω - y) ≤ v - u := by
      have : ∫ ω in u..v, ρ ω * s (ω - y) ≤ ∫ ω in u..v, (1:ℝ) :=
        intervalIntegral.integral_mono_on huv
          (ii_of_bound_on (hρ.meas.mul (hs.meas.comp (measurable_id.sub measurable_const))) huv
            (C := 1) (fun ω _ => by
              show |ρ ω * s (ω - y)| ≤ 1
              rw [abs_of_nonneg (mul_nonneg (hρ.nonneg _) (hs.nonneg _))]
              exact mul_le_one₀ (hρ.le_one _) (hs.nonneg _) (hs.le_one _)))
          intervalIntegrable_const
          (fun ω _ => mul_le_one₀ (hρ.le_one _) (hs.nonneg _) (hs.le_one _))
      simpa using this
    show |r y * ∫ ω in u..v, ρ ω * s (ω - y)| ≤ v - u
    rw [abs_of_nonneg (mul_nonneg (hr.nonneg y) h0)]
    nlinarith [hr.le_one y, hr.nonneg y]
  have hK : ∀ y ∈ Icc (0:ℝ) β, D ≤ ∫ ω in u..v, ρ ω * s (ω - y) := by
    intro y hy
    have i1 : IntervalIntegrable (fun ω => s (ω - y)) volume u v :=
      ii_of_bound_on (hs.meas.comp (measurable_id.sub measurable_const)) huv (C := 1)
        (fun ω _ => hs.abs_le _)
    have i2 : IntervalIntegrable (fun ω => 1 - ρ ω) volume u v := ii_col hρ.compl u v
    have i3 : IntervalIntegrable (fun ω => ρ ω * s (ω - y)) volume u v :=
      ii_of_bound_on (hρ.meas.mul (hs.meas.comp (measurable_id.sub measurable_const))) huv
        (C := 1) (fun ω _ => by
          show |ρ ω * s (ω - y)| ≤ 1
          rw [abs_of_nonneg (mul_nonneg (hρ.nonneg _) (hs.nonneg _))]
          exact mul_le_one₀ (hρ.le_one _) (hs.nonneg _) (hs.le_one _))
    have pw : ∫ ω in u..v, (s (ω - y) - (1 - ρ ω)) ≤ ∫ ω in u..v, ρ ω * s (ω - y) :=
      intervalIntegral.integral_mono_on huv (i1.sub i2) i3 (fun ω _ => by
        have h1 := hs.le_one (ω - y); have h2 := hρ.le_one ω
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)])
    rw [intervalIntegral.integral_sub i1 i2] at pw
    have ev : ∫ ω in u..v, s (ω - y) = Q s (v - y) - Q s (u - y) := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => s x), Q_sub hs]
    have m1 := Q_mono hs (show v - β ≤ v - y by linarith [hy.2])
    have m2 := Q_mono hs (show u - y ≤ u by linarith [hy.1])
    rw [hD]; linarith
  have s2 := intervalIntegral.integral_mono_on hβ ((ii_col hr 0 β).mul_const D) iRK
    (fun y hy => mul_le_mul_of_nonneg_left (hK y hy) (hr.nonneg y))
  rw [intervalIntegral.integral_mul_const] at s2
  rw [intervalIntegral.integral_congr (fun y _ => hin y)] at s1
  have hQ : ∫ y in (0:ℝ)..β, r y = Q r β := rfl
  rw [hQ] at s2
  linarith

end AxayBath
