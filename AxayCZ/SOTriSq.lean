/-
  AxayCZ.SOTriSq — the square of a mass is twice its "triangle" moment.

  For a colour density `g` on `[0, D]`: `(∫₀^D g)² = 2 ∫₀^D g(u) Q g(u) du`
  (Fubini on the triangle `y ≤ x`).  Used to bound a net ramp by the window share.
-/
import AxayCZ.SOT1HBNet

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

lemma ae_ne_pt (y : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ y := by
  rw [ae_iff]; simp

theorem tri_sq {g : ℝ → ℝ} (hg : Col g) {D : ℝ} (hD : 0 ≤ D) :
    (∫ u in (0:ℝ)..D, g u) ^ 2 = 2 * ∫ u in (0:ℝ)..D, g u * Q g u := by
  set F : ℝ → ℝ → ℝ := fun x y => g x * g y * (if y ≤ x then 1 else 0) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℝ × ℝ => g p.1 * g p.2 :=
      (hg.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)
    have h2 : Measurable fun p : ℝ × ℝ => (if p.2 ≤ p.1 then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
        measurable_const
    exact h1.mul h2
  have hFb : ∀ x y, |F x y| ≤ 1 := by
    intro x y
    simp only [hF]
    have := abs_mul_le_one (hg.abs_le x) (hg.abs_le y)
    split_ifs <;> simp [abs_mul] at * <;> nlinarith [abs_nonneg (g x), abs_nonneg (g y)]
  have hint : IntegrableOn (Function.uncurry F) (uIoc 0 D ×ˢ uIoc 0 D) := by
    have hb : Bornology.IsBounded (uIoc (0:ℝ) D ×ˢ uIoc 0 D) := by
      rw [uIoc_of_le hD]; exact (Metric.isBounded_Ioc 0 D).prod (Metric.isBounded_Ioc 0 D)
    refine IntegrableOn.of_bound hb.measure_lt_top hFm.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]; exact hFb p.1 p.2)
  have hswap := intervalIntegral_intervalIntegral_swap hint
  have bnd : ∀ y (P : Prop) [Decidable P], |g y * (if P then (1:ℝ) else 0)| ≤ 1 := by
    intro y P _
    have := hg.abs_le y
    split_ifs <;> simp [abs_mul, this]
  have iy : ∀ x, IntervalIntegrable (fun y => g y * (if y ≤ x then (1:ℝ) else 0)) volume 0 D := by
    intro x
    have hm : Measurable (fun y => g y * (if y ≤ x then (1:ℝ) else 0)) :=
      hg.meas.mul (Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const)
    exact ii_of_bound hm (C := 1) (fun y => bnd y _) 0 D
  have ix : ∀ y, IntervalIntegrable (fun x => g x * (if y ≤ x then (1:ℝ) else 0)) volume 0 D := by
    intro y
    have hm : Measurable (fun x => g x * (if y ≤ x then (1:ℝ) else 0)) :=
      hg.meas.mul (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const)
    exact ii_of_bound hm (C := 1) (fun x => bnd x _) 0 D
  -- inner integral in y
  have inY : ∀ x ∈ uIcc 0 D, (∫ y in (0:ℝ)..D, F x y) = g x * Q g x := by
    intro x hx
    rw [uIcc_of_le hD] at hx
    have e : (fun y => F x y) = fun y => g x * (g y * (if y ≤ x then (1:ℝ) else 0)) := by
      funext y; simp only [hF]; ring
    rw [e, intervalIntegral.integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals ((iy x).mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hD]; exact Icc_subset_Icc le_rfl hx.2))
      ((iy x).mono_set (by
        rw [uIcc_of_le hx.2, uIcc_of_le hD]; exact Icc_subset_Icc hx.1 le_rfl))]
    have h1 : ∫ y in (0:ℝ)..x, g y * (if y ≤ x then (1:ℝ) else 0) = Q g x := by
      unfold Q
      apply intervalIntegral.integral_congr
      intro y hy; rw [uIcc_of_le hx.1] at hy
      simp [hy.2]
    have h2 : ∫ y in x..D, g y * (if y ≤ x then (1:ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]; · simp
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      rw [uIoc_of_le hx.2] at hy
      simp [not_le.2 hy.1]
    rw [h1, h2, add_zero]
  -- inner integral in x
  have inX : ∀ y ∈ uIcc 0 D, (∫ x in (0:ℝ)..D, F x y) = g y * (Q g D - Q g y) := by
    intro y hy
    rw [uIcc_of_le hD] at hy
    have e : (fun x => F x y) = fun x => g y * (g x * (if y ≤ x then (1:ℝ) else 0)) := by
      funext x; simp only [hF]; ring
    rw [e, intervalIntegral.integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals ((ix y).mono_set (by
        rw [uIcc_of_le hy.1, uIcc_of_le hD]; exact Icc_subset_Icc le_rfl hy.2))
      ((ix y).mono_set (by
        rw [uIcc_of_le hy.2, uIcc_of_le hD]; exact Icc_subset_Icc hy.1 le_rfl))]
    have h1 : ∫ x in (0:ℝ)..y, g x * (if y ≤ x then (1:ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]; · simp
      filter_upwards [ae_ne_pt y] with x hxy hx
      rw [uIoc_of_le hy.1] at hx
      have : ¬ y ≤ x := fun h => hxy (le_antisymm hx.2 h)
      simp [this]
    have h2 : ∫ x in y..D, g x * (if y ≤ x then (1:ℝ) else 0) = Q g D - Q g y := by
      rw [Q_sub hg]
      apply intervalIntegral.integral_congr
      intro x hx; rw [uIcc_of_le hy.2] at hx
      simp [hx.1]
    rw [h1, h2, zero_add]
  rw [intervalIntegral.integral_congr inY, intervalIntegral.integral_congr inX] at hswap
  have iA : IntervalIntegrable (fun u => g u * Q g u) volume 0 D :=
    (ii_col hg 0 D).mul_continuousOn (continuous_Q hg).continuousOn
  have iB : IntervalIntegrable (fun u => g u * Q g D) volume 0 D :=
    (ii_col hg 0 D).mul_const _
  have e2 : (∫ u in (0:ℝ)..D, g u * (Q g D - Q g u))
      = Q g D * Q g D - ∫ u in (0:ℝ)..D, g u * Q g u := by
    have : (fun u => g u * (Q g D - Q g u)) = fun u => g u * Q g D - g u * Q g u := by
      funext u; ring
    rw [this, intervalIntegral.integral_sub iB iA, intervalIntegral.integral_mul_const]
    rfl
  rw [e2] at hswap
  have eQ : (∫ u in (0:ℝ)..D, g u) = Q g D := rfl
  rw [eQ]
  nlinarith [hswap]

/-- the bathtub form: `(∫ φ)² ≤ 2 ∫ ψ·B` when `φ ≤ ψ`, `Q φ ≤ B`. -/
theorem tri_sq_le {φ ψ B : ℝ → ℝ} (hφ : Col φ) {D : ℝ} (hD : 0 ≤ D)
    (iψB : IntervalIntegrable (fun u => ψ u * B u) volume 0 D)
    (hφψ : ∀ u ∈ Icc 0 D, φ u ≤ ψ u) (hQB : ∀ u ∈ Icc 0 D, Q φ u ≤ B u) :
    (∫ u in (0:ℝ)..D, φ u) ^ 2 ≤ 2 * ∫ u in (0:ℝ)..D, ψ u * B u := by
  rw [tri_sq hφ hD]
  have iA : IntervalIntegrable (fun u => φ u * Q φ u) volume 0 D :=
    (ii_col hφ 0 D).mul_continuousOn (continuous_Q hφ).continuousOn
  have := intervalIntegral.integral_mono_on hD iA iψB (fun u hu => by
    have h0 := hφ.nonneg u
    have hq := Q_nonneg hφ hu.1
    exact mul_le_mul (hφψ u hu) (hQB u hu) hq (h0.trans (hφψ u hu)))
  linarith

end AxayCO
