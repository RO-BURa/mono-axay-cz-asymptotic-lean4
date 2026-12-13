import AxayCZ.SOStarScale
import Asym.Bal2

/-!
Loss side of (★) in real units: the window loss `(2/a)∫₀^{mm-3/4} ν(mm-s) Q(min s t₀)`
minus the `T₃` diagonal `(2/c)∫ μ(Λω) Q(ω)` is at most `ζ · (2t₀²/c) · ∫₀¹ f·dmF`,
`ζ = 1 + c/a`, `f v = r (t₀ v)`, provided the multiple colour `μ` is red on `[0, 3mm/4]`.
-/

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

lemma Q_scL {r : ℝ → ℝ} {t₀ : ℝ} (ht : 0 < t₀) (u : ℝ) :
    t₀ * Q (scL t₀ r) u = Q r (t₀ * u) := by
  unfold Q scL
  rw [intervalIntegral.integral_comp_mul_left (fun x => r x) (ne_of_gt ht), mul_zero,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]

lemma int_comp_mul {F : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (B : ℝ) :
    (∫ ω in (0:ℝ)..(k * B), F ω) = k * ∫ u in (0:ℝ)..B, F (k * u) := by
  rw [intervalIntegral.integral_comp_mul_left F (ne_of_gt hk), mul_zero, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hk), one_mul]

/-- the model loss weight, integrated by parts -/
lemma model_P_eq {f : ℝ → ℝ} (hf : Col f) :
    (∫ v in (0:ℝ)..1, f v * dmF v) = 1 / 4 * Q f 1 - ∫ u in (0:ℝ)..(3/4), Q f u := by
  have iF : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => ii_of_bound hf.meas
    (fun x => hf.abs_le x) u v
  have iFd : ∀ u v : ℝ, IntervalIntegrable (fun v => f v * dmF v) volume u v := fun u v =>
    (iF u v).mul_continuousOn (by unfold dmF; fun_prop)
  have iFl : IntervalIntegrable (fun v => f v * (3 / 4 - v)) volume 0 (3/4) :=
    (iF 0 (3/4)).mul_continuousOn (by fun_prop)
  rw [int_Q hf (by norm_num : (0:ℝ) ≤ 3/4)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iFd 0 (3/4)) (iFd (3/4) 1)]
  have e1 : (∫ v in (0:ℝ)..(3/4), f v * dmF v)
      = ∫ v in (0:ℝ)..(3/4), (1 / 4 * f v - f v * (3 / 4 - v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num)] at hv
    simp only [dmF]
    rw [min_eq_left (by linarith [hv.2])]; ring
  have e2 : (∫ v in (3/4:ℝ)..1, f v * dmF v) = ∫ v in (3/4:ℝ)..1, 1 / 4 * f v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num)] at hv
    simp only [dmF]
    rw [min_eq_right (by linarith [hv.1])]; ring
  have eQ : Q f 1 = (∫ v in (0:ℝ)..(3/4), f v) + ∫ v in (3/4:ℝ)..1, f v := by
    unfold Q; rw [intervalIntegral.integral_add_adjacent_intervals (iF 0 (3/4)) (iF (3/4) 1)]
  rw [e1, e2, intervalIntegral.integral_sub ((iF 0 (3/4)).const_mul _) iFl,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, eQ]
  ring

theorem loss_T3_scale {r μ ν : ℝ → ℝ} (hr : Col r) (hμ : Col μ) (hν : Col ν)
    {a c t₀ mm Λ T : ℝ} (ha : 0 < a) (hc : 0 < c) (hΛ : Λ = a / c)
    (ht0 : t₀ = c * mm / (a + c)) (hmm0 : 0 < mm) (hmm1 : mm ≤ 1)
    (hB : t₀ ≤ mm - 3 / 4) (hT : 3 / 4 * mm / Λ ≤ T)
    (hμ1 : ∀ x ∈ Icc (0:ℝ) (3 / 4 * mm), μ x = 1) :
    2 / a * (∫ s in (0:ℝ)..(mm - 3/4), ν (mm - s) * Q r (min s t₀))
      ≤ 2 / c * (∫ ω in (0:ℝ)..T, μ (Λ * ω) * Q r ω)
        + (1 + c / a) * (2 * t₀ ^ 2 / c) * ∫ v in (0:ℝ)..1, scL t₀ r v * dmF v := by
  have ht : 0 < t₀ := by rw [ht0]; positivity
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hQc := continuous_Q hr
  have iQ : ∀ u v : ℝ, IntervalIntegrable (Q r) volume u v := fun u v =>
    hQc.intervalIntegrable u v
  set q := Q r t₀ with hq
  have q0 : 0 ≤ q := Q_nonneg hr ht.le
  -- (1) drop ν
  have s1 : (∫ s in (0:ℝ)..(mm - 3/4), ν (mm - s) * Q r (min s t₀))
      ≤ ∫ s in (0:ℝ)..(mm - 3/4), Q r (min s t₀) := by
    have hm1 : Measurable fun s => Q r (min s t₀) :=
      hQc.measurable.comp (measurable_id.min measurable_const)
    apply intervalIntegral.integral_mono_on (by linarith)
    · refine ii_of_bound_on ((hν.meas.comp (measurable_const.sub measurable_id)).mul hm1)
        (C := 1) (by linarith) (fun s hs => ?_)
      have a1 := hν.abs_le (mm - s)
      have b0 := Q_nonneg hr (le_min hs.1 ht.le)
      have b1 := Q_le hr (le_min hs.1 ht.le)
      have b2 := min_le_right s t₀
      have a2 : |Q r (min s t₀)| ≤ 1 := by rw [abs_of_nonneg b0]; linarith
      show |ν (mm - s) * Q r (min s t₀)| ≤ 1
      rw [abs_mul]; nlinarith [abs_nonneg (ν (mm - s)), abs_nonneg (Q r (min s t₀))]
    · exact (hQc.comp (continuous_id.min continuous_const)).intervalIntegrable _ _
    · intro s hs
      have := Q_nonneg hr (le_min hs.1 ht.le)
      have := hν.le_one (mm - s)
      nlinarith
  -- (2) split at t₀
  have s2 : (∫ s in (0:ℝ)..(mm - 3/4), Q r (min s t₀))
      = (∫ s in (0:ℝ)..t₀, Q r s) + (mm - 3 / 4 - t₀) * q := by
    have ic : ∀ u v : ℝ, IntervalIntegrable (fun s => Q r (min s t₀)) volume u v := fun u v =>
      (hQc.comp (continuous_id.min continuous_const)).intervalIntegrable u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 t₀) (ic t₀ (mm - 3/4))]
    congr 1
    · apply intervalIntegral.integral_congr
      intro s hs; rw [uIcc_of_le ht.le] at hs
      simp only [min_eq_left hs.2]
    · rw [intervalIntegral.integral_congr (g := fun _ => q)]
      · simp
      intro s hs; rw [uIcc_of_le hB] at hs
      simp only [min_eq_right hs.1, hq]
  -- (3) T₃ lower bound
  set W := 3 / 4 * mm / Λ with hW
  have hW0 : 0 ≤ W := by positivity
  have s3 : (∫ ω in (0:ℝ)..W, Q r ω) ≤ ∫ ω in (0:ℝ)..T, μ (Λ * ω) * Q r ω := by
    have iμ : ∀ u v : ℝ, IntervalIntegrable (fun ω => μ (Λ * ω) * Q r ω) volume u v :=
      fun u v => (ii_of_bound (hμ.meas.comp (measurable_const.mul measurable_id))
        (fun ω => hμ.abs_le _) u v).mul_continuousOn hQc.continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals (iμ 0 W) (iμ W T)]
    have e : (∫ ω in (0:ℝ)..W, μ (Λ * ω) * Q r ω) = ∫ ω in (0:ℝ)..W, Q r ω := by
      apply intervalIntegral.integral_congr
      intro ω hω; rw [uIcc_of_le hW0] at hω
      have : Λ * ω ≤ 3 / 4 * mm := by
        have := mul_le_mul_of_nonneg_left hω.2 hΛ0.le
        rw [hW, mul_div_cancel₀ _ (ne_of_gt hΛ0)] at this; exact this
      simp only [hμ1 (Λ * ω) ⟨mul_nonneg hΛ0.le hω.1, this⟩, one_mul]
    rw [e]
    have : 0 ≤ ∫ ω in W..T, μ (Λ * ω) * Q r ω := by
      apply intervalIntegral.integral_nonneg hT
      intro ω hω
      exact mul_nonneg (hμ.nonneg _) (Q_nonneg hr (hW0.trans hω.1))
    linarith
  -- (4) ζ rescaling of T₃
  set ζ := 1 + c / a with hζ
  have hζt : ζ * t₀ = mm / Λ := by
    rw [hζ, ht0, hΛ]; field_simp
  have hζ1 : 1 ≤ ζ := by rw [hζ]; have : 0 ≤ c / a := by positivity
                         linarith
  set I := ∫ u in (0:ℝ)..(3/4), Q r (t₀ * u) with hI
  have s4 : ζ * t₀ * I ≤ ∫ ω in (0:ℝ)..W, Q r ω := by
    have hk : 0 < ζ * t₀ := by positivity
    have : W = ζ * t₀ * (3 / 4) := by rw [hW, hζt]; ring
    rw [this, int_comp_mul hk]
    apply mul_le_mul_of_nonneg_left _ hk.le
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (hQc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    · exact (hQc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    · intro u hu
      apply Q_mono hr
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hζ1) ht.le) hu.1]
  -- (5) the first window piece
  have s5 : (∫ s in (0:ℝ)..t₀, Q r s) ≤ t₀ * q := by
    have := intervalIntegral.integral_mono_on ht.le (iQ 0 t₀)
      (intervalIntegrable_const (c := q)) (fun s hs => Q_mono hr hs.2)
    simpa [mul_comm] using this
  -- (6) the model
  have s6 : t₀ ^ 2 * (∫ v in (0:ℝ)..1, scL t₀ r v * dmF v) = t₀ / 4 * q - t₀ * I := by
    rw [model_P_eq (col_scL hr t₀)]
    have e1 : t₀ * Q (scL t₀ r) 1 = q := by rw [Q_scL ht, mul_one]
    have e2 : t₀ * (∫ u in (0:ℝ)..(3/4), Q (scL t₀ r) u) = I := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro u _; exact Q_scL ht u
    have : t₀ ^ 2 * (1 / 4 * Q (scL t₀ r) 1 - ∫ u in (0:ℝ)..(3/4), Q (scL t₀ r) u)
        = t₀ / 4 * (t₀ * Q (scL t₀ r) 1) - t₀ * (t₀ * ∫ u in (0:ℝ)..(3/4), Q (scL t₀ r) u) := by
      ring
    rw [this, e1, e2]
  -- assemble
  have hfin : (1 + c / a) * (2 * t₀ ^ 2 / c) * (∫ v in (0:ℝ)..1, scL t₀ r v * dmF v)
      = 2 / c * ζ * (t₀ ^ 2 * ∫ v in (0:ℝ)..1, scL t₀ r v * dmF v) := by
    rw [hζ]; ring
  rw [hfin, s6]
  have hζt' : ζ * t₀ = c * mm / a := by
    rw [hζt, hΛ]; field_simp
  have key : 2 / a * ((mm - 3 / 4) * q) ≤ 2 / c * (ζ * t₀ / 4 * q) := by
    rw [hζt']
    have : 2 / c * (c * mm / a / 4 * q) = 2 / a * (mm / 4 * q) := by field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have L1 : 2 / a * (∫ s in (0:ℝ)..(mm - 3/4), ν (mm - s) * Q r (min s t₀))
      ≤ 2 / a * ((mm - 3 / 4) * q) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [s2] at s1; nlinarith
  have R1 : 2 / c * (ζ * t₀ * I) ≤ 2 / c * (∫ ω in (0:ℝ)..T, μ (Λ * ω) * Q r ω) :=
    mul_le_mul_of_nonneg_left (s4.trans s3) (by positivity)
  have : 2 / c * ζ * (t₀ / 4 * q - t₀ * I) = 2 / c * (ζ * t₀ / 4 * q) - 2 / c * (ζ * t₀ * I) := by
    ring
  rw [this]
  linarith

end AxayCO
