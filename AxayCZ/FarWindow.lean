/-
  AxayCZ.FarWindow — far red mass of a red-first class, from the cost of its red sums.

  For a density `r` whose front `[0, b]` has blue mass at most `e`, every far sum `ω ≥ 2b` has
  `RR r ω ≥ 2∫₀ᵇ r(y) r(ω − y) dy`.  Integrating against a colour `ρ` of the sums and moving the
  front blue part by Fubini:
  * `far_cost`   : `2∫ᵤᵛ ρ(ω)(Q r ω − Q r (ω − b)) − 2e(Q r v − Q r (u − b)) ≤ ∫ᵤᵛ ρ · RR r`;
  * `far_window` : with `window_mass`,
                   `Q r (v − b) − Q r u ≤ ∫ᵤᵛ (1 − ρ) + (∫ᵤᵛ ρ·RR r / 2 + e(Q r v − Q r (u − b)))/b`.
  Prepared with an AI Assistant.
-/
import Asym.Bal4
import Asym.Thr1
import AxayCZ.WindowMass

open MeasureTheory Set Asym

noncomputable section

namespace AxayBath

variable {r ρ : ℝ → ℝ}

/-- the front-blue part of the far red pairs -/
def frontBlue (r : ℝ → ℝ) (b ω : ℝ) : ℝ := ∫ y in (0:ℝ)..b, (1 - r y) * r (ω - y)

lemma frontBlue_nonneg (hr : Col r) {b : ℝ} (hb : 0 ≤ b) (ω : ℝ) : 0 ≤ frontBlue r b ω :=
  intervalIntegral.integral_nonneg hb (fun y _ =>
    mul_nonneg (by linarith [hr.le_one y]) (hr.nonneg _))

lemma measurable_frontBlue (hr : Col r) (b : ℝ) : Measurable (frontBlue r b) :=
  measurable_int_rmu hr.compl hr 0 b

lemma ii_fb (hr : Col r) (ω u v : ℝ) (huv : u ≤ v) :
    IntervalIntegrable (fun y => (1 - r y) * r (ω - y)) volume u v :=
  ii_of_bound_on (hr.compl.meas.mul (hr.meas.comp (measurable_const.sub measurable_id))) huv
    (C := 1) (fun y _ => by
      have := hr.le_one y; have := hr.nonneg y; have := hr.le_one (ω - y)
      have := hr.nonneg (ω - y)
      show |(1 - r y) * r (ω - y)| ≤ 1
      rw [abs_of_nonneg (by nlinarith)]; nlinarith)

lemma frontBlue_le (hr : Col r) {b : ℝ} (hb : 0 ≤ b) (ω : ℝ) : frontBlue r b ω ≤ b := by
  unfold frontBlue
  have := intervalIntegral.integral_mono_on hb (ii_fb hr ω 0 b hb)
    (intervalIntegrable_const (c := (1:ℝ))) (fun y _ => by
      have := hr.le_one y; have := hr.nonneg y; have := hr.le_one (ω - y)
      have := hr.nonneg (ω - y)
      nlinarith)
  simpa using this

/-- pointwise: a far red pair sum sees the front -/
lemma RR_ge_front (hr : Col r) {b ω : ℝ} (hb : 0 ≤ b) (hω : 2 * b ≤ ω) :
    2 * ((Q r ω - Q r (ω - b)) - frontBlue r b ω) ≤ RR r ω := by
  have h1 := RR_ge_two hr hb hω
  have e1 : ∫ ξ in (0:ℝ)..b, r ξ * r (ω - ξ)
      = (∫ ξ in (0:ℝ)..b, r (ω - ξ)) - frontBlue r b ω := by
    unfold frontBlue
    rw [← intervalIntegral.integral_sub (ii_rev hr ω 0 b) (ii_fb hr ω 0 b hb)]
    congr 1; funext y; ring
  have e2 : ∫ ξ in (0:ℝ)..b, r (ω - ξ) = Q r ω - Q r (ω - b) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => r x), sub_zero, Q_sub hr]
  rw [e1, e2] at h1
  linarith

/-- the front-blue part, integrated over a window, by Fubini -/
lemma int_frontBlue_le (hr : Col r) {b e u v : ℝ} (hb : 0 ≤ b) (huv : u ≤ v)
    (hfront : ∫ y in (0:ℝ)..b, (1 - r y) ≤ e) :
    ∫ ω in u..v, frontBlue r b ω ≤ e * (Q r v - Q r (u - b)) := by
  unfold frontBlue
  rw [rmu_swap hr.compl hr u v 0 b]
  have hD0 : 0 ≤ Q r v - Q r (u - b) := sub_nonneg.mpr (Q_mono hr (by linarith))
  have hin : ∀ y, ∫ ω in u..v, (1 - r y) * r (ω - y)
      = (1 - r y) * (Q r (v - y) - Q r (u - y)) := by
    intro y
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => r x),
      (Q_sub hr _ _).symm]
  rw [intervalIntegral.integral_congr (fun y _ => hin y)]
  have hQc : Continuous (Q r) := continuous_Q hr
  have hgc : Continuous (fun y => Q r (v - y) - Q r (u - y)) :=
    (hQc.comp (continuous_const.sub continuous_id)).sub (hQc.comp (continuous_const.sub continuous_id))
  have hii1 : IntervalIntegrable (fun y => (1 - r y) * (Q r (v - y) - Q r (u - y))) volume 0 b :=
    (ii_col hr.compl 0 b).mul_continuousOn hgc.continuousOn
  have inner : ∀ y ∈ Icc (0:ℝ) b, (1 - r y) * (Q r (v - y) - Q r (u - y))
      ≤ (1 - r y) * (Q r v - Q r (u - b)) := by
    intro y hy
    have hy1 : 0 ≤ 1 - r y := by linarith [hr.le_one y]
    apply mul_le_mul_of_nonneg_left _ hy1
    have a1 := Q_mono hr (show v - y ≤ v by linarith [hy.1])
    have a2 := Q_mono hr (show u - b ≤ u - y by linarith [hy.2])
    linarith
  have step := intervalIntegral.integral_mono_on hb hii1
    (((ii_col hr.compl 0 b)).mul_const (Q r v - Q r (u - b))) inner
  rw [intervalIntegral.integral_mul_const] at step
  have := mul_le_mul_of_nonneg_right hfront hD0
  linarith

/-- **the cost of the far red sums** -/
theorem far_cost (hr : Col r) (hρ : Col ρ) {b e u v : ℝ} (hb : 0 ≤ b) (hu : 2 * b ≤ u)
    (huv : u ≤ v) (hfront : ∫ y in (0:ℝ)..b, (1 - r y) ≤ e) :
    2 * (∫ ω in u..v, ρ ω * (Q r ω - Q r (ω - b))) - 2 * e * (Q r v - Q r (u - b))
      ≤ ∫ ω in u..v, ρ ω * RR r ω := by
  have hQc : Continuous (Q r) := continuous_Q hr
  have hXc : Continuous (fun ω => Q r ω - Q r (ω - b)) := hQc.sub (hQc.comp (continuous_sub_right b))
  have i1 : IntervalIntegrable (fun ω => ρ ω * (Q r ω - Q r (ω - b))) volume u v :=
    (ii_col hρ u v).mul_continuousOn hXc.continuousOn
  have i2 : IntervalIntegrable (fun ω => ρ ω * frontBlue r b ω) volume u v := by
    apply ii_of_bound_on (hρ.meas.mul (measurable_frontBlue hr b)) huv (C := b)
    intro ω _
    have h0 := frontBlue_nonneg hr hb ω
    have h1 := frontBlue_le hr hb ω
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    nlinarith [hρ.le_one ω, hρ.nonneg ω]
  have i3 : IntervalIntegrable (fun ω => ρ ω * RR r ω) volume u v := by
    apply ii_of_bound_on (hρ.meas.mul (measurable_RR hr)) huv (C := |v| + |u|)
    intro ω hω
    have h0 := RR_nonneg hr (show 0 ≤ ω by linarith [hω.1])
    have h1 := RR_le hr (show 0 ≤ ω by linarith [hω.1])
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    have : ω ≤ |v| := le_trans hω.2 (le_abs_self v)
    nlinarith [hρ.le_one ω, hρ.nonneg ω, abs_nonneg u]
  have i4 : IntervalIntegrable (frontBlue r b) volume u v :=
    ii_of_bound_on (measurable_frontBlue hr b) huv (C := b) (fun ω _ => by
      rw [abs_of_nonneg (frontBlue_nonneg hr hb ω)]
      exact frontBlue_le hr hb ω)
  have pt : ∀ ω ∈ Icc u v, 2 * (ρ ω * (Q r ω - Q r (ω - b))) - 2 * (ρ ω * frontBlue r b ω)
      ≤ ρ ω * RR r ω := by
    intro ω hω
    have := RR_ge_front hr hb (le_trans hu hω.1) (ω := ω)
    have hρ0 := hρ.nonneg ω
    nlinarith
  have s1 := intervalIntegral.integral_mono_on huv
    (((i1.const_mul 2).sub (i2.const_mul 2))) i3 pt
  rw [intervalIntegral.integral_sub (i1.const_mul 2) (i2.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at s1
  have s2 : ∫ ω in u..v, ρ ω * frontBlue r b ω ≤ ∫ ω in u..v, frontBlue r b ω :=
    intervalIntegral.integral_mono_on huv i2 i4 (fun ω _ => by
      have := frontBlue_nonneg hr hb ω
      nlinarith [hρ.le_one ω])
  have s3 := int_frontBlue_le hr hb huv hfront
  linarith

/-- **far red mass of a red-first class** -/
theorem far_window (hr : Col r) (hρ : Col ρ) {b e u v : ℝ} (hb : 0 < b) (hu : 2 * b ≤ u)
    (huv : u + b ≤ v) (hfront : ∫ y in (0:ℝ)..b, (1 - r y) ≤ e) :
    Q r (v - b) - Q r u ≤ (∫ ω in u..v, (1 - ρ ω))
      + ((∫ ω in u..v, ρ ω * RR r ω) / 2 + e * (Q r v - Q r (u - b))) / b := by
  have huv' : u ≤ v := by linarith
  have hfc := far_cost hr hρ hb.le hu huv' hfront
  apply window_mass hb huv (continuous_Q hr)
  · intro x _ y _ hxy; exact Q_mono hr hxy
  · intro ω _
    rw [Q_sub hr]
    have := intervalIntegral.integral_mono_on (show ω - b ≤ ω by linarith) (ii_col hr _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => hr.le_one x)
    simp at this; linarith
  · intro x _; exact hρ.le_one x
  · exact ii_col hρ u v
  · linarith

end AxayBath
