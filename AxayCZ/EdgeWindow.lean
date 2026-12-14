/-
  AxayCZ.EdgeWindow — red mass of a red-first class at the far edge.

  For an edge `[p, e]` with `e − p ≤ b` and `e ≤ 2p`, a sum `ω ∈ [p, e]` pairs the front `[0, ω − p]`
  with `[p, ω]`, so `RR r ω ≥ 2(∫ₚ^ω r − frontBlue r b ω)`.  With `end_mass`:
  * `edge_window` : `Q r e − Q r p ≤ ∫ₚᵉ (1 − ρ) + √(2C)`,
    `C = ∫ₚᵉ ρ·RR r / 2 + e'(Q r e − Q r (p − b))` (`e'` the front blue mass).
  Prepared with an AI Assistant.
-/
import AxayCZ.FarWindow
import AxayCZ.EndMass

open MeasureTheory Set Asym

noncomputable section

namespace AxayBath

variable {r ρ : ℝ → ℝ}

lemma RR_ge_edge (hr : Col r) {b p ω : ℝ} (hb : 0 ≤ b) (hpω : p ≤ ω) (hωb : ω - p ≤ b)
    (hω2 : ω ≤ 2 * p) :
    2 * ((∫ x in p..ω, r x) - frontBlue r b ω) ≤ RR r ω := by
  have h1 := RR_ge_two hr (b := ω - p) (by linarith) (by linarith)
  have e1 : ∫ ξ in (0:ℝ)..(ω - p), r ξ * r (ω - ξ)
      = (∫ ξ in (0:ℝ)..(ω - p), r (ω - ξ)) - ∫ ξ in (0:ℝ)..(ω - p), (1 - r ξ) * r (ω - ξ) := by
    rw [← intervalIntegral.integral_sub (ii_rev hr ω 0 _) (ii_fb hr ω 0 _ (by linarith))]
    congr 1; funext y; ring
  have e2 : ∫ ξ in (0:ℝ)..(ω - p), r (ω - ξ) = ∫ x in p..ω, r x := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => r x), sub_zero, sub_sub_cancel]
  have e3 : ∫ ξ in (0:ℝ)..(ω - p), (1 - r ξ) * r (ω - ξ) ≤ frontBlue r b ω := by
    unfold frontBlue
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_fb hr ω 0 (ω - p) (by linarith))
      (ii_fb hr ω (ω - p) b hωb)]
    have : 0 ≤ ∫ ξ in (ω - p)..b, (1 - r ξ) * r (ω - ξ) :=
      intervalIntegral.integral_nonneg hωb (fun y _ =>
        mul_nonneg (by linarith [hr.le_one y]) (hr.nonneg _))
    linarith
  rw [e1, e2] at h1
  linarith

/-- **edge red mass of a red-first class** -/
theorem edge_window (hr : Col r) (hρ : Col ρ) {b e' p e : ℝ} (hb : 0 ≤ b) (hpe : p ≤ e)
    (heb : e - p ≤ b) (he2 : e ≤ 2 * p) (hpb : b ≤ p)
    (hfront : ∫ y in (0:ℝ)..b, (1 - r y) ≤ e') :
    Q r e - Q r p ≤ (∫ ω in p..e, (1 - ρ ω))
      + Real.sqrt (2 * ((∫ ω in p..e, ρ ω * RR r ω) / 2 + e' * (Q r e - Q r (p - b)))) := by
  have hGc : Continuous (fun ω => ∫ x in p..ω, r x) := by
    have : (fun ω => ∫ x in p..ω, r x) = fun ω => Q r ω - Q r p := by
      funext ω; rw [Q_sub hr]
    rw [this]; exact (continuous_Q hr).sub continuous_const
  have i1 : IntervalIntegrable (fun ω => ρ ω * ∫ x in p..ω, r x) volume p e :=
    (ii_col hρ p e).mul_continuousOn hGc.continuousOn
  have i2 : IntervalIntegrable (fun ω => ρ ω * frontBlue r b ω) volume p e := by
    apply ii_of_bound_on (hρ.meas.mul (measurable_frontBlue hr b)) hpe (C := b)
    intro ω _
    have h0 := frontBlue_nonneg hr hb ω
    have h1 := frontBlue_le hr hb ω
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    nlinarith [hρ.le_one ω, hρ.nonneg ω]
  have hp0 : 0 ≤ p := le_trans hb hpb
  have i3 : IntervalIntegrable (fun ω => ρ ω * RR r ω) volume p e := by
    apply ii_of_bound_on (hρ.meas.mul (measurable_RR hr)) hpe (C := |e|)
    intro ω hω
    have h0 := RR_nonneg hr (show 0 ≤ ω by linarith [hω.1])
    have h1 := RR_le hr (show 0 ≤ ω by linarith [hω.1])
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    have : ω ≤ |e| := le_trans hω.2 (le_abs_self e)
    nlinarith [hρ.le_one ω, hρ.nonneg ω]
  have i4 : IntervalIntegrable (frontBlue r b) volume p e :=
    ii_of_bound_on (measurable_frontBlue hr b) hpe (C := b) (fun ω _ => by
      rw [abs_of_nonneg (frontBlue_nonneg hr hb ω)]
      exact frontBlue_le hr hb ω)
  have pt : ∀ ω ∈ Icc p e, ρ ω * ∫ x in p..ω, r x
      ≤ ρ ω * RR r ω / 2 + ρ ω * frontBlue r b ω := by
    intro ω hω
    have := RR_ge_edge hr hb hω.1 (by linarith [hω.2]) (by linarith [hω.2]) (ω := ω)
    have hρ0 := hρ.nonneg ω
    nlinarith
  have s1 := intervalIntegral.integral_mono_on hpe i1 ((i3.div_const 2).add i2) pt
  rw [intervalIntegral.integral_add (i3.div_const 2) i2, intervalIntegral.integral_div] at s1
  have s2 : ∫ ω in p..e, ρ ω * frontBlue r b ω ≤ ∫ ω in p..e, frontBlue r b ω :=
    intervalIntegral.integral_mono_on hpe i2 i4 (fun ω _ => by
      have := frontBlue_nonneg hr hb ω
      nlinarith [hρ.le_one ω])
  have s3 := int_frontBlue_le hr hb hpe hfront
  have hC : ∫ ω in p..e, ρ ω * (∫ x in p..ω, r x)
      ≤ (∫ ω in p..e, ρ ω * RR r ω) / 2 + e' * (Q r e - Q r (p - b)) := by linarith
  have hm := end_mass hpe (fun x _ => hr.nonneg x) (fun x _ => hr.le_one x)
    (fun x _ => hρ.nonneg x) (fun x _ => hρ.le_one x) (ii_col hr p e) (ii_col hρ p e) hC
  have hone : ∫ ω in p..e, (1 - ρ ω) = (e - p) - ∫ ω in p..e, ρ ω := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hρ p e)]; simp
  rw [hone, Q_sub hr]
  linarith

end AxayBath
