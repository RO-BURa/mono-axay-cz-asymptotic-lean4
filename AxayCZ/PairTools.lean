/-
  AxayCZ.PairTools — analytic tools for the pair lemma P3:
  monotonicity and simple bounds of RRx, the interval Fubini lower bound,
  the threshold by the intermediate value theorem, and the red-pair lower bound.
-/
import AxayCZ.PairLedger

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {f g f' g' : ℝ → ℝ}

lemma ii_prod (hf : Col f) (hg : Col g) (ω u v : ℝ) :
    IntervalIntegrable (fun ξ => f ξ * g (ω - ξ)) volume u v :=
  ii_of_bound (hf.meas.mul (hg.meas.comp (measurable_const.sub measurable_id)))
    (fun ξ => abs_mul_le_one (hf.abs_le ξ) (hg.abs_le (ω - ξ))) u v

lemma RRx_mono (hf : Col f) (hf' : Col f') (hg : Col g) (hg' : Col g')
    (h1 : ∀ x, f x ≤ f' x) (h2 : ∀ x, g x ≤ g' x) {ω : ℝ} (hω : 0 ≤ ω) :
    RRx f g ω ≤ RRx f' g' ω := by
  unfold RRx
  apply intervalIntegral.integral_mono_on hω (ii_prod hf hg ω 0 ω) (ii_prod hf' hg' ω 0 ω)
  intro ξ _
  exact mul_le_mul (h1 ξ) (h2 _) (hg.nonneg _) ((hf.nonneg ξ).trans (h1 ξ))

lemma RRx_le_Q (hf : Col f) (hg : Col g) {ω : ℝ} (hω : 0 ≤ ω) : RRx f g ω ≤ Q f ω := by
  unfold RRx Q
  apply intervalIntegral.integral_mono_on hω (ii_prod hf hg ω 0 ω) (ii_col hf 0 ω)
  intro ξ _
  exact mul_le_of_le_one_right (hf.nonneg ξ) (hg.le_one _)

lemma RRx_ge (hf : Col f) (hg : Col g) {ω : ℝ} (hω : 0 ≤ ω) :
    Q f ω + Q g ω - ω ≤ RRx f g ω := by
  have hi1 : IntervalIntegrable f volume 0 ω := ii_col hf 0 ω
  have hi2 : IntervalIntegrable (fun ξ => g (ω - ξ)) volume 0 ω := ii_rev hg ω 0 ω
  have e2 : ∫ ξ in (0:ℝ)..ω, g (ω - ξ) = Q g ω := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => g x)]; simp [Q]
  have h : ∫ ξ in (0:ℝ)..ω, (f ξ + g (ω - ξ) - 1) ≤ RRx f g ω := by
    unfold RRx
    apply intervalIntegral.integral_mono_on hω ((hi1.add hi2).sub intervalIntegrable_const)
      (ii_prod hf hg ω 0 ω)
    intro ξ _
    nlinarith [hf.nonneg ξ, hf.le_one ξ, hg.nonneg (ω - ξ), hg.le_one (ω - ξ)]
  rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2, e2] at h
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  unfold Q at *; linarith

lemma Q_abs_le (hg : Col g) (y : ℝ) : |Q g y| ≤ |y| := by
  unfold Q
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := 1)
    (f := g) (fun x _ => by rw [Real.norm_eq_abs]; exact hg.abs_le x)
  simpa [Real.norm_eq_abs] using h

lemma ii_fQ (hf : Col f) (hg : Col g) (v : ℝ) {u w : ℝ} (huw : u ≤ w) :
    IntervalIntegrable (fun ξ => f ξ * Q g (v - ξ)) volume u w := by
  refine ii_of_bound_on (hf.meas.mul ((continuous_Q hg).measurable.comp
    (measurable_const.sub measurable_id))) huw (C := |v| + |u| + |w|) (fun ξ hξ => ?_)
  show |f ξ * Q g (v - ξ)| ≤ _
  rw [abs_mul]
  have h1 := hf.abs_le ξ
  have h2 := Q_abs_le hg (v - ξ)
  have h3 : |v - ξ| ≤ |v| + |u| + |w| := by
    rw [abs_le] at *
    constructor <;> cases abs_cases v <;> cases abs_cases u <;> cases abs_cases w <;>
      linarith [hξ.1, hξ.2]
  calc |f ξ| * |Q g (v - ξ)| ≤ 1 * |Q g (v - ξ)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ |v| + |u| + |w| := by linarith

lemma ii_RRx (hf : Col f) (hg : Col g) {v : ℝ} (hv : 0 ≤ v) :
    IntervalIntegrable (RRx f g) volume 0 v :=
  ii_of_bound_on (measurable_RRx hf hg) hv (C := v) (fun ω hω => by
    rw [abs_of_nonneg (RRx_nonneg hf hg hω.1)]
    exact (RRx_le hf hg hω.1).trans hω.2)

/-- **interval Fubini lower bound**: sums in `[u, v]` with first part `ξ ≤ x ≤ v − u` -/
theorem int_RRx_interval (hf : Col f) (hg : Col g) {u v x : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hx0 : 0 ≤ x) (hx : x ≤ v - u) :
    ∫ ξ in (0:ℝ)..x, f ξ * (Q g (v - ξ) - Q g u) ≤ ∫ ω in u..v, RRx f g ω := by
  have hv : 0 ≤ v := hu.trans huv
  rw [← intervalIntegral.integral_interval_sub_left (ii_RRx hf hg hv) (ii_RRx hf hg hu),
    int_RRx_tri hf hg hv, int_RRx_tri hf hg hu]
  set Fv : ℝ → ℝ := fun ξ => f ξ * Q g (v - ξ)
  set Fu : ℝ → ℝ := fun ξ => f ξ * Q g (u - ξ)
  set H : ℝ → ℝ := fun ξ => f ξ * (Q g (v - ξ) - Q g u)
  have iV : ∀ {p q : ℝ}, p ≤ q → IntervalIntegrable Fv volume p q :=
    fun h => ii_fQ hf hg v h
  have iU : ∀ {p q : ℝ}, p ≤ q → IntervalIntegrable Fu volume p q :=
    fun h => ii_fQ hf hg u h
  have iH : ∀ {p q : ℝ}, p ≤ q → IntervalIntegrable H volume p q := by
    intro p q h
    have e : H = fun ξ => Fv ξ - Q g u * f ξ := by
      funext ξ; simp only [H, Fv]; ring
    rw [e]; exact (iV h).sub ((ii_col hf p q).const_mul _)
  have Qnn : ∀ y, 0 ≤ y → 0 ≤ Q g y := fun y hy => Q_nonneg hg hy
  show ∫ ξ in (0:ℝ)..x, H ξ ≤ (∫ ξ in (0:ℝ)..v, Fv ξ) - ∫ ξ in (0:ℝ)..u, Fu ξ
  rcases le_total x u with hxu | hux
  · -- x ≤ u
    rw [← intervalIntegral.integral_add_adjacent_intervals (iV hx0) (iV (hxu.trans huv)),
      ← intervalIntegral.integral_add_adjacent_intervals (iV hxu) (iV huv),
      ← intervalIntegral.integral_add_adjacent_intervals (iU hx0) (iU hxu)]
    have a1 : ∫ ξ in (0:ℝ)..x, H ξ ≤ ∫ ξ in (0:ℝ)..x, (Fv ξ - Fu ξ) := by
      apply intervalIntegral.integral_mono_on hx0 (iH hx0) ((iV hx0).sub (iU hx0))
      intro ξ hξ
      simp only [H, Fv, Fu]
      have : Q g (u - ξ) ≤ Q g u := Q_mono hg (by linarith [hξ.1])
      nlinarith [hf.nonneg ξ]
    have a2 : 0 ≤ ∫ ξ in x..u, (Fv ξ - Fu ξ) := by
      apply intervalIntegral.integral_nonneg hxu
      intro ξ hξ
      simp only [Fv, Fu]
      have : Q g (u - ξ) ≤ Q g (v - ξ) := Q_mono hg (by linarith)
      nlinarith [hf.nonneg ξ]
    have a3 : 0 ≤ ∫ ξ in u..v, Fv ξ := by
      apply intervalIntegral.integral_nonneg huv
      intro ξ hξ
      exact mul_nonneg (hf.nonneg ξ) (Qnn _ (by linarith [hξ.2]))
    rw [intervalIntegral.integral_sub (iV hx0) (iU hx0)] at a1
    rw [intervalIntegral.integral_sub (iV hxu) (iU hxu)] at a2
    linarith
  · -- u ≤ x
    rw [← intervalIntegral.integral_add_adjacent_intervals (iV hu) (iV (hux.trans (by linarith))),
      ← intervalIntegral.integral_add_adjacent_intervals (iV hux) (iV (by linarith : x ≤ v)),
      ← intervalIntegral.integral_add_adjacent_intervals (iH hu) (iH hux)]
    have a1 : ∫ ξ in (0:ℝ)..u, H ξ ≤ ∫ ξ in (0:ℝ)..u, (Fv ξ - Fu ξ) := by
      apply intervalIntegral.integral_mono_on hu (iH hu) ((iV hu).sub (iU hu))
      intro ξ hξ
      simp only [H, Fv, Fu]
      have : Q g (u - ξ) ≤ Q g u := Q_mono hg (by linarith [hξ.1])
      nlinarith [hf.nonneg ξ]
    have a2 : ∫ ξ in u..x, H ξ ≤ ∫ ξ in u..x, Fv ξ := by
      apply intervalIntegral.integral_mono_on hux (iH hux) (iV hux)
      intro ξ _
      simp only [H, Fv]
      nlinarith [hf.nonneg ξ, Qnn u hu]
    have a3 : 0 ≤ ∫ ξ in x..v, Fv ξ := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro ξ hξ
      exact mul_nonneg (hf.nonneg ξ) (Qnn _ (by linarith [hξ.2]))
    rw [intervalIntegral.integral_sub (iV hu) (iU hu)] at a1
    have a4 : 0 ≤ ∫ ξ in (0:ℝ)..u, Fu ξ := by
      apply intervalIntegral.integral_nonneg hu
      intro ξ hξ
      exact mul_nonneg (hf.nonneg ξ) (Qnn _ (by linarith [hξ.2]))
    linarith

/-- **threshold** by the intermediate value theorem -/
theorem threshold (hg : Col g) {u v δ : ℝ} (huv : u ≤ v) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ Q g v - Q g u) : ∃ t ∈ Icc u v, Q g t - Q g u = δ := by
  have hc : ContinuousOn (fun t => Q g t - Q g u) (Icc u v) :=
    ((continuous_Q hg).sub continuous_const).continuousOn
  have hmem : δ ∈ Icc ((fun t => Q g t - Q g u) u) ((fun t => Q g t - Q g u) v) := by
    simp only [sub_self]; exact ⟨hδ0, hδ⟩
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc huv hc hmem
  exact ⟨t, ht, hte⟩

/-- **red pair** lower bound on a window `[α, β]` of first parts -/
theorem RRx_window (hf : Col f) (hg : Col g) {ω α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ ω) :
    (β - α) - ((β - α) - (Q f β - Q f α)) - ((β - α) - (Q g (ω - α) - Q g (ω - β)))
      ≤ RRx f g ω := by
  have hω : 0 ≤ ω := by linarith
  have h1 : ∫ ξ in α..β, f ξ * g (ω - ξ) ≤ RRx f g ω := by
    unfold RRx
    apply intervalIntegral.integral_mono_interval hα hαβ hβ
    · exact Filter.Eventually.of_forall (fun ξ => mul_nonneg (hf.nonneg _) (hg.nonneg _))
    · exact ii_prod hf hg ω 0 ω
  have hi1 : IntervalIntegrable f volume α β := ii_col hf α β
  have hi2 : IntervalIntegrable (fun ξ => g (ω - ξ)) volume α β := ii_rev hg ω α β
  have h2 : ∫ ξ in α..β, (f ξ + g (ω - ξ) - 1) ≤ ∫ ξ in α..β, f ξ * g (ω - ξ) := by
    apply intervalIntegral.integral_mono_on hαβ ((hi1.add hi2).sub intervalIntegrable_const)
      (ii_prod hf hg ω α β)
    intro ξ _
    nlinarith [hf.nonneg ξ, hf.le_one ξ, hg.nonneg (ω - ξ), hg.le_one (ω - ξ)]
  rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_comp_sub_left
      (fun x => g x)] at h2
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  rw [← Q_sub hf α β, ← Q_sub hg (ω - β) (ω - α)] at h2
  linarith

end AxayCO
