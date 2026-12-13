import AxayCZ.SOPairStarE

/-!
The rescaling of (★) with the window centred at a general point `m0` (instead of `1`):
`g u = s (m0 + t₀ (u - 1))`.  Used for the even case with `γ < 1/2`, where the
centre is `m0 = 2γ`.
-/

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

/-- rescaled `J₊` colour near `m0` -/
def scPm (t₀ m0 : ℝ) (s : ℝ → ℝ) (u : ℝ) : ℝ := s (m0 + t₀ * (u - 1))

lemma col_scPm {s : ℝ → ℝ} (hs : Col s) (t₀ m0 : ℝ) : Col (scPm t₀ m0 s) :=
  ⟨hs.meas.comp (measurable_const.add (measurable_const.mul (measurable_id.sub_const 1))),
    fun _ => hs.nonneg _, fun _ => hs.le_one _⟩

lemma RRx_scaleM {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) {t₀ σ m0 : ℝ} (ht : 0 < t₀)
    (hω : t₀ ≤ m0 + t₀ * (σ - 1)) :
    t₀ * KrrF (scL t₀ r) (scPm t₀ m0 s) σ ≤ RRx r s (m0 + t₀ * (σ - 1)) := by
  set ω := m0 + t₀ * (σ - 1) with hωdef
  have ii : ∀ u v : ℝ, IntervalIntegrable (fun ξ => r ξ * s (ω - ξ)) volume u v := fun u v =>
    ii_of_bound (hr.meas.mul (hs.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hr.abs_le ξ) (hs.abs_le (ω - ξ))) u v
  have split : RRx r s ω = (∫ ξ in (0:ℝ)..t₀, r ξ * s (ω - ξ)) + ∫ ξ in t₀..ω, r ξ * s (ω - ξ) := by
    unfold RRx; rw [intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)]
  have rest : 0 ≤ ∫ ξ in t₀..ω, r ξ * s (ω - ξ) :=
    intervalIntegral.integral_nonneg hω (fun _ _ => mul_nonneg (hr.nonneg _) (hs.nonneg _))
  have chg : t₀ * KrrF (scL t₀ r) (scPm t₀ m0 s) σ = ∫ ξ in (0:ℝ)..t₀, r ξ * s (ω - ξ) := by
    unfold KrrF scL scPm
    have := intervalIntegral.integral_comp_mul_left (fun ξ => r ξ * s (ω - ξ)) (a := 0) (b := 1)
      (ne_of_gt ht)
    simp only [mul_zero, mul_one] at this
    rw [show (∫ v in (0:ℝ)..1, r (t₀ * v) * s (m0 + t₀ * (σ - v - 1)))
        = ∫ v in (0:ℝ)..1, r (t₀ * v) * s (ω - t₀ * v) by
      apply intervalIntegral.integral_congr; intro v _; simp only [hωdef]; congr 2; ring]
    rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]
  rw [chg, split]; linarith

lemma BBx_scaleM {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) {t₀ σ m0 : ℝ} (ht : 0 < t₀)
    (hω : t₀ ≤ m0 + t₀ * (σ - 1)) :
    t₀ * KbbF (scL t₀ r) (scPm t₀ m0 s) σ ≤ BBx r s (m0 + t₀ * (σ - 1)) := by
  rw [Kbb_eq_Krr]
  exact RRx_scaleM hr.compl hs.compl ht hω

theorem G2_scaleM {r p q : ℝ → ℝ} (hr : Col r) (hp : Col p) (hq : Col q) {a t₀ S n c m0 : ℝ}
    (hα0 : 0 ≤ 1 - 1 / a) (hα1 : 1 - 1 / a ≤ 1)
    (hpq : ∀ y, (1 - 1 / a) * q y ≤ p y) (hpq' : ∀ y, (1 - 1 / a) * (1 - q y) ≤ 1 - p y)
    (ht : 0 < t₀) (hm0 : t₀ ≤ m0) (hS : 0 ≤ S) (hn : 0 < n) (hnc : 2 * n ≤ c) (hc : 4 ≤ c)
    {X : ℝ → ℝ} (hXm : Measurable X)
    (hX : ∀ σ ∈ Icc 1 (S + 2), 2 * t₀ * (σ - 1 - S) ≤ X (m0 + t₀ * (σ - 1))) :
    2 * t₀ ^ 2 / c * (1 - 1 / a) * (∫ σ in (1:ℝ)..(S + 2),
        min (4 * KrrF (scL t₀ r) (scPm t₀ m0 q) σ)
          (2 * max (σ - 1 - S) 0 + 4 * KbbF (scL t₀ r) (scPm t₀ m0 q) σ))
      ≤ ∫ ω in m0..(m0 + t₀ * (S + 1)), min (2 * RRx r p ω) (max (X ω) 0 / n + 2 * BBx r p ω) := by
  set α := 1 - 1 / a with hαdef
  set f := scL t₀ r
  set g := scPm t₀ m0 q
  have hf := col_scL hr t₀
  have hg := col_scPm hq t₀ m0
  have hc0 : 0 < c := by linarith
  set H : ℝ → ℝ := fun ω => min (2 * RRx r p ω) (max (X ω) 0 / n + 2 * BBx r p ω) with hH
  -- change of variables
  have hcv : (∫ ω in m0..(m0 + t₀ * (S + 1)), H ω)
      = t₀ * ∫ σ in (1:ℝ)..(S + 2), H (t₀ * σ + (m0 - t₀)) := by
    have := intervalIntegral.integral_comp_mul_add H (ne_of_gt ht) (m0 - t₀) (a := 1) (b := S + 2)
    rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]
    congr 1 <;> ring
  -- pointwise
  have hpt : ∀ σ ∈ Icc (1:ℝ) (S + 2),
      2 * t₀ / c * α * min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ)
        ≤ H (t₀ * σ + (m0 - t₀)) := by
    intro σ hσ
    have harg : t₀ * σ + (m0 - t₀) = m0 + t₀ * (σ - 1) := by ring
    have hω : t₀ ≤ m0 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have hω0 : (0:ℝ) ≤ m0 + t₀ * (σ - 1) := by linarith
    have R1 := RRx_scaleM hr hp ht hω
    have B1 := BBx_scaleM hr hp ht hω
    have R2 := Krr_mono_fac hf hg (col_scPm hp t₀ m0) hα0 (fun u => hpq _) σ
    have B2 := Kbb_mono_fac hf hg (col_scPm hp t₀ m0) hα0 (fun u => hpq' _) σ
    have K0 := Krr_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one σ
    have Bb0 := Kbb_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one σ
    have hXσ := hX σ hσ
    set y := max (σ - 1 - S) 0
    have hy0 : 0 ≤ y := le_max_right _ _
    have hyX : 2 * t₀ * y ≤ max (X (m0 + t₀ * (σ - 1))) 0 := by
      rcases le_total (σ - 1 - S) 0 with h | h
      · rw [show y = 0 from max_eq_right h]; simp
      · rw [show y = σ - 1 - S from max_eq_left h]; exact hXσ.trans (le_max_left _ _)
    have hyn : 4 * t₀ * α * y / c ≤ max (X (m0 + t₀ * (σ - 1))) 0 / n := by
      rw [div_le_div_iff₀ hc0 hn]
      have : 4 * t₀ * α * y * n ≤ 2 * t₀ * y * c := by
        have h1 : 0 ≤ t₀ * y := mul_nonneg ht.le hy0
        nlinarith [mul_le_mul_of_nonneg_left hα1 (mul_nonneg h1 hn.le)]
      nlinarith [mul_le_mul_of_nonneg_left hyX hc0.le]
    rw [harg]
    show _ ≤ min (2 * RRx r p (m0 + t₀ * (σ - 1)))
      (max (X (m0 + t₀ * (σ - 1))) 0 / n + 2 * BBx r p (m0 + t₀ * (σ - 1)))
    have m1 := min_le_left (4 * KrrF f g σ) (2 * y + 4 * KbbF f g σ)
    have m2 := min_le_right (4 * KrrF f g σ) (2 * y + 4 * KbbF f g σ)
    have mnn : 0 ≤ min (4 * KrrF f g σ) (2 * y + 4 * KbbF f g σ) := le_min (by linarith) (by linarith)
    have k0 : 0 ≤ 2 * t₀ / c * α := by positivity
    apply le_min
    · have e1 : 2 * t₀ / c * α * min (4 * KrrF f g σ) (2 * y + 4 * KbbF f g σ)
          ≤ 2 * t₀ / c * α * (4 * KrrF f g σ) := mul_le_mul_of_nonneg_left m1 k0
      have e2 : 2 * t₀ / c * α * (4 * KrrF f g σ) ≤ 2 * (t₀ * (α * KrrF f g σ)) := by
        rw [show 2 * t₀ / c * α * (4 * KrrF f g σ) = (4 / c) * (2 * (t₀ * (α * KrrF f g σ))) by
          field_simp]
        have : 0 ≤ 2 * (t₀ * (α * KrrF f g σ)) := by positivity
        have : 4 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
        nlinarith
      have e3 : t₀ * (α * KrrF f g σ) ≤ t₀ * KrrF f (scPm t₀ m0 p) σ := mul_le_mul_of_nonneg_left R2 ht.le
      linarith
    · have e1 : 2 * t₀ / c * α * min (4 * KrrF f g σ) (2 * y + 4 * KbbF f g σ)
          ≤ 2 * t₀ / c * α * (2 * y + 4 * KbbF f g σ) := mul_le_mul_of_nonneg_left m2 k0
      have e2 : 2 * t₀ / c * α * (2 * y + 4 * KbbF f g σ)
          = 4 * t₀ * α * y / c + (4 / c) * (2 * (t₀ * (α * KbbF f g σ))) := by
        field_simp; ring
      have e3 : (4 / c) * (2 * (t₀ * (α * KbbF f g σ))) ≤ 2 * (t₀ * (α * KbbF f g σ)) := by
        have : 0 ≤ 2 * (t₀ * (α * KbbF f g σ)) := by positivity
        have : 4 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
        nlinarith
      have e4 : t₀ * (α * KbbF f g σ) ≤ t₀ * KbbF f (scPm t₀ m0 p) σ := mul_le_mul_of_nonneg_left B2 ht.le
      linarith
  -- integrate
  have hS2 : (1:ℝ) ≤ S + 2 := by linarith
  have iH : IntervalIntegrable (fun σ => H (t₀ * σ + (m0 - t₀))) volume 1 (S + 2) := by
    have hm : Measurable fun σ => H (t₀ * σ + (m0 - t₀)) := by
      have hA : Measurable fun σ : ℝ => t₀ * σ + (m0 - t₀) := by fun_prop
      exact (((measurable_const.mul (measurable_RRx hr hp)).comp hA).min
        ((((hXm.comp hA).max measurable_const).div_const n).add
          ((measurable_const.mul (measurable_RRx hr.compl hp.compl)).comp hA)))
    refine ii_bdd hm (C := 2 * (m0 + t₀ * (S + 1))) (fun σ hσ => ?_)
    rw [uIoc_of_le hS2] at hσ
    have harg : t₀ * σ + (m0 - t₀) = m0 + t₀ * (σ - 1) := by ring
    have hω0 : (0:ℝ) ≤ m0 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have hω1 : m0 + t₀ * (σ - 1) ≤ m0 + t₀ * (S + 1) := by nlinarith [hσ.2]
    show |min (2 * RRx r p (t₀ * σ + (m0 - t₀)))
      (max (X (t₀ * σ + (m0 - t₀))) 0 / n + 2 * BBx r p (t₀ * σ + (m0 - t₀)))| ≤ _
    rw [harg]
    have a0 := RRx_nonneg hr hp hω0
    have a1 := RRx_le hr hp hω0
    have b0 : 0 ≤ BBx r p (m0 + t₀ * (σ - 1)) := RRx_nonneg hr.compl hp.compl hω0
    have x0 : 0 ≤ max (X (m0 + t₀ * (σ - 1))) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have mz : 0 ≤ min (2 * RRx r p (m0 + t₀ * (σ - 1)))
        (max (X (m0 + t₀ * (σ - 1))) 0 / n + 2 * BBx r p (m0 + t₀ * (σ - 1))) :=
      le_min (by linarith) (by linarith)
    rw [abs_of_nonneg mz]
    linarith [min_le_left (2 * RRx r p (m0 + t₀ * (σ - 1)))
        (max (X (m0 + t₀ * (σ - 1))) 0 / n + 2 * BBx r p (m0 + t₀ * (σ - 1)))]
  have hmono := intervalIntegral.integral_mono_on hS2
    ((ii_G2m hf hg S 1 (S + 2)).const_mul (2 * t₀ / c * α)) iH hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [hcv]
  have : 2 * t₀ ^ 2 / c * α = t₀ * (2 * t₀ / c * α) := by ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono ht.le

theorem G1_scaleM {r q hb : ℝ → ℝ} (hr : Col r) (hq : Col q) (hhb : Col hb) {a t₀ n c m0 : ℝ}
    (hα0 : 0 ≤ 1 - 1 / a) (hα1 : 1 - 1 / a ≤ 1)
    (hhbq : ∀ y ∈ Icc (m0 - 2 * t₀) m0, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (ht : 0 < t₀) (ht2 : 2 * t₀ ≤ m0) (hm1 : m0 ≤ 1) (hn : 0 < n) (hnc : 2 * n ≤ c) (hc : 2 ≤ c)
    {P : ℝ → ℝ} (hPm : Measurable P) (hP : ∀ ω ∈ Icc (m0 - t₀) m0, m0 - ω ≤ P ω) :
    2 * t₀ ^ 2 / c * (1 - 1 / a) * (∫ σ in (0:ℝ)..1,
        min (2 * KbbF (scL t₀ r) (scPm t₀ m0 q) σ) (1 - σ))
      ≤ ∫ ω in (m0 - t₀)..m0, min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) := by
  set α := 1 - 1 / a with hαdef
  set f := scL t₀ r
  set g := scPm t₀ m0 q
  have hf := col_scL hr t₀
  have hg := col_scPm hq t₀ m0
  have hc0 : 0 < c := by linarith
  set H : ℝ → ℝ := fun ω => min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) with hH
  have hcv : (∫ ω in (m0 - t₀)..m0, H ω) = t₀ * ∫ σ in (0:ℝ)..1, H (t₀ * σ + (m0 - t₀)) := by
    have := intervalIntegral.integral_comp_mul_add H (ne_of_gt ht) (m0 - t₀) (a := 0) (b := 1)
    rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]
    congr 1 <;> ring
  have hpt : ∀ σ ∈ Icc (0:ℝ) 1,
      2 * t₀ / c * α * min (2 * KbbF f g σ) (1 - σ) ≤ H (t₀ * σ + (m0 - t₀)) := by
    intro σ hσ
    have harg : t₀ * σ + (m0 - t₀) = m0 + t₀ * (σ - 1) := by ring
    have hω : t₀ ≤ m0 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have R1 := RRx_scaleM hr.compl hhb ht hω
    have R2 : α * KbbF f g σ ≤ KrrF (scL t₀ (fun x => 1 - r x)) (scPm t₀ m0 hb) σ := by
      rw [Kbb_eq_Krr]
      apply Krr_mono_fac_on hf.compl hg.compl (col_scPm hhb t₀ m0)
      intro u hu
      apply hhbq
      constructor <;> nlinarith [hu.1, hu.2, hσ.1, hσ.2]
    have Bb0 := Kbb_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one σ
    have hPσ := hP (m0 + t₀ * (σ - 1)) ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    rw [harg]
    show _ ≤ min (max (P (m0 + t₀ * (σ - 1))) 0 / n)
      (2 * RRx hb (fun x => 1 - r x) (m0 + t₀ * (σ - 1)))
    rw [RRx_comm]
    have m1 := min_le_left (2 * KbbF f g σ) (1 - σ)
    have m2 := min_le_right (2 * KbbF f g σ) (1 - σ)
    have k0 : 0 ≤ 2 * t₀ / c * α := by positivity
    apply le_min
    · have e1 : 2 * t₀ / c * α * min (2 * KbbF f g σ) (1 - σ) ≤ 2 * t₀ / c * α * (1 - σ) :=
        mul_le_mul_of_nonneg_left m2 k0
      have hP0 : t₀ * (1 - σ) ≤ max (P (m0 + t₀ * (σ - 1))) 0 := by
        have : t₀ * (1 - σ) = m0 - (m0 + t₀ * (σ - 1)) := by ring
        rw [this]; exact hPσ.trans (le_max_left _ _)
      have e2 : 2 * t₀ / c * α * (1 - σ) ≤ max (P (m0 + t₀ * (σ - 1))) 0 / n := by
        rw [le_div_iff₀ hn]
        have h1 : 0 ≤ t₀ * (1 - σ) := mul_nonneg ht.le (by linarith [hσ.2])
        have : 2 * t₀ / c * α * (1 - σ) * n = (t₀ * (1 - σ)) * (2 * α * n / c) := by ring
        rw [this]
        have hk : 2 * α * n / c ≤ 1 := by
          rw [div_le_one hc0]; nlinarith [mul_le_mul_of_nonneg_left hα1 hn.le]
        nlinarith
      linarith
    · have e1 : 2 * t₀ / c * α * min (2 * KbbF f g σ) (1 - σ) ≤ 2 * t₀ / c * α * (2 * KbbF f g σ) :=
        mul_le_mul_of_nonneg_left m1 k0
      have e2 : 2 * t₀ / c * α * (2 * KbbF f g σ) = (2 / c) * (2 * (t₀ * (α * KbbF f g σ))) := by
        field_simp
      have e3 : (2 / c) * (2 * (t₀ * (α * KbbF f g σ))) ≤ 2 * (t₀ * (α * KbbF f g σ)) := by
        have : 0 ≤ 2 * (t₀ * (α * KbbF f g σ)) := by positivity
        have : 2 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
        nlinarith
      have e4 : t₀ * (α * KbbF f g σ) ≤ t₀ * KrrF (scL t₀ (fun x => 1 - r x)) (scPm t₀ m0 hb) σ :=
        mul_le_mul_of_nonneg_left R2 ht.le
      linarith
  have iH : IntervalIntegrable (fun σ => H (t₀ * σ + (m0 - t₀))) volume 0 1 := by
    have hA : Measurable fun σ : ℝ => t₀ * σ + (m0 - t₀) := by fun_prop
    have hm : Measurable fun σ => H (t₀ * σ + (m0 - t₀)) :=
      ((((hPm.max measurable_const).div_const n)).min
        (measurable_const.mul (measurable_RRx hhb hr.compl))).comp hA
    refine ii_bdd hm (C := 2) (fun σ hσ => ?_)
    rw [uIoc_of_le zero_le_one] at hσ
    have harg : t₀ * σ + (m0 - t₀) = m0 + t₀ * (σ - 1) := by ring
    have hω0 : (0:ℝ) ≤ m0 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have hω1 : m0 + t₀ * (σ - 1) ≤ 1 := by nlinarith [hσ.2]
    show |min (max (P (t₀ * σ + (m0 - t₀))) 0 / n)
      (2 * RRx hb (fun x => 1 - r x) (t₀ * σ + (m0 - t₀)))| ≤ 2
    rw [harg]
    have a0 := RRx_nonneg hhb hr.compl hω0
    have a1 := RRx_le hhb hr.compl hω0
    have x0 : 0 ≤ max (P (m0 + t₀ * (σ - 1))) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have mz : 0 ≤ min (max (P (m0 + t₀ * (σ - 1))) 0 / n)
        (2 * RRx hb (fun x => 1 - r x) (m0 + t₀ * (σ - 1))) := le_min x0 (by linarith)
    rw [abs_of_nonneg mz]
    linarith [min_le_right (max (P (m0 + t₀ * (σ - 1))) 0 / n)
        (2 * RRx hb (fun x => 1 - r x) (m0 + t₀ * (σ - 1)))]
  have iM : IntervalIntegrable (fun σ => min (2 * KbbF f g σ) (1 - σ)) volume 0 1 := by
    have Bb0 := Kbb_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one
    have Bb1 := Kbb_le hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one
    refine ii_bdd ((measurable_const.mul (Kbb_meas hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg
      hg.le_one)).min (measurable_const.sub measurable_id)) (C := 2) (fun σ hσ => ?_)
    rw [uIoc_of_le zero_le_one] at hσ
    show |min (2 * KbbF f g σ) (1 - σ)| ≤ 2
    have mz : 0 ≤ min (2 * KbbF f g σ) (1 - σ) := le_min (by linarith [Bb0 σ]) (by linarith [hσ.2])
    rw [abs_of_nonneg mz]
    linarith [min_le_left (2 * KbbF f g σ) (1 - σ), Bb1 σ]
  have hmono := intervalIntegral.integral_mono_on zero_le_one (iM.const_mul (2 * t₀ / c * α)) iH hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [hcv]
  have : 2 * t₀ ^ 2 / c * α = t₀ * (2 * t₀ / c * α) := by ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono ht.le

set_option maxHeartbeats 2000000 in
/-- `G₁` with an error term in the cap. -/
theorem G1_scale_EM {r q hb : ℝ → ℝ} (hr : Col r) (hq : Col q) (hhb : Col hb) {a t₀ n c mm : ℝ}
    (hα0 : 0 ≤ 1 - 1 / a) (hα1 : 1 - 1 / a ≤ 1)
    (hhbq : ∀ y ∈ Icc (mm - 2 * t₀) mm, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (ht : 0 < t₀) (ht2 : 2 * t₀ ≤ mm) (hm1 : mm ≤ 1) (hn : 0 < n) (hnc : 2 * n ≤ c) (hc : 2 ≤ c)
    {P E : ℝ → ℝ} (hPm : Measurable P) (hEm : Measurable E)
    (iE : IntervalIntegrable E volume (mm - t₀) mm)
    (hE0 : ∀ ω ∈ Icc (mm - t₀) mm, 0 ≤ E ω)
    (hP : ∀ ω ∈ Icc (mm - t₀) mm, mm - ω - E ω ≤ P ω) :
    2 * t₀ ^ 2 / c * (1 - 1 / a) * (∫ σ in (0:ℝ)..1,
        min (2 * KbbF (scL t₀ r) (scPm t₀ mm q) σ) (1 - σ))
      ≤ (∫ ω in (mm - t₀)..mm, min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω))
        + 1 / n * ∫ ω in (mm - t₀)..mm, E ω := by
  set P' : ℝ → ℝ := fun ω => max (P ω) 0 + |E ω| with hP'
  have hP'm : Measurable P' := (hPm.max measurable_const).add hEm.abs
  have hP'b : ∀ ω ∈ Icc (mm - t₀) mm, mm - ω ≤ P' ω := by
    intro ω hω
    have := hP ω hω; have := le_max_left (P ω) 0; have := le_abs_self (E ω)
    simp only [hP']; linarith
  have G := G1_scaleM hr hq hhb hα0 hα1 hhbq ht ht2 hm1 hn hnc hc hP'm hP'b
  have hle : t₀ ≤ 1 := by linarith only [ht2, ht, hm1]
  have h1 : mm - t₀ ≤ mm := by linarith only [ht]
  have mY : Measurable (fun ω => 2 * RRx hb (fun x => 1 - r x) ω) := (measurable_RRx hhb hr.compl).const_mul 2
  have iA : IntervalIntegrable (fun ω => min (max (P' ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)) volume (mm - t₀) mm := by
    refine ii_of_bound_on (((hP'm.max measurable_const).div_const n).min mY) (C := 2) h1
      (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have a0 := RRx_nonneg hhb hr.compl hω0
    have a1 := RRx_le hhb hr.compl hω0
    have x0 : 0 ≤ max (P' ω) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have m0 : 0 ≤ min (max (P' ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) := le_min x0 (by linarith only [a0])
    rw [abs_of_nonneg m0]
    have := min_le_right (max (P' ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)
    linarith [hω.2, hm1]
  have iM : IntervalIntegrable (fun ω => min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)) volume (mm - t₀) mm := by
    refine ii_of_bound_on (((hPm.max measurable_const).div_const n).min mY) (C := 2) h1
      (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have a0 := RRx_nonneg hhb hr.compl hω0
    have a1 := RRx_le hhb hr.compl hω0
    have x0 : 0 ≤ max (P ω) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have m0 : 0 ≤ min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) := le_min x0 (by linarith only [a0])
    rw [abs_of_nonneg m0]
    have := min_le_right (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)
    linarith [hω.2, hm1]
  have iB : IntervalIntegrable (fun ω => min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) + 1 / n * E ω) volume
      (mm - t₀) mm := iM.add (iE.const_mul _)
  have hmono := intervalIntegral.integral_mono_on h1 iA iB (fun ω hω => by
    have e0 := hE0 ω hω
    have : max (P' ω) 0 = max (P ω) 0 + E ω := by
      simp only [hP', abs_of_nonneg e0]
      exact max_eq_left (by have := le_max_right (P ω) 0; linarith)
    rw [this]
    have : (max (P ω) 0 + E ω) / n = max (P ω) 0 / n + 1 / n * E ω := by ring
    rw [this]
    have hEn : 0 ≤ 1 / n * E ω := mul_nonneg (by positivity) e0
    rcases le_total (max (P ω) 0 / n + 1 / n * E ω) (2 * RRx hb (fun x => 1 - r x) ω) with h | h
    · rw [min_eq_left h]
      have : max (P ω) 0 / n ≤ 2 * RRx hb (fun x => 1 - r x) ω := by linarith
      rw [min_eq_left this]
    · rw [min_eq_right h]
      have := min_le_right (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)
      rcases le_total (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) with h2 | h2
      · rw [min_eq_left h2]; linarith
      · rw [min_eq_right h2]; linarith)
  rw [intervalIntegral.integral_add iM (iE.const_mul _), intervalIntegral.integral_const_mul] at hmono
  linarith

set_option maxHeartbeats 2000000 in
/-- Per-pair (★) in real units with the `G₁` error. -/
theorem pair_star_real_EM {r p q hb μ ν : ℝ → ℝ} (hr : Col r) (hp : Col p) (hq : Col q)
    (hhb : Col hb) (hμ : Col μ) (hν : Col ν)
    {a c t₀ mm Λ T s₀ n : ℝ} (ha : 7 * c + 8 ≤ a) (hc : 4 ≤ c) (hΛ : Λ = a / c)
    (ht0 : t₀ = c * mm / (a + c)) (hmm0 : 0 < mm) (hmm1 : mm ≤ 1)
    (hB : t₀ ≤ mm - 3 / 4) (hT : 3 / 4 * mm / Λ ≤ T)
    (hμ1 : ∀ x ∈ Icc (0:ℝ) (3 / 4 * mm), μ x = 1)
    (hpq : ∀ y, (1 - 1 / a) * q y ≤ p y) (hpq' : ∀ y, (1 - 1 / a) * (1 - q y) ≤ 1 - p y)
    (hhbq : ∀ y ∈ Icc (mm - 2 * t₀) mm, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (hs₀ : 0 ≤ s₀) (hn : 0 < n) (hnc : 2 * n ≤ c)
    {kp : ℝ} (hk0 : 0 < kp) (hnk : 2 * n ≤ kp * c) (hck : 4 ≤ kp * c)
    {X P E : ℝ → ℝ} (hXm : Measurable X) (hPm : Measurable P) (hEm : Measurable E)
    (iE : IntervalIntegrable E volume (mm - t₀) mm) (hE0 : ∀ ω ∈ Icc (mm - t₀) mm, 0 ≤ E ω)
    (hX : ∀ σ ∈ Icc 1 (s₀ + 2), 2 * t₀ * (σ - 1 - s₀) ≤ X (mm + t₀ * (σ - 1)))
    (hP : ∀ ω ∈ Icc (mm - t₀) mm, mm - ω - E ω ≤ P ω) :
    2 / a * (∫ s in (0:ℝ)..(mm - 3/4), ν (mm - s) * Q r (min s t₀))
      ≤ 2 / c * (∫ ω in (0:ℝ)..T, μ (Λ * ω) * Q r ω)
        + (∫ ω in (mm - t₀)..mm, min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω))
        + 1 / n * (∫ ω in (mm - t₀)..mm, E ω)
        + kp * ∫ ω in mm..(mm + t₀ * (s₀ + 1)),
            min (2 * RRx r p ω) (max (X ω) 0 / n + 2 * BBx r p ω) := by
  have hc0 : 0 < c := by linarith only [hc]
  have ha0 : 0 < a := by linarith only [ha, hc]
  have ht : 0 < t₀ := by rw [ht0]; positivity
  have hα0 : 0 ≤ 1 - 1 / a := by
    rw [sub_nonneg, div_le_one ha0]; linarith only [ha, hc]
  have hα1 : 1 - 1 / a ≤ 1 := by
    have : 0 ≤ 1 / a := by positivity
    linarith only [this]
  have hαpos : 0 < 1 - 1 / a := by
    rw [sub_pos, div_lt_one ha0]; linarith only [ha, hc]
  have ht1 : t₀ ≤ 1 / 4 := by linarith only [hB, hmm1]
  have L := loss_T3_scale hr hμ hν ha0 hc0 hΛ ht0 hmm0 hmm1 hB hT hμ1
  have G1 := G1_scale_EM hr hq hhb hα0 hα1 hhbq ht (by linarith only [hB, ht, ht1]) hmm1 hn hnc
    (by linarith only [hc]) hPm hEm iE hE0 hP
  have G2 := G2_scaleM (c := kp * c) hr hp hq hα0 hα1 hpq hpq' ht (by linarith only [hB, ht]) hs₀ hn hnk hck hXm hX
  have G2' := mul_le_mul_of_nonneg_left G2 hk0.le
  set ζ := (1 + c / a) / (1 - 1 / a) with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ1 : ζ ≤ 8 / 7 := by
    rw [hζ, div_le_iff₀ hαpos]
    have e : (1 + c / a) = (a + c) / a := by field_simp
    have e2 : 8 / 7 * (1 - 1 / a) = 8 / 7 * ((a - 1) / a) := by field_simp
    rw [e, e2, mul_div_assoc', div_le_div_iff_of_pos_right ha0]
    linarith only [ha]
  have hf := col_scL hr t₀
  have hg := col_scPm hq t₀ mm
  have St := star_scaled hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one hs₀ hζ0 hζ1
  set U := 2 * t₀ ^ 2 / c * (1 - 1 / a) with hU
  have hU0 : 0 ≤ U := by positivity
  have St' := mul_le_mul_of_nonneg_left St hU0
  have e : (1 + c / a) * (2 * t₀ ^ 2 / c) = U * ζ := by
    have : a - 1 ≠ 0 := by linarith only [ha, hc]
    rw [hU, hζ]; field_simp
  rw [e, mul_assoc] at L
  rw [mul_add] at St'
  have eG : kp * (2 * t₀ ^ 2 / (kp * c) * (1 - 1 / a) *
      (∫ σ in (1:ℝ)..(s₀ + 2), min (4 * KrrF (scL t₀ r) (scPm t₀ mm q) σ)
        (2 * max (σ - 1 - s₀) 0 + 4 * KbbF (scL t₀ r) (scPm t₀ mm q) σ)))
      = U * (∫ σ in (1:ℝ)..(s₀ + 2), min (4 * KrrF (scL t₀ r) (scPm t₀ mm q) σ)
        (2 * max (σ - 1 - s₀) 0 + 4 * KbbF (scL t₀ r) (scPm t₀ mm q) σ)) := by
    rw [hU]; field_simp
  rw [eG] at G2'
  linarith only [L, St', G1, G2']


set_option maxHeartbeats 4000000 in
/-- (★) summed over the pairs, with the shared `T₁` cap and the shared `T₂` min. -/
theorem pairs_star_realM {κ : Type*} (S : Finset κ) {r p q hb μ ν : κ → ℝ → ℝ}
    (hr : ∀ j ∈ S, Col (r j)) (hp : ∀ j ∈ S, Col (p j)) (hq : ∀ j ∈ S, Col (q j))
    (hhb : ∀ j ∈ S, Col (hb j)) (hμ : ∀ j ∈ S, Col (μ j)) (hν : ∀ j ∈ S, Col (ν j))
    {a c t₀ mm Λ T s₀ n : ℝ} (ha : 7 * c + 8 ≤ a) (hc : 4 ≤ c) (hΛ : Λ = a / c)
    (ht0 : t₀ = c * mm / (a + c)) (hmm0 : 0 < mm) (hmm1 : mm ≤ 1)
    (hB : t₀ ≤ mm - 3 / 4) (hT : 3 / 4 * mm / Λ ≤ T)
    (hμ1 : ∀ j ∈ S, ∀ x ∈ Icc (0:ℝ) (3 / 4 * mm), μ j x = 1)
    (hpq : ∀ j ∈ S, ∀ y, (1 - 1 / a) * q j y ≤ p j y)
    (hpq' : ∀ j ∈ S, ∀ y, (1 - 1 / a) * (1 - q j y) ≤ 1 - p j y)
    (hhbq : ∀ j ∈ S, ∀ y ∈ Icc (mm - 2 * t₀) mm, (1 - 1 / a) * (1 - q j y) ≤ hb j y)
    (hs₀ : 0 ≤ s₀) (hn : 0 < n) (hnc : 2 * n ≤ c) (hcard : (S.card : ℝ) ≤ n)
    {kp : ℝ} (hk0 : 0 < kp) (hnk : 2 * n ≤ kp * c) (hck : 4 ≤ kp * c)
    {X P E : ℝ → ℝ} (hXm : Measurable X) (hPm : Measurable P) (hEm : Measurable E)
    (iE : IntervalIntegrable E volume (mm - t₀) mm) (hE0 : ∀ ω ∈ Icc (mm - t₀) mm, 0 ≤ E ω)
    (hX : ∀ σ ∈ Icc 1 (s₀ + 2), 2 * t₀ * (σ - 1 - s₀) ≤ X (mm + t₀ * (σ - 1)))
    (hP : ∀ ω ∈ Icc (mm - t₀) mm, mm - ω - E ω ≤ P ω) :
    ∑ j ∈ S, 2 / a * (∫ s in (0:ℝ)..(mm - 3/4), ν j (mm - s) * Q (r j) (min s t₀))
      ≤ (∑ j ∈ S, 2 / c * (∫ ω in (0:ℝ)..T, μ j (Λ * ω) * Q (r j) ω))
        + (∫ ω in (mm - t₀)..mm, min (max (P ω) 0)
            (2 * ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω))
        + (∫ ω in (mm - t₀)..mm, E ω)
        + kp * ∫ ω in mm..(mm + t₀ * (s₀ + 1)),
            min (∑ j ∈ S, 2 * RRx (r j) (p j) ω) (max (X ω) 0 + ∑ j ∈ S, 2 * BBx (r j) (p j) ω) := by
  have hc0 : 0 < c := by linarith only [hc]
  have ha0 : 0 < a := by linarith only [ha, hc]
  have ht : 0 < t₀ := by rw [ht0]; positivity
  have ht1 : t₀ ≤ mm := by linarith only [hB, hmm1]
  have h1 : mm - t₀ ≤ mm := by linarith only [ht]
  have h2 : mm ≤ mm + t₀ * (s₀ + 1) := by nlinarith only [ht, hs₀]
  set W := mm + t₀ * (s₀ + 1) with hW
  have each := fun j (hj : j ∈ S) => pair_star_real_EM (hr j hj) (hp j hj) (hq j hj) (hhb j hj)
    (hμ j hj) (hν j hj) ha hc hΛ ht0 hmm0 hmm1 hB hT (hμ1 j hj) (hpq j hj) (hpq' j hj)
    (hhbq j hj) hs₀ hn hnc hk0 hnk hck hXm hPm hEm iE hE0 hX hP
  have hsum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at hsum
  rw [← Finset.mul_sum S (fun j => ∫ ω in mm..W, min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω)) kp] at hsum
  -- integrability of the per-pair G₁ and G₂ integrands
  have iG1 : ∀ j ∈ S, IntervalIntegrable
      (fun ω => min (max (P ω) 0 / n) (2 * RRx (hb j) (fun x => 1 - r j x) ω)) volume (mm - t₀) mm :=
    fun j hj => ii_minPY hPm ((measurable_RRx (hhb j hj) (hr j hj).compl).const_mul 2) hn h1
      (C := 2) (fun ω hω => by
        have hω0 : 0 ≤ ω := by linarith only [hω.1, ht1]
        have a0 := RRx_nonneg (hhb j hj) (hr j hj).compl hω0
        have a1 := RRx_le (hhb j hj) (hr j hj).compl hω0
        exact ⟨by linarith only [a0], by linarith only [a1, hω.2, hmm1]⟩)
  have mR : ∀ j ∈ S, Measurable (RRx (r j) (p j)) := fun j hj => measurable_RRx (hr j hj) (hp j hj)
  have mB : ∀ j ∈ S, Measurable (BBx (r j) (p j)) := fun j hj =>
    measurable_RRx (hr j hj).compl (hp j hj).compl
  have iG2 : ∀ j ∈ S, IntervalIntegrable
      (fun ω => min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω)) volume mm W :=
    fun j hj => by
      refine ii_of_bound_on (((mR j hj).const_mul 2).min
        (((hXm.max measurable_const).div_const n).add ((mB j hj).const_mul 2))) (C := 2 * W) h2
        (fun ω hω => ?_)
      have hω0 : 0 ≤ ω := by linarith only [hω.1, hmm0]
      have a0 := RRx_nonneg (hr j hj) (hp j hj) hω0
      have a1 := RRx_le (hr j hj) (hp j hj) hω0
      have b0 : 0 ≤ BBx (r j) (p j) ω := RRx_nonneg (hr j hj).compl (hp j hj).compl hω0
      have x0 : 0 ≤ max (X ω) 0 / n := div_nonneg (le_max_right _ _) hn.le
      have m0 : 0 ≤ min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω) :=
        le_min (by linarith only [a0]) (by linarith only [x0, b0])
      show |min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω)| ≤ 2 * W
      rw [abs_of_nonneg m0]
      exact (min_le_left _ _).trans (by linarith only [a1, hω.2])
  rw [← intervalIntegral.integral_finsetSum iG1, ← intervalIntegral.integral_finsetSum iG2] at hsum
  -- pointwise splitting
  have iL1 : IntervalIntegrable (fun ω => ∑ j ∈ S,
      min (max (P ω) 0 / n) (2 * RRx (hb j) (fun x => 1 - r j x) ω)) volume (mm - t₀) mm :=
    IntervalIntegrable.sum S iG1 |>.congr (by
      intro x _; simp [Finset.sum_apply])
  have hG1 : (∫ ω in (mm - t₀)..mm, ∑ j ∈ S,
        min (max (P ω) 0 / n) (2 * RRx (hb j) (fun x => 1 - r j x) ω))
      ≤ ∫ ω in (mm - t₀)..mm, min (max (P ω) 0) (2 * ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω) := by
    apply intervalIntegral.integral_mono_on h1 iL1
    · refine ii_of_bound_on ((hPm.max measurable_const).min (measurable_const.mul
        (Finset.measurable_sum S (fun j hj => measurable_RRx (hhb j hj) (hr j hj).compl))))
        (C := 2 * n) h1 (fun ω hω => ?_)
      have hω0 : 0 ≤ ω := by linarith only [hω.1, ht1]
      have hs0 : 0 ≤ ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω :=
        Finset.sum_nonneg (fun j hj => RRx_nonneg (hhb j hj) (hr j hj).compl hω0)
      have hs1 : ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω ≤ ∑ j ∈ S, (1:ℝ) :=
        Finset.sum_le_sum (fun j hj => (RRx_le (hhb j hj) (hr j hj).compl hω0).trans (hω.2.trans hmm1))
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hs1
      have m0 : 0 ≤ min (max (P ω) 0) (2 * ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω) :=
        le_min (le_max_right _ _) (by linarith only [hs0])
      show |min (max (P ω) 0) (2 * ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω)| ≤ 2 * n
      rw [abs_of_nonneg m0]
      exact (min_le_right _ _).trans (by linarith only [hs1, hcard])
    · intro ω _
      have := min_sum_split' S hn hcard (le_max_right (P ω) 0)
        (fun j => 2 * RRx (hb j) (fun x => 1 - r j x) ω)
      rw [← Finset.mul_sum] at this
      exact this
  have iL2 : IntervalIntegrable (fun ω => ∑ j ∈ S,
      min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω)) volume mm W :=
    IntervalIntegrable.sum S iG2 |>.congr (by
      intro x _; simp [Finset.sum_apply])
  have hG2 : (∫ ω in mm..W, ∑ j ∈ S,
        min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω))
      ≤ ∫ ω in mm..W,
          min (∑ j ∈ S, 2 * RRx (r j) (p j) ω) (max (X ω) 0 + ∑ j ∈ S, 2 * BBx (r j) (p j) ω) := by
    apply intervalIntegral.integral_mono_on h2 iL2
    · refine ii_of_bound_on ((Finset.measurable_sum S (fun j hj => (mR j hj).const_mul 2)).min
        ((hXm.max measurable_const).add (Finset.measurable_sum S (fun j hj => (mB j hj).const_mul 2))))
        (C := 2 * n * W) h2 (fun ω hω => ?_)
      have hω0 : 0 ≤ ω := by linarith only [hω.1, hmm0]
      have hs0 : 0 ≤ ∑ j ∈ S, 2 * RRx (r j) (p j) ω :=
        Finset.sum_nonneg (fun j hj => by have := RRx_nonneg (hr j hj) (hp j hj) hω0; linarith only [this])
      have hb0 : 0 ≤ ∑ j ∈ S, 2 * BBx (r j) (p j) ω :=
        Finset.sum_nonneg (fun j hj => by
          have := RRx_nonneg (hr j hj).compl (hp j hj).compl hω0
          show 0 ≤ 2 * BBx (r j) (p j) ω
          unfold BBx; linarith only [this])
      have hs1 : ∑ j ∈ S, 2 * RRx (r j) (p j) ω ≤ ∑ j ∈ S, 2 * W :=
        Finset.sum_le_sum (fun j hj => by
          have := RRx_le (hr j hj) (hp j hj) hω0; linarith only [this, hω.2])
      rw [Finset.sum_const, nsmul_eq_mul] at hs1
      have hW0 : 0 ≤ 2 * W := by nlinarith only [h2, hmm0, ht, hs₀]
      have m0 : 0 ≤ min (∑ j ∈ S, 2 * RRx (r j) (p j) ω)
          (max (X ω) 0 + ∑ j ∈ S, 2 * BBx (r j) (p j) ω) :=
        le_min hs0 (by linarith only [hb0, le_max_right (X ω) 0])
      show |min (∑ j ∈ S, 2 * RRx (r j) (p j) ω)
          (max (X ω) 0 + ∑ j ∈ S, 2 * BBx (r j) (p j) ω)| ≤ 2 * n * W
      rw [abs_of_nonneg m0]
      refine (min_le_left _ _).trans (hs1.trans ?_)
      have := mul_le_mul_of_nonneg_right hcard hW0
      linarith only [this]
    · intro ω _
      exact min_sum_split S hn hcard (le_max_right (X ω) 0)
        (fun j => 2 * RRx (r j) (p j) ω) (fun j => 2 * BBx (r j) (p j) ω)
  -- the error term
  have hEint : 0 ≤ ∫ ω in (mm - t₀)..mm, E ω :=
    intervalIntegral.integral_nonneg h1 (fun ω hω => hE0 ω hω)
  have hEc : ∑ j ∈ S, 1 / n * (∫ ω in (mm - t₀)..mm, E ω) ≤ ∫ ω in (mm - t₀)..mm, E ω := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) * (1 / n) ≤ 1 := by rw [mul_one_div, div_le_one hn]; exact hcard
    nlinarith only [this, hEint]
  have hG2k := mul_le_mul_of_nonneg_left hG2 hk0.le
  linarith only [hsum, hG1, hG2k, hEc]


end AxayCO
