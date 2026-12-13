import AxayCZ.SOStar
import AxayCZ.PairDisc
import AxayCZ.PairLedger

/-!
Rescaling the reduced inequality (★) to real units: `RRx`, `BBx` near `ω = 1` dominate
`t₀ · Krr`, `t₀ · Kbb` of the rescaled colourings `f v = r (t₀ v)`, `g u = s (1 + t₀ (u - 1))`.
-/

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

/-- rescaled `J₋` colour -/
def scL (t₀ : ℝ) (r : ℝ → ℝ) (v : ℝ) : ℝ := r (t₀ * v)
/-- rescaled `J₊` colour near `1` -/
def scP (t₀ : ℝ) (s : ℝ → ℝ) (u : ℝ) : ℝ := s (1 + t₀ * (u - 1))

lemma col_scL {r : ℝ → ℝ} (hr : Col r) (t₀ : ℝ) : Col (scL t₀ r) :=
  ⟨hr.meas.comp (measurable_const.mul measurable_id), fun _ => hr.nonneg _, fun _ => hr.le_one _⟩

lemma col_scP {s : ℝ → ℝ} (hs : Col s) (t₀ : ℝ) : Col (scP t₀ s) :=
  ⟨hs.meas.comp (measurable_const.add (measurable_const.mul (measurable_id.sub_const 1))),
    fun _ => hs.nonneg _, fun _ => hs.le_one _⟩

lemma RRx_scale {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) {t₀ σ : ℝ} (ht : 0 < t₀)
    (hω : t₀ ≤ 1 + t₀ * (σ - 1)) :
    t₀ * KrrF (scL t₀ r) (scP t₀ s) σ ≤ RRx r s (1 + t₀ * (σ - 1)) := by
  set ω := 1 + t₀ * (σ - 1) with hωdef
  have ii : ∀ u v : ℝ, IntervalIntegrable (fun ξ => r ξ * s (ω - ξ)) volume u v := fun u v =>
    ii_of_bound (hr.meas.mul (hs.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hr.abs_le ξ) (hs.abs_le (ω - ξ))) u v
  have split : RRx r s ω = (∫ ξ in (0:ℝ)..t₀, r ξ * s (ω - ξ)) + ∫ ξ in t₀..ω, r ξ * s (ω - ξ) := by
    unfold RRx; rw [intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)]
  have rest : 0 ≤ ∫ ξ in t₀..ω, r ξ * s (ω - ξ) :=
    intervalIntegral.integral_nonneg hω (fun _ _ => mul_nonneg (hr.nonneg _) (hs.nonneg _))
  have chg : t₀ * KrrF (scL t₀ r) (scP t₀ s) σ = ∫ ξ in (0:ℝ)..t₀, r ξ * s (ω - ξ) := by
    unfold KrrF scL scP
    have := intervalIntegral.integral_comp_mul_left (fun ξ => r ξ * s (ω - ξ)) (a := 0) (b := 1)
      (ne_of_gt ht)
    simp only [mul_zero, mul_one] at this
    rw [show (∫ v in (0:ℝ)..1, r (t₀ * v) * s (1 + t₀ * (σ - v - 1)))
        = ∫ v in (0:ℝ)..1, r (t₀ * v) * s (ω - t₀ * v) by
      apply intervalIntegral.integral_congr; intro v _; simp only [hωdef]; congr 2; ring]
    rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]
  rw [chg, split]; linarith

lemma Kbb_eq_Krr (f g : ℝ → ℝ) (σ : ℝ) :
    KbbF f g σ = KrrF (fun v => 1 - f v) (fun u => 1 - g u) σ := rfl

lemma BBx_scale {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) {t₀ σ : ℝ} (ht : 0 < t₀)
    (hω : t₀ ≤ 1 + t₀ * (σ - 1)) :
    t₀ * KbbF (scL t₀ r) (scP t₀ s) σ ≤ BBx r s (1 + t₀ * (σ - 1)) := by
  rw [Kbb_eq_Krr]
  exact RRx_scale hr.compl hs.compl ht hω

/-- monotonicity of `KrrF` in the second colouring, with a factor. -/
lemma Krr_mono_fac {f g g' : ℝ → ℝ} (hf : Col f) (hg : Col g) (hg' : Col g') {α : ℝ}
    (hα : 0 ≤ α) (hle : ∀ u, α * g u ≤ g' u) (σ : ℝ) :
    α * KrrF f g σ ≤ KrrF f g' σ := by
  unfold KrrF
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (ii_of_bound (hf.meas.mul (hg.meas.comp (measurable_const.sub measurable_id)))
      (fun v => abs_mul_le_one (hf.abs_le v) (hg.abs_le (σ - v))) 0 1).const_mul α
  · exact ii_of_bound (hf.meas.mul (hg'.meas.comp (measurable_const.sub measurable_id)))
      (fun v => abs_mul_le_one (hf.abs_le v) (hg'.abs_le (σ - v))) 0 1
  · intro v _
    have := hle (σ - v); have := hf.nonneg v
    nlinarith

lemma Kbb_mono_fac {f g g' : ℝ → ℝ} (hf : Col f) (hg : Col g) (hg' : Col g') {α : ℝ}
    (hα : 0 ≤ α) (hle : ∀ u, α * (1 - g u) ≤ 1 - g' u) (σ : ℝ) :
    α * KbbF f g σ ≤ KbbF f g' σ := by
  rw [Kbb_eq_Krr, Kbb_eq_Krr]
  exact Krr_mono_fac hf.compl hg.compl hg'.compl hα hle σ

/-- integrability of the model `G₂` integrand -/
lemma ii_G2m {f g : ℝ → ℝ} (hf : Col f) (hg : Col g) (S u v : ℝ) :
    IntervalIntegrable (fun σ => min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ))
      volume u v := by
  have hK0 := Krr_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one
  have hK1 := Krr_le hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one
  have hB0 := Kbb_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one
  refine ii_bdd ((measurable_const.mul (Krr_meas hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one)).min
    ((measurable_const.mul ((measurable_id.sub_const 1 |>.sub_const S).max measurable_const)).add
      (measurable_const.mul (Kbb_meas hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one))))
    (C := 4) (fun x _ => ?_)
  show |min (4 * KrrF f g x) (2 * max (x - 1 - S) 0 + 4 * KbbF f g x)| ≤ 4
  have m0 : 0 ≤ min (4 * KrrF f g x) (2 * max (x - 1 - S) 0 + 4 * KbbF f g x) :=
    le_min (by linarith [hK0 x]) (by linarith [le_max_right (x - 1 - S) 0, hB0 x])
  rw [abs_of_nonneg m0]
  linarith [min_le_left (4 * KrrF f g x) (2 * max (x - 1 - S) 0 + 4 * KbbF f g x), hK1 x]

/-- `G₂` in real units dominates the rescaled model `G₂` (one pair, shared `X`). -/
theorem G2_scale {r p q : ℝ → ℝ} (hr : Col r) (hp : Col p) (hq : Col q) {a t₀ S n c : ℝ}
    (hα0 : 0 ≤ 1 - 1 / a) (hα1 : 1 - 1 / a ≤ 1)
    (hpq : ∀ y, (1 - 1 / a) * q y ≤ p y) (hpq' : ∀ y, (1 - 1 / a) * (1 - q y) ≤ 1 - p y)
    (ht : 0 < t₀) (ht1 : t₀ ≤ 1) (hS : 0 ≤ S) (hn : 0 < n) (hnc : 2 * n ≤ c) (hc : 4 ≤ c)
    {X : ℝ → ℝ} (hXm : Measurable X)
    (hX : ∀ σ ∈ Icc 1 (S + 2), 2 * t₀ * (σ - 1 - S) ≤ X (1 + t₀ * (σ - 1))) :
    2 * t₀ ^ 2 / c * (1 - 1 / a) * (∫ σ in (1:ℝ)..(S + 2),
        min (4 * KrrF (scL t₀ r) (scP t₀ q) σ)
          (2 * max (σ - 1 - S) 0 + 4 * KbbF (scL t₀ r) (scP t₀ q) σ))
      ≤ ∫ ω in (1:ℝ)..(1 + t₀ * (S + 1)), min (2 * RRx r p ω) (max (X ω) 0 / n + 2 * BBx r p ω) := by
  set α := 1 - 1 / a with hαdef
  set f := scL t₀ r
  set g := scP t₀ q
  have hf := col_scL hr t₀
  have hg := col_scP hq t₀
  have hc0 : 0 < c := by linarith
  set H : ℝ → ℝ := fun ω => min (2 * RRx r p ω) (max (X ω) 0 / n + 2 * BBx r p ω) with hH
  -- change of variables
  have hcv : (∫ ω in (1:ℝ)..(1 + t₀ * (S + 1)), H ω)
      = t₀ * ∫ σ in (1:ℝ)..(S + 2), H (t₀ * σ + (1 - t₀)) := by
    have := intervalIntegral.integral_comp_mul_add H (ne_of_gt ht) (1 - t₀) (a := 1) (b := S + 2)
    rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]
    congr 1 <;> ring
  -- pointwise
  have hpt : ∀ σ ∈ Icc (1:ℝ) (S + 2),
      2 * t₀ / c * α * min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ)
        ≤ H (t₀ * σ + (1 - t₀)) := by
    intro σ hσ
    have harg : t₀ * σ + (1 - t₀) = 1 + t₀ * (σ - 1) := by ring
    have hω : t₀ ≤ 1 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have hω0 : (0:ℝ) ≤ 1 + t₀ * (σ - 1) := by linarith
    have R1 := RRx_scale hr hp ht hω
    have B1 := BBx_scale hr hp ht hω
    have R2 := Krr_mono_fac hf hg (col_scP hp t₀) hα0 (fun u => hpq _) σ
    have B2 := Kbb_mono_fac hf hg (col_scP hp t₀) hα0 (fun u => hpq' _) σ
    have K0 := Krr_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one σ
    have Bb0 := Kbb_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one σ
    have hXσ := hX σ hσ
    set y := max (σ - 1 - S) 0
    have hy0 : 0 ≤ y := le_max_right _ _
    have hyX : 2 * t₀ * y ≤ max (X (1 + t₀ * (σ - 1))) 0 := by
      rcases le_total (σ - 1 - S) 0 with h | h
      · rw [show y = 0 from max_eq_right h]; simp
      · rw [show y = σ - 1 - S from max_eq_left h]; exact hXσ.trans (le_max_left _ _)
    have hyn : 4 * t₀ * α * y / c ≤ max (X (1 + t₀ * (σ - 1))) 0 / n := by
      rw [div_le_div_iff₀ hc0 hn]
      have : 4 * t₀ * α * y * n ≤ 2 * t₀ * y * c := by
        have h1 : 0 ≤ t₀ * y := mul_nonneg ht.le hy0
        nlinarith [mul_le_mul_of_nonneg_left hα1 (mul_nonneg h1 hn.le)]
      nlinarith [mul_le_mul_of_nonneg_left hyX hc0.le]
    rw [harg]
    show _ ≤ min (2 * RRx r p (1 + t₀ * (σ - 1)))
      (max (X (1 + t₀ * (σ - 1))) 0 / n + 2 * BBx r p (1 + t₀ * (σ - 1)))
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
      have e3 : t₀ * (α * KrrF f g σ) ≤ t₀ * KrrF f (scP t₀ p) σ := mul_le_mul_of_nonneg_left R2 ht.le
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
      have e4 : t₀ * (α * KbbF f g σ) ≤ t₀ * KbbF f (scP t₀ p) σ := mul_le_mul_of_nonneg_left B2 ht.le
      linarith
  -- integrate
  have hS2 : (1:ℝ) ≤ S + 2 := by linarith
  have iH : IntervalIntegrable (fun σ => H (t₀ * σ + (1 - t₀))) volume 1 (S + 2) := by
    have hm : Measurable fun σ => H (t₀ * σ + (1 - t₀)) := by
      have hA : Measurable fun σ : ℝ => t₀ * σ + (1 - t₀) := by fun_prop
      exact (((measurable_const.mul (measurable_RRx hr hp)).comp hA).min
        ((((hXm.comp hA).max measurable_const).div_const n).add
          ((measurable_const.mul (measurable_RRx hr.compl hp.compl)).comp hA)))
    refine ii_bdd hm (C := 2 * (1 + t₀ * (S + 1))) (fun σ hσ => ?_)
    rw [uIoc_of_le hS2] at hσ
    have harg : t₀ * σ + (1 - t₀) = 1 + t₀ * (σ - 1) := by ring
    have hω0 : (0:ℝ) ≤ 1 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have hω1 : 1 + t₀ * (σ - 1) ≤ 1 + t₀ * (S + 1) := by nlinarith [hσ.2]
    show |min (2 * RRx r p (t₀ * σ + (1 - t₀)))
      (max (X (t₀ * σ + (1 - t₀))) 0 / n + 2 * BBx r p (t₀ * σ + (1 - t₀)))| ≤ _
    rw [harg]
    have a0 := RRx_nonneg hr hp hω0
    have a1 := RRx_le hr hp hω0
    have b0 : 0 ≤ BBx r p (1 + t₀ * (σ - 1)) := RRx_nonneg hr.compl hp.compl hω0
    have x0 : 0 ≤ max (X (1 + t₀ * (σ - 1))) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have m0 : 0 ≤ min (2 * RRx r p (1 + t₀ * (σ - 1)))
        (max (X (1 + t₀ * (σ - 1))) 0 / n + 2 * BBx r p (1 + t₀ * (σ - 1))) :=
      le_min (by linarith) (by linarith)
    rw [abs_of_nonneg m0]
    linarith [min_le_left (2 * RRx r p (1 + t₀ * (σ - 1)))
        (max (X (1 + t₀ * (σ - 1))) 0 / n + 2 * BBx r p (1 + t₀ * (σ - 1)))]
  have hmono := intervalIntegral.integral_mono_on hS2
    ((ii_G2m hf hg S 1 (S + 2)).const_mul (2 * t₀ / c * α)) iH hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [hcv]
  have : 2 * t₀ ^ 2 / c * α = t₀ * (2 * t₀ / c * α) := by ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono ht.le

lemma Krr_mono_fac_on {f g g' : ℝ → ℝ} (hf : Col f) (hg : Col g) (hg' : Col g') {α σ : ℝ}
    (hle : ∀ u ∈ Icc (σ - 1) σ, α * g u ≤ g' u) :
    α * KrrF f g σ ≤ KrrF f g' σ := by
  unfold KrrF
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (ii_of_bound (hf.meas.mul (hg.meas.comp (measurable_const.sub measurable_id)))
      (fun v => abs_mul_le_one (hf.abs_le v) (hg.abs_le (σ - v))) 0 1).const_mul α
  · exact ii_of_bound (hf.meas.mul (hg'.meas.comp (measurable_const.sub measurable_id)))
      (fun v => abs_mul_le_one (hf.abs_le v) (hg'.abs_le (σ - v))) 0 1
  · intro v hv
    have := hle (σ - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩; have := hf.nonneg v
    nlinarith

/-- `G₁` (the `T₁` cap share) in real units dominates the rescaled model `G₁`. -/
theorem G1_scale {r q hb : ℝ → ℝ} (hr : Col r) (hq : Col q) (hhb : Col hb) {a t₀ n c : ℝ}
    (hα0 : 0 ≤ 1 - 1 / a) (hα1 : 1 - 1 / a ≤ 1)
    (hhbq : ∀ y ∈ Icc (1 - 2 * t₀) 1, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (ht : 0 < t₀) (ht2 : 2 * t₀ ≤ 1) (hn : 0 < n) (hnc : 2 * n ≤ c) (hc : 2 ≤ c)
    {P : ℝ → ℝ} (hPm : Measurable P) (hP : ∀ ω ∈ Icc (1 - t₀) 1, 1 - ω ≤ P ω) :
    2 * t₀ ^ 2 / c * (1 - 1 / a) * (∫ σ in (0:ℝ)..1,
        min (2 * KbbF (scL t₀ r) (scP t₀ q) σ) (1 - σ))
      ≤ ∫ ω in (1 - t₀)..1, min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) := by
  set α := 1 - 1 / a with hαdef
  set f := scL t₀ r
  set g := scP t₀ q
  have hf := col_scL hr t₀
  have hg := col_scP hq t₀
  have hc0 : 0 < c := by linarith
  set H : ℝ → ℝ := fun ω => min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) with hH
  have hcv : (∫ ω in (1 - t₀)..1, H ω) = t₀ * ∫ σ in (0:ℝ)..1, H (t₀ * σ + (1 - t₀)) := by
    have := intervalIntegral.integral_comp_mul_add H (ne_of_gt ht) (1 - t₀) (a := 0) (b := 1)
    rw [this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht), one_mul]
    congr 1 <;> ring
  have hpt : ∀ σ ∈ Icc (0:ℝ) 1,
      2 * t₀ / c * α * min (2 * KbbF f g σ) (1 - σ) ≤ H (t₀ * σ + (1 - t₀)) := by
    intro σ hσ
    have harg : t₀ * σ + (1 - t₀) = 1 + t₀ * (σ - 1) := by ring
    have hω : t₀ ≤ 1 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have R1 := RRx_scale hr.compl hhb ht hω
    have R2 : α * KbbF f g σ ≤ KrrF (scL t₀ (fun x => 1 - r x)) (scP t₀ hb) σ := by
      rw [Kbb_eq_Krr]
      apply Krr_mono_fac_on hf.compl hg.compl (col_scP hhb t₀)
      intro u hu
      apply hhbq
      constructor <;> nlinarith [hu.1, hu.2, hσ.1, hσ.2]
    have Bb0 := Kbb_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one σ
    have hPσ := hP (1 + t₀ * (σ - 1)) ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    rw [harg]
    show _ ≤ min (max (P (1 + t₀ * (σ - 1))) 0 / n)
      (2 * RRx hb (fun x => 1 - r x) (1 + t₀ * (σ - 1)))
    rw [RRx_comm]
    have m1 := min_le_left (2 * KbbF f g σ) (1 - σ)
    have m2 := min_le_right (2 * KbbF f g σ) (1 - σ)
    have k0 : 0 ≤ 2 * t₀ / c * α := by positivity
    apply le_min
    · have e1 : 2 * t₀ / c * α * min (2 * KbbF f g σ) (1 - σ) ≤ 2 * t₀ / c * α * (1 - σ) :=
        mul_le_mul_of_nonneg_left m2 k0
      have hP0 : t₀ * (1 - σ) ≤ max (P (1 + t₀ * (σ - 1))) 0 := by
        have : t₀ * (1 - σ) = 1 - (1 + t₀ * (σ - 1)) := by ring
        rw [this]; exact hPσ.trans (le_max_left _ _)
      have e2 : 2 * t₀ / c * α * (1 - σ) ≤ max (P (1 + t₀ * (σ - 1))) 0 / n := by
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
      have e4 : t₀ * (α * KbbF f g σ) ≤ t₀ * KrrF (scL t₀ (fun x => 1 - r x)) (scP t₀ hb) σ :=
        mul_le_mul_of_nonneg_left R2 ht.le
      linarith
  have iH : IntervalIntegrable (fun σ => H (t₀ * σ + (1 - t₀))) volume 0 1 := by
    have hA : Measurable fun σ : ℝ => t₀ * σ + (1 - t₀) := by fun_prop
    have hm : Measurable fun σ => H (t₀ * σ + (1 - t₀)) :=
      ((((hPm.max measurable_const).div_const n)).min
        (measurable_const.mul (measurable_RRx hhb hr.compl))).comp hA
    refine ii_bdd hm (C := 2) (fun σ hσ => ?_)
    rw [uIoc_of_le zero_le_one] at hσ
    have harg : t₀ * σ + (1 - t₀) = 1 + t₀ * (σ - 1) := by ring
    have hω0 : (0:ℝ) ≤ 1 + t₀ * (σ - 1) := by nlinarith [hσ.1]
    have hω1 : 1 + t₀ * (σ - 1) ≤ 1 := by nlinarith [hσ.2]
    show |min (max (P (t₀ * σ + (1 - t₀))) 0 / n)
      (2 * RRx hb (fun x => 1 - r x) (t₀ * σ + (1 - t₀)))| ≤ 2
    rw [harg]
    have a0 := RRx_nonneg hhb hr.compl hω0
    have a1 := RRx_le hhb hr.compl hω0
    have x0 : 0 ≤ max (P (1 + t₀ * (σ - 1))) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have m0 : 0 ≤ min (max (P (1 + t₀ * (σ - 1))) 0 / n)
        (2 * RRx hb (fun x => 1 - r x) (1 + t₀ * (σ - 1))) := le_min x0 (by linarith)
    rw [abs_of_nonneg m0]
    linarith [min_le_right (max (P (1 + t₀ * (σ - 1))) 0 / n)
        (2 * RRx hb (fun x => 1 - r x) (1 + t₀ * (σ - 1)))]
  have iM : IntervalIntegrable (fun σ => min (2 * KbbF f g σ) (1 - σ)) volume 0 1 := by
    have Bb0 := Kbb_nonneg hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one
    have Bb1 := Kbb_le hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one
    refine ii_bdd ((measurable_const.mul (Kbb_meas hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg
      hg.le_one)).min (measurable_const.sub measurable_id)) (C := 2) (fun σ hσ => ?_)
    rw [uIoc_of_le zero_le_one] at hσ
    show |min (2 * KbbF f g σ) (1 - σ)| ≤ 2
    have m0 : 0 ≤ min (2 * KbbF f g σ) (1 - σ) := le_min (by linarith [Bb0 σ]) (by linarith [hσ.2])
    rw [abs_of_nonneg m0]
    linarith [min_le_left (2 * KbbF f g σ) (1 - σ), Bb1 σ]
  have hmono := intervalIntegral.integral_mono_on zero_le_one (iM.const_mul (2 * t₀ / c * α)) iH hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [hcv]
  have : 2 * t₀ ^ 2 / c * α = t₀ * (2 * t₀ / c * α) := by ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono ht.le

end AxayCO
