/-
  AxayCZ.SOStar4 — (★) with the sharper flow inequality (`SOFlow4`): the constant `8/7` becomes
  `10/7`. This leaves a quarter of the shared `T₂` min free when `c = 4`.
-/
import AxayCZ.SOStar
import AxayCZ.SOFlow4

open MeasureTheory Set

namespace AxayCO

theorem star_core4 {f g : ℝ → ℝ} (hm : Measurable f) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1)
    {S : ℝ} (hS : 0 ≤ S) :
    ∃ Z : ℝ, 0 ≤ Z ∧ (∫ v in (0:ℝ)..1, f v * dmF v) ≤ Z ∧
      10 / 7 * Z ≤ (∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ))
      + ∫ σ in (1:ℝ)..(S + 2), min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ) := by
  set G2 := ∫ σ in (1:ℝ)..(S + 2), min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ)
  have hKb0 := Kbb_nonneg hm hg h0 h1 g0 g1
  have hKr0 := Krr_nonneg hm hg h0 h1 g0 g1
  have hKb1 := Kbb_le hm hg h0 h1 g0 g1
  have hKr1 := Krr_le hm hg h0 h1 g0 g1
  have hmb := Kbb_meas hm hg h0 h1 g0 g1
  have hmr := Krr_meas hm hg h0 h1 g0 g1
  have iG1 : ∀ a b : ℝ, IntervalIntegrable (fun σ => min (2 * KbbF f g σ) (1 - σ)) volume a b :=
    fun a b => ii_bdd ((measurable_const.mul hmb).min (measurable_const.sub measurable_id))
      (C := 2 + |a| + |b| + 1) (fun x hx => by
        show |min (2 * KbbF f g x) (1 - x)| ≤ 2 + |a| + |b| + 1
        have hx' := hx
        rw [mem_uIoc] at hx'
        have hxab : |x| ≤ |a| + |b| := by
          rcases hx' with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [abs_le] <;> constructor <;>
            linarith [abs_nonneg a, abs_nonneg b, neg_abs_le a, neg_abs_le b,
              le_abs_self a, le_abs_self b]
        have u1 := min_le_left (2 * KbbF f g x) (1 - x)
        have u2 : min (2 * KbbF f g x) (1 - x) ≥ min 0 (1 - x) :=
          min_le_min (by linarith [hKb0 x]) le_rfl
        have u3 : min 0 (1 - x) ≥ -(|a| + |b|) - 1 := le_min (by linarith [abs_nonneg a, abs_nonneg b])
          (by linarith [le_abs_self x])
        rw [abs_le]; constructor <;> linarith [hKb1 x, abs_nonneg a, abs_nonneg b])
  -- G1 restricted to [1-δ,1] is at most G1
  have G1ge : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (∫ σ in (1 - δ)..1, min (2 * KbbF f g σ) (1 - σ)) ≤ ∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ) := by
    intro δ hδ hδ1
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 - δ) (c := 1) (iG1 _ _) (iG1 _ _)]
    have : 0 ≤ ∫ σ in (0:ℝ)..(1 - δ), min (2 * KbbF f g σ) (1 - σ) :=
      intervalIntegral.integral_nonneg (by linarith) (fun σ hσ =>
        le_min (by linarith [hKb0 σ]) (by linarith [hσ.2]))
    linarith
  have G2nn : 0 ≤ G2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun σ _ =>
      le_min (by linarith [hKr0 σ]) (by linarith [hKb0 σ, le_max_right (σ - 1 - S) 0]))
  have G1nn : 0 ≤ ∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ) :=
    intervalIntegral.integral_nonneg zero_le_one (fun σ hσ =>
      le_min (by linarith [hKb0 σ]) (by linarith [hσ.2]))
  -- per-shift bound
  have step : ∀ δ φ : ℝ, 0 < δ → δ < 1 →
      φ ≤ (∫ σ in (1 - δ)..1, min (4 * (1 - δ) / 3) (1 - σ)) →
      (∫ x in (0:ℝ)..(1 - δ), (1 - f x) * f (x + δ)) / (1 - δ) * φ ≤
        (∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ)) + G2 := by
    intro δ φ hδ hδ1 hφ
    set P := ∫ x in (0:ℝ)..(1 - δ), (1 - f x) * f (x + δ) with hPdef
    have hsh : Measurable fun x => f (x + δ) := hm.comp (measurable_id.add_const δ)
    have iP : IntervalIntegrable (fun x => (1 - f x) * f (x + δ)) volume 0 (1 - δ) :=
      ii1 (h := fun x => (1 - f x) * f (x + δ)) (by fun_prop)
        (fun x => mul_nonneg (by linarith [h1 x]) (h0 _))
        (fun x => by have := h0 x; have := h1 x; have := h0 (x + δ); have := h1 (x + δ); nlinarith) _ _
    have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg (by linarith)
      (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
    have hP1 : P ≤ 1 - δ := by
      have : P ≤ ∫ x in (0:ℝ)..(1 - δ), (1:ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) iP intervalIntegrable_const
          (fun x _ => by have := h0 x; have := h1 x; have := h0 (x + δ); have := h1 (x + δ); nlinarith)
      simpa using this
    have hch := chain_int hKb0 hKr0 hKb1 hKr1 hmb hmr hδ hδ1.le hS hP0
      (fun σ _ _ => dich hm hg h0 h1 g0 g1 δ hδ.le hδ1.le σ)
    have hlin := chain_lin δ P hδ hδ1 hP0 hP1
    have hl0 : 0 ≤ P / (1 - δ) := div_nonneg hP0 (by linarith)
    have := G1ge δ hδ.le hδ1.le
    have : P / (1 - δ) * φ ≤ P / (1 - δ) * ∫ σ in (1 - δ)..1, min (4 * (1 - δ) / 3) (1 - σ) :=
      mul_le_mul_of_nonneg_left hφ hl0
    linarith

  have sA := step (1/2) (1/8) (by norm_num) (by norm_num) (by
    have := int_min_big (4 * (1 - 1/2) / 3) (1/2) (by norm_num) (by norm_num); linarith)
  have sB := step (11/20) (121/800) (by norm_num) (by norm_num) (by
    have := int_min_big (4 * (1 - 11/20) / 3) (11/20) (by norm_num) (by norm_num); linarith)
  have sC := step (3/5) (8/45) (by norm_num) (by norm_num) (by
    have := int_min_lin (4 * (1 - 3/5) / 3) (3/5) (by norm_num) (by norm_num); linarith)
  have sD := step (13/20) (7/36) (by norm_num) (by norm_num) (by
    have := int_min_lin (4 * (1 - 13/20) / 3) (13/20) (by norm_num) (by norm_num); linarith)
  have sE := step (7/10) (1/5) (by norm_num) (by norm_num) (by
    have := int_min_lin (4 * (1 - 7/10) / 3) (7/10) (by norm_num) (by norm_num); linarith)
  have sF := step (4/5) (8/45) (by norm_num) (by norm_num) (by
    have := int_min_lin (4 * (1 - 4/5) / 3) (4/5) (by norm_num) (by norm_num); linarith)
  have sG := step (17/20) (3/20) (by norm_num) (by norm_num) (by
    have := int_min_lin (4 * (1 - 17/20) / 3) (17/20) (by norm_num) (by norm_num); linarith)
  have hflow := flow_ineq4 f hm h0 h1
  norm_num at sA sB sC sD sE sF sG hflow
  set Q1 := ∫ x in (0:ℝ)..(1/2), (1 - f x) * f (x + 1/2)
  set Q2 := ∫ x in (0:ℝ)..(9/20), (1 - f x) * f (x + 11/20)
  set Q3 := ∫ x in (0:ℝ)..(2/5), (1 - f x) * f (x + 3/5)
  set Q4 := ∫ x in (0:ℝ)..(7/20), (1 - f x) * f (x + 13/20)
  set Q5 := ∫ x in (0:ℝ)..(3/10), (1 - f x) * f (x + 7/10)
  set Q6 := ∫ x in (0:ℝ)..(1/5), (1 - f x) * f (x + 4/5)
  set Q7 := ∫ x in (0:ℝ)..(3/20), (1 - f x) * f (x + 17/20)
  have q1 : 0 ≤ Q1 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q2 : 0 ≤ Q2 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q3 : 0 ≤ Q3 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q4 : 0 ≤ Q4 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q5 : 0 ≤ Q5 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q6 : 0 ≤ Q6 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q7 : 0 ≤ Q7 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  refine ⟨1/20 * Q1 + 1/20 * Q2 + 1/20 * Q3 + 1/20 * Q4 + 1/20 * Q5 + 1/20 * Q6 + 1/60 * Q7, by positivity, ?_, ?_⟩
  · linarith
  · linarith

theorem star_scaled4 {f g : ℝ → ℝ} (hm : Measurable f) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1)
    {S ζ : ℝ} (hS : 0 ≤ S) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 10 / 7) :
    ζ * ∫ v in (0:ℝ)..1, f v * dmF v ≤
      (∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ))
      + ∫ σ in (1:ℝ)..(S + 2), min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ) := by
  obtain ⟨Z, hZ0, hPZ, hZG⟩ := star_core4 hm hg h0 h1 g0 g1 hS
  have : ζ * (∫ v in (0:ℝ)..1, f v * dmF v) ≤ ζ * Z := mul_le_mul_of_nonneg_left hPZ hζ0
  have : ζ * Z ≤ 10 / 7 * Z := mul_le_mul_of_nonneg_right hζ hZ0
  linarith

end AxayCO
