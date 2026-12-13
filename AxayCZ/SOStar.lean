import AxayCZ.SOFlow

/-!
The reduced per-pair inequality (★) for the even-`c` pair side, in normalized units
(`t₀ = 1`, `c` reduced to `4`):
`∫₀¹ f·dm ≤ ∫₀¹ min(2Kbb, 1-σ) + ∫₁^{S+2} min(4Krr, 2(σ-1-S)₊ + 4Kbb)`,
where `Kbb = (1-f) * (1-g)` and `Krr = f * g` are convolutions.
Proof: chain lemma (`SOChain`) for four shifts, linearised, plus the flow inequality (`SOFlow`).
-/

open MeasureTheory Set

namespace AxayCO

noncomputable def KbbF (f g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, (1 - f v) * (1 - g (σ - v))

noncomputable def KrrF (f g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, f v * g (σ - v)

lemma ii1 {h : ℝ → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (a b : ℝ) :
    IntervalIntegrable h volume a b :=
  ii_bdd hm (C := 1) (fun x _ => by rw [abs_of_nonneg (h0 x)]; exact h1 x)

lemma meas_param {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable fun σ => ∫ v in (0:ℝ)..1, F σ v := by
  have : (fun σ => ∫ v in (0:ℝ)..1, F σ v) = fun σ => ∫ v, F σ v ∂(volume.restrict (Ioc 0 1)) := by
    funext σ; rw [intervalIntegral.integral_of_le zero_le_one]
  rw [this]
  exact (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

section
variable {f g : ℝ → ℝ} (hm : Measurable f) (hg : Measurable g)
  (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1)
include hm hg h0 h1 g0 g1

lemma Kbb_meas : Measurable (KbbF f g) := by
  unfold KbbF
  apply meas_param (F := fun σ v => (1 - f v) * (1 - g (σ - v)))
  exact (measurable_const.sub (hm.comp measurable_snd)).mul
    (measurable_const.sub (hg.comp (measurable_fst.sub measurable_snd)))

lemma Krr_meas : Measurable (KrrF f g) := by
  unfold KrrF
  apply meas_param (F := fun σ v => f v * g (σ - v))
  exact (hm.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))

lemma Kbb_int (σ : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun v => (1 - f v) * (1 - g (σ - v))) volume a b :=
  ii1 (h := fun v => (1 - f v) * (1 - g (σ - v))) (by fun_prop)
    (fun v => mul_nonneg (by linarith [h1 v]) (by linarith [g1 (σ - v)]))
    (fun v => by
      have := h0 v; have := h1 v; have := g0 (σ - v); have := g1 (σ - v)
      nlinarith) a b

lemma Krr_int (σ : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun v => f v * g (σ - v)) volume a b :=
  ii1 (h := fun v => f v * g (σ - v)) (by fun_prop)
    (fun v => mul_nonneg (h0 v) (g0 _))
    (fun v => by
      have := h0 v; have := h1 v; have := g0 (σ - v); have := g1 (σ - v)
      nlinarith) a b

lemma Kbb_nonneg (σ : ℝ) : 0 ≤ KbbF f g σ :=
  intervalIntegral.integral_nonneg zero_le_one
    (fun v _ => mul_nonneg (by linarith [h1 v]) (by linarith [g1 (σ - v)]))

lemma Krr_nonneg (σ : ℝ) : 0 ≤ KrrF f g σ :=
  intervalIntegral.integral_nonneg zero_le_one (fun v _ => mul_nonneg (h0 v) (g0 _))

lemma Kbb_le (σ : ℝ) : KbbF f g σ ≤ 1 := by
  unfold KbbF
  have : ∫ v in (0:ℝ)..1, (1 - f v) * (1 - g (σ - v)) ≤ ∫ v in (0:ℝ)..1, (1:ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one (Kbb_int hm hg h0 h1 g0 g1 σ 0 1)
      intervalIntegrable_const (fun v _ => by
        have := h0 v; have := h1 v; have := g0 (σ - v); have := g1 (σ - v); nlinarith)
  simpa using this

lemma Krr_le (σ : ℝ) : KrrF f g σ ≤ 1 := by
  unfold KrrF
  have : ∫ v in (0:ℝ)..1, f v * g (σ - v) ≤ ∫ v in (0:ℝ)..1, (1:ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one (Krr_int hm hg h0 h1 g0 g1 σ 0 1)
      intervalIntegrable_const (fun v _ => by
        have := h0 v; have := h1 v; have := g0 (σ - v); have := g1 (σ - v); nlinarith)
  simpa using this

/-- The pointwise dichotomy behind the chain lemma. -/
lemma dich (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (σ : ℝ) :
    (∫ x in (0:ℝ)..(1 - δ), (1 - f x) * f (x + δ)) ≤ KbbF f g σ + KrrF f g (σ + δ) := by
  have hsh : Measurable fun x => f (x + δ) := hm.comp (measurable_id.add_const δ)
  -- Kbb part
  have eB : KbbF f g σ = (∫ v in (0:ℝ)..(1 - δ), (1 - f v) * (1 - g (σ - v)))
      + ∫ v in (1 - δ)..1, (1 - f v) * (1 - g (σ - v)) := by
    unfold KbbF
    rw [intervalIntegral.integral_add_adjacent_intervals (Kbb_int hm hg h0 h1 g0 g1 σ _ _)
      (Kbb_int hm hg h0 h1 g0 g1 σ _ _)]
  have pB : 0 ≤ ∫ v in (1 - δ)..1, (1 - f v) * (1 - g (σ - v)) :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun v _ => mul_nonneg (by linarith [h1 v]) (by linarith [g1 (σ - v)]))
  -- Krr part
  have eR : KrrF f g (σ + δ) = (∫ v in (0:ℝ)..δ, f v * g (σ + δ - v))
      + ∫ v in δ..1, f v * g (σ + δ - v) := by
    unfold KrrF
    rw [intervalIntegral.integral_add_adjacent_intervals (Krr_int hm hg h0 h1 g0 g1 _ _ _)
      (Krr_int hm hg h0 h1 g0 g1 _ _ _)]
  have pR : 0 ≤ ∫ v in (0:ℝ)..δ, f v * g (σ + δ - v) :=
    intervalIntegral.integral_nonneg hδ (fun v _ => mul_nonneg (h0 v) (g0 _))
  have sR : (∫ v in δ..1, f v * g (σ + δ - v)) = ∫ x in (0:ℝ)..(1 - δ), f (x + δ) * g (σ - x) := by
    have := intervalIntegral.integral_comp_add_right (fun v => f v * g (σ + δ - v)) δ
      (a := 0) (b := 1 - δ)
    simp only [zero_add, sub_add_cancel] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    congr 2; ring
  have iA : IntervalIntegrable (fun x => f (x + δ) * g (σ - x)) volume 0 (1 - δ) :=
    ii1 (h := fun x => f (x + δ) * g (σ - x)) (by fun_prop)
      (fun x => mul_nonneg (h0 _) (g0 _))
      (fun x => by have := h0 (x + δ); have := h1 (x + δ); have := g0 (σ - x); have := g1 (σ - x); nlinarith) _ _
  have iP : IntervalIntegrable (fun x => (1 - f x) * f (x + δ)) volume 0 (1 - δ) :=
    ii1 (h := fun x => (1 - f x) * f (x + δ)) (by fun_prop)
      (fun x => mul_nonneg (by linarith [h1 x]) (h0 _))
      (fun x => by have := h0 x; have := h1 x; have := h0 (x + δ); have := h1 (x + δ); nlinarith) _ _
  have key : (∫ x in (0:ℝ)..(1 - δ), (1 - f x) * f (x + δ)) ≤
      ∫ x in (0:ℝ)..(1 - δ), ((1 - f x) * (1 - g (σ - x)) + f (x + δ) * g (σ - x)) := by
    apply intervalIntegral.integral_mono_on (by linarith) iP
      ((Kbb_int hm hg h0 h1 g0 g1 σ _ _).add iA)
    intro x _
    have a := h0 x; have b := h1 x; have c := h0 (x + δ); have d := h1 (x + δ)
    have e := g0 (σ - x); have e' := g1 (σ - x)
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 d)) (sub_nonneg.2 e'),
      mul_nonneg (mul_nonneg c a) e]
  rw [intervalIntegral.integral_add (Kbb_int hm hg h0 h1 g0 g1 σ _ _) iA] at key
  rw [eB, eR, sR]
  linarith

end

/-- The exact value of the linearisation integral. -/
lemma int_min_lin (A δ : ℝ) (hA : 0 ≤ A) (hAδ : A ≤ δ) :
    A * δ - A ^ 2 / 2 ≤ ∫ σ in (1 - δ)..1, min A (1 - σ) := by
  have i1 : ∀ a b : ℝ, IntervalIntegrable (fun σ : ℝ => min A (1 - σ)) volume a b := fun a b =>
    (continuous_const.min (continuous_const.sub continuous_id)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - A) (i1 _ _) (i1 _ _)]
  have e1 : (∫ σ in (1 - δ)..(1 - A), min A (1 - σ)) = ∫ σ in (1 - δ)..(1 - A), A := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le (by linarith)] at hσ
    exact min_eq_left (by linarith [hσ.2])
  have e2 : (∫ σ in (1 - A)..1, min A (1 - σ)) = ∫ σ in (1 - A)..1, (1 - σ) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le (by linarith)] at hσ
    exact min_eq_right (by linarith [hσ.1])
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  nlinarith

lemma int_min_big (A δ : ℝ) (hδ : 0 ≤ δ) (hAδ : δ ≤ A) :
    δ ^ 2 / 2 ≤ ∫ σ in (1 - δ)..1, min A (1 - σ) := by
  have e2 : (∫ σ in (1 - δ)..1, min A (1 - σ)) = ∫ σ in (1 - δ)..1, (1 - σ) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le (by linarith)] at hσ
    exact min_eq_right (by linarith [hσ.1])
  rw [e2, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  nlinarith

/-- Linearisation: the chain bound is at least `(Π/(1-δ)) ∫ min(4(1-δ)/3, 1-σ)`. -/
lemma chain_lin (δ P : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hP : 0 ≤ P) (hP1 : P ≤ 1 - δ) :
    P / (1 - δ) * ∫ σ in (1 - δ)..1, min (4 * (1 - δ) / 3) (1 - σ)
      ≤ ∫ σ in (1 - δ)..1, min (min (4 * P / 3) (1 - σ)) (2 * (1 - δ)) := by
  set lam := P / (1 - δ) with hlam
  have hl0 : 0 ≤ lam := div_nonneg hP (by linarith)
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one (by linarith)]; exact hP1
  have hPl : P = lam * (1 - δ) := by rw [hlam]; field_simp
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
  · exact ((continuous_const.min (continuous_const.sub continuous_id)).intervalIntegrable _ _).const_mul _
  · exact ((continuous_const.min (continuous_const.sub continuous_id)).min
      continuous_const).intervalIntegrable _ _
  · intro σ hσ
    have h1 : 0 ≤ 1 - σ := by linarith [hσ.2]
    have m1 := min_le_left (4 * (1 - δ) / 3) (1 - σ)
    have m2 := min_le_right (4 * (1 - δ) / 3) (1 - σ)
    have m0 : 0 ≤ min (4 * (1 - δ) / 3) (1 - σ) := le_min (by linarith) h1
    apply le_min
    · apply le_min
      · rw [hPl]; nlinarith
      · nlinarith
    · nlinarith

theorem star_core {f g : ℝ → ℝ} (hm : Measurable f) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1)
    {S : ℝ} (hS : 0 ≤ S) :
    ∃ Z : ℝ, 0 ≤ Z ∧ (∫ v in (0:ℝ)..1, f v * dmF v) ≤ Z ∧
      8 / 7 * Z ≤ (∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ))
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
  have sC := step (13/20) (7/36) (by norm_num) (by norm_num) (by
    have := int_min_lin (4 * (1 - 13/20) / 3) (13/20) (by norm_num) (by norm_num); linarith)
  have sD := step (3/4) (7/36) (by norm_num) (by norm_num) (by
    have := int_min_lin (4 * (1 - 3/4) / 3) (3/4) (by norm_num) (by norm_num); linarith)
  have hflow := flow_ineq f hm h0 h1
  norm_num at sA sB sC sD
  set Q1 := ∫ x in (0:ℝ)..(1/2), (1 - f x) * f (x + 1/2)
  set Q2 := ∫ x in (0:ℝ)..(9/20), (1 - f x) * f (x + 11/20)
  set Q3 := ∫ x in (0:ℝ)..(7/20), (1 - f x) * f (x + 13/20)
  set Q4 := ∫ x in (0:ℝ)..(1/4), (1 - f x) * f (x + 3/4)
  have q1 : 0 ≤ Q1 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q2 : 0 ≤ Q2 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q3 : 0 ≤ Q3 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  have q4 : 0 ≤ Q4 := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith [h1 x]) (h0 _))
  refine ⟨1/20 * Q1 + 1/10 * Q2 + 1/10 * Q3 + 3/20 * Q4, by positivity, hflow, ?_⟩
  linarith


/-- (★) with a multiplier: `ζ P ≤ G` for `0 ≤ ζ ≤ 8/7`. -/
theorem star_scaled {f g : ℝ → ℝ} (hm : Measurable f) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1)
    {S ζ : ℝ} (hS : 0 ≤ S) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 8 / 7) :
    ζ * ∫ v in (0:ℝ)..1, f v * dmF v ≤
      (∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ))
      + ∫ σ in (1:ℝ)..(S + 2), min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ) := by
  obtain ⟨Z, hZ0, hPZ, hZG⟩ := star_core hm hg h0 h1 g0 g1 hS
  have : ζ * (∫ v in (0:ℝ)..1, f v * dmF v) ≤ ζ * Z := mul_le_mul_of_nonneg_left hPZ hζ0
  have : ζ * Z ≤ 8 / 7 * Z := mul_le_mul_of_nonneg_right hζ hZ0
  linarith

theorem star_reduced {f g : ℝ → ℝ} (hm : Measurable f) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1)
    {S : ℝ} (hS : 0 ≤ S) :
    ∫ v in (0:ℝ)..1, f v * dmF v ≤
      (∫ σ in (0:ℝ)..1, min (2 * KbbF f g σ) (1 - σ))
      + ∫ σ in (1:ℝ)..(S + 2), min (4 * KrrF f g σ) (2 * max (σ - 1 - S) 0 + 4 * KbbF f g σ) := by
  have := star_scaled hm hg h0 h1 g0 g1 hS zero_le_one (by norm_num) (ζ := 1)
  rwa [one_mul] at this

end AxayCO
