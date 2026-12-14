/-
  AxayCZ.StartQuad — §21.4 steps 2 and 3 of lower_bound_c_ge3 (the start bathtub of the J₊ halves).

  μ is a colour on [0, W] (0 ≤ μ ≤ 1) of mass M; μ* = 1 on [0, M]; η = M − ∫₀^M μ is the moved mass.
  * `cum_bounds`: the cumulative difference Δ(ω) = ∫₀^ω μ − min(ω, M) lies in [−η, 0] on [0, W].
  * `quad_lower`: the quadratic part Q(δ) = ∫₀^{W/λ} δ(λω) Δ(ω) dω (δ = μ − μ*) is ≥ −η²/λ  (λ ≥ 1).
  * `start_bathtub`: linear part (slope k, defect D, `AxayBath.almost_bathtub_gain`) plus
    q·Q(δ) with q ≥ 0:  total ≥ ∫₀^M f + (k/2 − q/λ)η² − 2Dη.
  Prepared with an AI Assistant.
-/
import AxayCZ.Bathtub27b

open MeasureTheory Set intervalIntegral

noncomputable section

namespace AxayBath

variable {μ : ℝ → ℝ} {M W : ℝ}

/-- the cumulative difference of a colour against the front-loaded one -/
def cumD (μ : ℝ → ℝ) (M ω : ℝ) : ℝ := (∫ x in (0:ℝ)..ω, μ x) - min ω M

theorem cum_bounds (hM : 0 ≤ M) (hMW : M ≤ W)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hμi : IntervalIntegrable μ volume 0 W) (hmass : ∫ x in (0:ℝ)..W, μ x = M)
    {ω : ℝ} (hω : ω ∈ Icc 0 W) :
    -(M - ∫ x in (0:ℝ)..M, μ x) ≤ cumD μ M ω ∧ cumD μ M ω ≤ 0 := by
  have hW : 0 ≤ W := hω.1.trans hω.2
  have sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ W → IntervalIntegrable μ volume a b := by
    intro a b ha hab hb
    exact hμi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hW]; exact Icc_subset_Icc ha hb)
  have lo : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ W → 0 ≤ ∫ x in a..b, μ x := fun ha hab hb =>
    intervalIntegral.integral_nonneg hab (fun x hx => hμ0 x ⟨ha.trans hx.1, hx.2.trans hb⟩)
  have hi : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ W → ∫ x in a..b, μ x ≤ b - a := by
    intro a b ha hab hb
    have := intervalIntegral.integral_mono_on hab (sub ha hab hb)
      (intervalIntegrable_const (c := (1:ℝ))) (fun x hx => hμ1 x ⟨ha.trans hx.1, hx.2.trans hb⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this
  unfold cumD
  rcases le_total ω M with h | h
  · rw [min_eq_left h]
    have e := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hω.1 (h.trans hMW))
      (sub hω.1 h hMW)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hM hMW)
      (sub hM hMW le_rfl)
    have a1 := hi hω.1 h hMW
    have a2 := hi le_rfl hω.1 (h.trans hMW)
    constructor <;> linarith
  · rw [min_eq_right h]
    have e := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hM hMW)
      (sub hM h hω.2)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hω.1 hω.2)
      (sub hω.1 hω.2 le_rfl)
    have a1 := lo hM h hω.2
    have a2 := lo hω.1 hω.2 le_rfl
    rw [e2.symm] at hmass
    rw [← e] at hmass
    constructor <;> linarith

/-- the front-loaded colour at the z position λω -/
def frontInd (M : ℝ) (x : ℝ) : ℝ := if x ≤ M then 1 else 0

theorem quad_lower {lam : ℝ} (hlam : 1 ≤ lam) (hM : 0 ≤ M) (hMW : M ≤ W)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hμi : IntervalIntegrable μ volume 0 W) (hmass : ∫ x in (0:ℝ)..W, μ x = M)
    (hQi : IntervalIntegrable (fun ω => (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω)
      volume 0 (W / lam)) :
    -((M - ∫ x in (0:ℝ)..M, μ x) ^ 2 / lam)
      ≤ ∫ ω in (0:ℝ)..(W / lam), (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω := by
  have hl0 : 0 < lam := by linarith
  have hW : 0 ≤ W := hM.trans hMW
  set η := M - ∫ x in (0:ℝ)..M, μ x with hη
  have hη0 : 0 ≤ η := by
    have := (cum_bounds hM hMW hμ0 hμ1 hμi hmass ⟨hM, hMW⟩).2
    unfold cumD at this; rw [min_self] at this; linarith
  have h1 : 0 ≤ M / lam := div_nonneg hM hl0.le
  have h2 : M / lam ≤ W / lam := div_le_div_of_nonneg_right hMW hl0.le
  have hWl : W / lam ≤ W := div_le_self hW hlam
  have inW : ∀ ω ∈ Icc (0:ℝ) (W / lam), ω ∈ Icc 0 W := fun ω hω => ⟨hω.1, hω.2.trans hWl⟩
  have inWl : ∀ ω ∈ Icc (0:ℝ) (W / lam), lam * ω ∈ Icc 0 W := fun ω hω =>
    ⟨mul_nonneg hl0.le hω.1, by have := hω.2; rw [le_div_iff₀ hl0] at this; linarith⟩
  have QA := hQi.mono_set (by rw [uIcc_of_le h1, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc le_rfl h2)
  have QB := hQi.mono_set (by rw [uIcc_of_le h2, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc h1 le_rfl)
  have μB : IntervalIntegrable (fun ω => μ (lam * ω)) volume (M / lam) (W / lam) := by
    have := (hμi.mono_set (by rw [uIcc_of_le hMW, uIcc_of_le hW]; exact Icc_subset_Icc hM le_rfl) :
      IntervalIntegrable μ volume M W).comp_mul_left (c := lam)
    exact this
  -- first piece: nonnegative
  have pA : 0 ≤ ∫ ω in (0:ℝ)..(M / lam), (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω := by
    apply intervalIntegral.integral_nonneg h1
    intro ω hω
    have hωW : ω ∈ Icc (0:ℝ) (W / lam) := ⟨hω.1, hω.2.trans h2⟩
    have hx : lam * ω ≤ M := by have := hω.2; rw [le_div_iff₀ hl0] at this; linarith
    have hc := (cum_bounds hM hMW hμ0 hμ1 hμi hmass (inW ω hωW)).2
    have hm := hμ1 _ (inWl ω hωW)
    simp only [frontInd, if_pos hx]
    nlinarith
  -- second piece: at least −η·μ(λω)
  have pB : ∫ ω in (M / lam)..(W / lam), (-η) * μ (lam * ω)
      ≤ ∫ ω in (M / lam)..(W / lam), (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω := by
    apply intervalIntegral.integral_mono_on h2 (μB.const_mul _) QB
    intro ω hω
    have hωW : ω ∈ Icc (0:ℝ) (W / lam) := ⟨h1.trans hω.1, hω.2⟩
    have hc := cum_bounds hM hMW hμ0 hμ1 hμi hmass (inW ω hωW)
    have hm0 := hμ0 _ (inWl ω hωW)
    have hm1 := hμ1 _ (inWl ω hωW)
    by_cases hx : lam * ω ≤ M
    · simp only [frontInd, if_pos hx]
      nlinarith
    · simp only [frontInd, if_neg hx, sub_zero]
      nlinarith
  have ev : ∫ ω in (M / lam)..(W / lam), (-η) * μ (lam * ω) = -η * (η / lam) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hl0.ne',
      smul_eq_mul, mul_div_cancel₀ _ hl0.ne', mul_div_cancel₀ _ hl0.ne']
    have e := intervalIntegral.integral_add_adjacent_intervals
      (hμi.mono_set (by rw [uIcc_of_le hM, uIcc_of_le hW]; exact Icc_subset_Icc le_rfl hMW) :
        IntervalIntegrable μ volume 0 M)
      (hμi.mono_set (by rw [uIcc_of_le hMW, uIcc_of_le hW]; exact Icc_subset_Icc hM le_rfl) :
        IntervalIntegrable μ volume M W)
    rw [hmass] at e
    have : ∫ x in M..W, μ x = η := by rw [hη]; linarith
    rw [this]; field_simp
  rw [ev] at pB
  have e := intervalIntegral.integral_add_adjacent_intervals QA QB
  rw [← e]
  have : -(η ^ 2 / lam) = -η * (η / lam) := by ring
  rw [this]
  linarith

/-- **§21.4, steps 1–3.**  Linear part with slope k and defect D plus q times the quadratic part. -/
theorem start_bathtub {f : ℝ → ℝ} {lam D k q : ℝ} (hlam : 1 ≤ lam) (hM : 0 ≤ M) (hMW : M ≤ W)
    (hD : 0 ≤ D) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hfi : IntervalIntegrable f volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (hfμ : IntervalIntegrable (fun x => f x * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M)
    (hlo : ∀ x ∈ Icc 0 M, f x ≤ f M + D - k * (M - x)) (hhi : ∀ x ∈ Icc M W, f M - D ≤ f x)
    (hQi : IntervalIntegrable (fun ω => (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω)
      volume 0 (W / lam)) :
    (∫ x in (0:ℝ)..M, f x) + (k / 2 - q / lam) * (M - ∫ x in (0:ℝ)..M, μ x) ^ 2
      - 2 * D * (M - ∫ x in (0:ℝ)..M, μ x)
      ≤ (∫ x in (0:ℝ)..W, f x * μ x)
        + q * ∫ ω in (0:ℝ)..(W / lam), (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω := by
  have h1 := almost_bathtub_gain hM hMW hD hk hμ0 hμ1 hfi hμi hfμ hmass hlo hhi
  have h2 := quad_lower hlam hM hMW hμ0 hμ1 hμi hmass hQi
  have h3 := mul_le_mul_of_nonneg_left h2 hq
  have : q * -((M - ∫ x in (0:ℝ)..M, μ x) ^ 2 / lam)
      = -(q / lam) * (M - ∫ x in (0:ℝ)..M, μ x) ^ 2 := by ring
  rw [this] at h3
  nlinarith

/-- with a positive net curvature a = k/2 − q/λ the loss is at most D²/a; with D = 0 there is none -/
theorem start_bathtub_loss {f : ℝ → ℝ} {lam D k q : ℝ} (hlam : 1 ≤ lam) (hM : 0 ≤ M) (hMW : M ≤ W)
    (hD : 0 ≤ D) (hk : 0 ≤ k) (hq : 0 ≤ q) (ha : 0 < k / 2 - q / lam)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hfi : IntervalIntegrable f volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (hfμ : IntervalIntegrable (fun x => f x * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M)
    (hlo : ∀ x ∈ Icc 0 M, f x ≤ f M + D - k * (M - x)) (hhi : ∀ x ∈ Icc M W, f M - D ≤ f x)
    (hQi : IntervalIntegrable (fun ω => (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω)
      volume 0 (W / lam)) :
    (∫ x in (0:ℝ)..M, f x) - D ^ 2 / (k / 2 - q / lam)
      ≤ (∫ x in (0:ℝ)..W, f x * μ x)
        + q * ∫ ω in (0:ℝ)..(W / lam), (μ (lam * ω) - frontInd M (lam * ω)) * cumD μ M ω := by
  have h := start_bathtub hlam hM hMW hD hk hq hμ0 hμ1 hfi hμi hfμ hmass hlo hhi hQi
  set η := M - ∫ x in (0:ℝ)..M, μ x
  set a := k / 2 - q / lam
  have key : 2 * D * η - a * η ^ 2 ≤ D ^ 2 / a := by
    rw [le_div_iff₀ ha]
    nlinarith [sq_nonneg (a * η - D)]
  linarith

end AxayBath
