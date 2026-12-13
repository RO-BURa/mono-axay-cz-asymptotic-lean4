/-
  Even c, self side: the structure of the two self classes `0, c/2` (threshold of the mean,
  the window `15/32 < b < Λ/16`) and the assembly of the second-order self bound for the mean.
  The self functional of the two classes is `JSelf2`: tied sums weighted by the mean tie colour,
  untied sums by `min(RR2, BB2)`; it is bounded below by the two-class `JK` (Lemmas R and H).
-/
import AxayCZ.SOEvenL
import AxayCZ.CKMain

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

/-- the averaged `E` of the colours is at most the averaged `E` of the multiples-coupled colours,
  up to `(1 − 1/a)²` -/
lemma E2_q_le_E2_rd (ha : 1 ≤ a) (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {X : ℝ} (hX : 0 ≤ X) :
    (1 - 1 / a) ^ 2 * E2 X q0 q1 ≤ E2 X (rd a μ0 q0) (rd a μ1 q1) := by
  have hr0 := Col.rd ha hμ0 hq0
  have hr1 := Col.rd ha hμ1 hq1
  have hk : 0 ≤ (1 - 1 / a) ^ 2 := sq_nonneg _
  unfold E2
  rw [← intervalIntegral.integral_const_mul]
  have hmq : Measurable (fun ω => min (RR2 q0 q1 ω) (BB2 q0 q1 ω)) :=
    (measurable_RR2 hq0 hq1).min (measurable_BB2 hq0 hq1)
  have hmr : Measurable (fun ω => min (RR2 (rd a μ0 q0) (rd a μ1 q1) ω)
      (BB2 (rd a μ0 q0) (rd a μ1 q1) ω)) :=
    (measurable_RR2 hr0 hr1).min (measurable_BB2 hr0 hr1)
  apply intervalIntegral.integral_mono_on hX
  · exact ii_of_bound_on (hmq.const_mul _) hX (C := (1 - 1 / a) ^ 2 * X) (fun ω hω => by
      have h0 : 0 ≤ min (RR2 q0 q1 ω) (BB2 q0 q1 ω) :=
        le_min (RR2_nonneg hq0 hq1 hω.1) (BB2_nonneg hq0 hq1 hω.1)
      have h1 : min (RR2 q0 q1 ω) (BB2 q0 q1 ω) ≤ ω :=
        (min_le_left _ _).trans (RR2_le hq0 hq1 hω.1)
      rw [abs_of_nonneg (mul_nonneg hk h0)]
      exact mul_le_mul_of_nonneg_left (h1.trans hω.2) hk)
  · exact ii_of_bound_on hmr hX (C := X) (fun ω hω => by
      have h0 : 0 ≤ min (RR2 (rd a μ0 q0) (rd a μ1 q1) ω) (BB2 (rd a μ0 q0) (rd a μ1 q1) ω) :=
        le_min (RR2_nonneg hr0 hr1 hω.1) (BB2_nonneg hr0 hr1 hω.1)
      have h1 : min (RR2 (rd a μ0 q0) (rd a μ1 q1) ω) (BB2 (rd a μ0 q0) (rd a μ1 q1) ω) ≤ ω :=
        (min_le_left _ _).trans (RR2_le hr0 hr1 hω.1)
      rw [abs_of_nonneg h0]; linarith [hω.2])
  intro ω hω
  have a0 := RR_rd_ge ha hμ0 hq0 hω.1
  have a1 := RR_rd_ge ha hμ1 hq1 hω.1
  have b0 := BB_rd_ge ha hμ0 hq0 hω.1
  have b1 := BB_rd_ge ha hμ1 hq1 hω.1
  have hR : (1 - 1 / a) ^ 2 * RR2 q0 q1 ω ≤ RR2 (rd a μ0 q0) (rd a μ1 q1) ω := by
    unfold RR2; linarith
  have hB : (1 - 1 / a) ^ 2 * BB2 q0 q1 ω ≤ BB2 (rd a μ0 q0) (rd a μ1 q1) ω := by
    unfold BB2; linarith
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans hR
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hk).trans hB

/-- **Lemma S for the two self classes.** A small averaged `E2` makes the mean colour a threshold. -/
theorem self_lemmaS_even (ha : 4 ≤ a) (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hE : E2 L (rd a μ0 q0) (rd a μ1 q1) ≤ (9 / 16) * (ε ^ 2 / 16 * L ^ 2)) :
    ∃ b, RedFirst (avg q0 q1) (L / 2) b (ε * L) ∨ BlueFirst (avg q0 q1) (L / 2) b (ε * L) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hk : 3 / 4 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 / 4 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    linarith
  have hk2 : 9 / 16 ≤ (1 - 1 / a) ^ 2 := by nlinarith
  have h1 := E2_q_le_E2_rd ha1 hμ0 hq0 hμ1 hq1 hL.le
  have hEq0 : 0 ≤ E2 L q0 q1 := by
    unfold E2
    exact intervalIntegral.integral_nonneg hL.le (fun ω hω =>
      le_min (RR2_nonneg hq0 hq1 hω.1) (BB2_nonneg hq0 hq1 hω.1))
  have h2 : (9 / 16) * E2 L q0 q1 ≤ (1 - 1 / a) ^ 2 * E2 L q0 q1 :=
    mul_le_mul_of_nonneg_right hk2 hEq0
  have hEq : E2 L q0 q1 ≤ ε ^ 2 / 16 * L ^ 2 := by nlinarith
  exact lemmaS2_explicit hε hL hq0 hq1 hEq

end AxayC2

namespace AxayCK

open AxayC2

variable {μ0 q0 μ1 q1 μ r0 r1 : ℝ → ℝ} {a Λ θ : ℝ}

/-- the cost density of the two self classes -/
def selfX2 (Λ θ : ℝ) (μ r0 r1 : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then θ * (μ (Λ * ω) * RR2 r0 r1 ω + (1 - μ (Λ * ω)) * BB2 r0 r1 ω)
  else min (RR2 r0 r1 ω) (BB2 r0 r1 ω)

/-- the self functional of the two self classes `0, c/2` (mean tie colour) -/
def JSelf2 (a Λ θ : ℝ) (μ0 q0 μ1 q1 : ℝ → ℝ) : ℝ :=
  ∫ ω in (0:ℝ)..Λ, selfX2 Λ θ (avg μ0 μ1) (rd a μ0 q0) (rd a μ1 q1) ω

/-- the colour of the untied sums that realises the minimum -/
def rhoMin2 (r0 r1 : ℝ → ℝ) (ω : ℝ) : ℝ := if RR2 r0 r1 ω ≤ BB2 r0 r1 ω then 1 else 0

lemma Col.rhoMin2 (h0 : Col r0) (h1 : Col r1) : Col (rhoMin2 r0 r1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le (measurable_RR2 h0 h1) (measurable_BB2 h0 h1))
      measurable_const measurable_const
  · intro x; unfold AxayCK.rhoMin2; split_ifs <;> norm_num
  · intro x; unfold AxayCK.rhoMin2; split_ifs <;> norm_num

lemma measurable_selfX2 (hμ : Col μ) (h0 : Col r0) (h1 : Col r1) :
    Measurable (selfX2 Λ θ μ r0 r1) := by
  unfold selfX2
  have hμa : Measurable (fun ω => μ (Λ * ω)) := hμ.meas.comp (measurable_const_mul _)
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact ((hμa.mul (measurable_RR2 h0 h1)).add
      ((measurable_const.sub hμa).mul (measurable_BB2 h0 h1))).const_mul _
  · exact (measurable_RR2 h0 h1).min (measurable_BB2 h0 h1)

lemma selfX2_nonneg (hμ : Col μ) (h0 : Col r0) (h1 : Col r1) (hθ : 0 ≤ θ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ selfX2 Λ θ μ r0 r1 ω := by
  unfold selfX2
  have k1 := RR2_nonneg h0 h1 hω; have k2 := BB2_nonneg h0 h1 hω
  split_ifs
  · have := hμ.nonneg (Λ * ω); have := hμ.le_one (Λ * ω)
    have : 0 ≤ μ (Λ * ω) * RR2 r0 r1 ω + (1 - μ (Λ * ω)) * BB2 r0 r1 ω := by
      have := mul_nonneg (hμ.nonneg (Λ * ω)) k1
      have := mul_nonneg (show 0 ≤ 1 - μ (Λ * ω) by linarith) k2
      linarith
    positivity
  · exact le_min k1 k2

lemma selfX2_le (hμ : Col μ) (h0 : Col r0) (h1 : Col r1) (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {ω : ℝ}
    (hω : 0 ≤ ω) : selfX2 Λ θ μ r0 r1 ω ≤ ω := by
  unfold selfX2
  have k1 := RR2_le h0 h1 hω; have k2 := BB2_le h0 h1 hω
  have n1 := RR2_nonneg h0 h1 hω; have n2 := BB2_nonneg h0 h1 hω
  split_ifs
  · have hm0 := hμ.nonneg (Λ * ω); have hm1 := hμ.le_one (Λ * ω)
    have h0' : 0 ≤ μ (Λ * ω) * RR2 r0 r1 ω + (1 - μ (Λ * ω)) * BB2 r0 r1 ω := by
      have := mul_nonneg hm0 n1
      have := mul_nonneg (show 0 ≤ 1 - μ (Λ * ω) by linarith) n2
      linarith
    have hle : μ (Λ * ω) * RR2 r0 r1 ω + (1 - μ (Λ * ω)) * BB2 r0 r1 ω ≤ ω := by
      have := mul_le_mul_of_nonneg_left k1 hm0
      have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 1 - μ (Λ * ω) by linarith)
      nlinarith
    have : θ * (μ (Λ * ω) * RR2 r0 r1 ω + (1 - μ (Λ * ω)) * BB2 r0 r1 ω)
        ≤ 1 * (μ (Λ * ω) * RR2 r0 r1 ω + (1 - μ (Λ * ω)) * BB2 r0 r1 ω) :=
      mul_le_mul_of_nonneg_right hθ1 h0'
    linarith
  · exact (min_le_left _ _).trans k1

/-- **Reduction to the two-class functional.** -/
theorem JSelf2_ge_JK (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 1 ≤ a)
    (hΛ : 0 ≤ Λ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * JK a Λ μ0 q0 μ1 q1 (rhoMin2 (rd a μ0 q0) (rd a μ1 q1)) ≤ JSelf2 a Λ θ μ0 q0 μ1 q1 := by
  have hr0 : Col (rd a μ0 q0) := Col.rd ha hμ0 hq0
  have hr1 : Col (rd a μ1 q1) := Col.rd ha hμ1 hq1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hρ := Col.rhoMin2 hr0 hr1
  unfold JK JSelf2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hΛ
  · exact (ii_cost2K hμ hρ hr0 hr1 le_rfl hΛ).const_mul θ
  · exact ii_of_bound_on (measurable_selfX2 hμ hr0 hr1) hΛ (C := Λ) (fun x hx => by
      rw [abs_of_nonneg (selfX2_nonneg hμ hr0 hr1 hθ0 hx.1)]
      exact (selfX2_le hμ hr0 hr1 hθ0 hθ1 hx.1).trans hx.2)
  · intro ω hω
    have hω0 : 0 ≤ ω := hω.1
    unfold costK selfX2
    split_ifs with h1
    · exact le_rfl
    · unfold AxayCK.rhoMin2 at *
      have hR := RR2_nonneg hr0 hr1 hω0; have hB := BB2_nonneg hr0 hr1 hω0
      split_ifs at * with h3
      · rw [min_eq_left h3]; nlinarith
      · rw [min_eq_right (le_of_lt (not_le.mp h3))]; nlinarith

lemma selfX2_swap (μ r0 r1 : ℝ → ℝ) (ω : ℝ) :
    selfX2 Λ θ (fun y => 1 - μ y) (fun x => 1 - r0 x) (fun x => 1 - r1 x) ω
      = selfX2 Λ θ μ r0 r1 ω := by
  unfold selfX2 RR2 BB2
  rw [RR_compl, BB_compl, RR_compl, BB_compl]
  split_ifs
  · ring
  · rw [min_comm]

/-- **Swapping every colour leaves JSelf2 unchanged.** -/
theorem JSelf2_swap (ha : a ≠ 0) (μ0 q0 μ1 q1 : ℝ → ℝ) :
    JSelf2 a Λ θ (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y) (fun y => 1 - q1 y)
      = JSelf2 a Λ θ μ0 q0 μ1 q1 := by
  unfold JSelf2
  have e0 : rd a (fun y => 1 - μ0 y) (fun y => 1 - q0 y) = fun x => 1 - rd a μ0 q0 x :=
    funext (rd_swap μ0 q0 ha)
  have e1 : rd a (fun y => 1 - μ1 y) (fun y => 1 - q1 y) = fun x => 1 - rd a μ1 q1 x :=
    funext (rd_swap μ1 q1 ha)
  rw [e0, e1, avg_compl]
  apply intervalIntegral.integral_congr; intro ω _
  exact selfX2_swap (avg μ0 μ1) (rd a μ0 q0) (rd a μ1 q1) ω

/-- **Lemma R for the two self classes** (mean threshold) -/
theorem self_lemmaR2 (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 64 ≤ a)
    (hΛ1 : 1 ≤ Λ) (hΛa : 2 * Λ ≤ a)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {L : ℝ} (hL1 : Λ / 16 ≤ L) (hL2 : L ≤ Λ / 8)
    (hblL : L - Q (avg q0 q1) L ≤ L / 32) (hbl16 : 1 / 16 - Q (avg q0 q1) (1 / 16) ≤ 1 / 1024) :
    θ * (L ^ 2 / (64 * a ^ 2)) ≤ JSelf2 a Λ θ μ0 q0 μ1 q1 := by
  have ha1 : 1 ≤ a := by linarith
  have hr0 : Col (rd a μ0 q0) := Col.rd ha1 hμ0 hq0
  have hr1 : Col (rd a μ1 q1) := Col.rd ha1 hμ1 hq1
  have hR := lemmaR2K hμ0 hq0 hμ1 hq1 (Col.rhoMin2 hr0 hr1) ha hΛ1 hΛa hL1 hL2 hblL hbl16
  have h := JSelf2_ge_JK (Λ := Λ) hμ0 hq0 hμ1 hq1 ha1 (by linarith) hθ0 hθ1
  have := mul_le_mul_of_nonneg_left hR hθ0
  linarith

/-- **Lemma H for the two self classes** (per-class thresholds) -/
theorem self_lemmaH2 (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 2 ≤ a)
    (hΛ1 : 1 ≤ Λ) (hΛa : 2 * Λ ≤ a)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {b e : ℝ} (hb0 : 0 < b) (he0 : 0 < e)
    (hbl₀ : b - Q (rd a μ0 q0) b ≤ e) (hrd₀ : Q (rd a μ0 q0) 1 - Q (rd a μ0 q0) b ≤ e)
    (hbl₁ : b - Q (rd a μ1 q1) b ≤ e) (hrd₁ : Q (rd a μ1 q1) 1 - Q (rd a μ1 q1) b ≤ e)
    (hm : 4 * e ≤ min b (1 / 2 - b - e))
    (hY : 0 < 1 - (2 * b + 4 * e) - b / Λ) :
    θ * min ((min b (1 / 2 - b - e)) ^ 2 / 4)
        (min ((b - e) * (2 * Λ / a)) (2 * e) * (1 - (2 * b + 4 * e) - b / Λ))
      ≤ JSelf2 a Λ θ μ0 q0 μ1 q1 := by
  have ha1 : 1 ≤ a := by linarith
  have hr0 : Col (rd a μ0 q0) := Col.rd ha1 hμ0 hq0
  have hr1 : Col (rd a μ1 q1) := Col.rd ha1 hμ1 hq1
  have hH := lemmaH2K hμ0 hq0 hμ1 hq1 (Col.rhoMin2 hr0 hr1) ha hΛ1 hΛa hb0 he0 hbl₀ hrd₀ hbl₁ hrd₁
    hm hY
  have h := JSelf2_ge_JK (Λ := Λ) hμ0 hq0 hμ1 hq1 ha1 (by linarith) hθ0 hθ1
  have := mul_le_mul_of_nonneg_left hH hθ0
  linarith

end AxayCK
