/-
  AxayCZ.C2LemmaH — **Lemma 5.2′** for a x + a y = 2 z: a red-first threshold at b < 1/2 is expensive.

  If in each parity class Blue_{rⱼ}[0,b] ≤ e and Red_{rⱼ}[b,1] ≤ e, with
  m = min(b, 1/2 − b − e), ω₀ = 2b + 4e, Λ = 1 − ω₀ − b/(a/2), 4e ≤ m and Λ > 0, then
        JK ≥ min (m²/4) (2eΛ).
  Same exit argument as `Asym.lemmaH`, run on the mean density; at an exit one class has
  Qⱼ(ω₁) ≥ ω₁/2 and pays half of what the single class pays in the c = 1 proof.
-/
import AxayCZ.CKCharge

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {μ q μ0 q0 μ1 q1 ρ r : ℝ → ℝ} {a Λ : ℝ}

lemma ii_RRK (hr : Col r) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (RR r) volume u v :=
  ii_of_bound_on (measurable_RR hr) huv (C := v) (fun ω hω => by
    have hω0 : 0 ≤ ω := hu.trans hω.1
    rw [abs_of_nonneg (RR_nonneg hr hω0)]
    exact (RR_le hr hω0).trans hω.2)

/-- pairs with one member in `[0,b]` -/
lemma RR_pairsK (hr : Col r) {u v b : ℝ} (hb : 0 ≤ b) (hub : 2 * b ≤ u) (huv : u ≤ v) :
    2 * ∫ ξ in (0:ℝ)..b, r ξ * (Q r (v - ξ) - Q r (u - ξ)) ≤ ∫ ω in u..v, RR r ω := by
  rw [← int_RRb hr u v b, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on huv
  · exact ii_of_bound ((measurable_RRb hr b).const_mul 2) (C := 2 * b) (fun ω => by
      rw [abs_mul, abs_two]; have := abs_RRb_le hr hb ω; linarith) _ _
  · exact ii_RRK hr (by linarith) huv
  · intro ω hω; exact RR_ge_two hr hb (by linarith [hω.1])

lemma ii_pairsK (hr : Col r) (ω₀ ω₁ u v : ℝ) :
    IntervalIntegrable (fun ξ => r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ))) volume u v :=
  (ii_col hr u v).mul_continuousOn
    (((continuous_Q hr).comp (continuous_const.sub continuous_id)).sub
      ((continuous_Q hr).comp (continuous_const.sub continuous_id))).continuousOn

/-- exit case, one class -/
lemma exit_payK (hr : Col r) {b e m ω₀ ω₁ : ℝ} (hm0 : 0 < m) (hmb : m ≤ b)
    (hm2 : m ≤ 1 / 2 - b - e) (hbl : b - Q r b ≤ e) (hQω₀ : Q r ω₀ ≤ b + e)
    (h1ω₁ : 1 ≤ ω₁) (hQω₁ : ω₁ ≤ 2 * Q r ω₁) (hω₀ω₁ : ω₀ ≤ ω₁) :
    m ^ 2 / 2 - m * e ≤ ∫ ξ in (0:ℝ)..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) := by
  have hD := ii_pairsK hr ω₀ ω₁
  have hpt : ∀ ξ ∈ Icc (0:ℝ) m, (m - ξ) - m * (1 - r ξ) ≤ r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) := by
    intro ξ hξ
    have h1 := Q_lip hr (show ω₁ - ξ ≤ ω₁ by linarith [hξ.1])
    have h2 := Q_mono hr (show ω₀ - ξ ≤ ω₀ by linarith [hξ.1])
    have hD0 : m - ξ ≤ Q r (ω₁ - ξ) - Q r (ω₀ - ξ) := by linarith
    have hr0 := hr.nonneg ξ; have hr1 := hr.le_one ξ
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 hD0), mul_nonneg (sub_nonneg.2 hr1) hξ.1]
  have hpt2 : ∀ ξ ∈ Icc m b, 0 ≤ r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) := by
    intro ξ _
    exact mul_nonneg (hr.nonneg ξ) (by linarith [Q_mono hr (show ω₀ - ξ ≤ ω₁ - ξ by linarith)])
  have hlow1 : ∫ ξ in (0:ℝ)..m, ((m - ξ) - m * (1 - r ξ))
      ≤ ∫ ξ in (0:ℝ)..m, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) :=
    intervalIntegral.integral_mono_on hm0.le
      ((intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id).sub
        ((intervalIntegrable_const.sub (ii_col hr 0 m)).const_mul m)) (hD 0 m) hpt
  have hlow2 : 0 ≤ ∫ ξ in m..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) :=
    intervalIntegral.integral_nonneg hmb hpt2
  have hcalc : ∫ ξ in (0:ℝ)..m, ((m - ξ) - m * (1 - r ξ)) = m ^ 2 / 2 - m * (m - Q r m) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id)
        ((intervalIntegrable_const.sub (ii_col hr 0 m)).const_mul m),
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 m),
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, mul_one, sub_zero, Q]
    ring
  have hblm : m - Q r m ≤ e := by have := blue_mono hr hmb; linarith
  have hsplitb : ∫ ξ in (0:ℝ)..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ))
      = (∫ ξ in (0:ℝ)..m, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)))
        + ∫ ξ in m..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hD 0 m) (hD m b)).symm
  have hme : m * (m - Q r m) ≤ m * e := mul_le_mul_of_nonneg_left hblm hm0.le
  linarith

/-- no-exit case, one class: the far multiples are red or count as blue coupled sums -/
lemma noexit_payK (hμ : Col μ) (hq : Col q) (ha : 2 ≤ a) (hΛ1 : 1 ≤ Λ) {b e ω₀ y : ℝ} (hb0 : 0 < b)
    (hbl : b - Q (rd a μ q) b ≤ e) (hω₀0 : 0 ≤ ω₀) (hY : 0 ≤ 1 - ω₀ - b / (Λ))
    (hy : y = (1 / (Λ)) * ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - μ ζ)) :
    0 ≤ y ∧ y ≤ 1 - ω₀ - b / (Λ) ∧
    (b - e) * (2 * Λ / a) * ((1 - ω₀ - b / (Λ)) - y)
      ≤ 2 * ∫ ξ in (0:ℝ)..b, rd a μ q ξ * (Q (rd a μ q) (Λ - ξ) - Q (rd a μ q) (ω₀ - ξ)) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hl0 : 0 < Λ := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set Ymax := 1 - ω₀ - b / (Λ) with hYmax
  have haω₀ : Λ * ω₀ ≤ Λ - b := by
    have : ω₀ ≤ 1 - b / (Λ) := by linarith
    calc Λ * ω₀ ≤ Λ * (1 - b / (Λ)) := mul_le_mul_of_nonneg_left this hl0.le
      _ = Λ - b := by field_simp
  have hω₀aω₀ : ω₀ ≤ Λ * ω₀ := by nlinarith
  have hνi : ∀ u v, IntervalIntegrable (fun ζ => 1 - μ ζ) volume u v :=
    fun u v => intervalIntegrable_const.sub (ii_col hμ u v)
  have hy0 : 0 ≤ y := by
    rw [hy]; apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg haω₀ (fun ζ _ => by linarith [hμ.le_one ζ])
  have hΔ : Λ / a * (Ymax - y) ≤ Q r (Λ - b) - Q r ω₀ := by
    have e1 : Q r (Λ - b) - Q r ω₀
        = (∫ ξ in ω₀..(Λ * ω₀), r ξ) + ∫ ξ in (Λ * ω₀)..(Λ - b), r ξ := by
      rw [Q_sub hr, intervalIntegral.integral_add_adjacent_intervals (ii_col hr _ _) (ii_col hr _ _)]
    have e2 : 0 ≤ ∫ ξ in ω₀..(Λ * ω₀), r ξ :=
      intervalIntegral.integral_nonneg hω₀aω₀ (fun ξ _ => hr.nonneg ξ)
    have e3 : ∫ ξ in (Λ * ω₀)..(Λ - b), μ ξ / a ≤ ∫ ξ in (Λ * ω₀)..(Λ - b), r ξ :=
      intervalIntegral.integral_mono_on haω₀ ((ii_col hμ _ _).div_const a) (ii_col hr _ _)
        (fun ξ _ => by
          simp only [hrdef, rd]
          have := mul_nonneg (one_sub_inv_nonneg ha1) (hq.nonneg ξ); linarith)
    have e4 : ∫ ξ in (Λ * ω₀)..(Λ - b), μ ξ / a = Λ / a * (Ymax - y) := by
      rw [intervalIntegral.integral_div, hy, hYmax,
        intervalIntegral.integral_sub intervalIntegrable_const (ii_col hμ _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      field_simp; ring
    linarith
  have hYy : y ≤ Ymax := by
    have h1 : ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - μ ζ) ≤ ∫ ζ in (Λ * ω₀)..(Λ - b), (1:ℝ) :=
      intervalIntegral.integral_mono_on haω₀ (hνi _ _) intervalIntegrable_const
        (fun ζ _ => by linarith [hμ.nonneg ζ])
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    have h2 : (1 / (Λ)) * ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - μ ζ)
        ≤ (1 / (Λ)) * (Λ - b - Λ * ω₀) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : (1 / (Λ)) * (Λ - b - Λ * ω₀) = Ymax := by rw [hYmax]; field_simp; ring
    rw [hy]; linarith
  refine ⟨hy0, hYy, ?_⟩
  have hQb : b - e ≤ ∫ ξ in (0:ℝ)..b, r ξ := by unfold Q at hbl; linarith
  have hYy' : 0 ≤ Ymax - y := by linarith
  have hmono : ∫ ξ in (0:ℝ)..b, r ξ * (Λ / a * (Ymax - y))
      ≤ ∫ ξ in (0:ℝ)..b, r ξ * (Q r (Λ - ξ) - Q r (ω₀ - ξ)) := by
    apply intervalIntegral.integral_mono_on hb0.le ((ii_col hr 0 b).mul_const _) (ii_pairsK hr _ _ 0 b)
    intro ξ hξ
    apply mul_le_mul_of_nonneg_left _ (hr.nonneg ξ)
    have := Q_mono hr (show Λ - b ≤ Λ - ξ by linarith [hξ.2])
    have := Q_mono hr (show ω₀ - ξ ≤ ω₀ by linarith [hξ.1])
    linarith
  rw [intervalIntegral.integral_mul_const] at hmono
  have := mul_le_mul_of_nonneg_right hQb (show 0 ≤ Λ / a * (Ymax - y) by positivity)
  have e5 : (b - e) * (2 * Λ / a) * (Ymax - y) = 2 * ((b - e) * (Λ / a * (Ymax - y))) := by ring
  rw [e5]; linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma 5.2′** -/
theorem lemmaH2K (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 2 ≤ a) (hΛ1 : 1 ≤ Λ) (hΛa : 2 * Λ ≤ a) {b e : ℝ} (hb0 : 0 < b) (he0 : 0 < e)
    (hbl₀ : b - Q (rd a μ0 q0) b ≤ e) (hrd₀ : Q (rd a μ0 q0) 1 - Q (rd a μ0 q0) b ≤ e)
    (hbl₁ : b - Q (rd a μ1 q1) b ≤ e) (hrd₁ : Q (rd a μ1 q1) 1 - Q (rd a μ1 q1) b ≤ e)
    (hm : 4 * e ≤ min b (1 / 2 - b - e))
    (hY : 0 < 1 - (2 * b + 4 * e) - b / (Λ)) :
    min ((min b (1 / 2 - b - e)) ^ 2 / 4)
        (min ((b - e) * (2 * Λ / a)) (2 * e) * (1 - (2 * b + 4 * e) - b / (Λ)))
      ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hl1 : 1 ≤ Λ := hΛ1
  have hl0 : 0 < Λ := by linarith
  set r0 := rd a μ0 q0 with hr0def
  set r1 := rd a μ1 q1 with hr1def
  have hr0 : Col r0 := Col.rd ha1 hμ0 hq0
  have hr1 : Col r1 := Col.rd ha1 hμ1 hq1
  have hrb : Col (avg r0 r1) := Col.avg hr0 hr1
  set χ := avg μ0 μ1 with hχdef
  have hχ : Col χ := Col.avg hμ0 hμ1
  have hχx : ∀ x, χ x = (μ0 x + μ1 x) / 2 := fun x => rfl
  have hQb : ∀ ω, Q (avg r0 r1) ω = (Q r0 ω + Q r1 ω) / 2 := fun ω => Q_avg hr0 hr1 ω
  set m := min b (1 / 2 - b - e) with hmdef
  set ω₀ := 2 * b + 4 * e with hω₀
  set Ymax := 1 - ω₀ - b / (Λ) with hYmax
  have hmb : m ≤ b := min_le_left _ _
  have hm2 : m ≤ 1 / 2 - b - e := min_le_right _ _
  have hm0 : 0 < m := by linarith
  have hω₀1 : ω₀ < 1 := by
    have : 0 ≤ b / (Λ) := by positivity
    linarith
  have hω₀0 : 0 ≤ ω₀ := by linarith
  have hQs0 : ∀ ω, b ≤ ω → ω ≤ 1 → Q r0 ω ≤ b + e := by
    intro ω h1 h2; have := Q_mono hr0 h2; have := Q_le hr0 hb0.le; linarith
  have hQs1 : ∀ ω, b ≤ ω → ω ≤ 1 → Q r1 ω ≤ b + e := by
    intro ω h1 h2; have := Q_mono hr1 h2; have := Q_le hr1 hb0.le; linarith
  have hQsmall : ∀ ω, b ≤ ω → ω ≤ 1 → Q (avg r0 r1) ω ≤ b + e := by
    intro ω h1 h2; rw [hQb]; have := hQs0 ω h1 h2; have := hQs1 ω h1 h2; linarith
  have hbelow : ∀ ω, ω₀ ≤ ω → ω ≤ 1 → 2 * Q (avg r0 r1) ω < ω := by
    intro ω h1 h2
    have := hQsmall ω (by linarith) h2; linarith
  -- the first exit
  set T : Set ℝ := {ω | ω₀ ≤ ω ∧ ω ≤ Λ ∧ ω ≤ 2 * Q (avg r0 r1) ω} with hT
  have hTc : IsClosed T := by
    have h1 : IsClosed {ω : ℝ | ω₀ ≤ ω} := isClosed_le continuous_const continuous_id
    have h2 : IsClosed {ω : ℝ | ω ≤ Λ} := isClosed_le continuous_id continuous_const
    have h3 : IsClosed {ω : ℝ | ω ≤ 2 * Q (avg r0 r1) ω} :=
      isClosed_le continuous_id (continuous_const.mul (continuous_Q hrb))
    have e : T = {ω : ℝ | ω₀ ≤ ω} ∩ ({ω : ℝ | ω ≤ Λ} ∩ {ω : ℝ | ω ≤ 2 * Q (avg r0 r1) ω}) := by
      ext ω; simp [hT]
    rw [e]; exact h1.inter (h2.inter h3)
  have hbdd : BddBelow T := ⟨ω₀, fun ω hω => hω.1⟩
  obtain ⟨ω₁, h1ω₁, hω₁a, hlow, hexit⟩ : ∃ ω₁, 1 ≤ ω₁ ∧ ω₁ ≤ Λ ∧
      (∀ ω, ω₀ ≤ ω → ω < ω₁ → 2 * Q (avg r0 r1) ω < ω) ∧
      (ω₁ = Λ ∨ ω₁ ≤ 2 * Q (avg r0 r1) ω₁) := by
    by_cases hne : T.Nonempty
    · have hmem : sInf T ∈ T := hTc.csInf_mem hne hbdd
      refine ⟨sInf T, ?_, hmem.2.1, ?_, Or.inr hmem.2.2⟩
      · by_contra hlt
        have hlt' : sInf T < 1 := not_le.mp hlt
        have := hbelow (sInf T) hmem.1 hlt'.le
        linarith [hmem.2.2]
      · intro ω h1 h2
        by_contra hcon
        have hmemω : ω ∈ T := ⟨h1, by linarith [hmem.2.1], not_lt.mp hcon⟩
        have := csInf_le hbdd hmemω
        linarith
    · refine ⟨Λ, hl1, le_rfl, ?_, Or.inl rfl⟩
      intro ω h1 h2
      by_contra hcon
      exact hne ⟨ω, h1, h2.le, not_lt.mp hcon⟩
  have hω₀ω₁ : ω₀ ≤ ω₁ := by linarith
  -- the minorant on [ω₀, ω₁]
  set bon : ℝ → ℝ := fun ω => if ω ≤ 1 then 2 * e * (1 - χ (Λ * ω)) else 0 with hbondef
  have hbon_m : Measurable bon :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.mul (measurable_const.sub (hχ.meas.comp (measurable_const_mul (Λ)))))
      measurable_const
  have hbon_b : ∀ ω, |bon ω| ≤ 2 * e := by
    intro ω; simp only [hbondef]
    split_ifs
    · have h0 := hχ.nonneg (Λ * ω); have h1 := hχ.le_one (Λ * ω)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · simp; linarith
  have hbon_i : ∀ u v, IntervalIntegrable bon volume u v := fun u v =>
    ii_of_bound hbon_m hbon_b u v
  have hmin_m : Measurable (fun ω => min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) :=
    (measurable_RR2 hr0 hr1).min (measurable_BB2 hr0 hr1)
  have hmin_i : IntervalIntegrable (fun ω => min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) volume ω₀ ω₁ :=
    ii_of_bound_on hmin_m hω₀ω₁ (C := Λ) (fun ω hω => by
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      rw [abs_of_nonneg (le_min (RR2_nonneg hr0 hr1 hω0) (BB2_nonneg hr0 hr1 hω0))]
      exact (min_le_left _ _).trans ((RR2_le hr0 hr1 hω0).trans (hω.2.trans hω₁a)))
  have hgc : ∀ ω ∈ Icc ω₀ ω₁, min (RR2 r0 r1 ω) (BB2 r0 r1 ω) + bon ω ≤ costK Λ χ ρ r0 r1 ω := by
    intro ω hω
    simp only [hbondef]
    by_cases h1 : ω ≤ 1
    · rw [if_pos h1]
      have hc : costK Λ χ ρ r0 r1 ω
          = RR2 r0 r1 ω + (1 - χ (Λ * ω)) * (ω - 2 * Q (avg r0 r1) ω) := by
        unfold costK; rw [if_pos h1]
        have hBB : BB2 r0 r1 ω = RR2 r0 r1 ω - (2 * Q (avg r0 r1) ω - ω) := by
          have := RR2_sub_BB2 hr0 hr1 ω; linarith
        rw [hBB]; ring
      rw [hc]
      have hQ := hQsmall ω (by linarith [hω.1]) h1
      have hν0 : 0 ≤ 1 - χ (Λ * ω) := by linarith [hχ.le_one (Λ * ω)]
      have h2e : 2 * e ≤ ω - 2 * Q (avg r0 r1) ω := by linarith [hω.1]
      have h3 : (1 - χ (Λ * ω)) * (2 * e) ≤ (1 - χ (Λ * ω)) * (ω - 2 * Q (avg r0 r1) ω) :=
        mul_le_mul_of_nonneg_left h2e hν0
      have h4 := min_le_left (RR2 r0 r1 ω) (BB2 r0 r1 ω)
      nlinarith
    · rw [if_neg h1, add_zero]
      exact cost2_ge_minK hχ hρ ω
  have hJ := J2_geK hμ0 hq0 hμ1 hq1 hρ ha1 hω₀0 hω₀ω₁ hω₁a (hmin_i.add (hbon_i ω₀ ω₁)) hgc
  rw [intervalIntegral.integral_add hmin_i (hbon_i ω₀ ω₁)] at hJ
  have hminRR : ∫ ω in ω₀..ω₁, min (RR2 r0 r1 ω) (BB2 r0 r1 ω) = ∫ ω in ω₀..ω₁, RR2 r0 r1 ω := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton ω₁).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le hω₀ω₁] at hmem
    have hne : ω ≠ ω₁ := by simpa using hω
    have hlt : ω < ω₁ := lt_of_le_of_ne hmem.2 hne
    have h := hlow ω hmem.1.le hlt
    have := RR2_sub_BB2 hr0 hr1 ω
    exact min_eq_left (by linarith)
  have hbon : ∫ ω in ω₀..ω₁, bon ω = ∫ ω in ω₀..1, 2 * e * (1 - χ (Λ * ω)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hbon_i ω₀ 1) (hbon_i 1 ω₁)]
    have h1 : ∫ ω in ω₀..1, bon ω = ∫ ω in ω₀..1, 2 * e * (1 - χ (Λ * ω)) := by
      apply intervalIntegral.integral_congr
      intro ω hω
      rw [Set.uIcc_of_le hω₀1.le] at hω
      simp only [hbondef]; rw [if_pos hω.2]
    have h2 : ∫ ω in (1:ℝ)..ω₁, bon ω = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
      · simp
      refine Filter.Eventually.of_forall (fun ω hω => ?_)
      rw [Set.uIoc_of_le h1ω₁] at hω
      simp only [hbondef]; rw [if_neg (by linarith [hω.1])]
    rw [h1, h2, add_zero]
  rw [hminRR, hbon] at hJ
  have hbon0 : 0 ≤ ∫ ω in ω₀..1, 2 * e * (1 - χ (Λ * ω)) :=
    intervalIntegral.integral_nonneg hω₀1.le (fun ω _ => by
      have := hχ.le_one (Λ * ω); have : 0 ≤ 1 - χ (Λ * ω) := by linarith
      positivity)
  have hRR2split : ∫ ω in ω₀..ω₁, RR2 r0 r1 ω
      = ((∫ ω in ω₀..ω₁, RR r0 ω) + ∫ ω in ω₀..ω₁, RR r1 ω) / 2 := by
    simp only [RR2]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (ii_RRK hr0 hω₀0 hω₀ω₁)
      (ii_RRK hr1 hω₀0 hω₀ω₁)]
  have hRR0nn : 0 ≤ ∫ ω in ω₀..ω₁, RR r0 ω :=
    intervalIntegral.integral_nonneg hω₀ω₁ (fun ω hω => RR_nonneg hr0 (hω₀0.trans hω.1))
  have hRR1nn : 0 ≤ ∫ ω in ω₀..ω₁, RR r1 ω :=
    intervalIntegral.integral_nonneg hω₀ω₁ (fun ω hω => RR_nonneg hr1 (hω₀0.trans hω.1))
  have hP0 := RR_pairsK hr0 hb0.le (show 2 * b ≤ ω₀ by linarith) hω₀ω₁
  have hP1 := RR_pairsK hr1 hb0.le (show 2 * b ≤ ω₀ by linarith) hω₀ω₁
  rcases hexit with hω₁eq | hQω₁
  · -- no exit
    apply le_trans (min_le_right _ _)
    subst ω₁
    set y0 := (1 / (Λ)) * ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - μ0 ζ) with hy0
    set y1 := (1 / (Λ)) * ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - μ1 ζ) with hy1
    obtain ⟨hy00, hy0Y, hpair0⟩ := noexit_payK hμ0 hq0 ha hΛ1 hb0 hbl₀ hω₀0 hY.le hy0
    obtain ⟨hy10, hy1Y, hpair1⟩ := noexit_payK hμ1 hq1 ha hΛ1 hb0 hbl₁ hω₀0 hY.le hy1
    rw [← hr0def, ← hYmax] at hpair0
    rw [← hr1def, ← hYmax] at hpair1
    rw [← hYmax] at hy0Y hy1Y
    have haω₀ : Λ * ω₀ ≤ Λ - b := by
      have : ω₀ ≤ 1 - b / (Λ) := by linarith
      calc Λ * ω₀ ≤ Λ * (1 - b / (Λ)) := mul_le_mul_of_nonneg_left this hl0.le
        _ = Λ - b := by field_simp
    have hνi : ∀ u v, IntervalIntegrable (fun ζ => 1 - χ ζ) volume u v :=
      fun u v => intervalIntegrable_const.sub (ii_col hχ u v)
    have hbonus : 2 * e * ((y0 + y1) / 2) ≤ ∫ ω in ω₀..1, 2 * e * (1 - χ (Λ * ω)) := by
      rw [intervalIntegral.integral_const_mul]
      have hs := intervalIntegral.smul_integral_comp_mul_left (fun ζ => 1 - χ ζ) (Λ)
        (a := ω₀) (b := 1)
      simp only [smul_eq_mul, mul_one] at hs
      have hsplit : ∫ ζ in (Λ * ω₀)..(Λ), (1 - χ ζ)
          = (∫ ζ in (Λ * ω₀)..(Λ - b), (1 - χ ζ)) + ∫ ζ in (Λ - b)..(Λ), (1 - χ ζ) :=
        (intervalIntegral.integral_add_adjacent_intervals (hνi _ _) (hνi _ _)).symm
      have htail : 0 ≤ ∫ ζ in (Λ - b)..(Λ), (1 - χ ζ) :=
        intervalIntegral.integral_nonneg (by linarith) (fun ζ _ => by linarith [hχ.le_one ζ])
      have hχsplit : ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - χ ζ)
          = ((∫ ζ in (Λ * ω₀)..(Λ - b), (1 - μ0 ζ))
            + ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - μ1 ζ)) / 2 := by
        rw [← intervalIntegral.integral_add (intervalIntegrable_const.sub (ii_col hμ0 _ _))
          (intervalIntegrable_const.sub (ii_col hμ1 _ _)), ← intervalIntegral.integral_div]
        apply intervalIntegral.integral_congr
        intro ζ _
        simp only [hχx]; ring
      have hyy : (y0 + y1) / 2 = (1 / (Λ)) * ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - χ ζ) := by
        rw [hχsplit, hy0, hy1]; ring
      have hyle : (y0 + y1) / 2 ≤ ∫ ω in ω₀..1, (1 - χ (Λ * ω)) := by
        rw [hyy]
        have : Λ * ∫ ω in ω₀..1, (1 - χ (Λ * ω))
            ≥ ∫ ζ in (Λ * ω₀)..(Λ - b), (1 - χ ζ) := by
          rw [hs, hsplit]; linarith
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hl0]; linarith
      exact mul_le_mul_of_nonneg_left hyle (by positivity)
    have hbe : 0 ≤ b - 3 * e := by linarith [hm, hmb]
    have hYy : 0 ≤ Ymax - (y0 + y1) / 2 := by linarith
    set θ := 2 * Λ / a with hθ
    have hθ0 : 0 ≤ θ := by positivity
    set Mn := min ((b - e) * θ) (2 * e) with hMn
    have hM1 : Mn ≤ (b - e) * θ := min_le_left _ _
    have hM2 : Mn ≤ 2 * e := min_le_right _ _
    have hfin : Mn * Ymax
        ≤ ((b - e) * θ * (Ymax - y0) + (b - e) * θ * (Ymax - y1)) / 2 + 2 * e * ((y0 + y1) / 2) := by
      have k1 := mul_le_mul_of_nonneg_right hM1 hYy
      have k2 := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ (y0 + y1) / 2 by linarith)
      nlinarith
    linarith
  · -- the exit happens: one class pays
    apply le_trans (min_le_left _ _)
    rw [hQb] at hQω₁
    have hb1 : b ≤ ω₀ := by linarith
    have hpay : m ^ 2 / 2 - m * e ≤ ∫ ω in ω₀..ω₁, RR2 r0 r1 ω := by
      rw [hRR2split]
      by_cases hc0 : ω₁ ≤ 2 * Q r0 ω₁
      · have := exit_payK hr0 hm0 hmb hm2 hbl₀ (hQs0 ω₀ hb1 hω₀1.le) h1ω₁ hc0 hω₀ω₁
        linarith
      · have hc1 : ω₁ ≤ 2 * Q r1 ω₁ := by linarith
        have := exit_payK hr1 hm0 hmb hm2 hbl₁ (hQs1 ω₀ hb1 hω₀1.le) h1ω₁ hc1 hω₀ω₁
        linarith
    have hme : m * (4 * e) ≤ m * m := mul_le_mul_of_nonneg_left (by linarith) hm0.le
    nlinarith

end AxayCK
