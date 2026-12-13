import AxayCZ.SOPairStar

/-!
Splitting the shared caps over the pairs, and the `G₁` share with an error `E`
(`P ≥ (1 − ω) − E` near `1`, as with `P = (2γ − ω) − 2ρ`).
-/

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

/-- a shared min splits into per-pair mins with the shared part divided by `n ≥ #S`. -/
lemma min_sum_split {κ : Type*} (S : Finset κ) {n Z : ℝ} (hn : 0 < n) (hcard : (S.card : ℝ) ≤ n)
    (hZ : 0 ≤ Z) (R B : κ → ℝ) :
    ∑ j ∈ S, min (R j) (Z / n + B j) ≤ min (∑ j ∈ S, R j) (Z + ∑ j ∈ S, B j) := by
  apply le_min
  · exact Finset.sum_le_sum (fun j _ => min_le_left _ _)
  · calc ∑ j ∈ S, min (R j) (Z / n + B j) ≤ ∑ j ∈ S, (Z / n + B j) :=
          Finset.sum_le_sum (fun j _ => min_le_right _ _)
      _ = (S.card : ℝ) * (Z / n) + ∑ j ∈ S, B j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Z + ∑ j ∈ S, B j := by
          have : (S.card : ℝ) * (Z / n) ≤ Z := by
            rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
          linarith

lemma min_sum_split' {κ : Type*} (S : Finset κ) {n Z : ℝ} (hn : 0 < n) (hcard : (S.card : ℝ) ≤ n)
    (hZ : 0 ≤ Z) (Y : κ → ℝ) :
    ∑ j ∈ S, min (Z / n) (Y j) ≤ min Z (∑ j ∈ S, Y j) := by
  have := min_sum_split S hn hcard hZ Y (fun _ => 0)
  simp only [add_zero, Finset.sum_const_zero] at this
  rw [min_comm Z]
  calc ∑ j ∈ S, min (Z / n) (Y j) = ∑ j ∈ S, min (Y j) (Z / n) :=
        Finset.sum_congr rfl (fun j _ => min_comm _ _)
    _ ≤ _ := this

set_option maxHeartbeats 2000000 in
/-- `G₁` with an error term in the cap. -/
theorem G1_scale_E {r q hb : ℝ → ℝ} (hr : Col r) (hq : Col q) (hhb : Col hb) {a t₀ n c : ℝ}
    (hα0 : 0 ≤ 1 - 1 / a) (hα1 : 1 - 1 / a ≤ 1)
    (hhbq : ∀ y ∈ Icc (1 - 2 * t₀) 1, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (ht : 0 < t₀) (ht2 : 2 * t₀ ≤ 1) (hn : 0 < n) (hnc : 2 * n ≤ c) (hc : 2 ≤ c)
    {P E : ℝ → ℝ} (hPm : Measurable P) (hEm : Measurable E)
    (iE : IntervalIntegrable E volume (1 - t₀) 1)
    (hE0 : ∀ ω ∈ Icc (1 - t₀) 1, 0 ≤ E ω)
    (hP : ∀ ω ∈ Icc (1 - t₀) 1, 1 - ω - E ω ≤ P ω) :
    2 * t₀ ^ 2 / c * (1 - 1 / a) * (∫ σ in (0:ℝ)..1,
        min (2 * KbbF (scL t₀ r) (scP t₀ q) σ) (1 - σ))
      ≤ (∫ ω in (1 - t₀)..1, min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω))
        + 1 / n * ∫ ω in (1 - t₀)..1, E ω := by
  set P' : ℝ → ℝ := fun ω => max (P ω) 0 + |E ω| with hP'
  have hP'm : Measurable P' := (hPm.max measurable_const).add hEm.abs
  have hP'b : ∀ ω ∈ Icc (1 - t₀) 1, 1 - ω ≤ P' ω := by
    intro ω hω
    have := hP ω hω; have := le_max_left (P ω) 0; have := le_abs_self (E ω)
    simp only [hP']; linarith
  have G := G1_scale hr hq hhb hα0 hα1 hhbq ht ht2 hn hnc hc hP'm hP'b
  have hle : t₀ ≤ 1 := by linarith only [ht2, ht]
  have h1 : 1 - t₀ ≤ 1 := by linarith only [ht]
  have mY : Measurable (fun ω => 2 * RRx hb (fun x => 1 - r x) ω) := (measurable_RRx hhb hr.compl).const_mul 2
  have iA : IntervalIntegrable (fun ω => min (max (P' ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)) volume (1 - t₀) 1 := by
    refine ii_of_bound_on (((hP'm.max measurable_const).div_const n).min mY) (C := 2) h1
      (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have a0 := RRx_nonneg hhb hr.compl hω0
    have a1 := RRx_le hhb hr.compl hω0
    have x0 : 0 ≤ max (P' ω) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have m0 : 0 ≤ min (max (P' ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) := le_min x0 (by linarith only [a0])
    rw [abs_of_nonneg m0]
    have := min_le_right (max (P' ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)
    linarith [hω.2]
  have iM : IntervalIntegrable (fun ω => min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)) volume (1 - t₀) 1 := by
    refine ii_of_bound_on (((hPm.max measurable_const).div_const n).min mY) (C := 2) h1
      (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have a0 := RRx_nonneg hhb hr.compl hω0
    have a1 := RRx_le hhb hr.compl hω0
    have x0 : 0 ≤ max (P ω) 0 / n := div_nonneg (le_max_right _ _) hn.le
    have m0 : 0 ≤ min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) := le_min x0 (by linarith only [a0])
    rw [abs_of_nonneg m0]
    have := min_le_right (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω)
    linarith [hω.2]
  have iB : IntervalIntegrable (fun ω => min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω) + 1 / n * E ω) volume
      (1 - t₀) 1 := iM.add (iE.const_mul _)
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

lemma ii_minPY {P : ℝ → ℝ} (hPm : Measurable P) {Y : ℝ → ℝ} (hYm : Measurable Y) {n u v C : ℝ}
    (hn : 0 < n) (huv : u ≤ v) (hY : ∀ ω ∈ Icc u v, 0 ≤ Y ω ∧ Y ω ≤ C) :
    IntervalIntegrable (fun ω => min (max (P ω) 0 / n) (Y ω)) volume u v := by
  refine ii_of_bound_on (((hPm.max measurable_const).div_const n).min hYm) (C := C) huv
    (fun ω hω => ?_)
  obtain ⟨y0, y1⟩ := hY ω hω
  have x0 : 0 ≤ max (P ω) 0 / n := div_nonneg (le_max_right _ _) hn.le
  have m0 : 0 ≤ min (max (P ω) 0 / n) (Y ω) := le_min x0 y0
  show |min (max (P ω) 0 / n) (Y ω)| ≤ C
  rw [abs_of_nonneg m0]
  exact (min_le_right _ _).trans y1

set_option maxHeartbeats 2000000 in
/-- Per-pair (★) in real units with the `G₁` error. -/
theorem pair_star_real_E {r p q hb μ ν : ℝ → ℝ} (hr : Col r) (hp : Col p) (hq : Col q)
    (hhb : Col hb) (hμ : Col μ) (hν : Col ν)
    {a c t₀ mm Λ T s₀ n : ℝ} (ha : 7 * c + 8 ≤ a) (hc : 4 ≤ c) (hΛ : Λ = a / c)
    (ht0 : t₀ = c * mm / (a + c)) (hmm0 : 0 < mm) (hmm1 : mm ≤ 1)
    (hB : t₀ ≤ mm - 3 / 4) (hT : 3 / 4 * mm / Λ ≤ T)
    (hμ1 : ∀ x ∈ Icc (0:ℝ) (3 / 4 * mm), μ x = 1)
    (hpq : ∀ y, (1 - 1 / a) * q y ≤ p y) (hpq' : ∀ y, (1 - 1 / a) * (1 - q y) ≤ 1 - p y)
    (hhbq : ∀ y ∈ Icc (1 - 2 * t₀) 1, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (hs₀ : 0 ≤ s₀) (hn : 0 < n) (hnc : 2 * n ≤ c)
    {X P E : ℝ → ℝ} (hXm : Measurable X) (hPm : Measurable P) (hEm : Measurable E)
    (iE : IntervalIntegrable E volume (1 - t₀) 1) (hE0 : ∀ ω ∈ Icc (1 - t₀) 1, 0 ≤ E ω)
    (hX : ∀ σ ∈ Icc 1 (s₀ + 2), 2 * t₀ * (σ - 1 - s₀) ≤ X (1 + t₀ * (σ - 1)))
    (hP : ∀ ω ∈ Icc (1 - t₀) 1, 1 - ω - E ω ≤ P ω) :
    2 / a * (∫ s in (0:ℝ)..(mm - 3/4), ν (mm - s) * Q r (min s t₀))
      ≤ 2 / c * (∫ ω in (0:ℝ)..T, μ (Λ * ω) * Q r ω)
        + (∫ ω in (1 - t₀)..1, min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω))
        + 1 / n * (∫ ω in (1 - t₀)..1, E ω)
        + ∫ ω in (1:ℝ)..(1 + t₀ * (s₀ + 1)),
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
  have G1 := G1_scale_E hr hq hhb hα0 hα1 hhbq ht (by linarith only [ht1]) hn hnc
    (by linarith only [hc]) hPm hEm iE hE0 hP
  have G2 := G2_scale hr hp hq hα0 hα1 hpq hpq' ht (by linarith only [ht1]) hs₀ hn hnc hc hXm hX
  set ζ := (1 + c / a) / (1 - 1 / a) with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ1 : ζ ≤ 8 / 7 := by
    rw [hζ, div_le_iff₀ hαpos]
    have e : (1 + c / a) = (a + c) / a := by field_simp
    have e2 : 8 / 7 * (1 - 1 / a) = 8 / 7 * ((a - 1) / a) := by field_simp
    rw [e, e2, mul_div_assoc', div_le_div_iff_of_pos_right ha0]
    linarith only [ha]
  have hf := col_scL hr t₀
  have hg := col_scP hq t₀
  have St := star_scaled hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one hs₀ hζ0 hζ1
  set U := 2 * t₀ ^ 2 / c * (1 - 1 / a) with hU
  have hU0 : 0 ≤ U := by positivity
  have St' := mul_le_mul_of_nonneg_left St hU0
  have e : (1 + c / a) * (2 * t₀ ^ 2 / c) = U * ζ := by
    have : a - 1 ≠ 0 := by linarith only [ha, hc]
    rw [hU, hζ]; field_simp
  rw [e, mul_assoc] at L
  rw [mul_add] at St'
  linarith only [L, St', G1, G2]

set_option maxHeartbeats 4000000 in
/-- (★) summed over the pairs, with the shared `T₁` cap and the shared `T₂` min. -/
theorem pairs_star_real {κ : Type*} (S : Finset κ) {r p q hb μ ν : κ → ℝ → ℝ}
    (hr : ∀ j ∈ S, Col (r j)) (hp : ∀ j ∈ S, Col (p j)) (hq : ∀ j ∈ S, Col (q j))
    (hhb : ∀ j ∈ S, Col (hb j)) (hμ : ∀ j ∈ S, Col (μ j)) (hν : ∀ j ∈ S, Col (ν j))
    {a c t₀ mm Λ T s₀ n : ℝ} (ha : 7 * c + 8 ≤ a) (hc : 4 ≤ c) (hΛ : Λ = a / c)
    (ht0 : t₀ = c * mm / (a + c)) (hmm0 : 0 < mm) (hmm1 : mm ≤ 1)
    (hB : t₀ ≤ mm - 3 / 4) (hT : 3 / 4 * mm / Λ ≤ T)
    (hμ1 : ∀ j ∈ S, ∀ x ∈ Icc (0:ℝ) (3 / 4 * mm), μ j x = 1)
    (hpq : ∀ j ∈ S, ∀ y, (1 - 1 / a) * q j y ≤ p j y)
    (hpq' : ∀ j ∈ S, ∀ y, (1 - 1 / a) * (1 - q j y) ≤ 1 - p j y)
    (hhbq : ∀ j ∈ S, ∀ y ∈ Icc (1 - 2 * t₀) 1, (1 - 1 / a) * (1 - q j y) ≤ hb j y)
    (hs₀ : 0 ≤ s₀) (hn : 0 < n) (hnc : 2 * n ≤ c) (hcard : (S.card : ℝ) ≤ n)
    {X P E : ℝ → ℝ} (hXm : Measurable X) (hPm : Measurable P) (hEm : Measurable E)
    (iE : IntervalIntegrable E volume (1 - t₀) 1) (hE0 : ∀ ω ∈ Icc (1 - t₀) 1, 0 ≤ E ω)
    (hX : ∀ σ ∈ Icc 1 (s₀ + 2), 2 * t₀ * (σ - 1 - s₀) ≤ X (1 + t₀ * (σ - 1)))
    (hP : ∀ ω ∈ Icc (1 - t₀) 1, 1 - ω - E ω ≤ P ω) :
    ∑ j ∈ S, 2 / a * (∫ s in (0:ℝ)..(mm - 3/4), ν j (mm - s) * Q (r j) (min s t₀))
      ≤ (∑ j ∈ S, 2 / c * (∫ ω in (0:ℝ)..T, μ j (Λ * ω) * Q (r j) ω))
        + (∫ ω in (1 - t₀)..1, min (max (P ω) 0)
            (2 * ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω))
        + (∫ ω in (1 - t₀)..1, E ω)
        + ∫ ω in (1:ℝ)..(1 + t₀ * (s₀ + 1)),
            min (∑ j ∈ S, 2 * RRx (r j) (p j) ω) (max (X ω) 0 + ∑ j ∈ S, 2 * BBx (r j) (p j) ω) := by
  have hc0 : 0 < c := by linarith only [hc]
  have ha0 : 0 < a := by linarith only [ha, hc]
  have ht : 0 < t₀ := by rw [ht0]; positivity
  have ht1 : t₀ ≤ 1 := by linarith only [hB, hmm1]
  have h1 : 1 - t₀ ≤ 1 := by linarith only [ht]
  have h2 : (1:ℝ) ≤ 1 + t₀ * (s₀ + 1) := by nlinarith only [ht, hs₀]
  set W := 1 + t₀ * (s₀ + 1) with hW
  have each := fun j (hj : j ∈ S) => pair_star_real_E (hr j hj) (hp j hj) (hq j hj) (hhb j hj)
    (hμ j hj) (hν j hj) ha hc hΛ ht0 hmm0 hmm1 hB hT (hμ1 j hj) (hpq j hj) (hpq' j hj)
    (hhbq j hj) hs₀ hn hnc hXm hPm hEm iE hE0 hX hP
  have hsum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at hsum
  -- integrability of the per-pair G₁ and G₂ integrands
  have iG1 : ∀ j ∈ S, IntervalIntegrable
      (fun ω => min (max (P ω) 0 / n) (2 * RRx (hb j) (fun x => 1 - r j x) ω)) volume (1 - t₀) 1 :=
    fun j hj => ii_minPY hPm ((measurable_RRx (hhb j hj) (hr j hj).compl).const_mul 2) hn h1
      (C := 2) (fun ω hω => by
        have hω0 : 0 ≤ ω := by linarith only [hω.1, ht1]
        have a0 := RRx_nonneg (hhb j hj) (hr j hj).compl hω0
        have a1 := RRx_le (hhb j hj) (hr j hj).compl hω0
        exact ⟨by linarith only [a0], by linarith only [a1, hω.2]⟩)
  have mR : ∀ j ∈ S, Measurable (RRx (r j) (p j)) := fun j hj => measurable_RRx (hr j hj) (hp j hj)
  have mB : ∀ j ∈ S, Measurable (BBx (r j) (p j)) := fun j hj =>
    measurable_RRx (hr j hj).compl (hp j hj).compl
  have iG2 : ∀ j ∈ S, IntervalIntegrable
      (fun ω => min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω)) volume 1 W :=
    fun j hj => by
      refine ii_of_bound_on (((mR j hj).const_mul 2).min
        (((hXm.max measurable_const).div_const n).add ((mB j hj).const_mul 2))) (C := 2 * W) h2
        (fun ω hω => ?_)
      have hω0 : 0 ≤ ω := by linarith only [hω.1]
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
      min (max (P ω) 0 / n) (2 * RRx (hb j) (fun x => 1 - r j x) ω)) volume (1 - t₀) 1 :=
    IntervalIntegrable.sum S iG1 |>.congr (by
      intro x _; simp [Finset.sum_apply])
  have hG1 : (∫ ω in (1 - t₀)..1, ∑ j ∈ S,
        min (max (P ω) 0 / n) (2 * RRx (hb j) (fun x => 1 - r j x) ω))
      ≤ ∫ ω in (1 - t₀)..1, min (max (P ω) 0) (2 * ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω) := by
    apply intervalIntegral.integral_mono_on h1 iL1
    · refine ii_of_bound_on ((hPm.max measurable_const).min (measurable_const.mul
        (Finset.measurable_sum S (fun j hj => measurable_RRx (hhb j hj) (hr j hj).compl))))
        (C := 2 * n) h1 (fun ω hω => ?_)
      have hω0 : 0 ≤ ω := by linarith only [hω.1, ht1]
      have hs0 : 0 ≤ ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω :=
        Finset.sum_nonneg (fun j hj => RRx_nonneg (hhb j hj) (hr j hj).compl hω0)
      have hs1 : ∑ j ∈ S, RRx (hb j) (fun x => 1 - r j x) ω ≤ ∑ j ∈ S, (1:ℝ) :=
        Finset.sum_le_sum (fun j hj => (RRx_le (hhb j hj) (hr j hj).compl hω0).trans hω.2)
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
      min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω)) volume 1 W :=
    IntervalIntegrable.sum S iG2 |>.congr (by
      intro x _; simp [Finset.sum_apply])
  have hG2 : (∫ ω in (1:ℝ)..W, ∑ j ∈ S,
        min (2 * RRx (r j) (p j) ω) (max (X ω) 0 / n + 2 * BBx (r j) (p j) ω))
      ≤ ∫ ω in (1:ℝ)..W,
          min (∑ j ∈ S, 2 * RRx (r j) (p j) ω) (max (X ω) 0 + ∑ j ∈ S, 2 * BBx (r j) (p j) ω) := by
    apply intervalIntegral.integral_mono_on h2 iL2
    · refine ii_of_bound_on ((Finset.measurable_sum S (fun j hj => (mR j hj).const_mul 2)).min
        ((hXm.max measurable_const).add (Finset.measurable_sum S (fun j hj => (mB j hj).const_mul 2))))
        (C := 2 * n * W) h2 (fun ω hω => ?_)
      have hω0 : 0 ≤ ω := by linarith only [hω.1]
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
      have hW0 : 0 ≤ 2 * W := by linarith only [h2]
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
  have hEint : 0 ≤ ∫ ω in (1 - t₀)..1, E ω :=
    intervalIntegral.integral_nonneg h1 (fun ω hω => hE0 ω hω)
  have hEc : ∑ j ∈ S, 1 / n * (∫ ω in (1 - t₀)..1, E ω) ≤ ∫ ω in (1 - t₀)..1, E ω := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) * (1 / n) ≤ 1 := by rw [mul_one_div, div_le_one hn]; exact hcard
    nlinarith only [this, hEint]
  linarith only [hsum, hG1, hG2, hEc]

end AxayCO
