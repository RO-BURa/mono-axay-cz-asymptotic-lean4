/-
  AxayCZ.SOStarScaleM4 — the pair (★) centred at `mm` with the sharper constant `10/7`
  (`SOStar4`): the pairs need only a share `kp` of the joint `T₂` min, as long as
  `(1 + c/a)/(1 − 1/a) ≤ (10/7)·kp`. For `c = 4` this allows `kp = 3/4`.
-/
import AxayCZ.SOStarScaleM
import AxayCZ.SOStar4

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

set_option maxHeartbeats 4000000 in
theorem pair_star_real_EM4 {r p q hb μ ν : ℝ → ℝ} (hr : Col r) (hp : Col p) (hq : Col q)
    (hhb : Col hb) (hμ : Col μ) (hν : Col ν)
    {a c t₀ mm Λ T s₀ n : ℝ} (ha : 7 * c + 8 ≤ a) (hc : 4 ≤ c) (hΛ : Λ = a / c)
    (ht0 : t₀ = c * mm / (a + c)) (hmm0 : 0 < mm) (hmm1 : mm ≤ 1)
    (hB : t₀ ≤ mm - 3 / 4) (hT : 3 / 4 * mm / Λ ≤ T)
    (hμ1 : ∀ x ∈ Icc (0:ℝ) (3 / 4 * mm), μ x = 1)
    (hpq : ∀ y, (1 - 1 / a) * q y ≤ p y) (hpq' : ∀ y, (1 - 1 / a) * (1 - q y) ≤ 1 - p y)
    (hhbq : ∀ y ∈ Icc (mm - 2 * t₀) mm, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (hs₀ : 0 ≤ s₀) (hn : 0 < n) (hnc : 2 * n ≤ c)
    {kp : ℝ} (hk0 : 0 < kp) (hk1 : kp ≤ 1) (hζk : (1 + c / a) / (1 - 1 / a) ≤ 10 / 7 * kp)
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
  have G2 := G2_scaleM (c := c) hr hp hq hα0 hα1 hpq hpq' ht (by linarith only [hB, ht]) hs₀ hn hnc hc hXm hX
  set ζ := (1 + c / a) / (1 - 1 / a) with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hf := col_scL hr t₀
  have hg := col_scPm hq t₀ mm
  have hf0 := hf.nonneg; have hf1 := hf.le_one; have hg0 := hg.nonneg; have hg1 := hg.le_one
  set ζ' := ζ / kp with hζ'
  have hζ'0 : 0 ≤ ζ' := by positivity
  have hζ'1 : ζ' ≤ 10 / 7 := by rw [hζ', div_le_iff₀ hk0]; rw [hζ] at hζk ⊢; linarith only [hζk]
  have St := star_scaled4 hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one hs₀ hζ'0 hζ'1
  set U := 2 * t₀ ^ 2 / c * (1 - 1 / a) with hU
  have hU0 : 0 ≤ U := by positivity
  set G1p := ∫ σ in (0:ℝ)..1, min (2 * KbbF (scL t₀ r) (scPm t₀ mm q) σ) (1 - σ) with hG1p
  set G2p := ∫ σ in (1:ℝ)..(s₀ + 2), min (4 * KrrF (scL t₀ r) (scPm t₀ mm q) σ)
        (2 * max (σ - 1 - s₀) 0 + 4 * KbbF (scL t₀ r) (scPm t₀ mm q) σ) with hG2p
  have G1nn : 0 ≤ G1p := intervalIntegral.integral_nonneg zero_le_one (fun σ hσ =>
      le_min (by have := Kbb_nonneg hf.meas hg.meas hf0 hf1 hg0 hg1 σ; linarith) (by linarith [hσ.2]))
  have hUkp : 0 ≤ U * kp := mul_nonneg hU0 hk0.le
  have St' := mul_le_mul_of_nonneg_left St hUkp
  have e : (1 + c / a) * (2 * t₀ ^ 2 / c) = U * ζ := by
    have : a - 1 ≠ 0 := by linarith only [ha, hc]
    rw [hU, hζ]; field_simp
  rw [e, mul_assoc] at L
  have eζ : U * kp * (ζ' * ∫ v in (0:ℝ)..1, scL t₀ r v * dmF v)
      = U * (ζ * ∫ v in (0:ℝ)..1, scL t₀ r v * dmF v) := by
    rw [hζ']; field_simp
  rw [eζ, mul_add] at St'
  have k1 : U * kp * G1p ≤ U * G1p := by
    have := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hU0 G1nn); nlinarith
  have k2 : U * kp * G2p = kp * (U * G2p) := by ring
  have G2' := mul_le_mul_of_nonneg_left G2 hk0.le
  linarith only [L, St', G1, G2', k1, k2]

set_option maxHeartbeats 4000000 in
/-- (★) summed over the pairs, sharper constant. -/
theorem pairs_star_realM4 {κ : Type*} (S : Finset κ) {r p q hb μ ν : κ → ℝ → ℝ}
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
    {kp : ℝ} (hk0 : 0 < kp) (hk1 : kp ≤ 1) (hζk : (1 + c / a) / (1 - 1 / a) ≤ 10 / 7 * kp)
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
  have each := fun j (hj : j ∈ S) => pair_star_real_EM4 (hr j hj) (hp j hj) (hq j hj) (hhb j hj)
    (hμ j hj) (hν j hj) ha hc hΛ ht0 hmm0 hmm1 hB hT (hμ1 j hj) (hpq j hj) (hpq' j hj)
    (hhbq j hj) hs₀ hn hnc hk0 hk1 hζk hXm hPm hEm iE hE0 hX hP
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
