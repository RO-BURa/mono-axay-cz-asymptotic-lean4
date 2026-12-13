import AxayCZ.SOLossScale

/-!
Per-pair inequality (★) in real units (even `c`): the window loss of pair `j` is paid by its
`T₃` diagonal, its share of the `T₁` cap (`G₁`) and its share of the `T₂` min (`G₂`).
-/

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

theorem pair_star_real {r p q hb μ ν : ℝ → ℝ} (hr : Col r) (hp : Col p) (hq : Col q)
    (hhb : Col hb) (hμ : Col μ) (hν : Col ν)
    {a c t₀ mm Λ T S n : ℝ} (ha : 7 * c + 8 ≤ a) (hc : 4 ≤ c) (hΛ : Λ = a / c)
    (ht0 : t₀ = c * mm / (a + c)) (hmm0 : 0 < mm) (hmm1 : mm ≤ 1)
    (hB : t₀ ≤ mm - 3 / 4) (hT : 3 / 4 * mm / Λ ≤ T)
    (hμ1 : ∀ x ∈ Icc (0:ℝ) (3 / 4 * mm), μ x = 1)
    (hpq : ∀ y, (1 - 1 / a) * q y ≤ p y) (hpq' : ∀ y, (1 - 1 / a) * (1 - q y) ≤ 1 - p y)
    (hhbq : ∀ y ∈ Icc (1 - 2 * t₀) 1, (1 - 1 / a) * (1 - q y) ≤ hb y)
    (hS : 0 ≤ S) (hn : 0 < n) (hnc : 2 * n ≤ c)
    {X P : ℝ → ℝ} (hXm : Measurable X) (hPm : Measurable P)
    (hX : ∀ σ ∈ Icc 1 (S + 2), 2 * t₀ * (σ - 1 - S) ≤ X (1 + t₀ * (σ - 1)))
    (hP : ∀ ω ∈ Icc (1 - t₀) 1, 1 - ω ≤ P ω) :
    2 / a * (∫ s in (0:ℝ)..(mm - 3/4), ν (mm - s) * Q r (min s t₀))
      ≤ 2 / c * (∫ ω in (0:ℝ)..T, μ (Λ * ω) * Q r ω)
        + (∫ ω in (1 - t₀)..1, min (max (P ω) 0 / n) (2 * RRx hb (fun x => 1 - r x) ω))
        + ∫ ω in (1:ℝ)..(1 + t₀ * (S + 1)),
            min (2 * RRx r p ω) (max (X ω) 0 / n + 2 * BBx r p ω) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have ht : 0 < t₀ := by rw [ht0]; positivity
  have hα0 : 0 ≤ 1 - 1 / a := by
    rw [sub_nonneg, div_le_one ha0]; linarith
  have hα1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                 linarith
  have hαpos : 0 < 1 - 1 / a := by
    rw [sub_pos, div_lt_one ha0]; linarith
  have ht1 : t₀ ≤ 1 / 4 := by linarith
  have L := loss_T3_scale hr hμ hν ha0 hc0 hΛ ht0 hmm0 hmm1 hB hT hμ1
  have G1 := G1_scale hr hq hhb hα0 hα1 hhbq ht (by linarith) hn hnc (by linarith) hPm hP
  have G2 := G2_scale hr hp hq hα0 hα1 hpq hpq' ht (by linarith) hS hn hnc hc hXm hX
  set ζ := (1 + c / a) / (1 - 1 / a) with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ1 : ζ ≤ 8 / 7 := by
    rw [hζ, div_le_iff₀ hαpos]
    have e : (1 + c / a) = (a + c) / a := by field_simp
    have e2 : 8 / 7 * (1 - 1 / a) = 8 / 7 * ((a - 1) / a) := by field_simp
    rw [e, e2, mul_div_assoc', div_le_div_iff_of_pos_right ha0]
    linarith
  have hf := col_scL hr t₀
  have hg := col_scP hq t₀
  have St := star_scaled hf.meas hg.meas hf.nonneg hf.le_one hg.nonneg hg.le_one hS hζ0 hζ1
  set U := 2 * t₀ ^ 2 / c * (1 - 1 / a) with hU
  have hU0 : 0 ≤ U := by positivity
  have St' := mul_le_mul_of_nonneg_left St hU0
  have e : (1 + c / a) * (2 * t₀ ^ 2 / c) = U * ζ := by
    have : a - 1 ≠ 0 := by linarith
    rw [hU, hζ]; field_simp
  rw [e, mul_assoc] at L
  rw [mul_add] at St'
  linarith

end AxayCO
