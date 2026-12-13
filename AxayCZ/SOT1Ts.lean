/-
  AxayCZ.SOT1Ts — `T1_zero` with the window of the pair accounting, `[¾, ts]`, `ts = m − t₀`.

  `T1_ts`: as `T1_zero`, but the window surplus is `(2/a + 64k/a²·t₀/η)·Σ_j ∫_{¾}^{ts} ν_j(ts − x)`
  (the window `pair_win_num3` returns), plus `loss₀ = Σ_j (2/a)∫ν_j(m − s)Q₋_j(min(s, t₀))` (paid by
  the T₃ gain of the J₋ red, `pair_T3_loss0`) and the constant `|S|·64k/a²·(t₀/η)(t₀ + η)²/2`.
-/
import AxayCZ.SOWinTs
import AxayCZ.SOT1Zero

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {κ : Type*} (S : Finset κ) (μp qp fm : κ → ℝ → ℝ) {a : ℝ}

theorem T1_ts (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {P ρ : ℝ → ℝ} (hPm : Measurable P) {γ m x₁ ε Yx k : ℝ}
    (u L : κ → ℝ)
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ) (hm1 : m ≤ 1)
    (hcard : (S.card : ℝ) ≤ k)
    (h1u : ∀ j ∈ S, 1 ≤ u j) (huL : ∀ j ∈ S, u j ≤ L j) (hL2 : ∀ j ∈ S, 2 ≤ L j)
    {ts t₀ η : ℝ} (hts : ts = m - t₀) (ht0 : 0 ≤ t₀) (h34 : 3 / 4 ≤ ts) (hk0 : 0 ≤ k)
    (hη : 0 < η) (hka : 32 * k ≤ a)
    (iρ : IntervalIntegrable ρ volume γ m)
    (hYx : ∀ ω ∈ Icc 0 x₁, YloC S a μp qp ω + YhiC S a μp m ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC S a μp qp ω + YhiC S a μp m ω ≤ P ω)
    (hYlo : ∀ ω ∈ Icc γ m, YloC S a μp qp ω ≤ ε)
    (hP : ∀ ω ∈ Icc γ m, P ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..m, (YloC S a μp qp ω + YhiC S a μp m ω))
        - 2 * ∑ j ∈ S, ((∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
          + (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1)))
        - (2 / a + 64 * k / a ^ 2 * (t₀ / η))
            * ∑ j ∈ S, (∫ x in (3 / 4 : ℝ)..ts, (1 - μp j x) * (ts - x))
        - ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s t₀)) / a
        - (S.card : ℝ) * (64 * k / a ^ 2 * (t₀ / η * ((t₀ + η) ^ 2 / 2)))
        - x₁ * Yx - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2
        - (4 / 3) * (∫ ω in γ..m, ρ ω)
        + ∫ ω in γ..m, min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)
      ≤ ∫ ω in (0:ℝ)..1, min (max (P ω) 0) (BPC S a μp qp fm ω) := by
  have ha0 : 0 < a := by linarith
  have hm34 : 3 / 4 ≤ m := by linarith
  set ξs : κ → ℝ := fun j => u j - Q (rd a (μp j) (qp j)) 1 with hξs
  have hξ : ∀ j ∈ S, 0 ≤ ξs j := fun j hj => by
    simp only [hξs]
    have := Q_le (Col.rd ha (hμ j hj) (hq j hj)) (show (0:ℝ) ≤ 1 by norm_num)
    linarith [h1u j hj]
  have h1 := T1_pairs_net S μp qp fm ha hμ hq hf hPm ξs hx₁0 hx₁γ hγm hm2 hm1 hm34 hcard hξ iρ
    hYx hlow hYlo hP hρ0 hρD
  have h2 := QmC_le_win S μp qp fm ha hμ hq hf u L hm34 hm1 h1u huL hL2
  have h3 := ramp_win_ts S μp fm hμ hf ξs hts ht0 h34 ha0 hk0 hξ hη hka
  have hD : (0:ℝ) ≤ m - 3 / 4 := by linarith
  have ewl : ∀ j ∈ S, (1 / a) * (∫ s in (0:ℝ)..(m - 3 / 4),
        (1 - μp j (m - s)) * Q (cutF (u j - Q (rd a (μp j) (qp j)) 1) (fm j)) s)
      = (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a := by
    intro j hj
    rw [one_div_mul_eq_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs; rw [uIcc_of_le hD] at hs
    simp only
    rw [Q_cutF_min (hf j hj) (hξ j hj) hs.1]
  rw [Finset.sum_congr rfl (fun j hj => by rw [ewl j hj])] at h2
  rw [Finset.mul_sum] at h2
  simp only [mul_add] at h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  have e3 : ∑ j ∈ S, 2 * ((∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a)
      = ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [e3] at h2
  have e4 : 2 * ∑ j ∈ S, ((∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
          + (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1)))
      = ∑ j ∈ S, 2 * (∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
        + ∑ j ∈ S, 2 * (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [e4]
  linarith

end AxayCO
