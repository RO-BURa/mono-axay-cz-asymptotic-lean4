/-
  AxayCZ.SOT1Zero — T₁ on the actual pairs with window depth `t₀ = 0`: no ledger.

  `T1_zero`: `T1_pairs_net` + `QmC_le_win` + `ramp_win_zero`.  The red of `J₋` against the kept
  blue (`∫QmC`) and the net high ramp are paid by the T₂ shares, the low-blue rests and the
  window surplus `ακ Σ_j ∫_{¾}^m (1 − μ₊ⱼ)(m − x)` alone, once `32k ≤ a`:
    `∫(Ylo + Yhi) − 2Σ_j (T2share_j + rest_j) − ακ Σ_j Win_j − x₁Yx − 8(ε − (2γ−m)/8)₊²
       − (4/3)∫ρ + ∫_γ^m min(Yhb, (2γ − ω)/12)  ≤  T₁`.
  The high blue term is kept but no longer needed; no `n`, `ℓ`, shells, `TB`, `HB`, `DEF`.
-/
import AxayCZ.SOWinZero
import AxayCZ.SOT1Win

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

lemma Q_cutF_min {f : ℝ → ℝ} (hf : Col f) {σ s : ℝ} (hσ : 0 ≤ σ) (hs : 0 ≤ s) :
    Q (cutF σ f) s = Q f (min s σ) := by
  rcases le_total s σ with h | h
  · rw [min_eq_left h]; exact Q_cutF_le hσ hs h
  · rw [min_eq_right h]; exact Q_cutF_ge hf hσ h

variable {κ : Type*} (S : Finset κ) (μp qp fm : κ → ℝ → ℝ) {a : ℝ}

theorem T1_zero (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {P ρ : ℝ → ℝ} (hPm : Measurable P) {γ m x₁ ε Yx k ακ : ℝ}
    (u L : κ → ℝ)
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ) (hm1 : m ≤ 1)
    (hm34 : 3 / 4 ≤ m) (hcard : (S.card : ℝ) ≤ k)
    (h1u : ∀ j ∈ S, 1 ≤ u j) (huL : ∀ j ∈ S, u j ≤ L j) (hL2 : ∀ j ∈ S, 2 ≤ L j)
    (hακ : 2 / a ≤ ακ) (hka : 32 * k ≤ a)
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
        - ακ * ∑ j ∈ S, (∫ x in (3 / 4 : ℝ)..m, (1 - μp j x) * (m - x))
        - x₁ * Yx - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2
        - (4 / 3) * (∫ ω in γ..m, ρ ω)
        + ∫ ω in γ..m, min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)
      ≤ ∫ ω in (0:ℝ)..1, min (max (P ω) 0) (BPC S a μp qp fm ω) := by
  have ha0 : 0 < a := by linarith
  set ξs : κ → ℝ := fun j => u j - Q (rd a (μp j) (qp j)) 1 with hξs
  have hξ : ∀ j ∈ S, 0 ≤ ξs j := fun j hj => by
    simp only [hξs]
    have := Q_le (Col.rd ha (hμ j hj) (hq j hj)) (show (0:ℝ) ≤ 1 by norm_num)
    linarith [h1u j hj]
  have h1 := T1_pairs_net S μp qp fm ha hμ hq hf hPm ξs hx₁0 hx₁γ hγm hm2 hm1 hm34 hcard hξ iρ
    hYx hlow hYlo hP hρ0 hρD
  have h2 := QmC_le_win S μp qp fm ha hμ hq hf u L hm34 hm1 h1u huL hL2
  have h3 := ramp_win_zero S μp fm hμ hf ξs hm34 ha0 hακ hξ hka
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
