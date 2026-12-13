/-
  AxayCZ.CKStructE — `asymptotic_lower_c2K_S` with the structure accuracy `ε` as a free parameter
  (any `0 < ε ≤ min(τ/400, 1/65536)` with `Λε ≥ 4` and `(Λε)² ≥ 4K`), so that the absolute error
  `5εB` can be made small even when `B` is as large as `√K`.
-/
import AxayCZ.CKStruct

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a Λ : ℝ}

theorem asymptotic_lower_c2K_Sε {K : ℝ} (hK1 : 1 ≤ K) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) {a ε : ℝ}
    (hε0 : 0 < ε) (hετ : ε ≤ τ / 400) (hε2 : ε ≤ 1 / 65536)
    (hΛε' : 4 ≤ Λ * ε) (hΛa : 2 * Λ ≤ a) (hΛτ : 4 * a ≤ τ * Λ ^ 2)
    (hΛ4 : 2048 * a ^ 2 ≤ Λ ^ 4) (hΛ4K : 2048 * K * a ^ 2 ≤ Λ ^ 4)
    (hKm : 2 * K ≤ Λ * min (1 / 2048 : ℝ) (τ / 16)) (hΛτK : K * a ≤ τ * Λ ^ 2)
    (hΛεK : 4 * K ≤ (Λ * ε) ^ 2)
    (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ) :
    K * (1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ
      ∨ ((1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ
        ∧ (StructQ (avg q0 q1) ε τ Λ K
          ∨ StructQ (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) ε τ Λ K)) := by
  have hΛpos : 0 < Λ := by
    by_contra h; push_neg at h; nlinarith
  have hΛb : 262144 ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hε2 hΛpos.le
    have hΛε2 : Λ * ε = ε * Λ := mul_comm _ _
    nlinarith
  have hΛ : 4096 ≤ Λ := by linarith
  have hΛτ2 : 32 ≤ τ * Λ := by nlinarith [mul_le_mul_of_nonneg_left hετ hΛpos.le]
  have ha1 : 16384 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha2 : 200 / τ ≤ a := by rw [div_le_iff₀ hτ0]; nlinarith
  rcases le_or_gt (K / (8 * Λ ^ 2)) (JK a Λ μ0 q0 μ1 q1 ρ) with hbig | hsmall
  · left
    have : K * (1 - τ) / (8 * Λ ^ 2) ≤ K / (8 * Λ ^ 2) := by
      gcongr; nlinarith
    linarith
  -- small cost: stability for the mean at every scale X ∈ [1, a/2]
  have hE : ∀ (μ₀ p₀ μ₁ p₁ ρ₁ : ℝ → ℝ), Col μ₀ → Col p₀ → Col μ₁ → Col p₁ → Col ρ₁ →
      JK a Λ μ₀ p₀ μ₁ p₁ ρ₁ < K / (8 * Λ ^ 2) →
      ∀ X, 1 ≤ X → X ≤ Λ →
        ∃ c, RedFirst (avg p₀ p₁) (X / 2) c (ε * X) ∨ BlueFirst (avg p₀ p₁) (X / 2) c (ε * X) := by
    intro μ₀ p₀ μ₁ p₁ ρ₁ hμ₀ hp₀ hμ₁ hp₁ hρ₁ hJ X hX1 hXa
    apply lemmaS2_explicit hε0 (by linarith) hp₀ hp₁
    have h1 := E2_le_two_J2K hμ₀ hp₀ hμ₁ hp₁ hρ₁ (a := a) (Λ := Λ) (by linarith) (by linarith) hXa
    have h2 : 2 * JK a Λ μ₀ p₀ μ₁ p₁ ρ₁ ≤ K / (4 * Λ ^ 2) := by
      have e : 2 * (K / (8 * Λ ^ 2)) = K / (4 * Λ ^ 2) := by field_simp; ring
      linarith
    have h3 : K / (4 * Λ ^ 2) ≤ ε ^ 2 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (Λ * ε) ^ 2 = Λ ^ 2 * ε ^ 2 := by ring
      nlinarith
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    have h4 : ε ^ 2 / 16 ≤ ε ^ 2 / 16 * X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX2 (by positivity : (0:ℝ) ≤ ε ^ 2 / 16); linarith
    linarith
  have hSq := hE μ0 q0 μ1 q1 ρ hμ0 hq0 hμ1 hq1 hρ hsmall
  have hsmall' : JK a Λ (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y)
      (fun y => 1 - q1 y) (fun y => 1 - ρ y) < K / (8 * Λ ^ 2) := by
    rw [J2_swapK ha0.ne']; exact hsmall
  have hSq' := hE _ _ _ _ _ hμ0.swap hq0.swap hμ1.swap hq1.swap hρ.swap hsmall'
  obtain ⟨b, hb⟩ := hSq 2 (by norm_num) (by linarith)
  have e2 : (2:ℝ) / 2 = 1 := by norm_num
  rw [e2, mul_comm] at hb
  have ha' : 16384 ≤ a := ha1
  rcases hb with hRF | hBF
  · exact main2_redK_S hK1 hμ0 hq0 hμ1 hq1 hρ hτ0 hτ1 hε0 hετ hε2 ha' ha2 hΛ hΛτ2 hΛa hΛτ hΛ4
      hΛ4K hKm hΛτK hSq hSq' hRF
  · -- blue-first: swap the colours
    have hqb := Col.avg hq0 hq1
    have hRF' := BlueFirst.swap hqb hBF
    rw [← avg_compl] at hRF'
    have hqq0 : (fun y => 1 - (fun y => 1 - q0 y) y) = q0 := by funext y; simp
    have hqq1 : (fun y => 1 - (fun y => 1 - q1 y) y) = q1 := by funext y; simp
    have hSq'' : ∀ X, 1 ≤ X → X ≤ Λ → ∃ c,
        RedFirst (avg (fun y => 1 - (fun y => 1 - q0 y) y) (fun y => 1 - (fun y => 1 - q1 y) y))
          (X / 2) c (ε * X)
        ∨ BlueFirst (avg (fun y => 1 - (fun y => 1 - q0 y) y) (fun y => 1 - (fun y => 1 - q1 y) y))
          (X / 2) c (ε * X) := by
      rw [hqq0, hqq1]; exact hSq
    have hM := main2_redK_S hK1 hμ0.swap hq0.swap hμ1.swap hq1.swap hρ.swap hτ0 hτ1 hε0 hετ hε2
      ha' ha2 hΛ hΛτ2 hΛa hΛτ hΛ4 hΛ4K hKm hΛτK hSq' hSq'' hRF'
    rw [J2_swapK ha0.ne' μ0 q0 μ1 q1 ρ] at hM
    rw [hqq0, hqq1] at hM
    rcases hM with h | ⟨h1, h2 | h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h1, Or.inl h2⟩




end AxayCK
