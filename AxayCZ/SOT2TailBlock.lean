/-
  AxayCZ.SOT2TailBlock — the T₂ tail integrated over a block of ω just past 1.

  On `ω = 1 + t`, `t ∈ [t₁, t₂]`, if `X ≥ τ` and the J₋ red in every window `[t, t + ¼]` is at
  least `Rg`, then the T₂ integrand is at least `min τ (2 (Rg − TB))`, where `TB` bounds the J₊
  blue on `[¾, 1]`.  Integrated: `(t₂ − t₁) · min τ (2 (Rg − TB))`.
-/
import AxayCZ.SOT2Tail

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

theorem T2_tail_block {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) (X : ℝ → ℝ) {t₁ t₂ τ Rg TB : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (hX : ∀ t ∈ Icc t₁ t₂, τ ≤ X (1 + t))
    (hR : ∀ t ∈ Icc t₁ t₂, Rg ≤ ∑ i ∈ S, (Q (fm i) (t + 1 / 4) - Q (fm i) t))
    (hTB : ∑ i ∈ S, topBlue (fp i) ≤ TB)
    (iT : IntervalIntegrable (T2f S fm fp X) volume (1 + t₁) (1 + t₂)) :
    (t₂ - t₁) * min τ (2 * (Rg - TB)) ≤ ∫ ω in (1 + t₁)..(1 + t₂), T2f S fm fp X ω := by
  have hle : ∫ _ω in (1 + t₁)..(1 + t₂), min τ (2 * (Rg - TB)) ≤
      ∫ ω in (1 + t₁)..(1 + t₂), T2f S fm fp X ω := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const iT
    intro ω hω
    have hm : ω - 1 ∈ Icc t₁ t₂ := ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have key := T2f_ge_tail S fm fp hfm hfp X (t := ω - 1) (by linarith [hm.1])
    rw [show 1 + (ω - 1) = ω by ring] at key
    refine le_trans ?_ key
    apply min_le_min
    · exact le_trans (hX _ hm) (by rw [show 1 + (ω - 1) = ω by ring]; exact le_max_left _ _)
    · rw [Finset.sum_sub_distrib]
      have := hR _ hm
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

end AxaySO
