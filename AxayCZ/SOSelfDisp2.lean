/-
  AxayCZ.SOSelfDisp2 — Lemma S with both orderings and blocks anywhere past the threshold.

  The red-red sum `r∗r(ω)` meets a displaced red block `[y₁, y₂]` twice: as the first summand and
  as the second (window `[ω − y₂, ω − y₁]`).  For `ω ∈ [max(2b, y₂), y₁ + b]` both windows are
  disjoint, so `r∗r ≥ 2(E − errB)`, while `b∗b ≥ ω − 2b − 2·(near red)`.  Integrated, a block of
  red `E` displaced by `D₀ = y₁ − b` pays about `2E·D₀` in T₀ (and `≈ E` once `D₀ ≥ ½`).
-/
import AxayCZ.SOSelfDisp

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {f g r : ℝ → ℝ}

/-- one window, as in `RRx_window` but kept as an integral over the window. -/
theorem win_lb (hf : Col f) (hg : Col g) {ω α β : ℝ} (hαβ : α ≤ β) :
    (Q f β - Q f α) + (Q g (ω - α) - Q g (ω - β)) - (β - α) ≤ ∫ ξ in α..β, f ξ * g (ω - ξ) := by
  have hi1 : IntervalIntegrable f volume α β := ii_col hf α β
  have hi2 : IntervalIntegrable (fun ξ => g (ω - ξ)) volume α β := ii_rev hg ω α β
  have h2 : ∫ ξ in α..β, (f ξ + g (ω - ξ) - 1) ≤ ∫ ξ in α..β, f ξ * g (ω - ξ) := by
    apply intervalIntegral.integral_mono_on hαβ ((hi1.add hi2).sub intervalIntegrable_const)
      (ii_prod hf hg ω α β)
    intro ξ _
    nlinarith [hf.nonneg ξ, hf.le_one ξ, hg.nonneg (ω - ξ), hg.le_one (ω - ξ)]
  rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_comp_sub_left
      (fun x => g x)] at h2
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  rw [← Q_sub hf α β, ← Q_sub hg (ω - β) (ω - α)] at h2
  linarith

/-- two disjoint windows inside `[0, ω]`. -/
theorem RRx_two (hf : Col f) (hg : Col g) {ω α β α' β' : ℝ} (h0 : 0 ≤ α) (_h1 : α ≤ β)
    (h2 : β ≤ α') (_h3 : α' ≤ β') (h4 : β' ≤ ω) :
    (∫ ξ in α..β, f ξ * g (ω - ξ)) + (∫ ξ in α'..β', f ξ * g (ω - ξ)) ≤ RRx f g ω := by
  unfold RRx
  have I : ∀ u v, IntervalIntegrable (fun ξ => f ξ * g (ω - ξ)) volume u v :=
    fun u v => ii_prod hf hg ω u v
  have nn : ∀ ξ, 0 ≤ f ξ * g (ω - ξ) := fun ξ => mul_nonneg (hf.nonneg _) (hg.nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 α) (I α ω),
    ← intervalIntegral.integral_add_adjacent_intervals (I α β) (I β ω),
    ← intervalIntegral.integral_add_adjacent_intervals (I β α') (I α' ω),
    ← intervalIntegral.integral_add_adjacent_intervals (I α' β') (I β' ω)]
  have a1 : 0 ≤ ∫ ξ in (0:ℝ)..α, f ξ * g (ω - ξ) := intervalIntegral.integral_nonneg h0 (fun ξ _ => nn ξ)
  have a2 : 0 ≤ ∫ ξ in β..α', f ξ * g (ω - ξ) := intervalIntegral.integral_nonneg h2 (fun ξ _ => nn ξ)
  have a3 : 0 ≤ ∫ ξ in β'..ω, f ξ * g (ω - ξ) := intervalIntegral.integral_nonneg h4 (fun ξ _ => nn ξ)
  linarith

/-- pointwise, both orderings. -/
theorem self_disp_pt2 (hr : Col r) {b y₁ y₂ ω : ℝ} (hb : 0 ≤ b) (hby : b ≤ y₁) (h12 : y₁ ≤ y₂)
    (hω1 : 2 * b ≤ ω) (hωy : y₂ ≤ ω) (hω2 : ω ≤ y₁ + b) :
    min (2 * ((Q r y₂ - Q r y₁) - ((y₂ - y₁) - (Q r (ω - y₁) - Q r (ω - y₂)))))
        ((ω - 2 * b) - 2 * (Q r (ω - b) - Q r b))
      ≤ min (RRx r r ω) (BBx r r ω) := by
  apply min_le_min
  · have w1 := win_lb hr hr (ω := ω) h12
    have w2 := win_lb hr hr (ω := ω) (show ω - y₂ ≤ ω - y₁ by linarith)
    have t := RRx_two hr hr (ω := ω) (α := ω - y₂) (β := ω - y₁) (α' := y₁) (β' := y₂)
      (by linarith) (by linarith) (by linarith) h12 hωy
    rw [show ω - (ω - y₂) = y₂ by ring, show ω - (ω - y₁) = y₁ by ring] at w2
    linarith
  · have hc : Col (fun x => 1 - r x) := hr.compl
    have := RRx_window hc hc (ω := ω) (α := b) (β := ω - b) hb (by linarith) (by linarith)
    unfold BBx
    simp only [AxaySO.Q_compl hr] at this
    rw [show ω - (ω - b) = b by ring] at this
    linarith

/-- **Lemma S, both orderings, integrated.** On `[sl, sh] ⊆ [max(2b, y₂), y₁ + b]`, with the blue of
  `[0, b]` seen by the block at most `errB`, near red `Q r (sh − b) − Q r b ≤ ρn` and `A = E − errB`,
  T₀ over `[sl, sh]` is at least `2A (sh − s₀)` for any `s₀ ≥ max(sl, 2b + 2ρn + 2A)`. -/
theorem self_disp_int2 (hr : Col r) {b y₁ y₂ E errB ρn sl sh s₀ : ℝ} (hb : 0 ≤ b) (hby : b ≤ y₁)
    (h12 : y₁ ≤ y₂) (hsl1 : 2 * b ≤ sl) (hsl2 : y₂ ≤ sl) (hsh : sh ≤ y₁ + b)
    (hE : E ≤ Q r y₂ - Q r y₁)
    (hB : ∀ ω ∈ Icc sl sh, (y₂ - y₁) - (Q r (ω - y₁) - Q r (ω - y₂)) ≤ errB)
    (hN : Q r (sh - b) - Q r b ≤ ρn)
    (hs0a : sl ≤ s₀) (hs0b : 2 * b + 2 * ρn + 2 * (E - errB) ≤ s₀) (hs0c : s₀ ≤ sh)
    (iM : IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume sl sh) :
    2 * (E - errB) * (sh - s₀) ≤ ∫ ω in sl..sh, min (RRx r r ω) (BBx r r ω) := by
  set A := E - errB with hA
  have i1 : IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume sl s₀ :=
    iM.mono_set (by rw [uIcc_of_le hs0a, uIcc_of_le (hs0a.trans hs0c)]; exact Icc_subset_Icc le_rfl hs0c)
  have i2 : IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume s₀ sh :=
    iM.mono_set (by rw [uIcc_of_le hs0c, uIcc_of_le (hs0a.trans hs0c)]; exact Icc_subset_Icc hs0a le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hnn : ∀ ω, 0 ≤ ω → 0 ≤ min (RRx r r ω) (BBx r r ω) := fun ω hω =>
    le_min (RRx_nonneg hr hr hω) (RRx_nonneg hr.compl hr.compl hω)
  have p1 : 0 ≤ ∫ ω in sl..s₀, min (RRx r r ω) (BBx r r ω) :=
    intervalIntegral.integral_nonneg hs0a (fun ω hω => hnn ω (by linarith [hω.1]))
  have p2 : ∫ _ω in s₀..sh, 2 * A ≤ ∫ ω in s₀..sh, min (RRx r r ω) (BBx r r ω) := by
    apply intervalIntegral.integral_mono_on hs0c intervalIntegrable_const i2
    intro ω hω
    have hωI : ω ∈ Icc sl sh := ⟨by linarith [hω.1], hω.2⟩
    refine le_trans ?_ (self_disp_pt2 hr hb hby h12 (by linarith [hω.1]) (by linarith [hω.1]) (by linarith [hω.2]))
    apply le_min
    · linarith [hB ω hωI]
    · have hm : Q r (ω - b) - Q r b ≤ ρn := by
        have := Q_mono hr (show ω - b ≤ sh - b by linarith [hω.2])
        linarith
      linarith [hω.1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at p2
  nlinarith

end AxaySO
