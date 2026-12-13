/-
  AxayCZ.SOBoot — the T₀ share of the bootstrap (§4.15), two displaced blocks at once.

  Block 1: self-class red `E₁` on `[y₁, y₂] ⊂ [b + y₀, 2b]`, paid on `ω ∈ [2b, 2b + y₀]`.
  Block 2: self-class red `E₂` on `[z₁, z₂]` with `2b ≤ z₁`, paid on `ω ∈ [z₂, z₁ + b]`.
  The two ω-ranges do not overlap when `2b + y₀ ≤ z₂`, so the shares add (`self_disp_int2`
  twice, the gap in between is nonnegative).
-/
import AxayCZ.SOLemmaRT
import AxayCZ.SOSelfDisp2

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

theorem boot_T0 {r : ℝ → ℝ} (hr : Col r)
    {b y₀ y₁ y₂ z₁ z₂ E₁ E₂ e₁ e₂ ρ₁ ρ₂ s₁ s₂ : ℝ}
    (hb : 0 ≤ b) (hy1 : b + y₀ ≤ y₁) (h12 : y₁ ≤ y₂) (hy2 : y₂ ≤ 2 * b)
    (hE₁ : E₁ ≤ Q r y₂ - Q r y₁)
    (hB₁ : ∀ ω ∈ Icc (2 * b) (2 * b + y₀), (y₂ - y₁) - (Q r (ω - y₁) - Q r (ω - y₂)) ≤ e₁)
    (hN₁ : Q r (b + y₀) - Q r b ≤ ρ₁)
    (hs1a : 2 * b ≤ s₁) (hs1b : 2 * b + 2 * ρ₁ + 2 * (E₁ - e₁) ≤ s₁) (hs1c : s₁ ≤ 2 * b + y₀)
    (hz : 2 * b + y₀ ≤ z₂) (hz1 : 2 * b ≤ z₁) (hz12 : z₁ ≤ z₂) (hz2 : z₂ ≤ z₁ + b)
    (hE₂ : E₂ ≤ Q r z₂ - Q r z₁)
    (hB₂ : ∀ ω ∈ Icc z₂ (z₁ + b), (z₂ - z₁) - (Q r (ω - z₁) - Q r (ω - z₂)) ≤ e₂)
    (hN₂ : Q r z₁ - Q r b ≤ ρ₂)
    (hs2a : z₂ ≤ s₂) (hs2b : 2 * b + 2 * ρ₂ + 2 * (E₂ - e₂) ≤ s₂) (hs2c : s₂ ≤ z₁ + b)
    (iM : IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume (2 * b) (z₁ + b)) :
    2 * (E₁ - e₁) * (2 * b + y₀ - s₁) + 2 * (E₂ - e₂) * (z₁ + b - s₂)
      ≤ ∫ ω in (2 * b)..(z₁ + b), min (RRx r r ω) (BBx r r ω) := by
  have hy0 : 0 ≤ y₀ := by linarith
  have hsub : ∀ u v, 2 * b ≤ u → u ≤ v → v ≤ z₁ + b →
      IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume u v := by
    intro u v hu huv hv
    apply iM.mono_set
    rw [uIcc_of_le huv, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hu hv
  have i1 := hsub (2 * b) (2 * b + y₀) le_rfl (by linarith) (by linarith)
  have i2 := hsub (2 * b + y₀) z₂ (by linarith) hz (by linarith)
  have i3 := hsub z₂ (z₁ + b) (by linarith) hz2 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3]
  have p1 := self_disp_int2 hr (b := b) (y₁ := y₁) (y₂ := y₂) (sl := 2 * b) (sh := 2 * b + y₀)
    hb (by linarith) h12 le_rfl hy2 (by linarith) hE₁ hB₁
    (by rw [show 2 * b + y₀ - b = b + y₀ by ring]; exact hN₁) hs1a hs1b hs1c i1
  have p3 := self_disp_int2 hr (b := b) (y₁ := z₁) (y₂ := z₂) (sl := z₂) (sh := z₁ + b)
    hb (by linarith) hz12 (by linarith) le_rfl le_rfl hE₂ hB₂
    (by rw [show z₁ + b - b = z₁ by ring]; exact hN₂) hs2a hs2b hs2c i3
  have p2 : 0 ≤ ∫ ω in (2 * b + y₀)..z₂, min (RRx r r ω) (BBx r r ω) :=
    intervalIntegral.integral_nonneg hz (fun ω hω =>
      le_min (RRx_nonneg hr hr (by linarith [hω.1])) (RRx_nonneg hr.compl hr.compl (by linarith [hω.1])))
  linarith

end AxaySO
