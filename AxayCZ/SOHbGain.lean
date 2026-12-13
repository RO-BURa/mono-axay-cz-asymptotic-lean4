/-
  AxayCZ.SOHbGain — a lower bound for the high-blue gain of `T1_bad_hb`.

  `T1_bad_hb` adds `∫_γ^m min (Y_hb ω) ((2γ − ω)/12)` to the T₁ lower bound, where `Y_hb` is
  2(1 − w) times the J₊ non-multiple blue mass in [¾, ω].  If that mass reaches `Z` at `ω = m`
  and grows at rate at most `k` (k classes, density ≤ 1), then on the last stretch of length
  `Z/(2k)` it is at least `Z/2`, and the gain is at least `Z²/(96 k²)`.
-/
import AxayCZ.SOT1High

open MeasureTheory Set

noncomputable section

namespace AxaySO

/-- Gain on the last stretch `[m − L, m]` where the blue term is already above `L/12`. -/
theorem hb_gain {γ m L A : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L) (hLm : γ ≤ m - L) (hm2 : m ≤ 2 * γ)
    (hA : L / 12 ≤ A) (hf : ∀ ω ∈ Icc γ m, 0 ≤ f ω) (hfA : ∀ ω ∈ Icc (m - L) m, A ≤ f ω)
    (iM : IntervalIntegrable (fun ω => min (f ω) ((2 * γ - ω) / 12)) volume γ m) :
    L ^ 2 / 24 ≤ ∫ ω in γ..m, min (f ω) ((2 * γ - ω) / 12) := by
  have hγm : γ ≤ m := by linarith
  have i1 : IntervalIntegrable (fun ω => min (f ω) ((2 * γ - ω) / 12)) volume γ (m - L) :=
    iM.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le hγm]; exact Icc_subset_Icc le_rfl (by linarith))
  have i2 : IntervalIntegrable (fun ω => min (f ω) ((2 * γ - ω) / 12)) volume (m - L) m :=
    iM.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le hγm]; exact Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have h1 : 0 ≤ ∫ ω in γ..(m - L), min (f ω) ((2 * γ - ω) / 12) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro ω hω
    have hω' : ω ∈ Icc γ m := ⟨hω.1, by linarith [hω.2]⟩
    exact le_min (hf ω hω') (by linarith [hω.2])
  have cl : Continuous fun ω : ℝ => (m - ω) / 12 := by fun_prop
  have h2 : ∫ ω in (m - L)..m, (m - ω) / 12 ≤ ∫ ω in (m - L)..m, min (f ω) ((2 * γ - ω) / 12) := by
    apply intervalIntegral.integral_mono_on (by linarith) (cl.intervalIntegrable _ _) i2
    intro ω hω
    apply le_min
    · linarith [hfA ω hω, hω.1]
    · linarith
  have h3 : ∫ ω in (m - L)..m, (m - ω) / 12 = L ^ 2 / 24 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  linarith

/-- **High-blue gain.** If the J₊ non-multiple blue mass `Z` in `[¾, ω]` is nonnegative,
  reaches `Zm` at `m` and grows at rate at most `k`, then the `T1_bad_hb` gain with
  `Y_hb = 2(1 − w) Z` is at least `Zm² / (96 k²)`. -/
theorem hb_gain_lip {γ m w k Zm : ℝ} {Z : ℝ → ℝ} (hk : 1 / 12 ≤ k) (hw : w ≤ 1 / 2)
    (hZm : 0 ≤ Zm) (hLm : γ ≤ m - Zm / (2 * k)) (hm2 : m ≤ 2 * γ)
    (hZ0 : ∀ ω ∈ Icc γ m, 0 ≤ Z ω) (hZlip : ∀ ω ∈ Icc γ m, Zm - k * (m - ω) ≤ Z ω)
    (iM : IntervalIntegrable (fun ω => min (2 * (1 - w) * Z ω) ((2 * γ - ω) / 12)) volume γ m) :
    Zm ^ 2 / (96 * k ^ 2) ≤ ∫ ω in γ..m, min (2 * (1 - w) * Z ω) ((2 * γ - ω) / 12) := by
  have hk0 : 0 < k := by linarith
  set L := Zm / (2 * k) with hLdef
  have hL : 0 ≤ L := div_nonneg hZm (by linarith)
  have hkL : k * L = Zm / 2 := by rw [hLdef]; field_simp
  have key := hb_gain (f := fun ω => 2 * (1 - w) * Z ω) (A := Zm / 2) hL hLm hm2
    (by
      have : L / 12 ≤ k * L := by nlinarith
      linarith)
    (fun ω hω => by have := hZ0 ω hω; nlinarith)
    (fun ω hω => by
      have hω' : ω ∈ Icc γ m := ⟨by linarith [hω.1], hω.2⟩
      have h1 := hZlip ω hω'
      have h2 : k * (m - ω) ≤ k * L := mul_le_mul_of_nonneg_left (by linarith [hω.1]) hk0.le
      have h3 : Zm / 2 ≤ Z ω := by linarith
      nlinarith)
    iM
  have e : L ^ 2 / 24 = Zm ^ 2 / (96 * k ^ 2) := by rw [hLdef]; field_simp; ring
  linarith

end AxaySO
