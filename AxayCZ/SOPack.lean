/-
  AxayCZ.SOPack — the packing (bathtub) bound for window multiples.

  A density `0 ≤ ν ≤ 1` on `[0, D]` with mass `N` has first moment at least `N²/2` (the mass
  sits no closer to 0 than a solid block `[0, N]`).  If an uncovered amount `G ≤ ℓ` is taken off
  every depth, the remaining moment is still at least `N²/2 − ℓN`, which is `≥ N²/4` once `N ≥ 4ℓ`.
  This is the excess left for the ramp in case (b) of Lemma R.
-/
import AxayCZ.SOHbGain

open MeasureTheory Set

noncomputable section

namespace AxaySO

theorem pack_int {ν : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hν : IntervalIntegrable ν volume 0 D)
    (h0 : ∀ s ∈ Icc 0 D, 0 ≤ ν s) (h1 : ∀ s ∈ Icc 0 D, ν s ≤ 1) :
    (∫ s in (0:ℝ)..D, ν s) ^ 2 / 2 ≤ ∫ s in (0:ℝ)..D, ν s * s := by
  set N := ∫ s in (0:ℝ)..D, ν s with hN
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hD h0
  have hND : N ≤ D := by
    have := intervalIntegral.integral_mono_on hD hν intervalIntegrable_const h1
    simpa using this
  have cs : Continuous fun s : ℝ => s - N := by fun_prop
  have iA : IntervalIntegrable (fun s => ν s * (s - N)) volume 0 D :=
    hν.mul_continuousOn cs.continuousOn
  have iB : IntervalIntegrable (fun s => N * ν s) volume 0 D := hν.const_mul N
  have split : ∫ s in (0:ℝ)..D, ν s * s = (∫ s in (0:ℝ)..D, ν s * (s - N)) + N * N := by
    have e : ∀ s, ν s * s = ν s * (s - N) + N * ν s := fun s => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul]
  have iA1 : IntervalIntegrable (fun s => ν s * (s - N)) volume 0 N :=
    iA.mono_set (by rw [uIcc_of_le hN0, uIcc_of_le hD]; exact Icc_subset_Icc le_rfl hND)
  have iA2 : IntervalIntegrable (fun s => ν s * (s - N)) volume N D :=
    iA.mono_set (by rw [uIcc_of_le hND, uIcc_of_le hD]; exact Icc_subset_Icc hN0 le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals iA1 iA2] at split
  have p1 : ∫ s in (0:ℝ)..N, (s - N) ≤ ∫ s in (0:ℝ)..N, ν s * (s - N) := by
    apply intervalIntegral.integral_mono_on hN0 (cs.intervalIntegrable _ _) iA1
    intro s hs
    have hs' : s ∈ Icc 0 D := ⟨hs.1, hs.2.trans hND⟩
    have := h1 s hs'
    nlinarith [hs.2]
  have p1' : ∫ s in (0:ℝ)..N, (s - N) = -(N ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have p2 : 0 ≤ ∫ s in N..D, ν s * (s - N) := by
    apply intervalIntegral.integral_nonneg hND
    intro s hs
    exact mul_nonneg (h0 s ⟨hN0.trans hs.1, hs.2⟩) (by linarith [hs.1])
  rw [split]
  nlinarith

/-- **Packing with an uncovered part.** If `0 ≤ G ≤ ℓ` is taken off every depth, the moment
  `∫ ν (s − G)` is at least `N²/2 − ℓ N`. -/
theorem pack_gap {ν G : ℝ → ℝ} {D ℓ : ℝ} (hD : 0 ≤ D) (hν : IntervalIntegrable ν volume 0 D)
    (iG : IntervalIntegrable (fun s => ν s * G s) volume 0 D)
    (h0 : ∀ s ∈ Icc 0 D, 0 ≤ ν s) (h1 : ∀ s ∈ Icc 0 D, ν s ≤ 1) (hG : ∀ s ∈ Icc 0 D, G s ≤ ℓ) :
    (∫ s in (0:ℝ)..D, ν s) ^ 2 / 2 - ℓ * ∫ s in (0:ℝ)..D, ν s ≤
      ∫ s in (0:ℝ)..D, ν s * (s - G s) := by
  have cid : Continuous fun s : ℝ => s := continuous_id
  have iS : IntervalIntegrable (fun s => ν s * s) volume 0 D := hν.mul_continuousOn cid.continuousOn
  have e : ∫ s in (0:ℝ)..D, ν s * (s - G s) = (∫ s in (0:ℝ)..D, ν s * s) - ∫ s in (0:ℝ)..D, ν s * G s := by
    rw [← intervalIntegral.integral_sub iS iG]; congr 1; ext s; ring
  have hGle : ∫ s in (0:ℝ)..D, ν s * G s ≤ ∫ s in (0:ℝ)..D, ℓ * ν s := by
    apply intervalIntegral.integral_mono_on hD iG (hν.const_mul ℓ)
    intro s hs
    have := h0 s hs
    nlinarith [hG s hs]
  rw [intervalIntegral.integral_const_mul] at hGle
  have := pack_int hD hν h0 h1
  linarith

/-- With `N ≥ 4ℓ` the remaining moment is at least `N²/4`. -/
theorem pack_gap_quarter {ν G : ℝ → ℝ} {D ℓ : ℝ} (hD : 0 ≤ D) (hν : IntervalIntegrable ν volume 0 D)
    (iG : IntervalIntegrable (fun s => ν s * G s) volume 0 D)
    (h0 : ∀ s ∈ Icc 0 D, 0 ≤ ν s) (h1 : ∀ s ∈ Icc 0 D, ν s ≤ 1) (hG : ∀ s ∈ Icc 0 D, G s ≤ ℓ)
    (hN : 4 * ℓ ≤ ∫ s in (0:ℝ)..D, ν s) :
    (∫ s in (0:ℝ)..D, ν s) ^ 2 / 4 ≤ ∫ s in (0:ℝ)..D, ν s * (s - G s) := by
  have := pack_gap hD hν iG h0 h1 hG
  set N := ∫ s in (0:ℝ)..D, ν s
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hD h0
  nlinarith

end AxaySO
