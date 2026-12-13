/-
  AxayCZ.SOSelfDisp — displaced self red pays in T₀.

  T₀ = ∫ min (r∗r, b∗b) for the self class.  Suppose the self colouring `r` has red mass `E` on a
  block `[y₁, y₂]` sitting past the threshold `b` (`b + y₀ ≤ y₁`, `y₂ ≤ 2b`).  For `ω ∈ [2b, 2b + y₀]`
  the red-red sum sees that block against the red `[0, b]` part, and the blue-blue sum sees the
  blue `[b, ω − b]`.  So on that stretch `min (r∗r, b∗b) ≥ min (E − errB, ω − 2b − 2ρn)` and,
  integrated, T₀ gains about `E · y₀`: red displaced by `y₀` costs linearly in its mass.
-/
import AxayCZ.SOPack
import AxayCZ.SOPairNet

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {r : ℝ → ℝ}

/-- pointwise: red-red sum against the displaced block, blue-blue sum on `[b, ω − b]`. -/
theorem self_disp_pt (hr : Col r) {b y₁ y₂ ω : ℝ} (hb : 0 ≤ b) (hby : b ≤ y₁) (h12 : y₁ ≤ y₂)
    (hy2 : y₂ ≤ 2 * b) (hω1 : 2 * b ≤ ω) :
    min ((Q r y₂ - Q r y₁) - ((y₂ - y₁) - (Q r (ω - y₁) - Q r (ω - y₂))))
        ((ω - 2 * b) - 2 * (Q r (ω - b) - Q r b))
      ≤ min (RRx r r ω) (BBx r r ω) := by
  apply min_le_min
  · have := RRx_window hr hr (ω := ω) (by linarith) h12 (by linarith)
    linarith
  · have hc : Col (fun x => 1 - r x) := hr.compl
    have := RRx_window hc hc (ω := ω) (α := b) (β := ω - b) hb (by linarith) (by linarith)
    unfold BBx
    simp only [AxaySO.Q_compl hr] at this
    have e : ω - (ω - b) = b := by ring
    rw [e] at this
    linarith

/-- integrated: with near red `≤ ρn` on `[b, b + y₀]` and the blue of `[0, b]` seen by the block
  at most `errB`, the stretch `[2b, 2b + y₀]` of T₀ is at least `A (y₀ − 2ρn − A)`,
  `A = E − errB`. -/
theorem self_disp_int (hr : Col r) {b y₀ y₁ y₂ E errB ρn : ℝ} (hb : 0 ≤ b) (hy₀ : 0 ≤ y₀)
    (hby : b + y₀ ≤ y₁) (h12 : y₁ ≤ y₂) (hy2 : y₂ ≤ 2 * b)
    (hE : E ≤ Q r y₂ - Q r y₁)
    (hB : ∀ ω ∈ Icc (2 * b) (2 * b + y₀), (y₂ - y₁) - (Q r (ω - y₁) - Q r (ω - y₂)) ≤ errB)
    (hN : Q r (b + y₀) - Q r b ≤ ρn) (hA0 : 0 ≤ E - errB) (hfit : 2 * ρn + (E - errB) ≤ y₀)
    (iM : IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume (2 * b) (2 * b + y₀)) :
    (E - errB) * (y₀ - 2 * ρn - (E - errB)) ≤
      ∫ ω in (2 * b)..(2 * b + y₀), min (RRx r r ω) (BBx r r ω) := by
  set A := E - errB with hA
  have hρ0 : 0 ≤ ρn := le_trans (by linarith [Q_mono hr (show b ≤ b + y₀ by linarith)]) hN
  set s₀ := 2 * b + 2 * ρn + A with hs₀
  have hs1 : 2 * b ≤ s₀ := by linarith
  have hs2 : s₀ ≤ 2 * b + y₀ := by linarith
  have i1 : IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume (2 * b) s₀ :=
    iM.mono_set (by rw [uIcc_of_le hs1, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hs2)
  have i2 : IntervalIntegrable (fun ω => min (RRx r r ω) (BBx r r ω)) volume s₀ (2 * b + y₀) :=
    iM.mono_set (by rw [uIcc_of_le hs2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hs1 le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hnn : ∀ ω, 0 ≤ ω → 0 ≤ min (RRx r r ω) (BBx r r ω) := fun ω hω =>
    le_min (RRx_nonneg hr hr hω) (RRx_nonneg hr.compl hr.compl hω)
  have p1 : 0 ≤ ∫ ω in (2 * b)..s₀, min (RRx r r ω) (BBx r r ω) :=
    intervalIntegral.integral_nonneg hs1 (fun ω hω => hnn ω (by linarith [hω.1]))
  have p2 : ∫ _ω in s₀..(2 * b + y₀), A ≤ ∫ ω in s₀..(2 * b + y₀), min (RRx r r ω) (BBx r r ω) := by
    apply intervalIntegral.integral_mono_on hs2 intervalIntegrable_const i2
    intro ω hω
    have hωI : ω ∈ Icc (2 * b) (2 * b + y₀) := ⟨by linarith [hω.1], hω.2⟩
    refine le_trans ?_ (self_disp_pt hr hb (by linarith) h12 hy2 (by linarith [hω.1]))
    apply le_min
    · linarith [hB ω hωI]
    · have hm : Q r (ω - b) - Q r b ≤ ρn := by
        have := Q_mono hr (show ω - b ≤ b + y₀ by linarith [hω.2])
        linarith
      linarith [hω.1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at p2
  nlinarith

end AxaySO
