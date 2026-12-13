/-
  AxayCZ.SOT2Mid — the `X` conditions of the T₂ ledger (`T2_ledger`) from the balance point.

  For odd `c` the linear part of T₂ is `X = −Pf r₀` (`r₀` the self-paired colour) and
  `Q r₀ (2γ) = γ`. By `X_tail`:
  * on `[1, 7/6]`: `t − ε₁ ≤ X(1 + t)`, `ε₁ = (2γ − 1)₊ + 2(Q r₀ (7/6) − Q r₀ (2γ))`;
  * on `[7/6, 2]`: `X(ω) ≥ 1/6 − ε₂`, `ε₂ = (2γ − 1)₊ + 2(Q r₀ 2 − Q r₀ (2γ))`, so the
    condition `2ΣQ₋(1) ≤ X` of the middle range holds once `2ΣQ₋(1) ≤ 1/6 − ε₂`.
-/
import AxayCZ.SOT2Ledger
import AxayCZ.SOSelfG

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

theorem hX_low {r : ℝ → ℝ} (hr : Col r) {γ : ℝ} (hbal : Q r (2 * γ) = γ) :
    ∀ t ∈ Icc (0:ℝ) (1 / 6),
      t - (max (2 * γ - 1) 0 + 2 * (Q r (7 / 6) - Q r (2 * γ))) ≤ -Pf r (1 + t) := by
  intro t ht
  exact X_tail hr hbal (by linarith [ht.2])

theorem hX_mid {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) {r : ℝ → ℝ} (hr : Col r) {γ : ℝ}
    (hbal : Q r (2 * γ) = γ)
    (hP : 2 * ∑ i ∈ S, Q (fm i) 1
      ≤ 1 / 6 - (max (2 * γ - 1) 0 + 2 * (Q r 2 - Q r (2 * γ)))) :
    ∀ ω ∈ Icc (7 / 6 : ℝ) 2, 2 * ∑ i ∈ S, Q (fm i) 1 ≤ -Pf r ω := by
  intro ω hω
  have h := X_tail hr hbal (t := ω - 1) (U := 2) (by linarith [hω.2])
  rw [show 1 + (ω - 1) = ω by ring] at h
  linarith [hω.1]

end AxayCO
