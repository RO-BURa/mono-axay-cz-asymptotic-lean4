/-
  AxayCZ.SOWinRed — the window red meets the ledger's bound `hGb` (quarter ledger).

  The T₁ window loss of a window multiple at depth `s ∈ [0, m − ¾] ⊂ [0, ¼]` is the partner red
  `Q₋(min(s, ξ*))` (`SOPairWinLoss`). We use the window red
    `G(s) = max(Q₋(min(s, ξ*)), min(s, t₀))`,
  which dominates the loss and is at least `min(s, t₀)` (as `win_link` needs). With the shells
  reaching `¼` (`AxayCO.QT`), this `G` satisfies
  * `G(s) ≤ s` (`winRed_le`), and
  * `G(s) ≤ Σ_S (Q(fm j)(¼) − Q(fm j)(min(¼, ξ))) + t₀ + ξ` (`winRed_hGb`) whenever the
    partner is a shell class: the red below `ξ` is at most `ξ`, the red in `[ξ, ¼]` is one term
    of the shell sum, and every other term is `≥ 0`.
  So the hypothesis `hGb` of the quarter ledger holds for the actual window loss.
-/
import AxayCZ.SOSelfLedgerQ
import AxayCZ.SOPairWinLoss
import AxayCZ.SOPairAcct

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

/-- the window red -/
def winRed (f : ℝ → ℝ) (ξs t₀ s : ℝ) : ℝ := max (Q f (min s ξs)) (min s t₀)

lemma Q_le_self {f : ℝ → ℝ} (hf : Col f) {x : ℝ} (hx : 0 ≤ x) : Q f x ≤ x := by
  have h := AxaySO.Q_diff_le hf hx
  have h0 : Q f 0 = 0 := by unfold Q; simp
  linarith

lemma Q_nonpos_of_nonpos {f : ℝ → ℝ} (hf : Col f) {x : ℝ} (hx : x ≤ 0) : Q f x ≤ 0 := by
  have h := AxaySO.Q_diff_nonneg hf hx
  have h0 : Q f 0 = 0 := by unfold Q; simp
  linarith

lemma winRed_ge {f : ℝ → ℝ} {ξs t₀ s : ℝ} : min s t₀ ≤ winRed f ξs t₀ s :=
  le_max_right _ _

lemma winRed_le {f : ℝ → ℝ} (hf : Col f) {ξs t₀ s : ℝ} (hs : 0 ≤ s) :
    winRed f ξs t₀ s ≤ s := by
  unfold winRed
  refine max_le ?_ (min_le_left _ _)
  rcases le_total (min s ξs) 0 with h | h
  · exact (Q_nonpos_of_nonpos hf h).trans hs
  · exact (Q_le_self hf h).trans (min_le_left _ _)

lemma winRed_ge_loss {f : ℝ → ℝ} {ξs t₀ s : ℝ} : Q f (min s ξs) ≤ winRed f ξs t₀ s :=
  le_max_left _ _

theorem winRed_hGb {κ : Type*} (S : Finset κ) (fm : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j))
    {j₀ : κ} (hj₀ : j₀ ∈ S) {ξs t₀ ξ s : ℝ} (ht₀ : 0 ≤ t₀) (hξ : 0 ≤ ξ)
    (hs : s ∈ Icc (0:ℝ) (1 / 4)) :
    winRed (fm j₀) ξs t₀ s
      ≤ (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) ξ))) + t₀ + ξ := by
  have hterm : ∀ j ∈ S, 0 ≤ Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) ξ) := fun j _ =>
    AxaySO.Q_diff_nonneg (hfm j) (min_le_left _ _)
  have hsum0 := Finset.sum_nonneg hterm
  have hone : Q (fm j₀) (1 / 4) - Q (fm j₀) (min (1 / 4) ξ)
      ≤ ∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) ξ)) :=
    Finset.single_le_sum hterm hj₀
  unfold winRed
  refine max_le ?_ ?_
  · -- Q f(min s ξs) ≤ Q f(¼) = Q f(min(¼,ξ)) + term ≤ ξ + Rsum
    have h1 : Q (fm j₀) (min s ξs) ≤ Q (fm j₀) (1 / 4) := by
      have := AxaySO.Q_diff_nonneg (hfm j₀) ((min_le_left s ξs).trans hs.2); linarith
    have h2 : Q (fm j₀) (min (1 / 4) ξ) ≤ ξ :=
      (Q_le_self (hfm j₀) (le_min (by norm_num) hξ)).trans (min_le_right _ _)
    linarith
  · have := min_le_right s t₀; linarith

end AxayCO.QT
