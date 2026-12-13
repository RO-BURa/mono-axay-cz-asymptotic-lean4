/-
  AxayCZ.SOWinRedNet — the window red that the ledger and the window loss can share.

  `SOWinRed` used `max(Q₋(min(s, ξ*)), min(s, t₀))`; with that choice the ledger's packing share
  and the window loss together can exceed the window surplus. Here the window red is
    `G(s) = min(s, t₀) + (Q₋(min(s, ξ*)) − Q₋(min(s, t₀)))₊`,
  i.e. the depth `min(s, t₀)` (no surplus there) plus the partner red in `(t₀, min(s, ξ*)]`.
  * `winRedN_ge`, `winRedN_le`: `min(s, t₀) ≤ G(s) ≤ s`.
  * `winRedN_hGb`: the quarter ledger's bound `hGb`.
  * `winRedN_net`: `s − G(s) + Q₋(min(s, ξ*)) ≤ (s − t₀)₊ + Q₋(min(s, t₀))`.
  * `win_link_net`: integrated, the ledger's packing share plus the window loss is paid by the
    window surplus, up to the one leftover `loss₀ = (2/a)∫ν(m − s) Q₋(min(s, t₀))`, the partner red
    within `t₀` of `0`.
-/
import AxayCZ.SOWinRed
import AxayCZ.SOPairWin

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxaySO

/-- the shared window red -/
def winRedN (f : ℝ → ℝ) (ξs t₀ s : ℝ) : ℝ :=
  min s t₀ + max (Q f (min s ξs) - Q f (min s t₀)) 0

lemma winRedN_ge {f : ℝ → ℝ} {ξs t₀ s : ℝ} : min s t₀ ≤ winRedN f ξs t₀ s := by
  unfold winRedN; have := le_max_right (Q f (min s ξs) - Q f (min s t₀)) 0; linarith

lemma winRedN_le {f : ℝ → ℝ} (hf : Col f) {ξs t₀ s : ℝ} :
    winRedN f ξs t₀ s ≤ s := by
  unfold winRedN
  rcases le_total s t₀ with h | h
  · rw [min_eq_left h]
    have := Q_mono hf (min_le_left s ξs)
    rw [max_eq_right (by linarith)]; linarith
  · rw [min_eq_right h]
    have h1 := Q_mono hf (min_le_left s ξs)
    have h2 := Q_diff_le hf h
    have : max (Q f (min s ξs) - Q f t₀) 0 ≤ s - t₀ := max_le (by linarith) (by linarith)
    linarith

lemma winRedN_net {f : ℝ → ℝ} {ξs t₀ s : ℝ} :
    s - winRedN f ξs t₀ s + Q f (min s ξs) ≤ max (s - t₀) 0 + Q f (min s t₀) := by
  unfold winRedN
  have hD := le_max_left (Q f (min s ξs) - Q f (min s t₀)) 0
  rcases le_total s t₀ with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : s - t₀ ≤ 0)]
    rw [min_eq_left h] at hD; linarith
  · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ s - t₀)]
    rw [min_eq_right h] at hD; linarith

theorem winRedN_hGb {κ : Type*} (S : Finset κ) (fm : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j))
    {j₀ : κ} (hj₀ : j₀ ∈ S) {ξs t₀ ξ s : ℝ} (ht₀ : 0 ≤ t₀) (hξ : 0 ≤ ξ)
    (hs : s ∈ Icc (0:ℝ) (1 / 4)) :
    winRedN (fm j₀) ξs t₀ s
      ≤ (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) ξ))) + t₀ + ξ := by
  have hterm : ∀ j ∈ S, 0 ≤ Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) ξ) := fun j _ =>
    Q_diff_nonneg (hfm j) (min_le_left _ _)
  have hone : Q (fm j₀) (1 / 4) - Q (fm j₀) (min (1 / 4) ξ)
      ≤ ∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) ξ)) :=
    Finset.single_le_sum hterm hj₀
  have h1 : Q (fm j₀) (min s ξs) ≤ Q (fm j₀) (1 / 4) :=
    Q_mono (hfm j₀) ((min_le_left s ξs).trans hs.2)
  have h2 : Q (fm j₀) (min (1 / 4) ξ) ≤ ξ :=
    (AxayCO.QT.Q_le_self (hfm j₀) (le_min (by norm_num) hξ)).trans (min_le_right _ _)
  have h3 : 0 ≤ Q (fm j₀) (min s t₀) := Q_nonneg (hfm j₀) (le_min hs.1 ht₀)
  have h4 : Q (fm j₀) (min s t₀) ≤ Q (fm j₀) (1 / 4) :=
    Q_mono (hfm j₀) ((min_le_left s t₀).trans hs.2)
  have hR : max (Q (fm j₀) (min s ξs) - Q (fm j₀) (min s t₀)) 0
      ≤ Q (fm j₀) (1 / 4) - Q (fm j₀) (min s t₀) := max_le (by linarith) (by linarith)
  have h5 := min_le_right s t₀
  unfold winRedN
  linarith

/-- **the ledger share and the window loss, together.** -/
theorem win_link_net {ν f : ℝ → ℝ} (hν : Col ν) (hf : Col f) {m ts t₀ ακ a ξs : ℝ}
    (ht : ts = m - t₀) (ht0 : 0 ≤ t₀) (h34 : 3 / 4 ≤ ts) (ha : 0 < a) (hακ : 2 / a ≤ ακ) :
    2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - winRedN f ξs t₀ s)) / a
      + 2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s ξs)) / a
      ≤ ακ * (∫ x in (3 / 4 : ℝ)..ts, ν x * (ts - x))
        + 2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)) / a := by
  have hνw : Col (fun s => ν (m - s)) :=
    ⟨hν.meas.comp (measurable_const.sub measurable_id), fun s => hν.nonneg _, fun s => hν.le_one _⟩
  have cQξ : Continuous fun s : ℝ => Q f (min s ξs) :=
    (continuous_Q hf).comp (continuous_id.min continuous_const)
  have cQt : Continuous fun s : ℝ => Q f (min s t₀) :=
    (continuous_Q hf).comp (continuous_id.min continuous_const)
  have cG : Continuous fun s : ℝ => winRedN f ξs t₀ s := by
    unfold winRedN
    exact (continuous_id.min continuous_const).add ((cQξ.sub cQt).max continuous_const)
  set G' : ℝ → ℝ := fun s => winRedN f ξs t₀ s - Q f (min s ξs) + Q f (min s t₀) with hG'
  have cG' : Continuous G' := (cG.sub cQξ).add cQt
  have ii : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun s => ν (m - s) * g s) volume 0 (m - 3 / 4) :=
    fun g hg => (ii_col hνw _ _).mul_continuousOn hg.continuousOn
  have hGmin : ∀ s ∈ Icc 0 (m - 3 / 4), min s t₀ ≤ G' s := by
    intro s _
    have hn := winRedN_net (f := f) (ξs := ξs) (t₀ := t₀) (s := s)
    have : min s t₀ + max (s - t₀) 0 = s := by
      rcases le_total s t₀ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    simp only [hG']; linarith
  have hL := win_link hν ht ht0 h34 ha hακ (ii G' cG') hGmin
  have iS : IntervalIntegrable (fun s => ν (m - s) * (s - winRedN f ξs t₀ s)) volume 0 (m - 3 / 4) :=
    ii _ (continuous_id.sub cG)
  have e : ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - G' s)
      = (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - winRedN f ξs t₀ s))
        + (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s ξs))
        - ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀) := by
    rw [← intervalIntegral.integral_add iS (ii _ cQξ),
      ← intervalIntegral.integral_sub (iS.add (ii _ cQξ)) (ii _ cQt)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [hG']; ring
  rw [e] at hL
  have : 2 * ((∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - winRedN f ξs t₀ s))
        + (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s ξs))
        - ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)) / a
      = 2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - winRedN f ξs t₀ s)) / a
        + 2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s ξs)) / a
        - 2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)) / a := by ring
  rw [this] at hL
  linarith

end AxaySO
