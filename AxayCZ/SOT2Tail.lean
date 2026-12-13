/-
  AxayCZ.SOT2Tail — the tail of T₂ just past ω = 1.

  At ω = 1 + t the pair red sum sees the `J₋` red on `[t, t + 1/4]` against the `J₊` colour on
  `[3/4, 1]`.  So T₂ there is at least `min(X₊, 2Σ(Q₋(t + ¼) − Q₋(t) − b₊))`, where `b₊` is the
  `J₊` blue on `[3/4, 1]` (blue multiples near the top and the high blue non-multiples).
  Unlike the cut bound `T2_ge_u`, nothing here needs `X ≥ 2ΣQ₋(x)` on a whole step.
-/
import AxayCZ.SOT2Win

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

/-- the `J₊` blue on `[3/4, 1]` -/
def topBlue (g : ℝ → ℝ) : ℝ := 1 / 4 - (Q g 1 - Q g (3 / 4))

lemma topBlue_nonneg (hg : Col g) : 0 ≤ topBlue g := by
  unfold topBlue
  have h : Q g 1 - Q g (3 / 4) ≤ 1 / 4 := by
    rw [Q_sub hg (3 / 4) 1]
    have := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (3/4:ℝ) ≤ 1)
      (ii_col hg (3 / 4) 1) (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => hg.le_one x)
    simp at this; linarith
  linarith

/-- one pair at `ω = 1 + t` -/
lemma RRx_tail (hf : Col f) (hg : Col g) {t : ℝ} (ht : 0 ≤ t) :
    (Q f (t + 1 / 4) - Q f t) - topBlue g ≤ RRx f g (1 + t) := by
  have h := RRx_window hf hg (ω := 1 + t) (α := t) (β := t + 1 / 4) ht (by linarith) (by linarith)
  have e1 : 1 + t - t = 1 := by ring
  have e2 : 1 + t - (t + 1 / 4) = 3 / 4 := by ring
  rw [e1, e2] at h
  unfold topBlue
  linarith

/-- **T₂ tail, pointwise.** -/
theorem T2f_ge_tail {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) (X : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    min (max (X (1 + t)) 0)
        (2 * ∑ i ∈ S, ((Q (fm i) (t + 1 / 4) - Q (fm i) t) - topBlue (fp i)))
      ≤ T2f S fm fp X (1 + t) := by
  unfold T2f
  apply min_le_min le_rfl
  have := Finset.sum_le_sum (fun i (_ : i ∈ S) => RRx_tail (hfm i) (hfp i) ht)
  linarith

end AxaySO
