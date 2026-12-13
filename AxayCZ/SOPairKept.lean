/-
  AxayCZ.SOPairKept — `SOPairNet.pair_net` with the kept blue `k ≤ 1 − r₊`.

  In `T1_bad_int` only the kept blue `k` of `+` (all blue below ¾, blue multiples above)
  enters `Y`, so `B_P ≥ Y − 2 Σ k ∗ r₋` and the loss is `2 Σ ∫₀^m r₋(ξ) K(m − ξ)`,
  `K = Q k`. The rest is then `min((ξ* − ξ)₊, K(1))`: blue of `+` that is not kept
  (high non-multiples) no longer appears in the rest, only in `ξ* = u − Q₊(1)`.
-/
import AxayCZ.SOPairNet

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {f g k : ℝ → ℝ}

lemma Q_le_of_le (hk : Col k) (hg : Col g) (hkg : ∀ x, k x ≤ 1 - g x) {t : ℝ} (ht : 0 ≤ t) :
    Q k t ≤ t - Q g t := by
  rw [← Q_compl hg]
  unfold Q
  exact intervalIntegral.integral_mono_on ht (ii_col hk 0 t) (ii_col hg.compl 0 t)
    (fun x _ => hkg x)

/-- pointwise, kept blue -/
lemma kept_le_pay (hk : Col k) (hg : Col g) (hkg : ∀ x, k x ≤ 1 - g x) {m u L ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξm : ξ ≤ m) (hm1 : m ≤ 1) (h1u : 1 ≤ u) (huL : u ≤ L) (hL2 : 2 ≤ L) :
    Q k (m - ξ) ≤ (Q g (L - ξ) - Q g (u - ξ)) + min (max (u - Q g 1 - ξ) 0) (Q k 1) := by
  have hP : 0 ≤ Q g (L - ξ) - Q g (u - ξ) := by
    have := Q_mono hg (by linarith : u - ξ ≤ L - ξ); linarith
  have hK1 : Q k (m - ξ) ≤ Q k 1 := Q_mono hk (by linarith)
  have hKB : Q k (m - ξ) ≤ (m - ξ) - Q g (m - ξ) := Q_le_of_le hk hg hkg (by linarith)
  have hB1 : (m - ξ) - Q g (m - ξ) ≤ 1 - Q g 1 := blue_mono hg (by linarith)
  have hBu : (m - ξ) - Q g (m - ξ) ≤ (u - ξ) - Q g (u - ξ) := blue_mono hg (by linarith)
  have hL1 : Q g 1 ≤ Q g (L - ξ) := Q_mono hg (by linarith)
  have hmx : u - Q g 1 - ξ ≤ max (u - Q g 1 - ξ) 0 := le_max_left _ _
  have hX : Q k (m - ξ) - (Q g (L - ξ) - Q g (u - ξ)) ≤ max (u - Q g 1 - ξ) 0 := by
    rcases le_total (u - ξ) 1 with h' | h'
    · have : Q g 1 - Q g (u - ξ) ≤ Q g (L - ξ) - Q g (u - ξ) := by linarith
      linarith
    · linarith
  have hY : Q k (m - ξ) - (Q g (L - ξ) - Q g (u - ξ)) ≤ Q k 1 := by linarith
  have := le_min hX hY
  linarith

/-- **one pair, kept blue, integrated** -/
theorem pair_net_kept (hf : Col f) (hk : Col k) (hg : Col g) (hkg : ∀ x, k x ≤ 1 - g x)
    {m u L : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (h1u : 1 ≤ u) (huL : u ≤ L) (hL2 : 2 ≤ L) :
    ∫ ω in (0:ℝ)..m, RRx f k ω
      ≤ (∫ ξ in (0:ℝ)..1, f ξ * (Q g (L - ξ) - Q g (u - ξ)))
        + ∫ ξ in (0:ℝ)..1, f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1) := by
  rw [int_RRx_tri hf hk hm0]
  have cM : Continuous fun ξ : ℝ => min (max (u - Q g 1 - ξ) 0) (Q k 1) := by fun_prop
  have cP : Continuous fun ξ : ℝ => Q g (L - ξ) - Q g (u - ξ) :=
    ((continuous_Q hg).comp (continuous_const.sub continuous_id)).sub
      ((continuous_Q hg).comp (continuous_const.sub continuous_id))
  have cB : Continuous fun ξ : ℝ => Q k (m - ξ) :=
    (continuous_Q hk).comp (continuous_const.sub continuous_id)
  have iP : ∀ p q : ℝ, IntervalIntegrable (fun ξ => f ξ * (Q g (L - ξ) - Q g (u - ξ))) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cP.continuousOn
  have iM : ∀ p q : ℝ, IntervalIntegrable
      (fun ξ => f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1)) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cM.continuousOn
  have iB : IntervalIntegrable (fun ξ => f ξ * Q k (m - ξ)) volume 0 m :=
    (ii_col hf 0 m).mul_continuousOn cB.continuousOn
  have hM0 : ∀ ξ, 0 ≤ min (max (u - Q g 1 - ξ) 0) (Q k 1) := fun ξ =>
    le_min (le_max_right _ _) (Q_nonneg hk (by norm_num))
  have h1 : ∫ ξ in (0:ℝ)..m, f ξ * Q k (m - ξ)
      ≤ ∫ ξ in (0:ℝ)..m, (f ξ * (Q g (L - ξ) - Q g (u - ξ))
          + f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1)) := by
    apply intervalIntegral.integral_mono_on hm0 iB ((iP 0 m).add (iM 0 m))
    intro ξ hξ
    have := kept_le_pay hk hg hkg hξ.1 hξ.2 hm1 h1u huL hL2
    have hf0 := hf.nonneg ξ
    nlinarith
  rw [intervalIntegral.integral_add (iP 0 m) (iM 0 m)] at h1
  have e1 := intervalIntegral.integral_add_adjacent_intervals (iP 0 m) (iP m 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (iM 0 m) (iM m 1)
  have n1 : 0 ≤ ∫ ξ in m..1, f ξ * (Q g (L - ξ) - Q g (u - ξ)) := by
    apply intervalIntegral.integral_nonneg hm1
    intro ξ _
    have := Q_mono hg (by linarith : u - ξ ≤ L - ξ)
    exact mul_nonneg (hf.nonneg ξ) (by linarith)
  have n2 : 0 ≤ ∫ ξ in m..1, f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1) := by
    apply intervalIntegral.integral_nonneg hm1
    intro ξ _
    exact mul_nonneg (hf.nonneg ξ) (hM0 ξ)
  linarith

/-- the kept rest is at most `K(1) · Q₋(s)` for any `s ∈ [0, 1]` with `ξ* ≤ s` -/
theorem pair_rest_kept (hf : Col f) (hk : Col k) {u s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hs : u - Q g 1 ≤ s) :
    ∫ ξ in (0:ℝ)..1, f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1) ≤ Q k 1 * Q f s := by
  have cM : Continuous fun ξ : ℝ => min (max (u - Q g 1 - ξ) 0) (Q k 1) := by fun_prop
  have iM : ∀ p q : ℝ, IntervalIntegrable
      (fun ξ => f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1)) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cM.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (iM 0 s) (iM s 1)]
  have hK0 : 0 ≤ Q k 1 := Q_nonneg hk (by norm_num)
  have z : ∫ ξ in s..1, f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro ξ hξ
      rw [uIcc_of_le hs1] at hξ
      have hmx : max (u - Q g 1 - ξ) 0 = 0 := max_eq_right (by linarith [hξ.1])
      simp only [hmx, min_eq_left hK0, mul_zero]
  have hb : ∫ ξ in (0:ℝ)..s, f ξ * min (max (u - Q g 1 - ξ) 0) (Q k 1)
      ≤ ∫ ξ in (0:ℝ)..s, Q k 1 * f ξ := by
    apply intervalIntegral.integral_mono_on hs0 (iM 0 s) ((ii_col hf 0 s).const_mul _)
    intro ξ _
    have := min_le_right (max (u - Q g 1 - ξ) 0) (Q k 1)
    have hf0 := hf.nonneg ξ
    nlinarith
  rw [intervalIntegral.integral_const_mul] at hb
  rw [z]
  have hq : Q f s = ∫ ξ in (0:ℝ)..s, f ξ := rfl
  rw [hq]
  linarith

end AxaySO
