/-
  AxayCZ.SOPairNet — the red of the `−` element near 0 is paid ξ by ξ.

  For one pair `(−, +)` with colours `f = r₋`, `g = r₊`, the T₁ loss of `T1_bad_int` is
  `∫₀^m (b₊ ∗ r₋) = ∫₀^m r₋(ξ) B₊(m − ξ) dξ`, where `B₊(t) = t − Q₊(t)` is the blue of `+`.
  `T2_ge_u` pays `∫₀^1 r₋(ξ) (Q₊(L − ξ) − Q₊(u − ξ)) dξ`.
  Here: the loss is at most that payment plus `∫₀^1 r₋(ξ) min((ξ* − ξ)₊, B₊(1))`,
  `ξ* = u − Q₊(1)`, and this rest is at most `B₊(1) · Q₋(s)` for any `s ≥ ξ*`.
  No hypothesis on the colour of `+` beyond 1 is used.
-/
import AxayCZ.SOPairQ

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {f g : ℝ → ℝ}

lemma Q_compl (hg : Col g) (t : ℝ) : Q (fun x => 1 - g x) t = t - Q g t := by
  unfold Q
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hg 0 t)]
  simp

lemma blue_mono (hg : Col g) {s t : ℝ} (hst : s ≤ t) : s - Q g s ≤ t - Q g t := by
  have := Q_mono hg.compl hst
  rw [Q_compl hg, Q_compl hg] at this
  exact this

/-- pointwise: the blue of `+` below `m − ξ` is paid by the red of `+` on `[u − ξ, L − ξ]`
  up to `min((ξ* − ξ)₊, B₊(1))` -/
lemma blue_le_pay (hg : Col g) {m u L ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξm : ξ ≤ m) (hm1 : m ≤ 1)
    (h1u : 1 ≤ u) (huL : u ≤ L) (hL2 : 2 ≤ L) :
    (m - ξ) - Q g (m - ξ)
      ≤ (Q g (L - ξ) - Q g (u - ξ)) + min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) := by
  have hP : 0 ≤ Q g (L - ξ) - Q g (u - ξ) := by
    have := Q_mono hg (by linarith : u - ξ ≤ L - ξ); linarith
  have hB1 : (m - ξ) - Q g (m - ξ) ≤ 1 - Q g 1 := blue_mono hg (by linarith)
  have hBu : (m - ξ) - Q g (m - ξ) ≤ (u - ξ) - Q g (u - ξ) := blue_mono hg (by linarith)
  have hL1 : Q g 1 ≤ Q g (L - ξ) := Q_mono hg (by linarith)
  rcases le_total (min (max (u - Q g 1 - ξ) 0) (1 - Q g 1)) (1 - Q g 1) with _ | _
  · rcases le_total (max (u - Q g 1 - ξ) 0) (1 - Q g 1) with h | h
    · rw [min_eq_left h]
      rcases le_total (u - ξ) 1 with h' | h'
      · have : u - Q g 1 - ξ ≤ max (u - Q g 1 - ξ) 0 := le_max_left _ _
        linarith
      · have hQ1 : Q g 1 ≤ 1 := Q_le hg (by norm_num)
        have : u - Q g 1 - ξ ≤ max (u - Q g 1 - ξ) 0 := le_max_left _ _
        linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total (max (u - Q g 1 - ξ) 0) (1 - Q g 1) with h | h
    · rw [min_eq_left h]
      rcases le_total (u - ξ) 1 with h' | h'
      · have : u - Q g 1 - ξ ≤ max (u - Q g 1 - ξ) 0 := le_max_left _ _
        linarith
      · have : u - Q g 1 - ξ ≤ max (u - Q g 1 - ξ) 0 := le_max_left _ _
        linarith
    · rw [min_eq_right h]; linarith

/-- **one pair, integrated**: the T₁ loss is at most the T₂ payment plus a rest -/
theorem pair_net (hf : Col f) (hg : Col g) {m u L : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (h1u : 1 ≤ u) (huL : u ≤ L) (hL2 : 2 ≤ L) :
    ∫ ω in (0:ℝ)..m, RRx f (fun x => 1 - g x) ω
      ≤ (∫ ξ in (0:ℝ)..1, f ξ * (Q g (L - ξ) - Q g (u - ξ)))
        + ∫ ξ in (0:ℝ)..1, f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) := by
  rw [int_RRx_tri hf hg.compl hm0]
  have cM : Continuous fun ξ : ℝ => min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) := by fun_prop
  have cP : Continuous fun ξ : ℝ => Q g (L - ξ) - Q g (u - ξ) :=
    ((continuous_Q hg).comp (continuous_const.sub continuous_id)).sub
      ((continuous_Q hg).comp (continuous_const.sub continuous_id))
  have cB : Continuous fun ξ : ℝ => Q (fun x => 1 - g x) (m - ξ) :=
    (continuous_Q hg.compl).comp (continuous_const.sub continuous_id)
  have iP : ∀ p q : ℝ, IntervalIntegrable (fun ξ => f ξ * (Q g (L - ξ) - Q g (u - ξ))) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cP.continuousOn
  have iM : ∀ p q : ℝ, IntervalIntegrable
      (fun ξ => f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1)) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cM.continuousOn
  have iB : IntervalIntegrable (fun ξ => f ξ * Q (fun x => 1 - g x) (m - ξ)) volume 0 m :=
    (ii_col hf 0 m).mul_continuousOn cB.continuousOn
  have hM0 : ∀ ξ, 0 ≤ min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) := by
    intro ξ
    have : 0 ≤ 1 - Q g 1 := by have := Q_le hg (by norm_num : (0:ℝ) ≤ 1); linarith
    exact le_min (le_max_right _ _) this
  -- on [0, m]
  have h1 : ∫ ξ in (0:ℝ)..m, f ξ * Q (fun x => 1 - g x) (m - ξ)
      ≤ ∫ ξ in (0:ℝ)..m, (f ξ * (Q g (L - ξ) - Q g (u - ξ))
          + f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1)) := by
    apply intervalIntegral.integral_mono_on hm0 iB ((iP 0 m).add (iM 0 m))
    intro ξ hξ
    rw [Q_compl hg]
    have := blue_le_pay hg hξ.1 hξ.2 hm1 h1u huL hL2
    have hf0 := hf.nonneg ξ
    nlinarith
  rw [intervalIntegral.integral_add (iP 0 m) (iM 0 m)] at h1
  -- extend to [0, 1]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (iP 0 m) (iP m 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (iM 0 m) (iM m 1)
  have n1 : 0 ≤ ∫ ξ in m..1, f ξ * (Q g (L - ξ) - Q g (u - ξ)) := by
    apply intervalIntegral.integral_nonneg hm1
    intro ξ hξ
    have := Q_mono hg (by linarith : u - ξ ≤ L - ξ)
    exact mul_nonneg (hf.nonneg ξ) (by linarith)
  have n2 : 0 ≤ ∫ ξ in m..1, f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) := by
    apply intervalIntegral.integral_nonneg hm1
    intro ξ _
    exact mul_nonneg (hf.nonneg ξ) (hM0 ξ)
  linarith

/-- the rest is at most `B₊(1) · Q₋(s)` for any `s ∈ [0, 1]` with `ξ* = u − Q₊(1) ≤ s` -/
theorem pair_rest_le (hf : Col f) (hg : Col g) {u s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : u - Q g 1 ≤ s) :
    ∫ ξ in (0:ℝ)..1, f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) ≤ (1 - Q g 1) * Q f s := by
  have cM : Continuous fun ξ : ℝ => min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) := by fun_prop
  have iM : ∀ p q : ℝ, IntervalIntegrable
      (fun ξ => f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1)) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cM.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (iM 0 s) (iM s 1)]
  have z : ∫ ξ in s..1, f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro ξ hξ
      rw [uIcc_of_le hs1] at hξ
      have hmx : max (u - Q g 1 - ξ) 0 = 0 := max_eq_right (by linarith [hξ.1])
      have hB : 0 ≤ 1 - Q g 1 := by have := Q_le hg (by norm_num : (0:ℝ) ≤ 1); linarith
      simp only [hmx, min_eq_left hB, mul_zero]
  have hb : ∫ ξ in (0:ℝ)..s, f ξ * min (max (u - Q g 1 - ξ) 0) (1 - Q g 1)
      ≤ ∫ ξ in (0:ℝ)..s, (1 - Q g 1) * f ξ := by
    apply intervalIntegral.integral_mono_on hs0 (iM 0 s) ((ii_col hf 0 s).const_mul _)
    intro ξ _
    have := min_le_right (max (u - Q g 1 - ξ) 0) (1 - Q g 1)
    have hf0 := hf.nonneg ξ
    nlinarith
  rw [intervalIntegral.integral_const_mul] at hb
  rw [z]
  have hq : Q f s = ∫ ξ in (0:ℝ)..s, f ξ := rfl
  rw [hq]
  linarith

end AxaySO
