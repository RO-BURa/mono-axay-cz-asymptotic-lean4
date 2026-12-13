/-
  AxayCZ.SOWinTs — the net ramp paid inside the pair window `[¾, ts]`, `ts = m − t₀`.

  The pair accounting (`pair_win_num3`) returns the window surplus only up to the threshold
  `ts = 2am/(2a + c) = m − t₀`. The net ramp share `shareP` (window coordinate `s = m − x` up to
  `m − ¾`) exceeds the ledger share `∫ν(m − s)(s − winRedN)` by at most `∫ν·min(s, t₀)`
  (`wrn_gap`), and `min(s, t₀) ≤ (t₀/η)(s − t₀)₊ + (t₀/η)(t₀ + η − s)₊` (`min_split`).
  The first part is again a window surplus, the second a constant `(t₀/η)(t₀ + η)²/2`.
  * `shareP_le`: `shareP ≤ share_N + (t₀/η)·W + (t₀/η)(t₀ + η)²/2`, `W = ∫_{¾}^{ts} ν(ts − x)`.
  * `ramp_win_ts`: with `32k ≤ a`,
      `64k/a²·Σ shareP + Σ (2/a)∫ν Q₋(min(s, ξ*))
         ≤ (2/a + 64k/a²·t₀/η)·Σ W + Σ (2/a)∫ν Q₋(min(s, t₀)) + 64k/a²·|S|·(t₀/η)(t₀ + η)²/2`.
    The middle sum is `loss₀`, paid by the T₃ gain of the J₋ red (`pair_T3_loss0`).
-/
import AxayCZ.SOWinZero

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

lemma wrn_gap {f : ℝ → ℝ} (hf : Col f) {ξs t₀ s : ℝ} (hs : 0 ≤ s) (hξ : 0 ≤ ξs) (ht : 0 ≤ t₀) :
    AxaySO.winRedN f ξs t₀ s - Q f (min s ξs) ≤ min s t₀ := by
  unfold AxaySO.winRedN
  have h1 := Q_nonneg hf (le_min hs hξ)
  have h2 := Q_nonneg hf (le_min hs ht)
  rcases le_total (Q f (min s ξs) - Q f (min s t₀)) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma min_split_t {s t₀ η : ℝ} (hη : 0 < η) (ht : 0 ≤ t₀) :
    min s t₀ ≤ t₀ / η * max (s - t₀) 0 + t₀ / η * max (t₀ + η - s) 0 := by
  have hc : 0 ≤ t₀ / η := div_nonneg ht hη.le
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (s - t₀) 0) hc
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (t₀ + η - s) 0) hc
  have h3 : t₀ / η * (s - t₀) + t₀ / η * (t₀ + η - s) = t₀ := by
    field_simp; ring
  linarith [min_le_right s t₀]

lemma int_pos_part {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    (∫ s in (0:ℝ)..D, max (A - s) 0) ≤ A ^ 2 / 2 := by
  have cg : Continuous fun s : ℝ => max (A - s) 0 := by fun_prop
  set B := max D A with hB
  have h1 : (∫ s in (0:ℝ)..D, max (A - s) 0) ≤ ∫ s in (0:ℝ)..B, max (A - s) 0 :=
    intervalIntegral.integral_mono_interval le_rfl hD (le_max_left _ _)
      (Filter.Eventually.of_forall (fun x => le_max_right _ _)) (cg.intervalIntegrable _ _)
  have hAB : A ≤ B := le_max_right _ _
  have e1 : (∫ s in (0:ℝ)..B, max (A - s) 0)
      = (∫ s in (0:ℝ)..A, max (A - s) 0) + ∫ s in A..B, max (A - s) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _)).symm
  have e2 : (∫ s in A..B, max (A - s) 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx; rw [uIcc_of_le hAB] at hx
      simp only; exact max_eq_right (by linarith [hx.1])
  have e3 : (∫ s in (0:ℝ)..A, max (A - s) 0) = ∫ s in (0:ℝ)..A, (A - s) := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le hA] at hx
    simp only; exact max_eq_left (by linarith [hx.2])
  have e4 : (∫ s in (0:ℝ)..A, (A - s)) = A ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp; ring
  rw [e1, e2, e3, e4] at h1; linarith

theorem shareP_le {μ f : ℝ → ℝ} (hμ : Col μ) (hf : Col f) {m ts t₀ ξs η : ℝ}
    (ht : ts = m - t₀) (ht0 : 0 ≤ t₀) (h34 : 3 / 4 ≤ ts) (hξ : 0 ≤ ξs) (hη : 0 < η) :
    shareP μ f m ξs
      ≤ (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μ (m - s)) * (s - AxaySO.winRedN f ξs t₀ s))
        + t₀ / η * (∫ x in (3 / 4 : ℝ)..ts, (1 - μ x) * (ts - x))
        + t₀ / η * ((t₀ + η) ^ 2 / 2) := by
  have hD : (0:ℝ) ≤ m - 3 / 4 := by linarith
  have hν : Col (fun x => 1 - μ x) :=
    ⟨measurable_const.sub hμ.meas, fun x => by linarith [hμ.le_one x],
      fun x => by linarith [hμ.nonneg x]⟩
  have hνw : Col (fun s => 1 - μ (m - s)) :=
    ⟨hν.meas.comp (measurable_const.sub measurable_id), fun s => hν.nonneg _, fun s => hν.le_one _⟩
  have cQξ : Continuous fun s : ℝ => Q f (min s ξs) :=
    (continuous_Q hf).comp (continuous_id.min continuous_const)
  have cQt : Continuous fun s : ℝ => Q f (min s t₀) :=
    (continuous_Q hf).comp (continuous_id.min continuous_const)
  have cG : Continuous fun s : ℝ => AxaySO.winRedN f ξs t₀ s := by
    unfold AxaySO.winRedN
    exact (continuous_id.min continuous_const).add ((cQξ.sub cQt).max continuous_const)
  have ii : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun s => (1 - μ (m - s)) * g s) volume 0 (m - 3 / 4) :=
    fun g hg => (ii_col hνw _ _).mul_continuousOn hg.continuousOn
  -- pointwise
  have hpt : ∀ s ∈ Icc (0:ℝ) (m - 3 / 4),
      (1 - μ (m - s)) * (s - Q f (min s ξs))
        ≤ (1 - μ (m - s)) * (s - AxaySO.winRedN f ξs t₀ s)
          + t₀ / η * ((1 - μ (m - s)) * max (s - t₀) 0)
          + t₀ / η * max (t₀ + η - s) 0 := by
    intro s hs
    have hg := wrn_gap hf (t₀ := t₀) hs.1 hξ ht0
    have hm := min_split_t (s := s) hη ht0
    have hn0 : 0 ≤ 1 - μ (m - s) := hνw.nonneg s
    have hn1 : 1 - μ (m - s) ≤ 1 := hνw.le_one s
    have hc : 0 ≤ t₀ / η := div_nonneg ht0 hη.le
    have hp : 0 ≤ max (t₀ + η - s) 0 := le_max_right _ _
    have k1 : (1 - μ (m - s)) * (AxaySO.winRedN f ξs t₀ s - Q f (min s ξs))
        ≤ (1 - μ (m - s)) * min s t₀ := mul_le_mul_of_nonneg_left hg hn0
    have k2 : (1 - μ (m - s)) * min s t₀
        ≤ (1 - μ (m - s)) * (t₀ / η * max (s - t₀) 0 + t₀ / η * max (t₀ + η - s) 0) :=
      mul_le_mul_of_nonneg_left hm hn0
    have k3 : (1 - μ (m - s)) * (t₀ / η * max (t₀ + η - s) 0) ≤ t₀ / η * max (t₀ + η - s) 0 := by
      have := mul_nonneg hc hp
      nlinarith
    nlinarith
  have cP : Continuous fun s : ℝ => max (s - t₀) 0 := by fun_prop
  have cP2 : Continuous fun s : ℝ => max (t₀ + η - s) 0 := by fun_prop
  have iL : IntervalIntegrable (fun s => (1 - μ (m - s)) * (s - Q f (min s ξs))) volume 0 (m - 3 / 4) :=
    ii _ (continuous_id.sub cQξ)
  have iA : IntervalIntegrable (fun s => (1 - μ (m - s)) * (s - AxaySO.winRedN f ξs t₀ s))
      volume 0 (m - 3 / 4) := ii _ (continuous_id.sub cG)
  have iB : IntervalIntegrable (fun s => (1 - μ (m - s)) * max (s - t₀) 0) volume 0 (m - 3 / 4) :=
    ii _ cP
  have iC : IntervalIntegrable (fun s => max (t₀ + η - s) 0) volume 0 (m - 3 / 4) :=
    cP2.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hD iL
    ((iA.add (iB.const_mul (t₀ / η))).add (iC.const_mul (t₀ / η))) hpt
  rw [intervalIntegral.integral_add (iA.add (iB.const_mul (t₀ / η))) (iC.const_mul (t₀ / η)),
    intervalIntegral.integral_add iA (iB.const_mul (t₀ / η)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  -- the window part
  have hW := AxaySO.win_link (ν := fun x => 1 - μ x) (G := fun s => min s t₀) hν ht ht0 h34
    (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) / 2 ≤ 1)
    (ii _ (continuous_id.min continuous_const)) (fun s _ => le_rfl)
  have eW : (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μ (m - s)) * (s - min s t₀))
      = ∫ s in (0:ℝ)..(m - 3 / 4), (1 - μ (m - s)) * max (s - t₀) 0 := by
    apply intervalIntegral.integral_congr; intro s _
    simp only
    congr 1
    rcases le_total s t₀ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  rw [eW] at hW
  have hP := int_pos_part (A := t₀ + η) (by linarith) hD
  have hc : 0 ≤ t₀ / η := div_nonneg ht0 hη.le
  have h1 := mul_le_mul_of_nonneg_left (show (∫ s in (0:ℝ)..(m - 3 / 4),
      (1 - μ (m - s)) * max (s - t₀) 0) ≤ ∫ x in (3 / 4 : ℝ)..ts, (1 - μ x) * (ts - x) by
      linarith) hc
  have h2 := mul_le_mul_of_nonneg_left hP hc
  unfold shareP
  linarith

theorem ramp_win_ts {κ : Type*} (S : Finset κ) (μp fm : κ → ℝ → ℝ) (hμ : ∀ j ∈ S, Col (μp j))
    (hf : ∀ j ∈ S, Col (fm j)) (ξs : κ → ℝ) {m ts t₀ a k η : ℝ}
    (ht : ts = m - t₀) (ht0 : 0 ≤ t₀) (h34 : 3 / 4 ≤ ts) (ha : 0 < a) (hk : 0 ≤ k)
    (hξ : ∀ j ∈ S, 0 ≤ ξs j) (hη : 0 < η) (hka : 32 * k ≤ a) :
    64 * k / a ^ 2 * (∑ j ∈ S, shareP (μp j) (fm j) m (ξs j))
      + ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a
      ≤ (2 / a + 64 * k / a ^ 2 * (t₀ / η))
          * ∑ j ∈ S, (∫ x in (3 / 4 : ℝ)..ts, (1 - μp j x) * (ts - x))
        + ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s t₀)) / a
        + (S.card : ℝ) * (64 * k / a ^ 2 * (t₀ / η * ((t₀ + η) ^ 2 / 2))) := by
  have hc : 64 * k / a ^ 2 ≤ 2 / a := by
    rw [div_le_div_iff₀ (by positivity) ha]; nlinarith
  have hc0 : 0 ≤ 64 * k / a ^ 2 := by positivity
  have each : ∀ j ∈ S, 64 * k / a ^ 2 * shareP (μp j) (fm j) m (ξs j)
      + 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a
      ≤ (2 / a + 64 * k / a ^ 2 * (t₀ / η)) * (∫ x in (3 / 4 : ℝ)..ts, (1 - μp j x) * (ts - x))
        + 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s t₀)) / a
        + 64 * k / a ^ 2 * (t₀ / η * ((t₀ + η) ^ 2 / 2)) := by
    intro j hj
    have hν : Col (fun x => 1 - μp j x) :=
      ⟨measurable_const.sub (hμ j hj).meas, fun x => by linarith [(hμ j hj).le_one x],
        fun x => by linarith [(hμ j hj).nonneg x]⟩
    have hS := shareP_le (hμ j hj) (hf j hj) ht ht0 h34 (hξ j hj) hη
    have hL := AxaySO.win_link_net (ξs := ξs j) hν (hf j hj) ht ht0 h34 ha le_rfl
    have hN0 : 0 ≤ ∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * (s - AxaySO.winRedN (fm j) (ξs j) t₀ s) := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro s _
      apply mul_nonneg (by linarith [(hμ j hj).le_one (m - s)])
      have := AxaySO.winRedN_le (hf j hj) (ξs := ξs j) (t₀ := t₀) (s := s)
      linarith
    have k1 := mul_le_mul_of_nonneg_left hS hc0
    have k2 := mul_le_mul_of_nonneg_right hc hN0
    have e : 2 / a * (∫ x in (3 / 4 : ℝ)..ts, (1 - μp j x) * (ts - x))
        + 64 * k / a ^ 2 * (t₀ / η * (∫ x in (3 / 4 : ℝ)..ts, (1 - μp j x) * (ts - x)))
        = (2 / a + 64 * k / a ^ 2 * (t₀ / η)) * (∫ x in (3 / 4 : ℝ)..ts, (1 - μp j x) * (ts - x)) := by
      ring
    have e2 : 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * (s - AxaySO.winRedN (fm j) (ξs j) t₀ s)) / a
        = 2 / a * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * (s - AxaySO.winRedN (fm j) (ξs j) t₀ s)) := by ring
    rw [e2] at hL
    nlinarith
  have := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  exact this

end AxayCO
