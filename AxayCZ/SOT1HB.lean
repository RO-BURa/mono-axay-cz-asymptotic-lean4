/-
  AxayCZ.SOT1HB — the high-blue gain of `T1_pairs` against the ledger's `highBlue`.

  `T1_pairs` gains `∫_γ^m min(Yhb, (2γ − ω)/12)` with `Yhb = 2Σ hb ∗ b₋` (exact). The ledger
  reads `2(1 − 1/a)·highBlue(ω) = 2Σ Q hb(ω)` (`QhbC_eq`). The difference is the high blue of
  `+` against the red of `−` near 0: `hb ∗ r₋ (ω) ≤ Q₋(ω − ¾)` (`RRx_hb_le`). So
    `∫_γ^m min(Yhb, D/12) ≥ ∫_γ^m min(2(1 − 1/a)highBlue, D/12) − 2Σ ∫_γ^m Q₋((ω − ¾)₊)`
  (`HB_gain_conc`).
-/
import AxayCZ.SOT1Pairs
import AxayCZ.SOHbLink
import AxayCZ.SOT2Win

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {a : ℝ} {μ q f : ℝ → ℝ}

lemma Q_scale_compl (hq : Col q) (s t : ℝ) :
    Q (fun y => s * (1 - q y)) t = s * (t - Q q t) := by
  have e : Q (fun y => s * (1 - q y)) t = s * Q (fun y => 1 - q y) t := by
    unfold Q; exact intervalIntegral.integral_const_mul s _
  rw [e, AxaySO.Q_compl hq t]

/-- `Q hb` is `(1 − 1/a)` times the blue of `q` on `[¾, ω]` -/
lemma Q_hbF (ha : 1 ≤ a) (hq : Col q) {m ω : ℝ} (hω0 : 0 ≤ ω) (hωm : ω ≤ m) :
    Q (hbF a q m) ω
      = (1 - 1 / a) * ((max ω (3 / 4) - 3 / 4) - (Q q (max ω (3 / 4)) - Q q (3 / 4))) := by
  have ha0 : 0 < a := by linarith
  have hs0 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
  have hs1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                 linarith
  have hh := col_scale_c hs0 hs1 hq
  rcases le_total ω (3 / 4) with h | h
  · rw [max_eq_right h]
    have hz : Q (hbF a q m) ω = 0 := by
      unfold Q
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
      · simp
      intro x hx
      rw [uIcc_of_le hω0] at hx
      simp only [hbF, winF]; rw [if_neg (by intro h'; linarith [h'.1, hx.2])]
    rw [hz]; ring
  · rw [max_eq_left h]
    have hm34 : (3 / 4 : ℝ) ≤ m := h.trans hωm
    unfold hbF
    rw [AxaySO.winF_eq_sub hm34]
    have e : Q (fun ξ => cutF m (fun y => (1 - 1 / a) * (1 - q y)) ξ
          - cutF (3 / 4) (fun y => (1 - 1 / a) * (1 - q y)) ξ) ω
        = Q (cutF m (fun y => (1 - 1 / a) * (1 - q y))) ω
          - Q (cutF (3 / 4) (fun y => (1 - 1 / a) * (1 - q y))) ω := by
      unfold Q
      exact intervalIntegral.integral_sub (ii_col (hh.cutF m) 0 ω) (ii_col (hh.cutF _) 0 ω)
    rw [e, Q_cutF_le (by linarith) hω0 hωm, Q_cutF_ge hh (by norm_num) h,
      Q_scale_compl hq, Q_scale_compl hq]
    ring

/-- the high blue of `+` meets the red of `−` only below `ω − ¾` -/
lemma RRx_hb_le (ha : 1 ≤ a) (hq : Col q) (hf : Col f) {m ω : ℝ} (hω : 3 / 4 ≤ ω) :
    RRx (hbF a q m) f ω ≤ Q f (ω - 3 / 4) := by
  have ha0 : 0 < a := by linarith
  have hs0 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
  have hH := col_hbF ha hq m
  have hω0 : 0 ≤ ω := by linarith
  have hσ : 0 ≤ ω - 3 / 4 := by linarith
  rw [RRx_comm]
  have e : RRx f (hbF a q m) ω = RRx (cutF (ω - 3 / 4) f) (hbF a q m) ω := by
    unfold RRx
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hω0] at hx
    simp only [cutF]
    by_cases hx' : x ≤ ω - 3 / 4
    · rw [if_pos hx']
    · rw [if_neg hx']
      have : hbF a q m (ω - x) = 0 := by
        simp only [hbF, winF]; rw [if_neg (by intro h'; linarith [h'.1])]
      rw [this]; ring
  rw [e]
  have := RRx_le_Q (hf.cutF (ω - 3 / 4)) hH hω0
  rw [Q_cutF_ge hf hσ (by linarith)] at this
  exact this

variable {κ : Type*} (S : Finset κ) (μp qp fm : κ → ℝ → ℝ)

lemma QhbC_eq (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) {m ω : ℝ} (hω0 : 0 ≤ ω) (hωm : ω ≤ m) :
    2 * ∑ j ∈ S, Q (hbF a (qp j) m) ω = 2 * (1 - 1 / a) * highBlue S qp ω := by
  unfold highBlue
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Q_hbF ha (hq j hj) hω0 hωm]; ring

/-- pointwise: `Yhb ≥ 2(1 − 1/a)highBlue − 2ΣQ₋((ω − ¾)₊)` on `[0, m]` -/
lemma YhbC_ge (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {m ω : ℝ} (hω0 : 0 ≤ ω) (hωm : ω ≤ m) :
    2 * (1 - 1 / a) * highBlue S qp ω - 2 * ∑ j ∈ S, Q (fm j) (max (ω - 3 / 4) 0)
      ≤ YhbC S a qp fm m ω := by
  rw [← QhbC_eq S qp ha hq hω0 hωm]
  unfold YhbC
  have h : ∀ j ∈ S, Q (hbF a (qp j) m) ω - Q (fm j) (max (ω - 3 / 4) 0)
      ≤ RRx (hbF a (qp j) m) (fun x => 1 - fm j x) ω := by
    intro j hj
    have hH := col_hbF ha (hq j hj) m
    have e : RRx (hbF a (qp j) m) (fun x => 1 - fm j x) ω
        = Q (hbF a (qp j) m) ω - RRx (hbF a (qp j) m) (fm j) ω := by
      unfold RRx Q
      rw [← intervalIntegral.integral_sub (ii_col hH 0 ω) (ii_prod hH (hf j hj) ω 0 ω)]
      apply intervalIntegral.integral_congr; intro x _; simp only; ring
    rw [e]
    rcases le_total ω (3 / 4) with h34 | h34
    · rw [max_eq_right (by linarith)]
      have hQ0 : Q (fm j) 0 = 0 := by unfold Q; simp
      have := RRx_le_Q hH (hf j hj) hω0
      have hz : Q (hbF a (qp j) m) ω = 0 := by
        rw [Q_hbF ha (hq j hj) hω0 hωm, max_eq_right h34]; ring
      rw [hQ0]
      have := RRx_nonneg hH (hf j hj) hω0
      linarith
    · rw [max_eq_left (by linarith)]
      have := RRx_hb_le (m := m) ha (hq j hj) (hf j hj) h34
      linarith
  have := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib] at this
  linarith

/-- **the high-blue gain in the ledger's units**, integrated over `[γ, m]` -/
theorem HB_gain_conc (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {γ m : ℝ} (hγ0 : 0 ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ) :
    (∫ ω in γ..m, min (2 * (1 - 1 / a) * highBlue S qp ω) ((2 * γ - ω) / 12))
        - 2 * ∑ j ∈ S, ∫ ω in γ..m, Q (fm j) (max (ω - 3 / 4) 0)
      ≤ ∫ ω in γ..m, min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12) := by
  have iM : IntervalIntegrable (fun ω => min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)) volume γ m :=
    ii_of_bound_on ((meas_YhbC S qp fm ha hq hf m).min
      (by fun_prop : Measurable fun ω : ℝ => (2 * γ - ω) / 12)) hγm (C := 2 * (S.card * m))
      (fun ω hω => by
        show |min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)| ≤ _
        have hω0 : 0 ≤ ω := le_trans hγ0 hω.1
        have h0 := YhbC_nonneg S qp fm (m := m) ha hq hf hω0
        have h1 := YhbC_le S qp fm (m := m) ha hq hf hω0
        have hD : 0 ≤ (2 * γ - ω) / 12 := by linarith [hω.2]
        rw [abs_of_nonneg (le_min h0 hD)]
        have : (S.card : ℝ) * ω ≤ S.card * m :=
          mul_le_mul_of_nonneg_left hω.2 (Nat.cast_nonneg _)
        linarith [min_le_left (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)])
  have cHB : Continuous (highBlue S qp) := by
    unfold highBlue
    refine continuous_finsetSum _ (fun j hj => ?_)
    have hmx : Continuous (fun ω : ℝ => max ω (3 / 4)) := continuous_id.max continuous_const
    exact ((hmx.sub continuous_const).sub (((continuous_Q (hq j hj)).comp hmx).sub continuous_const))
  have cH : Continuous (fun ω => min (2 * (1 - 1 / a) * highBlue S qp ω) ((2 * γ - ω) / 12)) :=
    (continuous_const.mul cHB).min ((continuous_const.sub continuous_id).div_const 12)
  · have cQ : ∀ j ∈ S, Continuous (fun ω => Q (fm j) (max (ω - 3 / 4) 0)) := fun j hj =>
      (continuous_Q (hf j hj)).comp ((continuous_id.sub continuous_const).max continuous_const)
    have iQ : ∀ j ∈ S, IntervalIntegrable (fun ω => Q (fm j) (max (ω - 3 / 4) 0)) volume γ m :=
      fun j hj => (cQ j hj).intervalIntegrable _ _
    have iS : IntervalIntegrable (fun ω => 2 * ∑ j ∈ S, Q (fm j) (max (ω - 3 / 4) 0)) volume γ m :=
      (continuous_const.mul (continuous_finsetSum _ cQ)).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on (μ := volume) hγm
      ((cH.intervalIntegrable γ m).sub iS) iM (fun ω hω => by
        have hω0 : 0 ≤ ω := le_trans hγ0 hω.1
        have hY := YhbC_ge S qp fm ha hq hf hω0 hω.2
        show min (2 * (1 - 1 / a) * highBlue S qp ω) ((2 * γ - ω) / 12)
            - 2 * ∑ j ∈ S, Q (fm j) (max (ω - 3 / 4) 0) ≤ _
        have hQ0 : 0 ≤ 2 * ∑ j ∈ S, Q (fm j) (max (ω - 3 / 4) 0) :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj =>
            Q_nonneg (hf j hj) (le_max_right _ _)))
        rcases le_total (YhbC S a qp fm m ω) ((2 * γ - ω) / 12) with h1 | h1
        · rw [min_eq_left h1]
          have := min_le_left (2 * (1 - 1 / a) * highBlue S qp ω) ((2 * γ - ω) / 12)
          linarith
        · rw [min_eq_right h1]
          have := min_le_right (2 * (1 - 1 / a) * highBlue S qp ω) ((2 * γ - ω) / 12)
          linarith)
    rw [intervalIntegral.integral_sub (cH.intervalIntegrable γ m) iS,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum iQ] at h
    exact h

end AxayCO
