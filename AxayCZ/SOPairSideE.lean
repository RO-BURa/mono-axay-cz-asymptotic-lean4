/-
  AxayCZ.SOPairSideE — the pair side of the even-`c` count (`c = 2h`), threshold side `γ ≥ 1/2`.

  The pieces, on the actual object (pairs `j ∈ [1, h)`, oriented by `σ`):
  * `T1_evenA`: `T₁ = ∫₀¹ min((RS − BS)₊, BP)` with `RS − BS = 2P`, `P = (Pf r_c + Pf r_h)/2`, splits
    into the window part (for `T1_tsR`) and the high-blue part on `[1 − t₀, 1]` (for (★)).
  * `T2_evenB`: `T₂ + T₂'` gives the joint min on `[1, W]` (for (★)) and the plain `T₂` on `[W, 2]`
    (for the rest terms of `T1_tsR`).
  * `T3_evenC`: the pair `T₃` shares give twice the red multiples term and the diagonal with the
    multiples made red on `[0, 3/4]`.
-/
import AxayCZ.SOPairSideE1
import AxayCZ.SOPairStarE
import AxayCZ.SOT1Split

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **T₁, even c: the cap split on the actual object.** -/
theorem T1_evenA (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col σ : ℕ → Bool) {mm t₀ : ℝ} (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1) :
    (∫ ω in (0:ℝ)..1, min (max ((Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2) 0)
        (BPC (Finset.Ico 1 h) a (μpC a c m col σ) (qRs (qpC a c m col σ) mm) (fmC a c m col σ) ω))
      + (∫ ω in (1 - t₀)..1,
          min (max ((Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2) 0)
            (YhbC (Finset.Ico 1 h) a (qpC a c m col σ) (fmC a c m col σ) mm ω))
      ≤ ∫ ω in (0:ℝ)..1, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
  have hc : 1 ≤ c := by omega
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  set S := Finset.Ico 1 h with hS
  have hμ : ∀ j ∈ S, Col (μpC a c m col σ j) := fun j _ => col_muC a c _ _ col
  have hq : ∀ j ∈ S, Col (qpC a c m col σ j) := fun j hj =>
    col_qC hco (plC_memE hch σ hj).1 (plC_memE hch σ hj).2 hca ha2 _ col
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_memE hch σ hj).1 (mnC_memE hch σ hj).2 hca ha2 _ col
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 _ col
  set P : ℝ → ℝ := fun ω => (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
    with hPd
  have cP : Continuous P := ((continuous_Pf hrc).add (continuous_Pf hrh)).div_const 2
  have hcs := T1_cap_split S (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ha1 hμ hq hf
    cP.measurable mm
  -- the high-blue part on [1 − t₀, 1] is part of the one on [0, 1]
  have mY : Measurable (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm) := by
    unfold YhbC
    exact measurable_const.mul (Finset.measurable_sum _ (fun j hj =>
      measurable_RRx (col_hbF ha1 (hq j hj) mm) (hf j hj).compl))
  have hY0 : ∀ ω, 0 ≤ ω → 0 ≤ YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω :=
    fun ω hω => YhbC_nonneg S (qpC a c m col σ) (fmC a c m col σ) ha1 hq hf hω
  have hY1 : ∀ ω, 0 ≤ ω → ω ≤ 1 →
      YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω ≤ 2 * S.card := by
    intro ω h0 h1
    unfold YhbC
    have : ∑ j ∈ S, RRx (hbF a (qpC a c m col σ j) mm) (fun x => 1 - fmC a c m col σ j x) ω
        ≤ ∑ j ∈ S, (1:ℝ) := Finset.sum_le_sum (fun j hj =>
          (RRx_le (col_hbF ha1 (hq j hj) mm) (hf j hj).compl h0).trans h1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have mM : Measurable fun ω => min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω) :=
    (cP.measurable.max measurable_const).min mY
  have iM : ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → IntervalIntegrable
      (fun ω => min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω)) volume p q := by
    intro p q hp hpq hq1
    refine ii_of_bound_on mM hpq (C := 2 * S.card) (fun ω hω => ?_)
    have h0 : 0 ≤ ω := hp.trans hω.1
    have hm0 := le_min (le_max_right (P ω) 0) (hY0 ω h0)
    rw [abs_of_nonneg hm0]
    exact (min_le_right _ _).trans (hY1 ω h0 (hω.2.trans hq1))
  have hsub : (∫ ω in (1 - t₀)..1,
        min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω))
      ≤ ∫ ω in (0:ℝ)..1,
        min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iM 0 (1 - t₀) le_rfl (by linarith)
      (by linarith)) (iM (1 - t₀) 1 (by linarith) (by linarith) le_rfl)]
    have : 0 ≤ ∫ ω in (0:ℝ)..(1 - t₀),
        min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω) :=
      intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
        le_min (le_max_right _ _) (hY0 ω hω.1))
    linarith
  have eR : (∫ ω in (0:ℝ)..1, min (max (2 * P ω) 0)
        (BPC S a (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ω))
      = ∫ ω in (0:ℝ)..1, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
    apply intervalIntegral.integral_congr
    intro ω _
    have e1 : (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
        - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) = 2 * P ω := by
      have h1 := RR_sub_BB hrc ω
      have h2 := RR_sub_BB hrh ω
      simp only [hPd]; unfold Pf; linarith
    simp only [e1, BPC_orientG S σ col ω]
  rw [eR] at hcs
  linarith
/-- **T₂ + T₂', even c, on the actual object.** -/
theorem T2_evenB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col σ : ℕ → Bool) {W : ℝ} (h1W : 1 ≤ W) (hW2 : W ≤ 2)
    (h2Λ : (2:ℝ) ≤ (a:ℝ) / c) :
    (∫ ω in (1:ℝ)..W, min (∑ j ∈ Finset.Ico 1 h,
          2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω)
        (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0
          + ∑ j ∈ Finset.Ico 1 h,
            2 * BBx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω))
      + (∫ ω in W..2, AxaySO.T2f (Finset.Ico 1 h) (fmC a c m col σ)
          (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j))
          (fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) ω)
      ≤ (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((∑ j ∈ Finset.Ico 1 h,
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
            - max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
              - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)) := by
  have hc : 1 ≤ c := by omega
  set S := Finset.Ico 1 h with hS
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 _ col
  have hr : ∀ j ∈ S, Col (rC a c j (c * m) col) := fun j hj => by
    simp only [hS, Finset.mem_Ico] at hj
    exact col_rC hco (by omega) (by omega) hca ha2 _ col
  have hr' : ∀ j ∈ S, Col (rC a c (c - j) (c * m) col) := fun j hj => by
    simp only [hS, Finset.mem_Ico] at hj
    exact col_rC hco (by omega) (by omega) hca ha2 _ col
  set Y : ℝ → ℝ := fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
      - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) with hYd
  set RP : ℝ → ℝ := fun ω => ∑ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    with hRPd
  set BP : ℝ → ℝ := fun ω => ∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    with hBPd
  have eY : Y = fun ω => -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) := by
    funext ω
    have h1 := RR_sub_BB hrc ω
    have h2 := RR_sub_BB hrh ω
    simp only [hYd]; unfold Pf; linarith
  have mY : Measurable Y := by
    rw [eY]; exact ((continuous_Pf hrc).add (continuous_Pf hrh)).neg.measurable
  have mRP : Measurable RP := Finset.measurable_sum _ (fun j hj =>
    (measurable_RRx (hr j hj) (hr' j hj)).const_mul 2)
  have mBP : Measurable BP := Finset.measurable_sum _ (fun j hj =>
    (measurable_RRx (hr j hj).compl (hr' j hj).compl).const_mul 2)
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hb : ∀ ω ∈ Icc (1:ℝ) Λ, 0 ≤ RP ω ∧ RP ω ≤ S.card * (2 * Λ)
      ∧ 0 ≤ BP ω ∧ BP ω ≤ S.card * (2 * Λ) := by
    intro ω hω
    have h0 : 0 ≤ ω := by linarith [hω.1]
    refine ⟨Finset.sum_nonneg (fun j hj => mul_nonneg (by norm_num)
        (RRx_nonneg (hr j hj) (hr' j hj) h0)), ?_,
      Finset.sum_nonneg (fun j hj => mul_nonneg (by norm_num)
        (RRx_nonneg (hr j hj).compl (hr' j hj).compl h0)), ?_⟩
    · have := Finset.sum_le_sum (fun j (hj : j ∈ S) =>
        (show 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω ≤ 2 * Λ by
          have := RRx_le (hr j hj) (hr' j hj) h0; linarith [hω.2]))
      rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
    · have := Finset.sum_le_sum (fun j (hj : j ∈ S) =>
        (show 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω ≤ 2 * Λ by
          have := RRx_le (hr j hj).compl (hr' j hj).compl h0; unfold BBx; linarith [hω.2]))
      rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
  have hsplit := T2_split_int mY mRP mBP h1W hW2 h2Λ hb
  have eRP : ∀ ω, ∑ j ∈ S, 2 * RRx (fmC a c m col σ j)
      (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω = RP ω := fun ω =>
    Finset.sum_congr rfl (fun j _ => by rw [RRx_orient (c * m) col σ j ω]; rfl)
  have eBP : ∀ ω, ∑ j ∈ S, 2 * BBx (fmC a c m col σ j)
      (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω = BP ω := fun ω =>
    Finset.sum_congr rfl (fun j _ => by rw [BBx_orient (c * m) col σ j ω, BBx_comm]; rfl)
  have e1 : (∫ ω in (1:ℝ)..W, min (∑ j ∈ S,
          2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω)
        (max (Y ω) 0 + ∑ j ∈ S,
            2 * BBx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω))
      = ∫ ω in (1:ℝ)..W, min (RP ω) (max (Y ω) 0 + BP ω) :=
    intervalIntegral.integral_congr (fun ω _ => by simp only [eRP, eBP])
  have e2 : (∫ ω in W..2, AxaySO.T2f S (fmC a c m col σ)
          (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j)) Y ω)
      = ∫ ω in W..2, min (max (Y ω) 0) (RP ω) :=
    intervalIntegral.integral_congr (fun ω _ => by
      unfold AxaySO.T2f; rw [Finset.mul_sum, eRP])
  rw [e1, e2]
  exact hsplit

/-- **T₃ pair shares, even c, from below.** -/
theorem T3_evenC (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col σ : ℕ → Bool) {mm : ℝ} (hmm0 : 0 ≤ mm) (hmm1 : mm ≤ 1) :
    2 * (∑ j ∈ Finset.Ico 1 h, (c:ℝ) / (a:ℝ) ^ 2 * ∫ x in (0:ℝ)..mm, x * μpC a c m col σ j x)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * EpCE a c h (c * m) col σ (1 / ((a:ℝ) / c))
        + ∑ j ∈ Finset.Ico 1 h, 2 / (c:ℝ) * (∫ ω in (0:ℝ)..(1 / ((a:ℝ) / c)),
            muR (μpC a c m col σ j) ((a:ℝ) / c * ω) * Q (fmC a c m col σ j) ω)
        - ∑ j ∈ Finset.Ico 1 h, 2 / (c:ℝ) * ((1 / ((a:ℝ) / c)) ^ 2
            * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4))
      ≤ ∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (RRall a c (c * m) col ω - BBall a c (c * m) col ω) 0
            + ((2 - muC a c j (c * m) col ((a:ℝ) / c * ω)
                - muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (-(RRall a c (c * m) col ω - BBall a c (c * m) col ω)) 0) := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have ha0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hΛ0 : (0:ℝ) < (a:ℝ) / c := by positivity
  set S := Finset.Ico 1 h with hS
  have hμ : ∀ j ∈ S, Col (μpC a c m col σ j) := fun j _ => col_muC a c _ _ col
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_memE hch σ hj).1 (mnC_memE hch σ hj).2 hca ha2 _ col
  have h1 := pair_T3_red_concE2 (m := m) hco hch hh hca ha2 col σ
  have h2 := pair_T3_diagE (m := m) hco hch hh hca ha2 col σ
  have h3 := ccP_geE (m := m) hch hh ha0 col σ hmm0 hmm1
  dsimp only at h1 h2
  have h4 : ∑ j ∈ S, 2 / (c:ℝ) * (∫ ω in (0:ℝ)..(1 / ((a:ℝ) / c)),
        muR (μpC a c m col σ j) ((a:ℝ) / c * ω) * Q (fmC a c m col σ j) ω)
      ≤ ∑ j ∈ S, 2 / (c:ℝ) * (∫ ω in (0:ℝ)..(1 / ((a:ℝ) / c)),
          muC a c (plC c σ j) (c * m) col ((a:ℝ) / c * ω) * Q (rC a c (mnC c σ j) (c * m) col) ω)
        + ∑ j ∈ S, 2 / (c:ℝ) * ((1 / ((a:ℝ) / c)) ^ 2
            * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j hj
    have := muR_cost (hμ j hj) (hf j hj) hΛ0
    have hc2 : (0:ℝ) ≤ 2 / c := by positivity
    have := mul_le_mul_of_nonneg_left this hc2
    simp only [μpC, fmC] at this ⊢
    linarith
  rw [← hS] at h1 h2 h3
  linarith

set_option maxHeartbeats 1000000 in
/-- **(★) on the actual even object** (`mm = 1`). -/
theorem star_evenD (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh2 : 2 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ε₁ : ℝ}
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8) {E P : ℝ → ℝ} (hEm : Measurable E) (hPm : Measurable P)
    (iE : IntervalIntegrable E volume (1 - (c:ℝ) / (a + c)) 1)
    (hE0 : ∀ ω ∈ Icc (1 - (c:ℝ) / (a + c)) 1, 0 ≤ E ω)
    (hPE : ∀ ω ∈ Icc (1 - (c:ℝ) / (a + c)) 1, 1 - ω - E ω ≤ P ω)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - ε₁) ≤ (BB (rC a c c (c * m) col) (1 + t)
        + BB (rC a c h (c * m) col) (1 + t))
        - (RR (rC a c c (c * m) col) (1 + t) + RR (rC a c h (c * m) col) (1 + t))) :
    ∑ j ∈ Finset.Ico 1 h, 2 * (∫ s in (0:ℝ)..(1 - 3 / 4),
        (1 - μpC a c m col σ j (1 - s)) * Q (fmC a c m col σ j) (min s ((c:ℝ) / (a + c)))) / a
      ≤ (∑ j ∈ Finset.Ico 1 h, 2 / (c:ℝ) * (∫ ω in (0:ℝ)..(1 / ((a:ℝ) / c)),
            muR (μpC a c m col σ j) ((a:ℝ) / c * ω) * Q (fmC a c m col σ j) ω))
        + (∫ ω in (1 - (c:ℝ) / (a + c))..1, min (max (P ω) 0)
            (YhbC (Finset.Ico 1 h) a (qpC a c m col σ) (fmC a c m col σ) 1 ω))
        + (∫ ω in (1 - (c:ℝ) / (a + c))..1, E ω)
        + ∫ ω in (1:ℝ)..(1 + (ε₁ + (c:ℝ) / (a + c))), min (∑ j ∈ Finset.Ico 1 h,
              2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω)
            (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
                - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0
              + ∑ j ∈ Finset.Ico 1 h,
                2 * BBx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω) := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hc4 : (4:ℝ) ≤ c := by
    have : 4 ≤ c := by omega
    exact_mod_cast this
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hac : (0:ℝ) < a + c := by linarith
  set S := Finset.Ico 1 h with hS
  set t₀ : ℝ := (c:ℝ) / (a + c) with ht₀
  have ht0p : 0 < t₀ := by positivity
  have ht0s : t₀ ≤ 1 / 200 := by
    rw [ht₀, div_le_iff₀ hac]; linarith
  have hμ : ∀ j ∈ S, Col (μpC a c m col σ j) := fun j _ => col_muC a c _ _ col
  have hq : ∀ j ∈ S, Col (qpC a c m col σ j) := fun j hj =>
    col_qC hco (plC_memE hch σ hj).1 (plC_memE hch σ hj).2 hca ha2 _ col
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_memE hch σ hj).1 (mnC_memE hch σ hj).2 hca ha2 _ col
  have hp : ∀ j ∈ S, Col (rd a (μpC a c m col σ j) (qpC a c m col σ j)) := fun j hj =>
    Col.rd ha1 (hμ j hj) (hq j hj)
  have hhb : ∀ j ∈ S, Col (hbF a (qpC a c m col σ j) 1) := fun j hj => col_hbF ha1 (hq j hj) 1
  have hR : ∀ j ∈ S, Col (muR (μpC a c m col σ j)) := fun j hj => col_muR (hμ j hj)
  have hν : ∀ j ∈ S, Col (fun x => 1 - μpC a c m col σ j x) := fun j hj => (hμ j hj).compl
  set n : ℝ := (h:ℝ) - 1 with hn
  have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hcard : (S.card : ℝ) ≤ n := by
    simp only [hS, Nat.card_Ico]
    rw [Nat.cast_sub (by omega : 1 ≤ h)]; simp [hn]
  have hn0 : 0 < n := by
    have : (2:ℝ) ≤ h := by exact_mod_cast hh2
    rw [hn]; linarith
  set Y : ℝ → ℝ := fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
      - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) with hYd
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 _ col
  have mY : Measurable Y := by
    have e : Y = fun ω => -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) := by
      funext ω
      have h1 := RR_sub_BB hrc ω
      have h2 := RR_sub_BB hrh ω
      simp only [hYd]; unfold Pf; linarith
    rw [e]; exact ((continuous_Pf hrc).add (continuous_Pf hrh)).neg.measurable
  set s₀ : ℝ := ε₁ / t₀ with hs₀
  have hs0 : 0 ≤ s₀ := by positivity
  have hts₀ : t₀ * s₀ = ε₁ := by rw [hs₀]; field_simp
  have hX : ∀ σ' ∈ Icc 1 (s₀ + 2), 2 * t₀ * (σ' - 1 - s₀) ≤ Y (1 + t₀ * (σ' - 1)) := by
    intro σ' hσ'
    have ht : t₀ * (σ' - 1) ∈ Icc (0:ℝ) (1 / 6) := by
      constructor
      · have : 0 ≤ σ' - 1 := by linarith [hσ'.1]
        positivity
      · have : t₀ * (σ' - 1) ≤ t₀ * (s₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hσ'.2]) ht0p.le
        have e : t₀ * (s₀ + 1) = ε₁ + t₀ := by rw [mul_add, hts₀]; ring
        linarith
    have := hXr _ ht
    have e : 2 * t₀ * (σ' - 1 - s₀) = 2 * (t₀ * (σ' - 1) - ε₁) := by rw [← hts₀]; ring
    rw [e]; exact this
  have hst := pairs_star_real S (r := fmC a c m col σ)
    (p := fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j)) (q := qpC a c m col σ)
    (hb := fun j => hbF a (qpC a c m col σ j) 1) (μ := fun j => muR (μpC a c m col σ j))
    (ν := fun j x => 1 - μpC a c m col σ j x) hf hp hq hhb hR hν
    (a := (a:ℝ)) (c := (c:ℝ)) (t₀ := t₀) (mm := 1) (Λ := (a:ℝ) / c) (T := 1 / ((a:ℝ) / c))
    (s₀ := s₀) (n := n) (by linarith) hc4 rfl (by rw [ht₀, mul_one]) one_pos le_rfl
    (by linarith) (by rw [mul_one, div_le_div_iff_of_pos_right (by positivity)]; norm_num)
    (fun j _ x hx => muR_one (by linarith [hx.2]))
    (fun j hj y => by
      unfold rd
      have := (hμ j hj).nonneg y
      have : (0:ℝ) ≤ μpC a c m col σ j y / a := by positivity
      linarith)
    (fun j hj y => by
      unfold rd
      have := (hμ j hj).le_one y
      have : μpC a c m col σ j y / a ≤ 1 / a := div_le_div_of_nonneg_right this ha0.le
      linarith)
    (fun j hj y hy => by
      unfold hbF winF
      have h1 : 3 / 4 < y := by linarith [hy.1]
      simp [h1, hy.2])
    hs0 hn0 (by rw [hn, hcR]; linarith) hcard mY hPm hEm iE hE0 hX hPE
  have eT : 1 + t₀ * (s₀ + 1) = 1 + (ε₁ + t₀) := by rw [mul_add, hts₀]; ring
  rw [eT] at hst
  have eL : ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(1 - 3 / 4),
        (1 - μpC a c m col σ j (1 - s)) * Q (fmC a c m col σ j) (min s t₀)) / a
      = ∑ j ∈ S, 2 / (a:ℝ) * (∫ s in (0:ℝ)..(1 - 3 / 4),
        (1 - μpC a c m col σ j (1 - s)) * Q (fmC a c m col σ j) (min s t₀)) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [eL]
  exact hst

set_option maxHeartbeats 4000000 in
/-- **the pair side, even c, threshold side `γ ≥ 1/2` (`m = 1`).** With
  `t₀ = c/(a + c)`, `η = 32(h − 1)t₀/c`, `P = (Pf r_c + Pf r_h)/2`:
    `(h − 1)·c/(a(a + c)) − (4/3)∫_γ^1 ρ − 2∫_{1−t₀}^1 ρ − (self blue below 1/Λ, both classes)
       − (h − 1)(2c/a²)(t₀ + η)²/2 + (1/100)Σβ ≤ T₁ + T₂ + T₂' + (pair shares of T₃)`. -/
theorem pair_side_even_ge (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hh2 : 2 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ρ : ℝ → ℝ}
    {γ x₁ ε₁ : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ) (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (iρ : IntervalIntegrable ρ volume γ 1)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) 1 ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hP : ∀ ω ∈ Icc γ 1, (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
        = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ 1, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ 1, ρ ω ≤ 2 * γ - ω)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6),
        2 * (t - ε₁) ≤ -(Pf (rC a c c (c * m) col) (1 + t) + Pf (rC a c h (c * m) col) (1 + t))) :
    ((c:ℝ) - 2) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (a + c)))
        - (4 / 3) * (∫ ω in γ..1, ρ ω)
        - 2 * (∫ ω in (1 - (c:ℝ) / (a + c))..1, ρ ω)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) / (a + c)) / c) ^ 2 / 2))
        + 1 / 100 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
            + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4))
      ≤ (∫ ω in (0:ℝ)..1, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((∑ j ∈ Finset.Ico 1 h,
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
            - max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
              - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (RRall a c (c * m) col ω - BBall a c (c * m) col ω) 0
            + ((2 - muC a c j (c * m) col ((a:ℝ) / c * ω)
                - muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (-(RRall a c (c * m) col ω - BBall a c (c * m) col ω)) 0)) := by
  -- constants
  have hh : 1 ≤ h := by omega
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hac : (0:ℝ) < a + c := by linarith
  have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh1 : (2:ℝ) ≤ h := by exact_mod_cast hh2
  set S := Finset.Ico 1 h with hS
  have hcardR : (S.card : ℝ) = (h:ℝ) - 1 := by
    simp only [hS, Nat.card_Ico]; rw [Nat.cast_sub hh]; simp
  have hμ : ∀ j ∈ S, Col (μpC a c m col σ j) := fun j _ => col_muC a c _ _ col
  have hq : ∀ j ∈ S, Col (qpC a c m col σ j) := fun j hj =>
    col_qC hco (plC_memE hch σ hj).1 (plC_memE hch σ hj).2 hca ha2 _ col
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_memE hch σ hj).1 (mnC_memE hch σ hj).2 hca ha2 _ col
  have hfp : ∀ j ∈ S, Col (rd a (μpC a c m col σ j) (qpC a c m col σ j)) := fun j hj =>
    Col.rd ha1 (hμ j hj) (hq j hj)
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 _ col
  set P : ℝ → ℝ := fun ω => (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
    with hPd
  have cP : Continuous P := ((continuous_Pf hrc).add (continuous_Pf hrh)).div_const 2
  -- the window
  set t₀ : ℝ := (c:ℝ) / (a + c) with ht₀
  set ts : ℝ := (a:ℝ) * 1 / (a + c) with hts
  set k : ℝ := (h:ℝ) - 1 with hk
  set η : ℝ := 32 * k * t₀ / c with hη
  have htse : ts = 1 - t₀ := by rw [hts, ht₀]; field_simp; ring
  have ht0p : 0 < t₀ := by positivity
  have ht0s : t₀ ≤ 1 / 200 := by rw [ht₀, div_le_iff₀ hac]; linarith
  have hk0 : 0 < k := by rw [hk]; linarith
  have hηp : 0 < η := by positivity
  have hka : 32 * k ≤ a := by rw [hk]; nlinarith
  have hcoef : 64 * k / (a:ℝ) ^ 2 * (t₀ / η) = 2 * (c:ℝ) / (a:ℝ) ^ 2 := by
    rw [hη]; field_simp; ring
  -- β
  set β : ℕ → ℝ := fun j => 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) with hβ
  have hw1 : 0 ≤ 1 - 1 / (a:ℝ) := one_sub_inv_nonneg ha1
  have hβ0 : ∀ j ∈ S, 0 ≤ β j := fun j hj => by
    simp only [hβ]
    have := Q_nonneg (hμ j hj).compl (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (hq j hj).compl (show (0:ℝ) ≤ 3 / 4 by norm_num)
    positivity
  have hSβ0 : 0 ≤ ∑ j ∈ S, β j := Finset.sum_nonneg hβ0
  have hYlo_eq : ∀ ω, 0 ≤ ω → YloC S a (μpC a c m col σ) (qpC a c m col σ) ω
      = 2 * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (min ω (3 / 4))
          + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (min ω (3 / 4))) := by
    intro ω hω; unfold YloC; congr 1
    apply Finset.sum_congr rfl; intro j hj
    exact Q_klF_eq ha1 (hμ j hj) (hq j hj) hω
  have hYhi0 : ∀ ω, 0 ≤ ω → ω ≤ 3 / 4 → YhiC S a (μpC a c m col σ) 1 ω = 0 := by
    intro ω h0 h1; unfold YhiC
    rw [Finset.sum_eq_zero (fun j _ => Q_khF_low h0 h1)]; simp
  set Yx : ℝ := 2 * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) x₁
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) x₁) with hYxd
  set ε : ℝ := 2 * ∑ j ∈ S, β j with hεd
  have hYx : ∀ ω ∈ Icc 0 x₁, YloC S a (μpC a c m col σ) (qpC a c m col σ) ω
      + YhiC S a (μpC a c m col σ) 1 ω ≤ Yx := by
    intro ω hω
    rw [hYlo_eq ω hω.1, hYhi0 ω hω.1 (by linarith [hω.2]), add_zero,
      min_eq_left (by linarith [hω.2] : ω ≤ 3 / 4)]
    rw [hYxd]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro j hj
    have a1 := Q_mono (hμ j hj).compl hω.2
    have a2 := Q_mono (hq j hj).compl hω.2
    have : (0:ℝ) ≤ 1 / a := by positivity
    nlinarith
  have hYlo : ∀ ω ∈ Icc γ 1, YloC S a (μpC a c m col σ) (qpC a c m col σ) ω ≤ ε := by
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    rw [hYlo_eq ω hω0, hεd]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro j hj
    simp only [hβ]
    have a1 := Q_mono (hμ j hj).compl (min_le_right ω (3 / 4 : ℝ))
    have a2 := Q_mono (hq j hj).compl (min_le_right ω (3 / 4 : ℝ))
    have : (0:ℝ) ≤ 1 / a := by positivity
    nlinarith
  -- T₁, window part
  have h34 : 3 / 4 ≤ ts := by rw [htse]; linarith
  have h1 := T1_tsR S (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ha1 hμ hq hf
    cP.measurable (ε := ε) (Yx := Yx) (k := k) (fun _ => (5 / 4 : ℝ)) (fun _ => (2 : ℝ))
    hx₁0 hx₁γ (by linarith) (by linarith) le_rfl (by rw [hcardR]) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) htse ht0p.le h34 hk0.le hηp hka iρ hYx
    hlow hYlo hP hρ0 hρD
  beta_reduce at h1
  rw [hcoef, Finset.sum_add_distrib, mul_add] at h1
  have hconst : (S.card : ℝ) * (64 * k / (a:ℝ) ^ 2 * (t₀ / η * ((t₀ + η) ^ 2 / 2)))
      = k * (2 * (c:ℝ) / (a:ℝ) ^ 2 * ((t₀ + η) ^ 2 / 2)) := by
    rw [hcardR, ← hcoef]; ring
  rw [hconst] at h1
  -- T₁ split
  have hA := T1_evenA (m := m) hco hch hh hca ha2 col σ (mm := 1) ht0p.le (by linarith)
  rw [← hS] at hA
  -- (★)
  set E : ℝ → ℝ := fun ω => max (1 - ω - P ω) 0 with hEd
  have mE : Measurable E := ((measurable_const.sub measurable_id).sub cP.measurable).max
    measurable_const
  have hEρ : ∀ ω ∈ Icc (1 - t₀) 1, E ω ≤ 2 * ρ ω := by
    intro ω hω
    have hω' : ω ∈ Icc γ 1 := ⟨by linarith [hω.1], hω.2⟩
    have := hP ω hω'
    have := hρ0 ω hω'
    simp only [hEd]
    apply max_le _ (by linarith)
    simp only [hPd] at this ⊢
    linarith
  have iρw : IntervalIntegrable ρ volume (1 - t₀) 1 :=
    iρ.mono_set (by
      rw [Set.uIcc_of_le (by linarith : γ ≤ 1), Set.uIcc_of_le (by linarith : 1 - t₀ ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have iE : IntervalIntegrable E volume (1 - t₀) 1 := by
    refine ii_of_bound_on mE (by linarith) (C := 1 + 1 + 2) (fun ω hω => ?_)
    have h0 : 0 ≤ E ω := le_max_right _ _
    rw [abs_of_nonneg h0]
    have hP1 : -2 ≤ P ω := by
      simp only [hPd]; unfold Pf
      have := Q_nonneg hrc (by linarith [hω.1] : (0:ℝ) ≤ ω)
      have := Q_nonneg hrh (by linarith [hω.1] : (0:ℝ) ≤ ω)
      linarith [hω.2]
    simp only [hEd]
    apply max_le _ (by norm_num)
    linarith [hω.1]
  have hEint : (∫ ω in (1 - t₀)..1, E ω) ≤ 2 * ∫ ω in (1 - t₀)..1, ρ ω := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) iE (iρw.const_mul 2) hEρ
  have hD := star_evenD (m := m) hco hch hh2 hca ha2 ha200 col σ hε₁0 hε₁ mE cP.measurable iE
    (fun ω _ => le_max_right _ _) (fun ω _ => by simp only [hEd]; linarith [le_max_left (1 - ω - P ω) 0])
    (fun t ht => by
      have := hXr t ht
      have e1 := RR_sub_BB hrc (1 + t)
      have e2 := RR_sub_BB hrh (1 + t)
      unfold Pf at this; linarith)
  rw [← hS] at hD
  -- T₂
  set W : ℝ := 1 + (ε₁ + t₀) with hW
  have h2Λ : (2:ℝ) ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  have hB := T2_evenB (m := m) hco hch hh hca ha2 col σ (W := W) (by linarith) (by linarith) h2Λ
  rw [← hS] at hB
  set Y : ℝ → ℝ := fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
      - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) with hYd
  have eY : ∀ ω, Y ω = -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) := by
    intro ω
    have h1 := RR_sub_BB hrc ω
    have h2 := RR_sub_BB hrh ω
    simp only [hYd]; unfold Pf; linarith
  have mY : Measurable Y := by
    have : Y = fun ω => -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) := funext eY
    rw [this]; exact ((continuous_Pf hrc).add (continuous_Pf hrh)).neg.measurable
  have hT2a := AxaySO.T2_ge_uS S (fmC a c m col σ) (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j))
    hf hfp (X := Y) mY (w := W) (x := 1) (u := 5 / 4) (L := 2) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (fun ω hω => by rw [eY]; exact hX2 ω hω)
  have eTf : (∫ ω in W..2, AxaySO.T2f S (fmC a c m col σ)
        (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j)) Y ω)
      = ∫ ω in W..2, min (max (Y ω) 0)
          (2 * ∑ i ∈ S, RRx (fmC a c m col σ i) (rd a (μpC a c m col σ i) (qpC a c m col σ i)) ω) :=
    rfl
  -- rest
  have hrest : 2 * ∑ j ∈ S, (∫ ξ in (0:ℝ)..1, fmC a c m col σ j ξ
        * min (max (5 / 4 - Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) 1 - ξ) 0)
          (Q (klF (rd a (μpC a c m col σ j) (qpC a c m col σ j))) 1))
      ≤ 1 / 24 * ∑ j ∈ S, β j := by
    have each : ∀ j ∈ S, (∫ ξ in (0:ℝ)..1, fmC a c m col σ j ξ
        * min (max (5 / 4 - Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) 1 - ξ) 0)
          (Q (klF (rd a (μpC a c m col σ j) (qpC a c m col σ j))) 1)) ≤ β j / 48 := by
      intro j hj
      have hK : Q (klF (rd a (μpC a c m col σ j) (qpC a c m col σ j))) 1 = β j := by
        rw [Q_klF_eq ha1 (hμ j hj) (hq j hj) (by norm_num : (0:ℝ) ≤ 1),
          min_eq_right (by norm_num : (3 / 4 : ℝ) ≤ 1)]
      rw [hK]
      have cM : Continuous fun ξ : ℝ =>
          min (max (5 / 4 - Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) 1 - ξ) 0) (β j) := by
        fun_prop
      have i1 : IntervalIntegrable (fun ξ => fmC a c m col σ j ξ
          * min (max (5 / 4 - Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) 1 - ξ) 0) (β j))
          volume 0 1 := (ii_col (hf j hj) 0 1).mul_continuousOn cM.continuousOn
      have i2 : IntervalIntegrable (fun ξ => fmC a c m col σ j ξ * β j) volume 0 1 :=
        (ii_col (hf j hj) 0 1).mul_const _
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) i1 i2
        (fun ξ _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ((hf j hj).nonneg ξ))
      have e : (∫ ξ in (0:ℝ)..1, fmC a c m col σ j ξ * β j) = Q (fmC a c m col σ j) 1 * β j := by
        rw [intervalIntegral.integral_mul_const]; rfl
      rw [e] at hmono
      refine le_trans hmono ?_
      have := mul_le_mul_of_nonneg_right (hQf j hj) (hβ0 j hj)
      linarith
    have hs := Finset.sum_le_sum each
    rw [← Finset.sum_div] at hs
    have h2 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)
    linarith only [h2]
  -- T₃
  have hC := T3_evenC (m := m) hco hch hh hca ha2 col σ (mm := 1) zero_le_one le_rfl
  rw [← hS] at hC
  have hΛ : 1 / ((a:ℝ) / c) = (c:ℝ) / a := one_div_div _ _
  have hca' : (c:ℝ) / a ≤ 1 / 200 := by rw [div_le_iff₀ ha0]; linarith
  have hca0 : 0 ≤ (c:ℝ) / a := by positivity
  have hEp : EpCE a c h (c * m) col σ (1 / ((a:ℝ) / c)) ≤ ∑ j ∈ S, β j := by
    unfold EpCE; rw [← hS, hΛ]
    apply Finset.sum_le_sum; intro j hj
    have hpl := plC_memE hch σ hj
    have hr := col_rC hco hpl.1 hpl.2 hca ha2 (c * m) col
    rw [Q_cmp hr]
    have e : Q (fun y => 1 - rC a c (plC c σ j) (c * m) col y) ((c:ℝ) / a)
        = 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) ((c:ℝ) / a)
          + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) ((c:ℝ) / a) :=
      Q_one_sub_rd (hμ j hj) (hq j hj) _
    rw [e]
    have hω : (c:ℝ) / a ≤ 3 / 4 := by linarith
    have a1 := Q_mono (hμ j hj).compl hω
    have a2 := Q_mono (hq j hj).compl hω
    show _ ≤ 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)
    have : (0:ℝ) ≤ 1 / a := by positivity
    nlinarith
  have hEp2 : 2 * (1 / ((a:ℝ) / c)) * EpCE a c h (c * m) col σ (1 / ((a:ℝ) / c))
      ≤ 2 * ((c:ℝ) / a) * ∑ j ∈ S, β j := by
    have := mul_le_mul_of_nonneg_left hEp (by positivity : (0:ℝ) ≤ 2 * (1 / ((a:ℝ) / c)))
    rw [hΛ] at this ⊢; exact this
  have hmuR : ∑ j ∈ S, 2 / (c:ℝ) * ((1 / ((a:ℝ) / c)) ^ 2
        * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4))
      ≤ 2 * ((c:ℝ) / a) * ∑ j ∈ S, β j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    rw [hΛ]
    have hν0 : 0 ≤ Q (fun x => 1 - μpC a c m col σ j x) (3 / 4) :=
      Q_nonneg (hμ j hj).compl (by norm_num)
    have hq0 : 0 ≤ Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) :=
      Q_nonneg (hq j hj).compl (by norm_num)
    have hβe : β j = 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) := rfl
    have e : 2 / (c:ℝ) * (((c:ℝ) / a) ^ 2 * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4))
        = 2 * ((c:ℝ) / a) * (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hβe]; nlinarith
  have hcβ : (c:ℝ) / a * ∑ j ∈ S, β j ≤ 1 / 200 * ∑ j ∈ S, β j :=
    mul_le_mul_of_nonneg_right hca' hSβ0
  -- the accounting
  have hpw := pair_win_num3E S (fun j x => 1 - μpC a c m col σ j x)
    (fun j x => 1 - qpC a c m col σ j x)
    (fun i hi => (hμ i hi).compl) (fun i hi => (hq i hi).compl)
    (a := (a:ℝ)) (c := (c:ℝ)) (m := 1) (X₀ := x₁) (c1 := 2 * x₁) hc1 ha200
    (by rw [hcardR, hcR]; ring) (by norm_num) le_rfl hx₁0 hx₁ (by linarith) (by exact hε)
  beta_reduce at hpw
  rw [← hts] at hpw
  have hβj : ∀ j, 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) = β j := fun j => rfl
  simp only [hβj] at hpw
  have hIY := int_YloYhi S (μpC a c m col σ) (qpC a c m col σ) ha1 hμ hq (m := 1) (by norm_num)
  have eA : ∀ j ∈ S, (∫ x in (0:ℝ)..1, (2 * (c:ℝ) / (a:ℝ) ^ 2 * x * (1 - (1 - μpC a c m col σ j x))
        + 2 / (a:ℝ) * (1 - x) * (1 - μpC a c m col σ j x)))
      = 2 * ((c:ℝ) / (a:ℝ) ^ 2 * (∫ x in (0:ℝ)..1, x * μpC a c m col σ j x))
        + 2 / (a:ℝ) * (∫ x in (0:ℝ)..1, (1 - μpC a c m col σ j x) * (1 - x)) := by
    intro j hj
    have i1 : IntervalIntegrable (fun x => 2 * ((c:ℝ) / (a:ℝ) ^ 2) * (x * μpC a c m col σ j x))
        volume 0 1 :=
      ((ii_col (hμ j hj) 0 1).continuousOn_mul continuousOn_id).const_mul _
    have i2 : IntervalIntegrable (fun x => 2 / (a:ℝ) * ((1 - μpC a c m col σ j x) * (1 - x)))
        volume 0 1 :=
      ((ii_col (hμ j hj).compl 0 1).mul_continuousOn
        ((continuous_const.sub continuous_id).continuousOn)).const_mul _
    have e : (∫ x in (0:ℝ)..1, (2 * (c:ℝ) / (a:ℝ) ^ 2 * x * (1 - (1 - μpC a c m col σ j x))
        + 2 / (a:ℝ) * (1 - x) * (1 - μpC a c m col σ j x)))
        = ∫ x in (0:ℝ)..1, (2 * ((c:ℝ) / (a:ℝ) ^ 2) * (x * μpC a c m col σ j x)
          + 2 / (a:ℝ) * ((1 - μpC a c m col σ j x) * (1 - x))) :=
      intervalIntegral.integral_congr (fun x _ => by ring)
    rw [e, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have eSum : (∑ j ∈ S, ((∫ x in (0:ℝ)..1, (2 * (c:ℝ) / (a:ℝ) ^ 2 * x
          * (1 - (1 - μpC a c m col σ j x)) + 2 / (a:ℝ) * (1 - x) * (1 - μpC a c m col σ j x)))
        + 2 * (1 - 1 / (a:ℝ)) * (∫ x in (0:ℝ)..(3 / 4), (1 - qpC a c m col σ j x) * (1 - x))))
      = 2 * (∑ j ∈ S, (c:ℝ) / (a:ℝ) ^ 2 * ∫ x in (0:ℝ)..1, x * μpC a c m col σ j x)
        + ∑ j ∈ S, (2 / (a:ℝ) * (∫ x in (0:ℝ)..1, (1 - μpC a c m col σ j x) * (1 - x))
          + 2 * (1 - 1 / (a:ℝ)) * ∫ x in (0:ℝ)..(3 / 4), (1 - qpC a c m col σ j x) * (1 - x)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [eA j hj]; ring
  have hramp : 8 * (max (ε - (2 * γ - 1) / 8) 0) ^ 2 ≤ 8 * (2 * ∑ j ∈ S, β j) ^ 2 := by
    rw [← hεd]
    have hε0 : 0 ≤ ε := by rw [hεd]; linarith only [hSβ0]
    have m0 : 0 ≤ max (ε - (2 * γ - 1) / 8) 0 := le_max_right _ _
    have m1 : max (ε - (2 * γ - 1) / 8) 0 ≤ ε := max_le (by linarith only [hγ]) hε0
    nlinarith
  have hYxx : x₁ * Yx = 2 * x₁ * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) x₁
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) x₁) := by
    rw [hYxd]; ring
  have eT1 : (1:ℝ) - 3 / 4 = 1 - 3 / 4 := rfl
  linarith only [h1, hA, hD, hEint, hB, hT2a, eTf, hrest, hC, hEp2, hmuR, hcβ, hpw, hIY, eSum,
    hramp, hYxx, hSβ0]

end AxayCO
