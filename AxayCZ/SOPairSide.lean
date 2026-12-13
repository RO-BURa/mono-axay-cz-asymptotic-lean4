/-
  AxayCZ.SOPairSide — the pair side of the odd-c count, with the net ramp (no ledger).

  `pair_side_odd`: on the actual object (odd `c = 2h + 1`, pairs oriented by `σ`),
    `h·c m²/(a(2a + c)) − (4/3)∫_γ^m ρ − 2(1/Λ)(1/Λ − Q r_c(1/Λ)) − h·(c/a²)(t₀ + η)²/2
       ≤ T₁ + T₂ + (pair shares of T₃)`,
  with `t₀ = cm/(2a + c)`, `η = 64h t₀/c`. Its pieces: `T1_ts` (T₁, ramp paid in the window),
  `T2_ge_uS` (T₂ pays the pair T₂ shares on `[5/4, 2]`), `pair_T3_loss0` (pair T₃: red multiples,
  and the J₋ red gain that pays `loss₀`), `pair_win_num3S` (the class tradeoff), and the β credit
  `1/12` for the low-blue rest, the β parts of `loss₀` and the J₊ blue below `1/Λ`.
  The two remaining costs, `(4/3)∫ρ` and the self blue below `1/Λ`, are paid on the self side
  (`RedLin`, `BlueOne`).
-/
import AxayCZ.SOPairSideA
import AxayCZ.SOT2Conc
import AxayCZ.SOT3Pair

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

open AxayCO
namespace AxaySO

/-- `T2_ge_u` with the colour hypotheses on `S` only, and the integral from any `w ≤ u`. -/
theorem T2_ge_uS {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i ∈ S, Col (fm i)) (hfp : ∀ i ∈ S, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {w x u L : ℝ} (hw0 : 0 ≤ w) (hwu : w ≤ u) (hx0 : 0 ≤ x) (hxu : x ≤ u) (huL : u ≤ L)
    (hX : ∀ ω ∈ Icc u L, 2 * ∑ i ∈ S, Q (fm i) x ≤ X ω) :
    2 * ∑ i ∈ S, ∫ ξ in (0:ℝ)..x, fm i ξ * (Q (fp i) (L - ξ) - Q (fp i) (u - ξ))
      ≤ ∫ ω in w..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
  have hu0 : 0 ≤ u := hx0.trans hxu
  set G : ℝ → ℝ := fun ω => 2 * ∑ i ∈ S, RRx (cutF x (fm i)) (fp i) ω
  have iG1 : ∀ i ∈ S, IntervalIntegrable (RRx (cutF x (fm i)) (fp i)) volume u L := by
    intro i hi
    have h0 := ii_RRx ((hfm i hi).cutF x) (hfp i hi) (v := L) (hu0.trans huL)
    exact h0.mono_set (by
      rw [uIcc_of_le (hu0.trans huL), uIcc_of_le huL]
      exact Icc_subset_Icc hu0 le_rfl)
  have iG : IntervalIntegrable G volume u L := by
    have h := (IntervalIntegrable.sum S iG1).const_mul 2
    have e : (fun y => 2 * (∑ i ∈ S, RRx (cutF x (fm i)) (fp i)) y) = G := by
      funext y; simp [G, Finset.sum_apply]
    rw [e] at h; exact h
  have hRP0 : ∀ ω, 0 ≤ ω → 0 ≤ 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω := fun ω hω =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i hi => RRx_nonneg (hfm i hi) (hfp i hi) hω))
  have hRPle : ∀ ω, 0 ≤ ω → 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω ≤ 2 * (S.card * ω) := by
    intro ω hω
    have : ∑ i ∈ S, RRx (fm i) (fp i) ω ≤ ∑ i ∈ S, ω :=
      Finset.sum_le_sum (fun i hi => RRx_le (hfm i hi) (hfp i hi) hω)
    rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
  have mRP : Measurable (fun ω => 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) :=
    measurable_const.mul (Finset.measurable_sum S (fun i hi => measurable_RRx (hfm i hi) (hfp i hi)))
  have hwL : w ≤ L := hwu.trans huL
  have iM : IntervalIntegrable (fun ω => min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω))
      volume w L := by
    refine ii_of_bound_on ((hXm.max measurable_const).min mRP) hwL (C := 2 * (S.card * L)) ?_
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have p0 := hRP0 ω hω0
    have p1 := hRPle ω hω0
    have hm0 : 0 ≤ min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) :=
      le_min (le_max_right _ _) p0
    rw [abs_of_nonneg hm0]
    have := min_le_right (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω)
    have hc : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith [hω.2]
  have iMu : IntervalIntegrable (fun ω => min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω))
      volume u L := iM.mono_set (by
        rw [uIcc_of_le hwL, uIcc_of_le huL]; exact Icc_subset_Icc hwu le_rfl)
  have hpt : ∀ ω ∈ Icc u L,
      G ω ≤ min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
    intro ω hω
    have h1 : x ≤ ω := hxu.trans hω.1
    apply le_min
    · have : G ω ≤ 2 * ∑ i ∈ S, Q (fm i) x := by
        simp only [G]
        have := Finset.sum_le_sum
          (fun i (hi : i ∈ S) => (cut_pair_bounds_x (hfm i hi) (hfp i hi) hx0 h1).2)
        linarith
      linarith [hX ω hω, le_max_left (X ω) 0]
    · simp only [G]
      have := Finset.sum_le_sum
        (fun i (hi : i ∈ S) => (cut_pair_bounds_x (hfm i hi) (hfp i hi) hx0 h1).1)
      linarith
  have hint := intervalIntegral.integral_mono_on huL iG iMu hpt
  have hwid : (∫ ω in u..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω))
      ≤ ∫ ω in w..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) :=
    intervalIntegral.integral_mono_interval hwu huL le_rfl
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall (fun ω hω => by
        simp only [Pi.zero_apply]
        exact le_min (le_max_right _ _) (hRP0 ω (by linarith [hω.1]))))) iM
  refine le_trans ?_ (hint.trans hwid)
  simp only [G]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum iG1]
  have := Finset.sum_le_sum
    (fun i (hi : i ∈ S) => int_RRx_cut (hfm i hi) (hfp i hi) (u := u) (v := L) hx0 hxu huL)
  linarith

end AxaySO

namespace AxayCO

lemma Q_cmp {r : ℝ → ℝ} (hr : Col r) (x : ℝ) : x - Q r x = Q (fun y => 1 - r y) x := by
  unfold Q
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 x)]
  simp

variable {a c h m : ℕ}

/-- the red multiples of the `+` members, weighted as in the class tradeoff, are part of the
  pair T₃ red term -/
lemma ccP_ge (hch : c = 2 * h + 1) (ha0 : (0:ℝ) < a) (col σ : ℕ → Bool) {mm : ℝ}
    (hmm0 : 0 ≤ mm) (hmm : mm ≤ 1) :
    ∑ j ∈ Finset.Ico 1 (h + 1), (c:ℝ) / (a:ℝ) ^ 2 * ∫ x in (0:ℝ)..mm, x * μpC a c m col σ j x
      ≤ (1 / ((a:ℝ) / c)) * (∫ x in (0:ℝ)..1, ccP a c h (c * m) col x * (x / ((a:ℝ) / c))) := by
  have hc0 : (0:ℝ) < c := by
    have : 1 ≤ c := by omega
    exact_mod_cast this
  set S := Finset.Ico 1 (h + 1)
  have cx : Continuous fun x : ℝ => x := continuous_id
  have iμ : ∀ i : ℕ, ∀ u v : ℝ, IntervalIntegrable (fun x => x * muC a c i (c * m) col x) volume u v :=
    fun i u v => ((ii_col (col_muC a c i (c * m) col) u v).continuousOn_mul cx.continuousOn)
  -- the right side as a sum
  have eR : (1 / ((a:ℝ) / c)) * (∫ x in (0:ℝ)..1, ccP a c h (c * m) col x * (x / ((a:ℝ) / c)))
      = ∑ j ∈ S, (c:ℝ) / (a:ℝ) ^ 2 * ((∫ x in (0:ℝ)..1, x * muC a c j (c * m) col x)
          + ∫ x in (0:ℝ)..1, x * muC a c (c - j) (c * m) col x) := by
    rw [← intervalIntegral.integral_const_mul]
    have e1 : ∀ x, 1 / ((a:ℝ) / c) * (ccP a c h (c * m) col x * (x / ((a:ℝ) / c)))
        = ∑ j ∈ S, (c:ℝ) / (a:ℝ) ^ 2 * (x * muC a c j (c * m) col x
            + x * muC a c (c - j) (c * m) col x) := by
      intro x; unfold ccP
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      field_simp
    simp_rw [e1]
    rw [intervalIntegral.integral_finsetSum (fun j _ => ((iμ j 0 1).add (iμ (c - j) 0 1)).const_mul _)]
    apply Finset.sum_congr rfl; intro j _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iμ j 0 1) (iμ (c - j) 0 1)]
  rw [eR]
  apply Finset.sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have n1 : ∀ i : ℕ, 0 ≤ ∫ x in (0:ℝ)..1, x * muC a c i (c * m) col x :=
    fun i => intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg hx.1 ((col_muC a c i (c * m) col).nonneg x))
  have hmono : ∀ i : ℕ, (∫ x in (0:ℝ)..mm, x * muC a c i (c * m) col x)
      ≤ ∫ x in (0:ℝ)..1, x * muC a c i (c * m) col x := fun i =>
    intervalIntegral.integral_mono_interval le_rfl hmm0 hmm
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall (fun x hx => by
        simp only [Pi.zero_apply]
        exact mul_nonneg (by linarith [hx.1]) ((col_muC a c i (c * m) col).nonneg x))))
      (iμ i 0 1)
  unfold μpC plC
  by_cases hσ : σ j = true
  · simp only [hσ, if_true]; linarith [hmono j, n1 (c - j)]
  · simp only [hσ, Bool.false_eq_true, if_false]; linarith [hmono (c - j), n1 j]


lemma BPC_orient (σ col : ℕ → Bool) (ω : ℝ) :
    BPC (Finset.Ico 1 (h + 1)) (a:ℝ) (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ω
      = ∑ j ∈ Finset.Ico 1 (h + 1), 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
  unfold BPC μpC qpC fmC
  apply Finset.sum_congr rfl
  intro j _
  rw [BBx_orient (c * m) col σ j ω]

set_option maxHeartbeats 4000000 in
/-- **the pair side, odd c.** -/
theorem pair_side_odd (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh : 1 ≤ h) (ha100 : 100 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ρ : ℝ → ℝ}
    {γ mm x₁ : ℝ}
    (hmm1 : 12 / 13 ≤ mm) (hmm2 : mm ≤ 1) (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ)
    (hγm : γ ≤ mm) (hm2γ : mm ≤ 2 * γ)
    (iρ : IntervalIntegrable ρ volume γ mm)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) mm ω ≤ Pf (rC a c c (c * m) col) ω)
    (hP : ∀ ω ∈ Icc γ mm, Pf (rC a c c (c * m) col) ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ mm, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ mm, ρ ω ≤ 2 * γ - ω)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 (h + 1), (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1
        ≤ -Pf (rC a c c (c * m) col) ω) :
    ((c:ℝ) - 1) / 2 * ((c:ℝ) * mm ^ 2 / ((a:ℝ) * (2 * a + c)))
        - (4 / 3) * (∫ ω in γ..mm, ρ ω)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - (h:ℝ) * ((c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * mm / (2 * a + c)
            + 64 * h * ((c:ℝ) * mm / (2 * a + c)) / c) ^ 2 / 2))
        + 1 / 100 * ∑ j ∈ Finset.Ico 1 (h + 1), (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
            + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4))
      ≤ (∫ ω in (0:ℝ)..1, min (max (RR (rC a c c (c * m) col) ω - BB (rC a c c (c * m) col) ω) 0)
            (∑ j ∈ Finset.Ico 1 (h + 1),
              2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
            min (max (BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω) 0)
              (∑ j ∈ Finset.Ico 1 (h + 1),
                2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
            (((muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
                * max (RRall a c (c * m) col ω - BBall a c (c * m) col ω) 0
              + ((2 - muC a c j (c * m) col ((a:ℝ) / c * ω)
                  - muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
                * max (-(RRall a c (c * m) col ω - BBall a c (c * m) col ω)) 0)) := by
  -- constants
  have hc1N : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc1N
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hcR : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  set S := Finset.Ico 1 (h + 1) with hS
  have hcard : S.card = h := by simp [hS]
  have hcardR : (S.card : ℝ) = h := by rw [hcard]
  have hμ : ∀ j ∈ S, Col (μpC a c m col σ j) := fun j _ => col_muC a c _ _ col
  have hq : ∀ j ∈ S, Col (qpC a c m col σ j) := fun j hj =>
    col_qC hco (plC_mem hch σ hj).1 (plC_mem hch σ hj).2 hca ha2 _ col
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_mem hch σ hj).1 (mnC_mem hch σ hj).2 hca ha2 _ col
  have hfp : ∀ j ∈ S, Col (rd a (μpC a c m col σ j) (qpC a c m col σ j)) := fun j hj =>
    Col.rd ha1 (hμ j hj) (hq j hj)
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hPm : Measurable (Pf (rC a c c (c * m) col)) := by
    have : Continuous (Pf (rC a c c (c * m) col)) := by
      unfold Pf; exact (continuous_const.mul (continuous_Q hrc)).sub continuous_id
    exact this.measurable
  -- the window threshold
  set t₀ : ℝ := (c:ℝ) * mm / (2 * a + c) with ht₀
  set ts : ℝ := 2 * a * mm / (2 * a + c) with hts
  set η : ℝ := 64 * h * t₀ / c with hη
  have hac : (0:ℝ) < 2 * a + c := by linarith
  have htse : ts = mm - t₀ := by rw [hts, ht₀]; field_simp; ring
  have ht0 : 0 ≤ t₀ := by positivity
  have ht0p : 0 < t₀ := by
    have : (0:ℝ) < mm := by linarith
    positivity
  have ht0le : t₀ ≤ c / (2 * a) := by
    rw [ht₀, div_le_div_iff₀ hac (by positivity)]
    have : 0 ≤ (c:ℝ) * (2 * a) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmm2 this]
  have h34 : 3 / 4 ≤ ts := by
    have := AxaySO.num_ts_ge hc1 ha100 hmm1 hmm2; rw [hts]; linarith
  have hηp : 0 < η := by positivity
  have hka : 32 * (h:ℝ) ≤ a := by linarith
  have hcoef : 64 * (h:ℝ) / (a:ℝ) ^ 2 * (t₀ / η) = (c:ℝ) / (a:ℝ) ^ 2 := by
    rw [hη]; field_simp
  -- β and the low blue
  set β : ℕ → ℝ := fun j => 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) with hβ
  have hw1 : 0 ≤ 1 - 1 / (a:ℝ) := one_sub_inv_nonneg ha1
  have hβ0 : ∀ j ∈ S, 0 ≤ β j := fun j hj => by
    simp only [hβ]
    have := Q_nonneg (hμ j hj).compl (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (hq j hj).compl (show (0:ℝ) ≤ 3 / 4 by norm_num)
    positivity
  have hYlo_eq : ∀ ω, 0 ≤ ω → YloC S a (μpC a c m col σ) (qpC a c m col σ) ω
      = 2 * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (min ω (3 / 4))
          + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (min ω (3 / 4))) := by
    intro ω hω; unfold YloC; congr 1
    apply Finset.sum_congr rfl; intro j hj
    exact Q_klF_eq ha1 (hμ j hj) (hq j hj) hω
  have hYhi0 : ∀ ω, 0 ≤ ω → ω ≤ 3 / 4 → YhiC S a (μpC a c m col σ) mm ω = 0 := by
    intro ω h0 h1; unfold YhiC
    rw [Finset.sum_eq_zero (fun j _ => Q_khF_low h0 h1)]; simp
  set Yx : ℝ := 2 * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) x₁
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) x₁) with hYxd
  set ε : ℝ := 2 * ∑ j ∈ S, β j with hεd
  have hYx : ∀ ω ∈ Icc 0 x₁, YloC S a (μpC a c m col σ) (qpC a c m col σ) ω
      + YhiC S a (μpC a c m col σ) mm ω ≤ Yx := by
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
  have hYlo : ∀ ω ∈ Icc γ mm, YloC S a (μpC a c m col σ) (qpC a c m col σ) ω ≤ ε := by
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
  -- T₁
  have h1 := T1_ts S (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ha1 hμ hq hf hPm
    (ε := ε) (Yx := Yx) (k := (h:ℝ)) (fun _ => (5 / 4 : ℝ)) (fun _ => (2 : ℝ))
    hx₁0 hx₁γ hγm hm2γ hmm2 (by rw [hcardR]) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) htse ht0 h34 (by linarith) hηp hka iρ hYx hlow hYlo hP hρ0 hρD
  have eT1 : (∫ ω in (0:ℝ)..1, min (max (Pf (rC a c c (c * m) col) ω) 0)
        (BPC S a (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ω))
      = ∫ ω in (0:ℝ)..1, min (max (RR (rC a c c (c * m) col) ω - BB (rC a c c (c * m) col) ω) 0)
            (∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
    apply intervalIntegral.integral_congr
    intro ω _
    have e2 := BPC_orient (h := h) (a := a) (c := c) (m := m) σ col ω
    rw [← hS] at e2
    have e1 : RR (rC a c c (c * m) col) ω - BB (rC a c c (c * m) col) ω
        = Pf (rC a c c (c * m) col) ω := by
      rw [RR_sub_BB hrc ω]; rfl
    simp only [e1, e2]
  rw [eT1] at h1
  beta_reduce at h1
  rw [hcoef, Finset.sum_add_distrib, mul_add] at h1
  have hconst : (S.card : ℝ) * (64 * (h:ℝ) / (a:ℝ) ^ 2 * (t₀ / η * ((t₀ + η) ^ 2 / 2)))
      = (h:ℝ) * ((c:ℝ) / (a:ℝ) ^ 2 * ((t₀ + η) ^ 2 / 2)) := by
    rw [hcardR, ← hcoef]; ring
  rw [hconst] at h1
  -- the β identity
  have hβj : ∀ j, 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) = β j := fun j => rfl
  have hSβ0 : 0 ≤ ∑ j ∈ S, β j := Finset.sum_nonneg hβ0
  -- T₂
  have hT2a := AxaySO.T2_ge_uS S (fmC a c m col σ) (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j))
    hf hfp (X := fun ω => -Pf (rC a c c (c * m) col) ω) (by exact hPm.neg)
    (w := 1) (x := 1) (u := 5 / 4) (L := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun ω hω => hX2 ω hω)
  have h2Λ : (2:ℝ) ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  have hT2b := T2_tot (m := m) hco hch hca ha2 col σ (L := 2) (by norm_num) h2Λ
  have hT2 := le_trans hT2a hT2b
  beta_reduce at hT2
  rw [← hS] at hT2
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
      have hF0 : 0 ≤ Q (fmC a c m col σ j) 1 := Q_nonneg (hf j hj) (by norm_num)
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
  -- T₃ pair
  have hpm : (a:ℝ) / c * t₀ ≤ mm / 2 := by
    rw [show (a:ℝ) / c * t₀ = a * mm / (2 * a + c) by rw [ht₀]; field_simp, div_le_iff₀ hac]
    nlinarith
  have h3 := pair_T3_loss0 (m := m) hco hch hca ha2 hm col σ (mm := mm) (t₀ := t₀)
    (by linarith) hmm2 ht0 hpm
  dsimp only at h3
  rw [← hS] at h3
  have hcc := ccP_ge (m := m) hch ha0 col σ (mm := mm) (by linarith) hmm2
  rw [← hS] at hcc
  have eL : (∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(mm - 3 / 4),
        (1 - μpC a c m col σ j (mm - s)) * Q (fmC a c m col σ j) (min s t₀)) / (a:ℝ))
      = ∑ j ∈ S, 2 / (a:ℝ) * ∫ s in (0:ℝ)..(mm - 3 / 4),
          (1 - muC a c (plC c σ j) (c * m) col (mm - s))
            * Q (rC a c (mnC c σ j) (c * m) col) (min s t₀) := by
    apply Finset.sum_congr rfl; intro j _
    simp only [μpC, fmC]; ring
  -- bq
  have hbq : ∑ j ∈ S, 2 / (a:ℝ) * Q (rC a c (mnC c σ j) (c * m) col) t₀
        * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)
      ≤ (c:ℝ) / a * ∑ j ∈ S, β j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have hQf' : Q (rC a c (mnC c σ j) (c * m) col) t₀ ≤ t₀ := Q_le (hf j hj) ht0
    have hQf0 : 0 ≤ Q (rC a c (mnC c σ j) (c * m) col) t₀ := Q_nonneg (hf j hj) ht0
    have hν0 : 0 ≤ Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4) :=
      Q_nonneg (hμ j hj).compl (by norm_num)
    have hq0 : 0 ≤ Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) :=
      Q_nonneg (hq j hj).compl (by norm_num)
    have hβe : β j = 1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) := rfl
    have hνβ : 1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4) ≤ β j := by
      rw [hβe]; nlinarith
    have hA : 2 / (a:ℝ) * Q (rC a c (mnC c σ j) (c * m) col) t₀
        * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)
        = 2 * Q (rC a c (mnC c σ j) (c * m) col) t₀
          * (1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)) := by ring
    rw [hA]
    have hb0 := hβ0 j hj
    have e1 : 2 * Q (rC a c (mnC c σ j) (c * m) col) t₀
        * (1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)) ≤ 2 * t₀ * β j := by
      have : 0 ≤ 1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4) := by
        positivity
      nlinarith
    have e2 : 2 * t₀ * β j ≤ (c:ℝ) / a * β j := by
      have : 2 * t₀ ≤ (c:ℝ) / a := by
        calc 2 * t₀ ≤ 2 * ((c:ℝ) / (2 * a)) := by linarith only [ht0le]
          _ = (c:ℝ) / a := by rw [mul_div_assoc', mul_div_mul_left _ _ (two_ne_zero)]
      exact mul_le_mul_of_nonneg_right this hb0
    linarith
  -- EpC
  have hΛ : 1 / ((a:ℝ) / c) = (c:ℝ) / a := one_div_div _ _
  have hca' : (c:ℝ) / a ≤ 1 / 100 := by rw [div_le_iff₀ ha0]; linarith
  have hca0 : 0 ≤ (c:ℝ) / a := by positivity
  have hEp : EpC a c h (c * m) col σ (1 / ((a:ℝ) / c)) ≤ ∑ j ∈ S, β j := by
    unfold EpC; rw [← hS, hΛ]
    apply Finset.sum_le_sum; intro j hj
    have hpl := plC_mem hch σ hj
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
  have hEp2 : 2 * (1 / ((a:ℝ) / c)) * EpC a c h (c * m) col σ (1 / ((a:ℝ) / c))
      ≤ 2 * ((c:ℝ) / a) * ∑ j ∈ S, β j := by
    have := mul_le_mul_of_nonneg_left hEp (by positivity : (0:ℝ) ≤ 2 * (1 / ((a:ℝ) / c)))
    rw [hΛ] at this ⊢; exact this
  have hcβ : (c:ℝ) / a * ∑ j ∈ S, β j ≤ 1 / 100 * ∑ j ∈ S, β j :=
    mul_le_mul_of_nonneg_right hca' hSβ0
  -- the accounting
  have hpw := pair_win_num3S S (fun j x => 1 - μpC a c m col σ j x) (fun j x => 1 - qpC a c m col σ j x)
    (fun i hi => (hμ i hi).compl) (fun i hi => (hq i hi).compl)
    (a := (a:ℝ)) (c := (c:ℝ)) (m := mm) (X₀ := x₁) (c1 := 2 * x₁) hc1 ha100
    (by rw [hcardR, hcR]; ring) hmm1 hmm2 hx₁0 hx₁ (by linarith) (by exact hε)
  beta_reduce at hpw
  rw [← hts] at hpw
  simp only [hβj] at hpw
  have hIY := int_YloYhi S (μpC a c m col σ) (qpC a c m col σ) ha1 hμ hq (m := mm) (by linarith)
  have eA : ∀ j ∈ S, (∫ x in (0:ℝ)..mm, ((c:ℝ) / (a:ℝ) ^ 2 * x * (1 - (1 - μpC a c m col σ j x))
        + 2 / (a:ℝ) * (mm - x) * (1 - μpC a c m col σ j x)))
      = (c:ℝ) / (a:ℝ) ^ 2 * (∫ x in (0:ℝ)..mm, x * μpC a c m col σ j x)
        + 2 / (a:ℝ) * (∫ x in (0:ℝ)..mm, (1 - μpC a c m col σ j x) * (mm - x)) := by
    intro j hj
    have i1 : IntervalIntegrable (fun x => (c:ℝ) / (a:ℝ) ^ 2 * (x * μpC a c m col σ j x)) volume 0 mm :=
      ((ii_col (hμ j hj) 0 mm).continuousOn_mul continuousOn_id).const_mul _
    have i2 : IntervalIntegrable (fun x => 2 / (a:ℝ) * ((1 - μpC a c m col σ j x) * (mm - x)))
        volume 0 mm :=
      ((ii_col (hμ j hj).compl 0 mm).mul_continuousOn
        ((continuous_const.sub continuous_id).continuousOn)).const_mul _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add i1 i2]
    apply intervalIntegral.integral_congr; intro x _
    simp only; ring
  have eSum : (∑ j ∈ S, ((∫ x in (0:ℝ)..mm, ((c:ℝ) / (a:ℝ) ^ 2 * x * (1 - (1 - μpC a c m col σ j x))
        + 2 / (a:ℝ) * (mm - x) * (1 - μpC a c m col σ j x)))
        + 2 * (1 - 1 / (a:ℝ)) * (∫ x in (0:ℝ)..(3 / 4), (1 - qpC a c m col σ j x) * (mm - x))))
      = (∑ j ∈ S, (c:ℝ) / (a:ℝ) ^ 2 * ∫ x in (0:ℝ)..mm, x * μpC a c m col σ j x)
        + ∑ j ∈ S, (2 / (a:ℝ) * (∫ x in (0:ℝ)..mm, (1 - μpC a c m col σ j x) * (mm - x))
          + 2 * (1 - 1 / (a:ℝ)) * ∫ x in (0:ℝ)..(3 / 4), (1 - qpC a c m col σ j x) * (mm - x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [eA j hj]; ring
  -- HB ≥ 0 and the ramp
  have hHB : 0 ≤ ∫ ω in γ..mm, min (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω)
      ((2 * γ - ω) / 12) := by
    apply intervalIntegral.integral_nonneg hγm
    intro ω hω
    exact le_min (YhbC_nonneg S (qpC a c m col σ) (fmC a c m col σ) ha1 hq hf
      (by linarith [hω.1])) (by linarith [hω.2])
  have hramp : 8 * (max (ε - (2 * γ - mm) / 8) 0) ^ 2 ≤ 8 * (2 * ∑ j ∈ S, β j) ^ 2 := by
    rw [← hεd]
    have hε0 : 0 ≤ ε := by rw [hεd]; linarith only [hSβ0]
    have m0 : 0 ≤ max (ε - (2 * γ - mm) / 8) 0 := le_max_right _ _
    have m1 : max (ε - (2 * γ - mm) / 8) 0 ≤ ε := max_le (by linarith only [hm2γ]) hε0
    nlinarith
  have hYxx : x₁ * Yx = 2 * x₁ * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) x₁
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) x₁) := by
    rw [hYxd]; ring
  rw [← eL] at h3
  linarith only [h1, hT2, hrest, h3, hcc, hpw, eSum, hIY, hbq, hEp2, hcβ, hHB, hramp, hYxx, hSβ0]

end AxayCO
