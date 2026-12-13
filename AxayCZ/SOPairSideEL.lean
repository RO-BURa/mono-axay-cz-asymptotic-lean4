/-
  AxayCZ.SOPairSideEL — the pair side of the even-`c` count (`c = 2h`), threshold side `γ < 1/2`,
  centered at `mm = 2γ` instead of `1`.

  * `T1_evenAM`: `T₁` on `[0, mm]` (on `[mm, 1]` the window sign makes it vanish) splits into the
    window part and the high-blue part on `[mm − t₀, mm]`.
  * `T2_split_intM`, `T2_evenBM`: `T₂ + T₂'` gives a share `θ` of the plain `T₂` on `[mm, 1]`, the
    share `1 − θ` of the joint min on `[mm, W]`, and the plain `T₂` on `[5/4, 2]`.
-/
import AxayCZ.SOPairSideE
import AxayCZ.SOStarScaleM
import AxayCZ.SODecompE4

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **T₁, even c, cap split with the window at `[mm − t₀, mm]`; `T₁` kept on `[0, mm]`.** -/
theorem T1_evenAM (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col σ : ℕ → Bool) {mm t₀ : ℝ} (ht0 : 0 ≤ t₀) (htm : t₀ ≤ mm) (hm1 : mm ≤ 1)
    (hneg : ∀ ω ∈ Icc mm 1, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0) :
    (∫ ω in (0:ℝ)..1, min (max ((Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2) 0)
        (BPC (Finset.Ico 1 h) a (μpC a c m col σ) (qRs (qpC a c m col σ) mm) (fmC a c m col σ) ω))
      + (∫ ω in (mm - t₀)..mm,
          min (max ((Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2) 0)
            (YhbC (Finset.Ico 1 h) a (qpC a c m col σ) (fmC a c m col σ) mm ω))
      ≤ ∫ ω in (0:ℝ)..mm, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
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
  have hm0 : 0 ≤ mm := ht0.trans htm
  have hsub : (∫ ω in (mm - t₀)..mm,
        min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω))
      ≤ ∫ ω in (0:ℝ)..1,
        min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iM 0 mm le_rfl hm0 hm1)
      (iM mm 1 hm0 hm1 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (iM 0 (mm - t₀) le_rfl (by linarith)
      (by linarith)) (iM (mm - t₀) mm (by linarith) (by linarith) hm1)]
    have n1 : 0 ≤ ∫ ω in (0:ℝ)..(mm - t₀),
        min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω) :=
      intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
        le_min (le_max_right _ _) (hY0 ω hω.1))
    have n2 : 0 ≤ ∫ ω in mm..1,
        min (max (P ω) 0) (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω) :=
      intervalIntegral.integral_nonneg hm1 (fun ω hω =>
        le_min (le_max_right _ _) (hY0 ω (hm0.trans hω.1)))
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
  have hBP0 : ∀ ω, 0 ≤ ω → 0 ≤ ∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω :=
    fun ω hω => Finset.sum_nonneg (fun j hj => by
      simp only [hS, Finset.mem_Ico] at hj
      have := RRx_nonneg (col_rC hco (by omega : 1 ≤ j) (by omega : j ≤ c) hca ha2 (c * m) col).compl
        (col_rC hco (by omega : 1 ≤ c - j) (by omega : c - j ≤ c) hca ha2 (c * m) col).compl hω
      show 0 ≤ 2 * BBx _ _ ω
      unfold BBx; linarith)
  have mT : Measurable fun ω => min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
    refine ((((measurable_RR hrc).add (measurable_RR hrh)).sub
      ((measurable_BB hrc).add (measurable_BB hrh))).max measurable_const).min
      (Finset.measurable_sum _ (fun j hj => ?_))
    simp only [hS, Finset.mem_Ico] at hj
    exact (measurable_RRx (col_rC hco (by omega : 1 ≤ j) (by omega : j ≤ c) hca ha2 (c * m) col).compl
        (col_rC hco (by omega : 1 ≤ c - j) (by omega : c - j ≤ c) hca ha2 (c * m) col).compl).const_mul 2
  have eRS : ∀ ω, (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
        - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) = 2 * P ω := by
    intro ω
    have h1 := RR_sub_BB hrc ω
    have h2 := RR_sub_BB hrh ω
    simp only [hPd]; unfold Pf; linarith
  have iT : ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → IntervalIntegrable (fun ω => min (max ((RR (rC a c c (c * m) col) ω
        + RR (rC a c h (c * m) col) ω) - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)) volume p q := by
    intro p q hp hpq hq1
    refine ii_of_bound_on mT hpq (C := 4) (fun ω hω => ?_)
    have h0 : 0 ≤ ω := hp.trans hω.1
    have hm0' := le_min (le_max_right ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0) (hBP0 ω h0)
    rw [abs_of_nonneg hm0']
    refine (min_le_left _ _).trans (max_le ?_ (by norm_num))
    have := RR_le hrc h0; have := RR_le hrh h0
    have := RR_nonneg hrc.compl h0; have := RR_nonneg hrh.compl h0
    show _ - (BB _ ω + BB _ ω) ≤ 4
    unfold BB; linarith [hω.2]
  have hzero : (∫ ω in mm..1, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    intro ω hω
    rw [Set.uIcc_of_le hm1] at hω
    have hn := hneg ω hω
    simp only
    rw [eRS ω, max_eq_right (by simp only [hPd]; linarith)]
    exact min_eq_left (hBP0 ω (hm0.trans hω.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals (iT 0 mm le_rfl hm0 hm1)
    (iT mm 1 hm0 hm1 le_rfl), hzero, add_zero] at hcs
  linarith

/-- **`T₂ + T₂'` from below, window at `mm`:** a share `θ` of the plain `T₂` on `[mm, 1]`, the
  share `1 − θ` of the joint min on `[mm, W]`, and the plain `T₂` on `[U, L]`. -/
theorem T2_split_intM {Y RP BP : ℝ → ℝ} (hY : Measurable Y) (hRP : Measurable RP)
    (hBP : Measurable BP) {mm W U L Λ K θ : ℝ} (hm0 : 0 ≤ mm) (hmW : mm ≤ W) (hWU : W ≤ U)
    (hm1 : mm ≤ 1) (h1U : 1 ≤ U) (hUL : U ≤ L) (hLΛ : L ≤ Λ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb : ∀ ω ∈ Icc mm Λ, 0 ≤ RP ω ∧ RP ω ≤ K ∧ 0 ≤ BP ω ∧ BP ω ≤ K) :
    θ * (∫ ω in mm..1, min (max (Y ω) 0) (RP ω))
        + (1 - θ) * (∫ ω in mm..W, min (RP ω) (max (Y ω) 0 + BP ω))
        + (∫ ω in U..L, min (max (Y ω) 0) (RP ω))
      ≤ (∫ ω in mm..Λ, min (max (Y ω) 0) (RP ω))
        + (∫ ω in mm..Λ, min (max (RP ω - max (Y ω) 0) 0) (BP ω)) := by
  have hmU : mm ≤ U := hm1.trans h1U
  have hmΛ : mm ≤ Λ := hmU.trans (hUL.trans hLΛ)
  have hUΛ : U ≤ Λ := hUL.trans hLΛ
  have hWΛ : W ≤ Λ := hWU.trans hUΛ
  have mA : Measurable fun ω => min (max (Y ω) 0) (RP ω) := (hY.max measurable_const).min hRP
  have mB : Measurable fun ω => min (max (RP ω - max (Y ω) 0) 0) (BP ω) :=
    ((hRP.sub (hY.max measurable_const)).max measurable_const).min hBP
  have bA : ∀ ω ∈ Icc mm Λ, 0 ≤ min (max (Y ω) 0) (RP ω) ∧ min (max (Y ω) 0) (RP ω) ≤ K :=
    fun ω hω => ⟨le_min (le_max_right _ _) (hb ω hω).1, (min_le_right _ _).trans (hb ω hω).2.1⟩
  have bB : ∀ ω ∈ Icc mm Λ, 0 ≤ min (max (RP ω - max (Y ω) 0) 0) (BP ω)
      ∧ min (max (RP ω - max (Y ω) 0) 0) (BP ω) ≤ K :=
    fun ω hω => ⟨le_min (le_max_right _ _) (hb ω hω).2.2.1,
      (min_le_right _ _).trans (hb ω hω).2.2.2⟩
  have iA : ∀ p q, mm ≤ p → p ≤ q → q ≤ Λ →
      IntervalIntegrable (fun ω => min (max (Y ω) 0) (RP ω)) volume p q := by
    intro p q hp hpq hq
    refine ii_of_bound_on mA hpq (C := K) (fun ω hω => ?_)
    have := bA ω ⟨hp.trans hω.1, hω.2.trans hq⟩
    rw [abs_of_nonneg this.1]; exact this.2
  have iB : ∀ p q, mm ≤ p → p ≤ q → q ≤ Λ →
      IntervalIntegrable (fun ω => min (max (RP ω - max (Y ω) 0) 0) (BP ω)) volume p q := by
    intro p q hp hpq hq
    refine ii_of_bound_on mB hpq (C := K) (fun ω hω => ?_)
    have := bB ω ⟨hp.trans hω.1, hω.2.trans hq⟩
    rw [abs_of_nonneg this.1]; exact this.2
  have nA : ∀ p q, mm ≤ p → p ≤ q → q ≤ Λ → 0 ≤ ∫ ω in p..q, min (max (Y ω) 0) (RP ω) :=
    fun p q hp hpq hq => intervalIntegral.integral_nonneg hpq
      (fun ω hω => (bA ω ⟨hp.trans hω.1, hω.2.trans hq⟩).1)
  have nB : ∀ p q, mm ≤ p → p ≤ q → q ≤ Λ →
      0 ≤ ∫ ω in p..q, min (max (RP ω - max (Y ω) 0) 0) (BP ω) :=
    fun p q hp hpq hq => intervalIntegral.integral_nonneg hpq
      (fun ω hω => (bB ω ⟨hp.trans hω.1, hω.2.trans hq⟩).1)
  have eJ : (∫ ω in mm..W, min (RP ω) (max (Y ω) 0 + BP ω))
      = (∫ ω in mm..W, min (max (Y ω) 0) (RP ω))
        + ∫ ω in mm..W, min (max (RP ω - max (Y ω) 0) 0) (BP ω) := by
    rw [← intervalIntegral.integral_add (iA mm W le_rfl hmW hWΛ) (iB mm W le_rfl hmW hWΛ)]
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le hmW] at hω
    have hb' := hb ω ⟨hω.1, hω.2.trans hWΛ⟩
    exact (T2_pt_id (le_max_right _ _) hb'.2.2.1).symm
  have s1 := intervalIntegral.integral_add_adjacent_intervals (iA mm 1 le_rfl hm1 (h1U.trans hUΛ))
    (iA 1 U hm1 h1U hUΛ)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (iA mm W le_rfl hmW hWΛ)
    (iA W U hmW hWU hUΛ)
  have s3 := intervalIntegral.integral_add_adjacent_intervals (iB mm W le_rfl hmW hWΛ)
    (iB W Λ hmW hWΛ le_rfl)
  have s4 := intervalIntegral.integral_add_adjacent_intervals (iA mm U le_rfl hmU hUΛ)
    (iA U Λ hmU hUΛ le_rfl)
  have s5 := intervalIntegral.integral_add_adjacent_intervals (iA U L hmU hUL hLΛ)
    (iA L Λ (hmU.trans hUL) hLΛ le_rfl)
  have n1 := nA 1 U hm1 h1U hUΛ
  have n2 := nA W U hmW hWU hUΛ
  have n3 := nB W Λ hmW hWΛ le_rfl
  have n4 := nA L Λ (hmU.trans hUL) hLΛ le_rfl
  have n5 := nB mm W le_rfl hmW hWΛ
  have n6 := nA mm 1 le_rfl hm1 (h1U.trans hUΛ)
  set IA1 := ∫ ω in mm..1, min (max (Y ω) 0) (RP ω)
  set IAU := ∫ ω in mm..U, min (max (Y ω) 0) (RP ω)
  set IAW := ∫ ω in mm..W, min (max (Y ω) 0) (RP ω)
  set IBW := ∫ ω in mm..W, min (max (RP ω - max (Y ω) 0) 0) (BP ω)
  set IBΛ := ∫ ω in mm..Λ, min (max (RP ω - max (Y ω) 0) 0) (BP ω)
  rw [eJ]
  have k1 : θ * IA1 ≤ θ * IAU := mul_le_mul_of_nonneg_left (by linarith) hθ0
  have k2 : (1 - θ) * (IAW + IBW) ≤ (1 - θ) * (IAU + IBΛ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k3 : (1 - θ) * IBΛ ≤ IBΛ := by nlinarith
  have k4 : θ * IAU + (1 - θ) * IAU = IAU := by ring
  nlinarith

/-- **T₂ + T₂', even c, window at `mm` with a share `θ` kept on `[mm, 1]`.** -/
theorem T2_evenBM (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col σ : ℕ → Bool) {mm W θ : ℝ} (hm0 : 0 ≤ mm) (hm1 : mm ≤ 1) (hmW : mm ≤ W)
    (hW : W ≤ 5 / 4) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h2Λ : (2:ℝ) ≤ (a:ℝ) / c) :
    θ * (∫ ω in mm..1, min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω))
    + (1 - θ) * (∫ ω in mm..W, min (∑ j ∈ Finset.Ico 1 h,
          2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω)
        (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0
          + ∑ j ∈ Finset.Ico 1 h,
            2 * BBx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω))
      + (∫ ω in (5 / 4 : ℝ)..2, AxaySO.T2f (Finset.Ico 1 h) (fmC a c m col σ)
          (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j))
          (fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) ω)
      ≤ (∫ ω in mm..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in mm..((a:ℝ) / c),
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
  have hb : ∀ ω ∈ Icc mm Λ, 0 ≤ RP ω ∧ RP ω ≤ S.card * (2 * Λ)
      ∧ 0 ≤ BP ω ∧ BP ω ≤ S.card * (2 * Λ) := by
    intro ω hω
    have h0 : 0 ≤ ω := hm0.trans hω.1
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
  have hsplit := T2_split_intM mY mRP mBP hm0 hmW hW hm1 (by norm_num) (by norm_num) h2Λ hθ0 hθ1 hb
  have eRP : ∀ ω, ∑ j ∈ S, 2 * RRx (fmC a c m col σ j)
      (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω = RP ω := fun ω =>
    Finset.sum_congr rfl (fun j _ => by rw [RRx_orient (c * m) col σ j ω]; rfl)
  have eBP : ∀ ω, ∑ j ∈ S, 2 * BBx (fmC a c m col σ j)
      (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω = BP ω := fun ω =>
    Finset.sum_congr rfl (fun j _ => by rw [BBx_orient (c * m) col σ j ω, BBx_comm]; rfl)
  have e0 : (∫ ω in mm..1, min (max (Y ω) 0)
          (∑ j ∈ S, 2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω))
      = ∫ ω in mm..1, min (max (Y ω) 0) (RP ω) :=
    intervalIntegral.integral_congr (fun ω _ => by simp only [eRP])
  have e1 : (∫ ω in mm..W, min (∑ j ∈ S,
          2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω)
        (max (Y ω) 0 + ∑ j ∈ S,
            2 * BBx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω))
      = ∫ ω in mm..W, min (RP ω) (max (Y ω) 0 + BP ω) :=
    intervalIntegral.integral_congr (fun ω _ => by simp only [eRP, eBP])
  have e2 : (∫ ω in (5 / 4 : ℝ)..2, AxaySO.T2f S (fmC a c m col σ)
          (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j)) Y ω)
      = ∫ ω in (5 / 4 : ℝ)..2, min (max (Y ω) 0) (RP ω) :=
    intervalIntegral.integral_congr (fun ω _ => by
      unfold AxaySO.T2f; rw [Finset.mul_sum, eRP])
  rw [e0, e1, e2]
  exact hsplit


/-- **(★), even c, centered at `mm`, with the share `1 − 1/h` of the joint min (`h ≥ 3`).** -/
theorem star_evenDM (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh2 : 3 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {mm ε₁ : ℝ} (hmm : 12 / 13 ≤ mm) (hmm1 : mm ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8) {E P : ℝ → ℝ} (hEm : Measurable E) (hPm : Measurable P)
    (iE : IntervalIntegrable E volume (mm - (c:ℝ) * mm / (a + c)) mm)
    (hE0 : ∀ ω ∈ Icc (mm - (c:ℝ) * mm / (a + c)) mm, 0 ≤ E ω)
    (hPE : ∀ ω ∈ Icc (mm - (c:ℝ) * mm / (a + c)) mm, mm - ω - E ω ≤ P ω)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - ε₁) ≤ (BB (rC a c c (c * m) col) (mm + t)
        + BB (rC a c h (c * m) col) (mm + t))
        - (RR (rC a c c (c * m) col) (mm + t) + RR (rC a c h (c * m) col) (mm + t))) :
    ∑ j ∈ Finset.Ico 1 h, 2 * (∫ s in (0:ℝ)..(mm - 3 / 4),
        (1 - μpC a c m col σ j (mm - s)) * Q (fmC a c m col σ j) (min s ((c:ℝ) * mm / (a + c)))) / a
      ≤ (∑ j ∈ Finset.Ico 1 h, 2 / (c:ℝ) * (∫ ω in (0:ℝ)..(1 / ((a:ℝ) / c)),
            muR (μpC a c m col σ j) ((a:ℝ) / c * ω) * Q (fmC a c m col σ j) ω))
        + (∫ ω in (mm - (c:ℝ) * mm / (a + c))..mm, min (max (P ω) 0)
            (YhbC (Finset.Ico 1 h) a (qpC a c m col σ) (fmC a c m col σ) mm ω))
        + (∫ ω in (mm - (c:ℝ) * mm / (a + c))..mm, E ω)
        + (1 - 1 / (h:ℝ)) * ∫ ω in mm..(mm + (ε₁ + (c:ℝ) * mm / (a + c))), min (∑ j ∈ Finset.Ico 1 h,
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
  set t₀ : ℝ := (c:ℝ) * mm / (a + c) with ht₀
  have hmm0 : 0 < mm := by linarith
  have ht0p : 0 < t₀ := by positivity
  have ht0s : t₀ ≤ 1 / 200 := by
    rw [ht₀, div_le_iff₀ hac]; nlinarith
  have hμ : ∀ j ∈ S, Col (μpC a c m col σ j) := fun j _ => col_muC a c _ _ col
  have hq : ∀ j ∈ S, Col (qpC a c m col σ j) := fun j hj =>
    col_qC hco (plC_memE hch σ hj).1 (plC_memE hch σ hj).2 hca ha2 _ col
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_memE hch σ hj).1 (mnC_memE hch σ hj).2 hca ha2 _ col
  have hp : ∀ j ∈ S, Col (rd a (μpC a c m col σ j) (qpC a c m col σ j)) := fun j hj =>
    Col.rd ha1 (hμ j hj) (hq j hj)
  have hhb : ∀ j ∈ S, Col (hbF a (qpC a c m col σ j) mm) := fun j hj => col_hbF ha1 (hq j hj) mm
  have hR : ∀ j ∈ S, Col (muR (μpC a c m col σ j)) := fun j hj => col_muR (hμ j hj)
  have hν : ∀ j ∈ S, Col (fun x => 1 - μpC a c m col σ j x) := fun j hj => (hμ j hj).compl
  set n : ℝ := (h:ℝ) - 1 with hn
  have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hcard : (S.card : ℝ) ≤ n := by
    simp only [hS, Nat.card_Ico]
    rw [Nat.cast_sub (by omega : 1 ≤ h)]; simp [hn]
  have hn0 : 0 < n := by
    have : (3:ℝ) ≤ h := by exact_mod_cast hh2
    rw [hn]; linarith
  have hhR : (3:ℝ) ≤ h := by exact_mod_cast hh2
  have hk0 : 0 < 1 - 1 / (h:ℝ) := by
    have : 1 / (h:ℝ) ≤ 1 / 3 := by gcongr
    linarith
  have ekc : (1 - 1 / (h:ℝ)) * c = 2 * n := by
    rw [hcR, hn]; field_simp
  have hnk : 2 * n ≤ (1 - 1 / (h:ℝ)) * c := by rw [ekc]
  have hck : 4 ≤ (1 - 1 / (h:ℝ)) * c := by rw [ekc, hn]; linarith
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
  have hX : ∀ σ' ∈ Icc 1 (s₀ + 2), 2 * t₀ * (σ' - 1 - s₀) ≤ Y (mm + t₀ * (σ' - 1)) := by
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
  have hst := pairs_star_realM S (r := fmC a c m col σ)
    (p := fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j)) (q := qpC a c m col σ)
    (hb := fun j => hbF a (qpC a c m col σ j) mm) (μ := fun j => muR (μpC a c m col σ j))
    (ν := fun j x => 1 - μpC a c m col σ j x) hf hp hq hhb hR hν
    (a := (a:ℝ)) (c := (c:ℝ)) (t₀ := t₀) (mm := mm) (Λ := (a:ℝ) / c) (T := 1 / ((a:ℝ) / c))
    (s₀ := s₀) (n := n) (by linarith) hc4 rfl rfl hmm0 hmm1
    (by linarith) (by rw [div_le_div_iff_of_pos_right (by positivity)]; linarith)
    (fun j _ x hx => muR_one (by nlinarith [hx.2]))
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
      have h1 : 3 / 4 < y := by linarith [hy.1, ht0s, hmm]
      simp [h1, hy.2])
    hs0 hn0 (by rw [hn, hcR]; linarith) hcard (kp := 1 - 1 / (h:ℝ)) hk0 hnk hck mY hPm hEm iE hE0 hX hPE
  have eT : mm + t₀ * (s₀ + 1) = mm + (ε₁ + t₀) := by rw [mul_add, hts₀]; ring
  rw [eT] at hst
  have eL : ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(mm - 3 / 4),
        (1 - μpC a c m col σ j (mm - s)) * Q (fmC a c m col σ j) (min s t₀)) / a
      = ∑ j ∈ S, 2 / (a:ℝ) * (∫ s in (0:ℝ)..(mm - 3 / 4),
        (1 - μpC a c m col σ j (mm - s)) * Q (fmC a c m col σ j) (min s t₀)) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [eL]
  exact hst


set_option maxHeartbeats 4000000 in
/-- **the pair side, even c, threshold side `γ < 1/2`, centered at `mm ∈ [γ, 2γ]` (`h ≥ 3`).**
  As `pair_side_even_ge`, with all windows moved from `1` to `mm`, `T₁` on `[0, mm]`, `T₂, T₂'` on
  `[mm, Λ]`, and a share `1/h` of the plain `T₂` on `[mm, 1]` left on the left side (it pays for
  the blue loss of the self link). With
  `t₀ = c/(a + c)`, `η = 32(h − 1)t₀/c`, `P = (Pf r_c + Pf r_h)/2`:
    `(h − 1)·c/(a(a + c)) − (4/3)∫_γ^1 ρ − 2∫_{1−t₀}^1 ρ − (self blue below 1/Λ, both classes)
       − (h − 1)(2c/a²)(t₀ + η)²/2 + (1/100)Σβ ≤ T₁ + T₂ + T₂' + (pair shares of T₃)`. -/
theorem pair_side_even_lt (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hh2 : 3 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ρ : ℝ → ℝ}
    {γ mm x₁ ε₁ : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ mm) (hm2 : mm ≤ 2 * γ) (hmm : 12 / 13 ≤ mm) (hmm1 : mm ≤ 1)
    (hγ1 : γ ≤ 3 / 4)
    (iρ : IntervalIntegrable ρ volume γ mm)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) mm ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hP : ∀ ω ∈ Icc γ mm, (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
        = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ mm, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ mm, ρ ω ≤ 2 * γ - ω)
    (hneg : ∀ ω ∈ Icc mm 1, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6),
        2 * (t - ε₁) ≤ -(Pf (rC a c c (c * m) col) (mm + t) + Pf (rC a c h (c * m) col) (mm + t))) :
    ((c:ℝ) - 2) / 2 * ((c:ℝ) * mm ^ 2 / ((a:ℝ) * (a + c)))
        - (4 / 3) * (∫ ω in γ..mm, ρ ω)
        - 2 * (∫ ω in (mm - (c:ℝ) * mm / (a + c))..mm, ρ ω)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * mm / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) * mm / (a + c)) / c) ^ 2 / 2))
        + 1 / 100 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
            + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4))
        + 1 / (h:ℝ) * (∫ ω in mm..1, min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
      ≤ (∫ ω in (0:ℝ)..mm, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in mm..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in mm..((a:ℝ) / c),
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
  have hh1 : (3:ℝ) ≤ h := by exact_mod_cast hh2
  have hmm0 : 0 < mm := by linarith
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
  set t₀ : ℝ := (c:ℝ) * mm / (a + c) with ht₀
  set ts : ℝ := (a:ℝ) * mm / (a + c) with hts
  set k : ℝ := (h:ℝ) - 1 with hk
  set η : ℝ := 32 * k * t₀ / c with hη
  have htse : ts = mm - t₀ := by rw [hts, ht₀]; field_simp; ring
  have ht0p : 0 < t₀ := by positivity
  have ht0s : t₀ ≤ 1 / 200 := by rw [ht₀, div_le_iff₀ hac]; nlinarith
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
  -- T₁, window part
  have h34 : 3 / 4 ≤ ts := by rw [htse]; linarith
  have h1 := T1_tsR S (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ha1 hμ hq hf
    cP.measurable (ε := ε) (Yx := Yx) (k := k) (fun _ => (5 / 4 : ℝ)) (fun _ => (2 : ℝ))
    hx₁0 hx₁γ hγm hm2 hmm1 (by rw [hcardR]) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) htse ht0p.le h34 hk0.le hηp hka iρ hYx
    hlow hYlo hP hρ0 hρD
  beta_reduce at h1
  rw [hcoef, Finset.sum_add_distrib, mul_add] at h1
  have hconst : (S.card : ℝ) * (64 * k / (a:ℝ) ^ 2 * (t₀ / η * ((t₀ + η) ^ 2 / 2)))
      = k * (2 * (c:ℝ) / (a:ℝ) ^ 2 * ((t₀ + η) ^ 2 / 2)) := by
    rw [hcardR, ← hcoef]; ring
  rw [hconst] at h1
  -- T₁ split
  have hA := T1_evenAM (m := m) hco hch hh hca ha2 col σ (mm := mm) ht0p.le (by linarith) hmm1 hneg
  rw [← hS] at hA
  -- (★)
  set E : ℝ → ℝ := fun ω => max (mm - ω - P ω) 0 with hEd
  have mE : Measurable E := ((measurable_const.sub measurable_id).sub cP.measurable).max
    measurable_const
  have hEρ : ∀ ω ∈ Icc (mm - t₀) mm, E ω ≤ 2 * ρ ω := by
    intro ω hω
    have hω' : ω ∈ Icc γ mm := ⟨by linarith [hω.1], hω.2⟩
    have := hP ω hω'
    have := hρ0 ω hω'
    simp only [hEd]
    apply max_le _ (by linarith)
    simp only [hPd] at this ⊢
    linarith
  have iρw : IntervalIntegrable ρ volume (mm - t₀) mm :=
    iρ.mono_set (by
      rw [Set.uIcc_of_le hγm, Set.uIcc_of_le (by linarith : mm - t₀ ≤ mm)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have iE : IntervalIntegrable E volume (mm - t₀) mm := by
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
  have hEint : (∫ ω in (mm - t₀)..mm, E ω) ≤ 2 * ∫ ω in (mm - t₀)..mm, ρ ω := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) iE (iρw.const_mul 2) hEρ
  have hD := star_evenDM (m := m) hco hch hh2 hca ha2 ha200 col σ hmm hmm1 hε₁0 hε₁ mE cP.measurable iE
    (fun ω _ => le_max_right _ _) (fun ω _ => by simp only [hEd]; linarith [le_max_left (mm - ω - P ω) 0])
    (fun t ht => by
      have := hXr t ht
      have e1 := RR_sub_BB hrc (mm + t)
      have e2 := RR_sub_BB hrh (mm + t)
      unfold Pf at this; linarith)
  rw [← hS] at hD
  -- T₂
  set W : ℝ := mm + (ε₁ + t₀) with hW
  have h2Λ : (2:ℝ) ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  have hθ0 : (0:ℝ) ≤ 1 / (h:ℝ) := by positivity
  have hθ1 : 1 / (h:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hB := T2_evenBM (m := m) hco hch hh hca ha2 col σ (W := W) (θ := 1 / (h:ℝ)) hmm0.le hmm1
    (by linarith) (by linarith) hθ0 hθ1 h2Λ
  have e1θ : 1 - 1 / (h:ℝ) = 1 - 1 / (h:ℝ) := rfl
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
    hf hfp (X := Y) mY (w := 5 / 4) (x := 1) (u := 5 / 4) (L := 2) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (fun ω hω => by rw [eY]; exact hX2 ω hω)
  have eTf : (∫ ω in (5 / 4 : ℝ)..2, AxaySO.T2f S (fmC a c m col σ)
        (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j)) Y ω)
      = ∫ ω in (5 / 4 : ℝ)..2, min (max (Y ω) 0)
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
  have hC := T3_evenC (m := m) hco hch hh hca ha2 col σ (mm := mm) hmm0.le hmm1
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
    (a := (a:ℝ)) (c := (c:ℝ)) (m := mm) (X₀ := x₁) (c1 := 2 * x₁) hc1 ha200
    (by rw [hcardR, hcR]; ring) hmm hmm1 hx₁0 hx₁ (by linarith) (by exact hε)
  beta_reduce at hpw
  rw [← hts] at hpw
  have hβj : ∀ j, 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) = β j := fun j => rfl
  simp only [hβj] at hpw
  have hIY := int_YloYhi S (μpC a c m col σ) (qpC a c m col σ) ha1 hμ hq (m := mm) (by linarith)
  have eA : ∀ j ∈ S, (∫ x in (0:ℝ)..mm, (2 * (c:ℝ) / (a:ℝ) ^ 2 * x * (1 - (1 - μpC a c m col σ j x))
        + 2 / (a:ℝ) * (mm - x) * (1 - μpC a c m col σ j x)))
      = 2 * ((c:ℝ) / (a:ℝ) ^ 2 * (∫ x in (0:ℝ)..mm, x * μpC a c m col σ j x))
        + 2 / (a:ℝ) * (∫ x in (0:ℝ)..mm, (1 - μpC a c m col σ j x) * (mm - x)) := by
    intro j hj
    have i1 : IntervalIntegrable (fun x => 2 * ((c:ℝ) / (a:ℝ) ^ 2) * (x * μpC a c m col σ j x))
        volume 0 mm :=
      ((ii_col (hμ j hj) 0 mm).continuousOn_mul continuousOn_id).const_mul _
    have i2 : IntervalIntegrable (fun x => 2 / (a:ℝ) * ((1 - μpC a c m col σ j x) * (mm - x)))
        volume 0 mm :=
      ((ii_col (hμ j hj).compl 0 mm).mul_continuousOn
        ((continuous_const.sub continuous_id).continuousOn)).const_mul _
    have e : (∫ x in (0:ℝ)..mm, (2 * (c:ℝ) / (a:ℝ) ^ 2 * x * (1 - (1 - μpC a c m col σ j x))
        + 2 / (a:ℝ) * (mm - x) * (1 - μpC a c m col σ j x)))
        = ∫ x in (0:ℝ)..mm, (2 * ((c:ℝ) / (a:ℝ) ^ 2) * (x * μpC a c m col σ j x)
          + 2 / (a:ℝ) * ((1 - μpC a c m col σ j x) * (mm - x))) :=
      intervalIntegral.integral_congr (fun x _ => by ring)
    rw [e, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have eSum : (∑ j ∈ S, ((∫ x in (0:ℝ)..mm, (2 * (c:ℝ) / (a:ℝ) ^ 2 * x
          * (1 - (1 - μpC a c m col σ j x)) + 2 / (a:ℝ) * (mm - x) * (1 - μpC a c m col σ j x)))
        + 2 * (1 - 1 / (a:ℝ)) * (∫ x in (0:ℝ)..(3 / 4), (1 - qpC a c m col σ j x) * (mm - x))))
      = 2 * (∑ j ∈ S, (c:ℝ) / (a:ℝ) ^ 2 * ∫ x in (0:ℝ)..mm, x * μpC a c m col σ j x)
        + ∑ j ∈ S, (2 / (a:ℝ) * (∫ x in (0:ℝ)..mm, (1 - μpC a c m col σ j x) * (mm - x))
          + 2 * (1 - 1 / (a:ℝ)) * ∫ x in (0:ℝ)..(3 / 4), (1 - qpC a c m col σ j x) * (mm - x)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [eA j hj]; ring
  have hramp : 8 * (max (ε - (2 * γ - mm) / 8) 0) ^ 2 ≤ 8 * (2 * ∑ j ∈ S, β j) ^ 2 := by
    rw [← hεd]
    have hε0 : 0 ≤ ε := by rw [hεd]; linarith only [hSβ0]
    have m0 : 0 ≤ max (ε - (2 * γ - mm) / 8) 0 := le_max_right _ _
    have m1 : max (ε - (2 * γ - mm) / 8) 0 ≤ ε := max_le (by linarith only [hm2]) hε0
    nlinarith
  have hYxx : x₁ * Yx = 2 * x₁ * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) x₁
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) x₁) := by
    rw [hYxd]; ring
  have eθ : (∫ ω in mm..1, min (max (Y ω) 0)
          (∑ j ∈ S, 2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω))
      = ∫ ω in mm..1, min (max (Y ω) 0)
          (∑ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
    intervalIntegral.integral_congr (fun ω _ => by
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by rw [RRx_orient (c * m) col σ j ω]; rfl))
  rw [eθ] at hB
  linarith only [h1, hA, hD, hEint, hB, hT2a, eTf, hrest, hC, hEp2, hmuR, hcβ, hpw, hIY, eSum,
    hramp, hYxx, hSβ0]

end AxayCO
