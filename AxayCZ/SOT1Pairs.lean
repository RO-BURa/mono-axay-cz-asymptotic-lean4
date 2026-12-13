/-
  AxayCZ.SOT1Pairs — T₁ from the three-way blue split, summed over pairs.

  For pairs `j ∈ S` with `r₊ = rd a μ⁺ q⁺` and `r₋ = f`, on `[0, m]` exactly
    `B = Σ 2 b₊ ∗ b₋ = Ylo + Yhi − Qm + Yhb`   (`BPC_eq`),
  `Ylo = 2Σ Q kl` (blue below ¾), `Yhi = 2Σ Q kh` (blue multiples on (¾, m]),
  `Qm = 2Σ (kl + kh) ∗ r₋` (the `−` red against the kept blue), `Yhb = 2Σ hb ∗ b₋ ≥ 0`.
  `T1_pairs`: `T1_bad_full` with these, and `∫₀^m ≤ ∫₀^1` (integrand `≥ 0`).
-/
import AxayCZ.SOT1Conc

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {κ : Type*}

def YloC (S : Finset κ) (a : ℝ) (μp qp : κ → ℝ → ℝ) (ω : ℝ) : ℝ :=
  2 * ∑ j ∈ S, Q (klF (rd a (μp j) (qp j))) ω
def YhiC (S : Finset κ) (a : ℝ) (μp : κ → ℝ → ℝ) (m ω : ℝ) : ℝ :=
  2 * ∑ j ∈ S, Q (khF a (μp j) m) ω
def QmC (S : Finset κ) (a : ℝ) (μp qp fm : κ → ℝ → ℝ) (m ω : ℝ) : ℝ :=
  2 * ∑ j ∈ S, RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j) ω
def YhbC (S : Finset κ) (a : ℝ) (qp fm : κ → ℝ → ℝ) (m ω : ℝ) : ℝ :=
  2 * ∑ j ∈ S, RRx (hbF a (qp j) m) (fun x => 1 - fm j x) ω
def BPC (S : Finset κ) (a : ℝ) (μp qp fm : κ → ℝ → ℝ) (ω : ℝ) : ℝ :=
  ∑ j ∈ S, 2 * BBx (rd a (μp j) (qp j)) (fm j) ω

variable (S : Finset κ) (μp qp fm : κ → ℝ → ℝ) {a : ℝ}

theorem BPC_eq (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {m ω : ℝ} (hω : 0 ≤ ω) (hωm : ω ≤ m) :
    BPC S a μp qp fm ω = YloC S a μp qp ω + YhiC S a μp m ω - QmC S a μp qp fm m ω
      + YhbC S a qp fm m ω := by
  have e : ∀ j ∈ S, 2 * BBx (rd a (μp j) (qp j)) (fm j) ω
      = 2 * Q (klF (rd a (μp j) (qp j))) ω + 2 * Q (khF a (μp j) m) ω
        - 2 * RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j) ω
        + 2 * RRx (hbF a (qp j) m) (fun x => 1 - fm j x) ω := by
    intro j hj
    rw [pair_blue_eq ha (hμ j hj) (hq j hj) (hf j hj) hω hωm,
      AxaySO.Q_add_fun (col_klF (Col.rd ha (hμ j hj) (hq j hj))) (col_khF ha (hμ j hj) m)]
    ring
  unfold BPC YloC YhiC QmC YhbC
  rw [Finset.sum_congr rfl e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

lemma BPC_nonneg (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ BPC S a μp qp fm ω :=
  Finset.sum_nonneg (fun j hj => mul_nonneg (by norm_num)
    (RRx_nonneg (Col.rd ha (hμ j hj) (hq j hj)).compl (hf j hj).compl hω))

lemma BPC_le (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {ω : ℝ} (hω : 0 ≤ ω) : BPC S a μp qp fm ω ≤ S.card * (2 * ω) := by
  unfold BPC
  have h : ∀ j ∈ S, 2 * BBx (rd a (μp j) (qp j)) (fm j) ω ≤ 2 * ω := fun j hj => by
    have := RRx_le (Col.rd ha (hμ j hj) (hq j hj)).compl (hf j hj).compl hω
    unfold BBx; linarith
  have := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at this; exact this

lemma QmC_nonneg (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {m ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ QmC S a μp qp fm m ω := by
  unfold QmC
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj =>
    RRx_nonneg (col_kk ha (hμ j hj) (hq j hj) m) (hf j hj) hω))

lemma QmC_le (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {m ω : ℝ} (hω : 0 ≤ ω) : QmC S a μp qp fm m ω ≤ 2 * (S.card * ω) := by
  unfold QmC
  have h : ∀ j ∈ S, RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j) ω ≤ ω :=
    fun j hj => RRx_le (col_kk ha (hμ j hj) (hq j hj) m) (hf j hj) hω
  have := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at this; linarith

lemma YhbC_nonneg (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {m ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ YhbC S a qp fm m ω := by
  unfold YhbC
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj =>
    RRx_nonneg (col_hbF ha (hq j hj) m) (hf j hj).compl hω))

lemma YhbC_le (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {m ω : ℝ} (hω : 0 ≤ ω) : YhbC S a qp fm m ω ≤ 2 * (S.card * ω) := by
  unfold YhbC
  have h : ∀ j ∈ S, RRx (hbF a (qp j) m) (fun x => 1 - fm j x) ω ≤ ω :=
    fun j hj => RRx_le (col_hbF ha (hq j hj) m) (hf j hj).compl hω
  have := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at this; linarith

lemma meas_BPC (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j)) :
    Measurable (BPC S a μp qp fm) := by
  have h : ∀ j ∈ S, Measurable (BBx (rd a (μp j) (qp j)) (fm j)) := fun j hj => by
    have hr := (Col.rd ha (hμ j hj) (hq j hj)).compl
    have hs := (hf j hj).compl
    unfold BBx
    exact measurable_RRx hr hs
  have e : BPC S a μp qp fm = fun ω => ∑ j ∈ S, 2 * BBx (rd a (μp j) (qp j)) (fm j) ω := rfl
  rw [e]
  exact Finset.measurable_sum _ (fun j hj => (h j hj).const_mul 2)

lemma meas_QmC (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    (m : ℝ) : Measurable (QmC S a μp qp fm m) := by
  unfold QmC
  exact measurable_const.mul (Finset.measurable_sum _ (fun j hj =>
    measurable_RRx (col_kk ha (hμ j hj) (hq j hj) m) (hf j hj)))

lemma meas_YhbC (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j)) (m : ℝ) :
    Measurable (YhbC S a qp fm m) := by
  unfold YhbC
  exact measurable_const.mul (Finset.measurable_sum _ (fun j hj =>
    measurable_RRx (col_hbF ha (hq j hj) m) (hf j hj).compl))

lemma cont_YloC (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) :
    Continuous (YloC S a μp qp) := by
  unfold YloC
  exact continuous_const.mul (continuous_finsetSum _ (fun j hj =>
    continuous_Q (col_klF (Col.rd ha (hμ j hj) (hq j hj)))))

lemma cont_YhiC (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (m : ℝ) :
    Continuous (YhiC S a μp m) := by
  unfold YhiC
  exact continuous_const.mul (continuous_finsetSum _ (fun j hj =>
    continuous_Q (col_khF ha (hμ j hj) m)))

/-- **T₁ on the pairs.** -/
theorem T1_pairs (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {P ρ : ℝ → ℝ} (hPm : Measurable P) {γ m x₁ ε Yh Yx : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ) (hm1 : m ≤ 1)
    (iρ : IntervalIntegrable ρ volume γ m)
    (hYx : ∀ ω ∈ Icc 0 x₁, YloC S a μp qp ω + YhiC S a μp m ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC S a μp qp ω + YhiC S a μp m ω ≤ P ω)
    (hYlo : ∀ ω ∈ Icc γ m, YloC S a μp qp ω ≤ ε) (hYhi : ∀ ω ∈ Icc γ m, YhiC S a μp m ω ≤ Yh)
    (hP : ∀ ω ∈ Icc γ m, P ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..m, (YloC S a μp qp ω + YhiC S a μp m ω)) - (∫ ω in (0:ℝ)..m, QmC S a μp qp fm m ω)
        - x₁ * Yx - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2 - 8 * (max (Yh - (2 * γ - m) / 8) 0) ^ 2
        - (4 / 3) * (∫ ω in γ..m, ρ ω)
        + ∫ ω in γ..m, min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)
      ≤ ∫ ω in (0:ℝ)..1, min (max (P ω) 0) (BPC S a μp qp fm ω) := by
  have hγ0 : 0 ≤ γ := le_trans hx₁0 hx₁γ
  have hm0 : 0 ≤ m := le_trans hγ0 hγm
  set F : ℝ → ℝ := fun ω => min (max (P ω) 0) (BPC S a μp qp fm ω) with hFdef
  have hFm : Measurable F := (hPm.max measurable_const).min (meas_BPC S μp qp fm ha hμ hq hf)
  have hF0 : ∀ ω, 0 ≤ ω → 0 ≤ F ω := fun ω hω =>
    le_min (le_max_right _ _) (BPC_nonneg S μp qp fm ha hμ hq hf hω)
  have hFle : ∀ ω, 0 ≤ ω → F ω ≤ S.card * (2 * ω) := fun ω hω =>
    (min_le_right _ _).trans (BPC_le S μp qp fm ha hμ hq hf hω)
  have iF : ∀ v, 0 ≤ v → IntervalIntegrable F volume 0 v := fun v hv =>
    ii_of_bound_on hFm hv (C := S.card * (2 * v)) (fun ω hω => by
      rw [abs_of_nonneg (hF0 ω hω.1)]
      have := hFle ω hω.1
      have : (S.card : ℝ) * (2 * ω) ≤ S.card * (2 * v) :=
        mul_le_mul_of_nonneg_left (by linarith [hω.2]) (Nat.cast_nonneg _)
      linarith)
  have iQ : IntervalIntegrable (QmC S a μp qp fm m) volume 0 m :=
    ii_of_bound_on (meas_QmC S μp qp fm ha hμ hq hf m) hm0 (C := 2 * (S.card * m))
      (fun ω hω => by
        rw [abs_of_nonneg (QmC_nonneg S μp qp fm ha hμ hq hf hω.1)]
        have := QmC_le S μp qp fm (m := m) ha hμ hq hf hω.1
        have : (S.card : ℝ) * ω ≤ S.card * m :=
          mul_le_mul_of_nonneg_left hω.2 (Nat.cast_nonneg _)
        linarith)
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
  have main := AxaySO.T1_bad_full (P := P) (B := BPC S a μp qp fm) (Ylo := YloC S a μp qp)
    (Yhi := YhiC S a μp m) (Qm := QmC S a μp qp fm m) (ρ := ρ) (Yhb := YhbC S a qp fm m)
    hx₁0 hx₁γ hγm hm2 (iF m hm0) ((cont_YloC S μp qp ha hμ hq).intervalIntegrable _ _)
    ((cont_YhiC S μp ha hμ m).intervalIntegrable _ _) iQ iρ
    (fun ω hω => by
      rw [BPC_eq S μp qp fm ha hμ hq hf hω.1 hω.2]
      linarith [YhbC_nonneg S qp fm (m := m) ha hq hf hω.1])
    (fun ω hω => QmC_nonneg S μp qp fm ha hμ hq hf hω.1)
    (fun ω hω => by
      unfold YloC YhiC
      have h1 : 0 ≤ ∑ j ∈ S, Q (klF (rd a (μp j) (qp j))) ω :=
        Finset.sum_nonneg (fun j hj => Q_nonneg (col_klF (Col.rd ha (hμ j hj) (hq j hj))) hω.1)
      have h2 : 0 ≤ ∑ j ∈ S, Q (khF a (μp j) m) ω :=
        Finset.sum_nonneg (fun j hj => Q_nonneg (col_khF ha (hμ j hj) m) hω.1)
      linarith)
    hYx hlow hYlo hYhi hP hρ0 hρD
    (fun ω hω => by
      rw [BPC_eq S μp qp fm ha hμ hq hf (le_trans hγ0 hω.1) hω.2]; linarith)
    iM
  have hext : ∫ ω in (0:ℝ)..m, F ω ≤ ∫ ω in (0:ℝ)..1, F ω := by
    have i2 : IntervalIntegrable F volume m 1 := (iF 1 (by norm_num)).mono_set (by
        rw [uIcc_of_le hm1, uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
        exact Icc_subset_Icc hm0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF m hm0) i2]
    have : 0 ≤ ∫ ω in m..1, F ω :=
      intervalIntegral.integral_nonneg hm1 (fun ω hω => hF0 ω (le_trans hm0 hω.1))
    linarith
  exact le_trans main hext

end AxayCO
