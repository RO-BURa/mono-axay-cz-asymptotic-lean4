/-
  AxayCZ.SOT1PairsNet — `T1_pairs` with the high ramp on NET window multiples.

  `T1_pairs_net`: the ramp `8(Yh − (2γ−m)/8)₊²` of `T1_pairs` is replaced by
  `(64k/a²) Σ_j shareP_j`, `shareP_j = ∫₀^{m−¾} (1 − μ₊ⱼ(m − s))(s − Q₋ⱼ(min(s, ξⱼ)))`,
  i.e. `(32k/a)·` the window share (depth `t₀ = 0`).  No bound on `YhiC` is needed.
-/
import AxayCZ.SOT1Pairs
import AxayCZ.SOT1RampNet

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {κ : Type*}

variable (S : Finset κ) (μp qp fm : κ → ℝ → ℝ) {a : ℝ}

/-- `YhiC − QmC` is at most `2Σ_j (Q kh_j − RRx(kh_j, f_j))`, each term `≥ 0`. -/
lemma net_sum_bound (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {m ω : ℝ} (hω : 0 ≤ ω) :
    YhiC S a μp m ω - QmC S a μp qp fm m ω
      ≤ 2 * ∑ j ∈ S, (Q (khF a (μp j) m) ω - RRx (khF a (μp j) m) (fm j) ω) := by
  unfold YhiC QmC
  have h : ∀ j ∈ S, RRx (khF a (μp j) m) (fm j) ω
      ≤ RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j) ω := by
    intro j hj
    apply RRx_mono (col_khF ha (hμ j hj) m) (col_kk ha (hμ j hj) (hq j hj) m) (hf j hj) (hf j hj)
      (fun x => by linarith [(col_klF (Col.rd ha (hμ j hj) (hq j hj))).nonneg x]) (fun x => le_rfl) hω
  have := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib]
  linarith

/-- the high net ramp constant -/
lemma net_sup (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {m ω k : ℝ} (ξs : κ → ℝ) (hm : 3 / 4 ≤ m) (hω0 : 0 ≤ ω)
    (hωm : ω ≤ m) (hcard : (S.card : ℝ) ≤ k) (hξ : ∀ j ∈ S, 0 ≤ ξs j) :
    YhiC S a μp m ω - QmC S a μp qp fm m ω
      ≤ Real.sqrt (8 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)) := by
  have ha0 : 0 < a := by linarith
  set x : κ → ℝ := fun j => Q (khF a (μp j) m) ω - RRx (khF a (μp j) m) (fm j) ω with hx
  have hx0 : ∀ j ∈ S, 0 ≤ x j := fun j hj => by
    simp only [hx]; linarith [RRx_le_Q (col_khF ha (hμ j hj) m) (hf j hj) hω0]
  have hb := net_sum_bound S μp qp fm ha hμ hq hf (m := m) hω0
  have hsq : ∀ j ∈ S, x j ^ 2 ≤ 2 / a ^ 2 * shareP (μp j) (fm j) m (ξs j) := fun j hj =>
    net_pair ha (hμ j hj) (hf j hj) hm hω0 hωm (hξ j hj)
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := x)
  have hsum := Finset.sum_le_sum hsq
  rw [← Finset.mul_sum] at hsum
  have hS0 : 0 ≤ ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j) :=
    Finset.sum_nonneg (fun j hj => shareP_nonneg (hμ j hj) (hf j hj) hm (hξ j hj))
  have hsumx0 : 0 ≤ ∑ j ∈ S, x j := Finset.sum_nonneg hx0
  have hsqsum : (2 * ∑ j ∈ S, x j) ^ 2 ≤ 8 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j) := by
    have h1 : (2 * ∑ j ∈ S, x j) ^ 2 = 4 * (∑ j ∈ S, x j) ^ 2 := by ring
    have h2 : (S.card : ℝ) * ∑ j ∈ S, x j ^ 2 ≤ k * ∑ j ∈ S, x j ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have hk0 : 0 ≤ k := le_trans (Nat.cast_nonneg _) hcard
    have h3 : k * ∑ j ∈ S, x j ^ 2 ≤ k * (2 / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)) :=
      mul_le_mul_of_nonneg_left hsum hk0
    have h4 : 8 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)
        = 4 * (k * (2 / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j))) := by
      field_simp; ring
    rw [h1, h4]
    have : (∑ j ∈ S, x j) ^ 2 ≤ k * (2 / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)) := by
      have := hcs; push_cast at this; linarith
    linarith
  have hle : 2 * ∑ j ∈ S, x j ≤ Real.sqrt (8 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)) :=
    Real.le_sqrt_of_sq_le hsqsum
  linarith

/-- **T₁ on the pairs, net high ramp.** -/
theorem T1_pairs_net (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {P ρ : ℝ → ℝ} (hPm : Measurable P) {γ m x₁ ε Yx k : ℝ} (ξs : κ → ℝ)
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ) (hm1 : m ≤ 1)
    (hm34 : 3 / 4 ≤ m) (hcard : (S.card : ℝ) ≤ k) (hξ : ∀ j ∈ S, 0 ≤ ξs j)
    (iρ : IntervalIntegrable ρ volume γ m)
    (hYx : ∀ ω ∈ Icc 0 x₁, YloC S a μp qp ω + YhiC S a μp m ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC S a μp qp ω + YhiC S a μp m ω ≤ P ω)
    (hYlo : ∀ ω ∈ Icc γ m, YloC S a μp qp ω ≤ ε)
    (hP : ∀ ω ∈ Icc γ m, P ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..m, (YloC S a μp qp ω + YhiC S a μp m ω)) - (∫ ω in (0:ℝ)..m, QmC S a μp qp fm m ω)
        - x₁ * Yx - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2 - 64 * k / a ^ 2 * (∑ j ∈ S, shareP (μp j) (fm j) m (ξs j))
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
  set Yh : ℝ := Real.sqrt (8 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)) with hYhdef
  have iY2 : IntervalIntegrable (fun ω => YhiC S a μp m ω - QmC S a μp qp fm m ω) volume 0 m :=
    ((cont_YhiC S μp ha hμ m).intervalIntegrable _ _).sub iQ
  have hnet : ∀ ω ∈ Icc 0 m, 0 ≤ YloC S a μp qp ω + (YhiC S a μp m ω - QmC S a μp qp fm m ω) := by
    intro ω hω
    have hb := net_sum_bound S μp qp fm ha hμ hq hf (m := m) hω.1
    unfold YloC YhiC QmC
    have hR : ∀ j ∈ S, RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j) ω
        ≤ Q (klF (rd a (μp j) (qp j))) ω + Q (khF a (μp j) m) ω := by
      intro j hj
      rw [← AxaySO.Q_add_fun (col_klF (Col.rd ha (hμ j hj) (hq j hj))) (col_khF ha (hμ j hj) m)]
      exact RRx_le_Q (col_kk ha (hμ j hj) (hq j hj) m) (hf j hj) hω.1
    have := Finset.sum_le_sum hR
    rw [Finset.sum_add_distrib] at this
    linarith
  have hQ0' : ∀ ω ∈ Icc 0 m, 0 ≤ QmC S a μp qp fm m ω := fun ω hω => QmC_nonneg S μp qp fm ha hμ hq hf hω.1
  have main := AxaySO.T1_bad_full (P := P) (B := BPC S a μp qp fm) (Ylo := YloC S a μp qp)
    (Yhi := fun ω => YhiC S a μp m ω - QmC S a μp qp fm m ω) (Qm := fun _ => (0:ℝ)) (ρ := ρ)
    (Yhb := YhbC S a qp fm m) (Yh := Yh)
    hx₁0 hx₁γ hγm hm2 (iF m hm0) ((cont_YloC S μp qp ha hμ hq).intervalIntegrable _ _)
    iY2 intervalIntegrable_const iρ
    (fun ω hω => by
      rw [BPC_eq S μp qp fm ha hμ hq hf hω.1 hω.2]
      linarith [YhbC_nonneg S qp fm (m := m) ha hq hf hω.1])
    (fun ω hω => le_refl _)
    (fun ω hω => hnet ω ⟨hω.1, le_trans hω.2 (le_trans hx₁γ hγm)⟩)
    (fun ω hω => by
      have := hYx ω hω
      have := hQ0' ω ⟨hω.1, le_trans hω.2 (le_trans hx₁γ hγm)⟩
      linarith)
    (fun ω hω => by
      have := hlow ω hω
      have := hQ0' ω ⟨le_trans hx₁0 hω.1, le_trans hω.2 hγm⟩
      linarith)
    hYlo
    (fun ω hω => net_sup S μp qp fm ha hμ hq hf ξs hm34 (le_trans hγ0 hω.1) hω.2 hcard hξ)
    hP hρ0 hρD
    (fun ω hω => by
      rw [BPC_eq S μp qp fm ha hμ hq hf (le_trans hγ0 hω.1) hω.2]; linarith)
    iM
  have hS0 : 0 ≤ ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j) :=
    Finset.sum_nonneg (fun j hj => shareP_nonneg (hμ j hj) (hf j hj) hm34 (hξ j hj))
  have hk0 : 0 ≤ k := le_trans (Nat.cast_nonneg _) hcard
  have hYh2 : Yh ^ 2 = 8 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j) :=
    Real.sq_sqrt (by positivity)
  have hYh0 : 0 ≤ Yh := Real.sqrt_nonneg _
  have hramp : 8 * (max (Yh - (2 * γ - m) / 8) 0) ^ 2
      ≤ 64 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j) := by
    have hd : 0 ≤ (2 * γ - m) / 8 := by linarith
    have h1 : max (Yh - (2 * γ - m) / 8) 0 ≤ Yh := max_le (by linarith) hYh0
    have h2 : 0 ≤ max (Yh - (2 * γ - m) / 8) 0 := le_max_right _ _
    have : (max (Yh - (2 * γ - m) / 8) 0) ^ 2 ≤ Yh ^ 2 := pow_le_pow_left₀ h2 h1 2
    rw [hYh2] at this
    have e : 64 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)
        = 8 * (8 * k / a ^ 2 * ∑ j ∈ S, shareP (μp j) (fm j) m (ξs j)) := by ring
    rw [e]; linarith
  have hlin : (∫ ω in (0:ℝ)..m, (YloC S a μp qp ω + (YhiC S a μp m ω - QmC S a μp qp fm m ω)))
      = (∫ ω in (0:ℝ)..m, (YloC S a μp qp ω + YhiC S a μp m ω)) - ∫ ω in (0:ℝ)..m, QmC S a μp qp fm m ω := by
    have iL := (cont_YloC S μp qp ha hμ hq).intervalIntegrable (μ := volume) 0 m
    have iH := (cont_YhiC S μp ha hμ m).intervalIntegrable (μ := volume) 0 m
    rw [← intervalIntegral.integral_sub (iL.add iH) iQ]
    congr 1; funext ω; ring
  rw [hlin] at main
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, sub_zero] at main
  have hext : ∫ ω in (0:ℝ)..m, F ω ≤ ∫ ω in (0:ℝ)..1, F ω := by
    have i2 : IntervalIntegrable F volume m 1 := (iF 1 (by norm_num)).mono_set (by
        rw [uIcc_of_le hm1, uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
        exact Icc_subset_Icc hm0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF m hm0) i2]
    have : 0 ≤ ∫ ω in m..1, F ω :=
      intervalIntegral.integral_nonneg hm1 (fun ω hω => hF0 ω (le_trans hm0 hω.1))
    linarith
  linarith

end AxayCO
