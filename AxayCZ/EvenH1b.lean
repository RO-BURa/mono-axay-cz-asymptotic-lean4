/-
  AxayCZ.EvenH1b — (H1) for even c = 2h: the failure cost and the window theorem.

  `E2_le_JK`: E2_Λ(r_c, r_h) ≤ JK (the coupled ledger is a mixture, hence ≥ min(RR2, BB2)).
  `even_H1`: if BBall(x0) ≤ RRall(x0) (H1 fails at x0) and the mean self class is far-red small
  (`far_red_small_even` at γ = 1/2), the even ledger is at least w·(x0 − w − 2M), M = 3/2 + Λ/8,
  for every window width w with c·w ≤ x0 − w − 2M.
  `even_H1_window`: from RedFirst(avg(q_c, q_h)) at Λ/2 with 0.48 ≤ b ≤ 0.53, e + 1/a ≤ 1/25,
  Λ = a/c ≥ 200 and ledger ≤ 1/c, RRall(x0) < BBall(x0) for all x0 ∈ [Λ/2, Λ]
  (window w = (x0 − 3 − Λ/4)/(c + 1), failure cost c·w² > 1/c).
  Prepared with an AI Assistant.
-/
import AxayCZ.EvenH1

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma E2_le_JK {A Λ : ℝ} {μ0 q0 μ1 q1 ρ : ℝ → ℝ} (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1)
    (hq1 : Col q1) (hρ : Col ρ) (hA : 1 ≤ A) (hΛ : 0 ≤ Λ) :
    E2 Λ (rd A μ0 q0) (rd A μ1 q1) ≤ AxayCK.JK A Λ μ0 q0 μ1 q1 ρ := by
  have hr0 := Col.rd hA hμ0 hq0
  have hr1 := Col.rd hA hμ1 hq1
  unfold E2 AxayCK.JK
  apply intervalIntegral.integral_mono_on hΛ (ii_min2 hr0 hr1 le_rfl hΛ)
    (AxayCK.ii_cost2K (Col.avg hμ0 hμ1) hρ hr0 hr1 le_rfl hΛ)
  intro ω _
  exact AxayCK.cost2_ge_minK (Λ := Λ) (Col.avg hμ0 hμ1) hρ ω

/-- **(H1) for even c: a failure at `x0` costs the even ledger at least `w·(x0 − w − 2M)`.** -/
theorem even_H1 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {x0 w : ℝ} (hΛ : 200 ≤ (a:ℝ) / c)
    (hβ : 1 / 2 - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) (1 / 2) ≤ (1 / 2) / 8)
    (hG : Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c / 2) ≤ 1 / 2 + 1)
    (hE : E2 ((a:ℝ) / c) (rC a c c (c * m) col) (rC a c h (c * m) col) ≤ 1)
    (hx0 : x0 ≤ (a:ℝ) / c)
    (hfail : BBall a c (c * m) col x0 ≤ RRall a c (c * m) col x0)
    (hw : 0 ≤ w) (hu : 1 < x0 - w)
    (hS : (c:ℝ) * w ≤ x0 - w - 2 * (1 / 2 + 1 + (a:ℝ) / c / 8)) :
    w * (x0 - w - 2 * (1 / 2 + 1 + (a:ℝ) / c / 8))
      ≤ (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) := by
  have hc : 1 ≤ c := by omega
  have hch' : c ≠ h := by omega
  set Λ : ℝ := (a:ℝ) / c with hΛdef
  set M : ℝ := 1 / 2 + 1 + Λ / 8 with hMdef
  set I := Finset.Ico 1 (c + 1) with hI
  set T : Finset ℕ := {c, h} with hT
  have hTI : T ⊆ I := by
    intro i hi; rw [hT, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [hI, Finset.mem_Ico]; omega
  have hr : ∀ i, Col (rI a c (c * m) col i) := col_rI hco hc hca ha2 (c * m) col
  have hself : ∀ i ∈ T, sI c i = i := by
    intro i hi; rw [hT, Finset.mem_insert, Finset.mem_singleton] at hi
    unfold sI; split_ifs with hic <;> omega
  have hcc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hhh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hIc : (I.card : ℝ) = c := by rw [hI, Nat.card_Ico]; simp
  have hTc : (T.card : ℝ) = 2 := by rw [hT, Finset.card_pair hch']; norm_num
  -- the mean self class is far-red small
  have hfar := far_red_small_even hcc hhh hΛ (c := 1 / 2) (by norm_num) (le_refl _) hβ hG hE
  have hmono := Q_mono (Col.avg hcc hhh) hx0
  have hM : ∑ i ∈ T, Q (rI a c (c * m) col i) x0 ≤ (T.card : ℝ) * M := by
    rw [hTc, hT, Finset.sum_pair hch', rI_of hc le_rfl, rI_of hh (by omega)]
    have := Q_avg hcc hhh x0
    have := Q_avg hcc hhh Λ
    have := Q_avg hcc hhh (Λ / 2)
    rw [hMdef]
    linarith
  have hred : 0 ≤ ∑ i ∈ I, Px (rI a c (c * m) col i) (rI a c (c * m) col (sI c i)) x0 := by
    have e : ∑ i ∈ I, Px (rI a c (c * m) col i) (rI a c (c * m) col (sI c i)) x0
        = RRt I (rI a c (c * m) col) (sI c) x0 - BBt I (rI a c (c * m) col) (sI c) x0 := by
      unfold RRt BBt
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (RRx_sub_BBx (hr i) (hr (sI c i)) x0).symm
    rw [e, RRall_eq_RRt hc, BBall_eq_BBt hc]
    linarith
  have hmain := H1_integral_sum I T hTI (rI a c (c * m) col) (sI c) hr hself
    (x0 := x0) (h := w) (M := M) hM hred hw (by linarith)
    (by rw [hIc, hTc]; linarith)
  rw [hTc] at hmain
  have hwin := ledger_ge_windowE hco hch hh hca ha2 m col hu (by linarith) hx0
  have heq : (∫ ω in (x0 - w)..x0, min (RRt I (rI a c (c * m) col) (sI c) ω)
      (BBt I (rI a c (c * m) col) (sI c) ω))
      = ∫ ω in (x0 - w)..x0, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω) := by
    congr 1; ext ω; rw [RRall_eq_RRt hc, BBall_eq_BBt hc]
  have hfin : w * (2 * (x0 - w - 2 * M) / 2) = w * (x0 - w - 2 * M) := by ring
  linarith

/-- **(H1) on the window `[Λ/2, Λ]` for even c (red-first mean self class).** -/
theorem even_H1_window (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {b e x0 : ℝ} (hΛ : 200 ≤ (a:ℝ) / c)
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b e)
    (hb1 : 48 / 100 ≤ b) (hb2 : b ≤ 53 / 100) (he : e + 1 / (a:ℝ) ≤ 1 / 25)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ 1 / (c:ℝ))
    (hx1 : (a:ℝ) / c / 2 ≤ x0) (hx2 : x0 ≤ (a:ℝ) / c) :
    RRall a c (c * m) col x0 < BBall a c (c * m) col x0 := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have hc2 : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hchr : (c:ℝ) = 2 * h := by rw [hch]; push_cast; ring
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have ha0 : (0:ℝ) < a := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛdef
  have hμc := col_muC a c c (c * m) col
  have hμh := col_muC a c h (c * m) col
  have hqc := col_qC hco hc le_rfl hca ha2 (c * m) col
  have hqh := col_qC hco hh (by omega) hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hrd : avg (rC a c c (c * m) col) (rC a c h (c * m) col)
      = rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
          (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) := by
    funext x; simp only [avg, rC, rd]; ring
  -- far-red hypotheses at γ = 1/2 for the mean
  have hG0 := hG_of_rf (A := (a:ℝ)) (Col.avg hμc hμh) (Col.avg hqc hqh) ha1 hRF
  rw [← hrd] at hG0
  have hLa : (1 / (a:ℝ)) * (Λ / 2) ≤ 1 / 2 := by
    rw [hΛdef]
    have : (1 / (a:ℝ)) * ((a:ℝ) / c / 2) = 1 / (2 * c) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hea : 0 ≤ 1 / (a:ℝ) := by positivity
  have he0 : e ≤ 1 / 25 := by linarith
  have hG : Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) (Λ / 2) ≤ 1 / 2 + 1 := by
    linarith
  have hβ0 := hβ_of_rf (A := (a:ℝ)) (Col.avg hμc hμh) (Col.avg hqc hqh) ha1 hRF hb1 (by linarith)
  rw [← hrd] at hβ0
  have hβ : 1 / 2 - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) (1 / 2) ≤ (1 / 2) / 8 := by
    have : (1 / (a:ℝ)) * (1 / 2) ≤ 1 / (a:ℝ) := by nlinarith
    linarith
  -- E2 from the ledger
  have hLP : 0 ≤ ∑ j ∈ Finset.Ico 1 h, LPe2 Λ c (muC a c j (c * m) col)
      (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
      (muC a c c (c * m) col) (muC a c h (c * m) col) := by
    apply Finset.sum_nonneg; intro j hj; simp only [Finset.mem_Ico] at hj
    unfold LPe2
    apply intervalIntegral.integral_nonneg (by positivity)
    intro ω hω
    exact add_nonneg (costPe_nonneg hc1 (col_muC a c j (c * m) col)
      (col_muC a c (c - j) (c * m) col) hν (hrc c hc le_rfl) (hrc h hh (by omega))
      (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω.1)
      (exE_nonneg hc1 hμc hμh (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω.1)
  have hJK : AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
      (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col) ≤ 1 := by
    by_contra hh'
    rw [not_le] at hh'
    have h3 := mul_lt_mul_of_pos_left hh' (show (0:ℝ) < 2 / (h:ℝ) by positivity)
    have h4 : 1 / (c:ℝ) < 2 / (h:ℝ) * 1 := by
      rw [hchr, mul_one, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hE : E2 Λ (rC a c c (c * m) col) (rC a c h (c * m) col) ≤ 1 :=
    (E2_le_JK (A := (a:ℝ)) (Λ := Λ) hμc hqc hμh hqh hν ha1 (by positivity)).trans hJK
  -- the window
  set w := (x0 - 3 - Λ / 4) / ((c:ℝ) + 1) with hwdef
  have h2c : (0:ℝ) < (c:ℝ) + 1 := by linarith
  have hwe : w * ((c:ℝ) + 1) = x0 - 3 - Λ / 4 := by rw [hwdef]; field_simp
  have hcw' : (c:ℝ) * w + w = x0 - 3 - Λ / 4 := by rw [← hwe]; ring
  have hD0 : 47 ≤ x0 - 3 - Λ / 4 := by linarith
  have hw0 : 0 ≤ w := by rw [hwdef]; apply div_nonneg (by linarith) h2c.le
  have h2w : 2 * w ≤ (c:ℝ) * w := mul_le_mul_of_nonneg_right hc2 hw0
  have hwx : 3 * w ≤ x0 := by linarith
  have hu : 1 < x0 - w := by linarith
  have hS : (c:ℝ) * w ≤ x0 - w - 2 * (1 / 2 + 1 + Λ / 8) := by linarith
  have hcw : 1 < (c:ℝ) * w := by linarith
  have hcost : w * (x0 - w - 2 * (1 / 2 + 1 + Λ / 8)) = c * w ^ 2 := by
    have : x0 - w - 2 * (1 / 2 + 1 + Λ / 8) = c * w := by linarith
    rw [this]; ring
  by_contra hcon
  rw [not_lt] at hcon
  have hmain := even_H1 hco hch hh hca ha2 m col hΛ hβ hG hE hx2 hcon hw0 hu hS
  rw [hcost] at hmain
  have h1 : 1 / (c:ℝ) < c * w ^ 2 := by
    rw [div_lt_iff₀ hc0]
    nlinarith
  linarith

end AxayCO
