/-
  AxayCZ.SwapH1 — (H1) in the blue-first branch (colours swapped), odd and even c.

  Replacing every class r_i by 1 − r_i swaps RRt and BBt (`RRt_compl`, `BBt_compl`), while the
  ledger bound ∫ min(RRall, BBall) ≤ ledger is symmetric.  The far-red lemmas are applied to the
  complemented self classes; their hypotheses come from the blue-first threshold
  `RedFirst (1 − q_c)` (odd) or `RedFirst (avg (1 − q_c) (1 − q_h))` (even), exactly as given by the
  second branch of `odd_near_full` / `even_near_full`, and E (resp. E2) is swap invariant.

  `odd_H1_window_blue`, `even_H1_window_blue`: BBall(x0) < RRall(x0) for all x0 ∈ [Λ/2, Λ].
  Prepared with an AI Assistant.
-/
import AxayCZ.EvenH1b

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma RRt_compl {ι : Type*} (I : Finset ι) (r : ι → ℝ → ℝ) (σ : ι → ι) (ω : ℝ) :
    RRt I (fun i x => 1 - r i x) σ ω = BBt I r σ ω := rfl

lemma BBt_compl {ι : Type*} (I : Finset ι) (r : ι → ℝ → ℝ) (σ : ι → ι) (ω : ℝ) :
    BBt I (fun i x => 1 - r i x) σ ω = RRt I r σ ω := by
  unfold BBt RRt
  apply Finset.sum_congr rfl
  intro i _
  simp [AxayPair.BBx]

/-- **(H1) on `[Λ/2, Λ]` for odd c, blue-first branch.** -/
theorem odd_H1_window_blue (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {b e x0 : ℝ} (hΛ : 200 ≤ (a:ℝ) / c)
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b e)
    (hb1 : 48 / 100 ≤ b) (hb2 : b ≤ 53 / 100) (he : e + 1 / (a:ℝ) ≤ 1 / 25)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ 1 / (c:ℝ))
    (hx1 : (a:ℝ) / c / 2 ≤ x0) (hx2 : x0 ≤ (a:ℝ) / c) :
    BBall a c (c * m) col x0 < RRall a c (c * m) col x0 := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have ha0 : (0:ℝ) < a := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛdef
  have hμ := col_muC a c c (c * m) col
  have hq := col_qC hco hc le_rfl hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hrd : (fun x => 1 - rC a c c (c * m) col x)
      = rd (a:ℝ) (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - qC a c c (c * m) col y) := by
    funext x; simp only [rC, rd]; ring
  have hG0 := hG_of_rf (A := (a:ℝ)) hμ.compl hq.compl ha1 hRF
  rw [← hrd] at hG0
  have hLa : (1 / (a:ℝ)) * (Λ / 2) ≤ 1 / 2 := by
    rw [hΛdef]
    have : (1 / (a:ℝ)) * ((a:ℝ) / c / 2) = 1 / (2 * c) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hea : 0 ≤ 1 / (a:ℝ) := by positivity
  have he0 : e ≤ 1 / 25 := by linarith
  have hG : Q (fun x => 1 - rC a c c (c * m) col x) (Λ / 2) ≤ 1 / 2 + 1 := by linarith
  have hβ0 := hβ_of_rf (A := (a:ℝ)) hμ.compl hq.compl ha1 hRF hb1 (by linarith)
  rw [← hrd] at hβ0
  have hβ : 1 / 2 - Q (fun x => 1 - rC a c c (c * m) col x) (1 / 2) ≤ (1 / 2) / 8 := by
    have : (1 / (a:ℝ)) * (1 / 2) ≤ 1 / (a:ℝ) := by nlinarith
    linarith
  have hLP : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), LP Λ c (muC a c j (c * m) col)
      (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
    apply Finset.sum_nonneg; intro j hj; simp only [Finset.mem_Ico] at hj
    unfold LP
    apply intervalIntegral.integral_nonneg (by positivity)
    intro ω hω
    exact costP_nonneg hc1 (col_muC a c j (c * m) col) (col_muC a c (c - j) (c * m) col) hν
      (hrc c hc le_rfl) (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω.1
  have hJK : AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
      (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col) ≤ 1 := by
    by_contra hh
    rw [not_le] at hh
    have h3 := mul_lt_mul_of_pos_left hh (show (0:ℝ) < 1 / (c:ℝ) by positivity)
    linarith
  have hE : E Λ (fun x => 1 - rC a c c (c * m) col x) ≤ 1 := by
    rw [E_swap]
    have := E_le_JK (A := (a:ℝ)) (Λ := Λ) hμ hq hν ha1 (by positivity)
    exact this.trans hJK
  -- the window
  set w := (x0 - 3 - Λ / 4) / (2 * c + 1) with hwdef
  have h2c : (0:ℝ) < 2 * c + 1 := by linarith
  have hwe : w * (2 * c + 1) = x0 - 3 - Λ / 4 := by rw [hwdef]; field_simp
  have hD0 : 47 ≤ x0 - 3 - Λ / 4 := by linarith
  have hw0 : 0 ≤ w := by rw [hwdef]; apply div_nonneg (by linarith) h2c.le
  have hwx : w ≤ x0 / 3 := by
    rw [hwdef, div_le_div_iff₀ h2c (by norm_num)]
    nlinarith
  have hu : 1 < x0 - w := by linarith
  have hS : (c:ℝ) * w ≤ (x0 - w - 2 * (1 / 2 + 1 + Λ / 8)) / 2 := by nlinarith
  have hcw : 1 < (c:ℝ) * w := by
    have : (c:ℝ) * w * (2 * c + 1) = c * (x0 - 3 - Λ / 4) := by rw [mul_assoc, hwe]
    nlinarith
  have hcost : w * ((x0 - w - 2 * (1 / 2 + 1 + Λ / 8)) / 2) = c * w ^ 2 := by
    have : x0 - w - 2 * (1 / 2 + 1 + Λ / 8) = 2 * c * w := by nlinarith
    rw [this]; ring
  -- the failure
  by_contra hcon
  rw [not_lt] at hcon
  set I := Finset.Ico 1 (c + 1) with hI
  set T : Finset ℕ := {c} with hT
  have hTI : T ⊆ I := by
    intro i hi; rw [hT, Finset.mem_singleton] at hi; rw [hI, Finset.mem_Ico]; omega
  set r' : ℕ → ℝ → ℝ := fun i x => 1 - rI a c (c * m) col i x with hr'def
  have hr : ∀ i, Col (r' i) := fun i => (col_rI hco hc hca ha2 (c * m) col i).compl
  have hself : ∀ i ∈ T, sI c i = i := by
    intro i hi; rw [hT, Finset.mem_singleton] at hi; subst hi; unfold sI; rw [if_pos rfl]
  have hr'c : r' c = fun x => 1 - rC a c c (c * m) col x := by
    funext x; simp only [hr'def]; rw [rI_of hc le_rfl]
  have hIc : (I.card : ℝ) = c := by rw [hI, Nat.card_Ico]; simp
  have hTc : (T.card : ℝ) = 1 := by rw [hT, Finset.card_singleton]; simp
  have hred : 0 ≤ ∑ i ∈ I, Px (r' i) (r' (sI c i)) x0 := by
    have e : ∑ i ∈ I, Px (r' i) (r' (sI c i)) x0 = RRt I r' (sI c) x0 - BBt I r' (sI c) x0 := by
      unfold RRt BBt
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (RRx_sub_BBx (hr i) (hr (sI c i)) x0).symm
    rw [e, hr'def, RRt_compl, BBt_compl, RRall_eq_RRt hc, BBall_eq_BBt hc]
    linarith
  have hmain := H1_integral_far I T hTI r' (sI c) hr hself
    (Λ := Λ) (γ := 1 / 2) (x0 := x0) (h := w) hΛ (by norm_num) (le_refl _)
    (fun i hi => by rw [hT, Finset.mem_singleton] at hi; subst hi; rw [hr'c]; exact hβ)
    (fun i hi => by rw [hT, Finset.mem_singleton] at hi; subst hi; rw [hr'c]; exact hG)
    (fun i hi => by rw [hT, Finset.mem_singleton] at hi; subst hi; rw [hr'c]; exact hE)
    hx2 hred hw0 (by linarith) (by rw [hIc, hTc, one_mul]; exact hS)
  rw [hTc, one_mul] at hmain
  have hwin := ledger_ge_window hco hch hca ha2 m col hu (by linarith) hx2
  have heq : (∫ ω in (x0 - w)..x0, min (RRt I r' (sI c) ω) (BBt I r' (sI c) ω))
      = ∫ ω in (x0 - w)..x0, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω) := by
    congr 1; ext ω
    rw [hr'def, RRt_compl, BBt_compl, RRall_eq_RRt hc, BBall_eq_BBt hc, min_comm]
  rw [hcost] at hmain
  have h1 : 1 / (c:ℝ) < c * w ^ 2 := by
    rw [div_lt_iff₀ hc0]
    nlinarith
  linarith

/-- **(H1) on `[Λ/2, Λ]` for even c, blue-first branch.** -/
theorem even_H1_window_blue (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {b e x0 : ℝ} (hΛ : 200 ≤ (a:ℝ) / c)
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      ((a:ℝ) / c / 2) b e)
    (hb1 : 48 / 100 ≤ b) (hb2 : b ≤ 53 / 100) (he : e + 1 / (a:ℝ) ≤ 1 / 25)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ 1 / (c:ℝ))
    (hx1 : (a:ℝ) / c / 2 ≤ x0) (hx2 : x0 ≤ (a:ℝ) / c) :
    BBall a c (c * m) col x0 < RRall a c (c * m) col x0 := by
  have hc : 1 ≤ c := by omega
  have hch' : c ≠ h := by omega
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
  have hcc := hrc c hc le_rfl
  have hhh := hrc h hh (by omega)
  set s0 : ℝ → ℝ := fun x => 1 - rC a c c (c * m) col x with hs0
  set s1 : ℝ → ℝ := fun x => 1 - rC a c h (c * m) col x with hs1
  have hrd : avg s0 s1
      = rd (a:ℝ) (avg (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - muC a c h (c * m) col y))
          (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)) := by
    funext x; simp only [hs0, hs1, avg, rC, rd]; ring
  have hG0 := hG_of_rf (A := (a:ℝ)) (Col.avg hμc.compl hμh.compl) (Col.avg hqc.compl hqh.compl) ha1 hRF
  rw [← hrd] at hG0
  have hLa : (1 / (a:ℝ)) * (Λ / 2) ≤ 1 / 2 := by
    rw [hΛdef]
    have : (1 / (a:ℝ)) * ((a:ℝ) / c / 2) = 1 / (2 * c) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hea : 0 ≤ 1 / (a:ℝ) := by positivity
  have he0 : e ≤ 1 / 25 := by linarith
  have hG : Q (avg s0 s1) (Λ / 2) ≤ 1 / 2 + 1 := by linarith
  have hβ0 := hβ_of_rf (A := (a:ℝ)) (Col.avg hμc.compl hμh.compl) (Col.avg hqc.compl hqh.compl)
    ha1 hRF hb1 (by linarith)
  rw [← hrd] at hβ0
  have hβ : 1 / 2 - Q (avg s0 s1) (1 / 2) ≤ (1 / 2) / 8 := by
    have : (1 / (a:ℝ)) * (1 / 2) ≤ 1 / (a:ℝ) := by nlinarith
    linarith
  have hLP : 0 ≤ ∑ j ∈ Finset.Ico 1 h, LPe2 Λ c (muC a c j (c * m) col)
      (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
      (muC a c c (c * m) col) (muC a c h (c * m) col) := by
    apply Finset.sum_nonneg; intro j hj; simp only [Finset.mem_Ico] at hj
    unfold LPe2
    apply intervalIntegral.integral_nonneg (by positivity)
    intro ω hω
    exact add_nonneg (costPe_nonneg hc1 (col_muC a c j (c * m) col)
      (col_muC a c (c - j) (c * m) col) hν hcc hhh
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
  have hE : E2 Λ s0 s1 ≤ 1 := by
    rw [hs0, hs1, E2_swap]
    exact (E2_le_JK (A := (a:ℝ)) (Λ := Λ) hμc hqc hμh hqh hν ha1 (by positivity)).trans hJK
  have hfar := far_red_small_even hcc.compl hhh.compl hΛ (c := 1 / 2) (by norm_num) (le_refl _)
    hβ hG hE
  -- the window
  set w := (x0 - 3 - Λ / 4) / ((c:ℝ) + 1) with hwdef
  have h2c : (0:ℝ) < (c:ℝ) + 1 := by linarith
  have hwe : w * ((c:ℝ) + 1) = x0 - 3 - Λ / 4 := by rw [hwdef]; field_simp
  have hcw' : (c:ℝ) * w + w = x0 - 3 - Λ / 4 := by rw [← hwe]; ring
  have hD0 : 47 ≤ x0 - 3 - Λ / 4 := by linarith
  have hw0 : 0 ≤ w := by rw [hwdef]; apply div_nonneg (by linarith) h2c.le
  have h2w : 2 * w ≤ (c:ℝ) * w := mul_le_mul_of_nonneg_right hc2 hw0
  have hu : 1 < x0 - w := by linarith
  have hcw : 1 < (c:ℝ) * w := by linarith
  set M : ℝ := 1 / 2 + 1 + Λ / 8 with hMdef
  have hS : (c:ℝ) * w ≤ x0 - w - 2 * M := by rw [hMdef]; linarith
  have hcost : w * (x0 - w - 2 * M) = c * w ^ 2 := by
    have : x0 - w - 2 * M = c * w := by rw [hMdef]; linarith
    rw [this]; ring
  -- the failure
  by_contra hcon
  rw [not_lt] at hcon
  set I := Finset.Ico 1 (c + 1) with hI
  set T : Finset ℕ := {c, h} with hT
  have hTI : T ⊆ I := by
    intro i hi; rw [hT, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [hI, Finset.mem_Ico]; omega
  set r' : ℕ → ℝ → ℝ := fun i x => 1 - rI a c (c * m) col i x with hr'def
  have hr : ∀ i, Col (r' i) := fun i => (col_rI hco hc hca ha2 (c * m) col i).compl
  have hself : ∀ i ∈ T, sI c i = i := by
    intro i hi; rw [hT, Finset.mem_insert, Finset.mem_singleton] at hi
    unfold sI; split_ifs with hic <;> omega
  have hr'c : r' c = s0 := by funext x; simp only [hr'def, hs0]; rw [rI_of hc le_rfl]
  have hr'h : r' h = s1 := by funext x; simp only [hr'def, hs1]; rw [rI_of hh (by omega)]
  have hIc : (I.card : ℝ) = c := by rw [hI, Nat.card_Ico]; simp
  have hTc : (T.card : ℝ) = 2 := by rw [hT, Finset.card_pair hch']; norm_num
  have hmono := Q_mono (Col.avg hcc.compl hhh.compl) hx2
  have hM : ∑ i ∈ T, Q (r' i) x0 ≤ (T.card : ℝ) * M := by
    rw [hTc, hT, Finset.sum_pair hch', hr'c, hr'h]
    have := Q_avg hcc.compl hhh.compl x0
    have := Q_avg hcc.compl hhh.compl Λ
    have := Q_avg hcc.compl hhh.compl (Λ / 2)
    rw [hMdef]
    linarith
  have hred : 0 ≤ ∑ i ∈ I, Px (r' i) (r' (sI c i)) x0 := by
    have e : ∑ i ∈ I, Px (r' i) (r' (sI c i)) x0 = RRt I r' (sI c) x0 - BBt I r' (sI c) x0 := by
      unfold RRt BBt
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (RRx_sub_BBx (hr i) (hr (sI c i)) x0).symm
    rw [e, hr'def, RRt_compl, BBt_compl, RRall_eq_RRt hc, BBall_eq_BBt hc]
    linarith
  have hmain := H1_integral_sum I T hTI r' (sI c) hr hself
    (x0 := x0) (h := w) (M := M) hM hred hw0 (by linarith)
    (by rw [hIc, hTc]; linarith)
  rw [hTc] at hmain
  have hwin := ledger_ge_windowE hco hch hh hca ha2 m col hu (by linarith) hx2
  have heq : (∫ ω in (x0 - w)..x0, min (RRt I r' (sI c) ω) (BBt I r' (sI c) ω))
      = ∫ ω in (x0 - w)..x0, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω) := by
    congr 1; ext ω
    rw [hr'def, RRt_compl, BBt_compl, RRall_eq_RRt hc, BBall_eq_BBt hc, min_comm]
  have hfin : w * (2 * (x0 - w - 2 * M) / 2) = c * w ^ 2 := by rw [← hcost]; ring
  have h1 : 1 / (c:ℝ) < c * w ^ 2 := by
    rw [div_lt_iff₀ hc0]
    nlinarith
  linarith

end AxayCO
