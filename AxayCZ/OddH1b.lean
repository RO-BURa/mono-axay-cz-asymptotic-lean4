/-
  AxayCZ.OddH1b — (H1) for odd c from the coarse localisation, with explicit constants.

  From a red-first threshold of the self class (`RedFirst (q_c) (Λ/2) b e`, 0.48 ≤ b ≤ 0.53, as given
  by `odd_near_full`) one gets the far-red hypotheses at γ = 1/2 (`hG_of_rf`, `hβ_of_rf`), and from
  the ledger E_Λ(r_c) ≤ JK ≤ c·ledger (`E_le_JK`).  With `odd_H1_holds` and the window
  w = (x0 − 3 − Λ/4)/(2c + 1):

  `odd_H1_window`: if Λ = a/c ≥ 200, e + 1/a ≤ 1/25 and the ledger is at most 1/c, then
  RRall(x0) < BBall(x0) for every x0 ∈ [Λ/2, Λ].  This is condition (H1) on the whole window.
  Prepared with an AI Assistant.
-/
import AxayCZ.OddH1

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma Q_rd_eq {A : ℝ} {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (x : ℝ) :
    Q (rd A μ q) x = (1 / A) * Q μ x + (1 - 1 / A) * Q q x := by
  unfold Q
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
  apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring

lemma hG_of_rf {A Y b e : ℝ} {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (hA : 1 ≤ A)
    (hRF : RedFirst q Y b e) : Q (rd A μ q) Y ≤ (1 / A) * Y + b + e := by
  obtain ⟨hb0, hbY, he⟩ := hRF
  have hY0 : 0 ≤ Y := le_trans hb0 hbY
  rw [Q_rd_eq hμ hq]
  have h1 := Q_le hμ hY0
  have h2 := Q_le hq hb0
  have h3 := Q_mono hq hbY
  have hA0 : 0 < A := by linarith
  have hiA : 0 ≤ 1 / A := by positivity
  have hia : 1 / A ≤ 1 := by rw [div_le_one hA0]; exact hA
  have hQq0 := Q_nonneg hq hY0
  have hQqY : Q q Y ≤ b + e := by linarith
  have t1 : (1 / A) * Q μ Y ≤ (1 / A) * Y := mul_le_mul_of_nonneg_left h1 hiA
  have t2 : (1 - 1 / A) * Q q Y ≤ Q q Y := by nlinarith
  linarith

lemma hβ_of_rf {A Y b e : ℝ} {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (hA : 1 ≤ A)
    (hRF : RedFirst q Y b e) (hb1 : 48 / 100 ≤ b) (hY : 1 / 2 ≤ Y) :
    1 / 2 - Q (rd A μ q) (1 / 2) ≤ e + 2 / 100 + (1 / A) * (1 / 2) := by
  obtain ⟨hb0, hbY, he⟩ := hRF
  rw [Q_rd_eq hμ hq]
  have hA0 : 0 < A := by linarith
  have hiA : 0 ≤ 1 / A := by positivity
  have hμ0 := Q_nonneg hμ (show (0:ℝ) ≤ 1 / 2 by norm_num)
  have hq1 := Q_le hq (show (0:ℝ) ≤ 1 / 2 by norm_num)
  have hq0 := Q_nonneg hq (show (0:ℝ) ≤ 1 / 2 by norm_num)
  have h3 := Q_mono hq hbY
  have hbb : b - Q q b ≤ e := by linarith
  have key : 1 / 2 - Q q (1 / 2) ≤ e + 2 / 100 := by
    rcases le_total (1 / 2 : ℝ) b with hh | hh
    · have := blue_mono hq hh; linarith
    · have := Q_mono hq hh; linarith
  have t1 : 0 ≤ (1 / A) * Q μ (1 / 2) := mul_nonneg hiA hμ0
  have t2 : (1 / A) * Q q (1 / 2) ≤ (1 / A) * (1 / 2) := mul_le_mul_of_nonneg_left hq1 hiA
  nlinarith

lemma E_le_JK {A Λ : ℝ} {μ q ρ : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (hA : 1 ≤ A)
    (hΛ : 0 ≤ Λ) : E Λ (rd A μ q) ≤ AxayCK.JK A Λ μ q μ q ρ := by
  have hr := Col.rd hA hμ hq
  unfold E AxayCK.JK
  apply intervalIntegral.integral_mono_on hΛ (ii_min_RR_BB hr le_rfl hΛ)
    (AxayCK.ii_cost2K (Col.avg hμ hμ) hρ hr hr le_rfl hΛ)
  intro ω _
  have := AxayCK.cost2_ge_minK (Λ := Λ) (r0 := rd A μ q) (r1 := rd A μ q) (Col.avg hμ hμ) hρ ω
  rwa [RR2_self, BB2_self] at this

/-- **(H1) on the window `[Λ/2, Λ]` for odd c (red-first self class).** -/
theorem odd_H1_window (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (m : ℕ) (col : ℕ → Bool) {b e x0 : ℝ} (hΛ : 200 ≤ (a:ℝ) / c)
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b e)
    (hb1 : 48 / 100 ≤ b) (hb2 : b ≤ 53 / 100) (he : e + 1 / (a:ℝ) ≤ 1 / 25)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ 1 / (c:ℝ))
    (hx1 : (a:ℝ) / c / 2 ≤ x0) (hx2 : x0 ≤ (a:ℝ) / c) :
    RRall a c (c * m) col x0 < BBall a c (c * m) col x0 := by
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
  have erd : rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) = rC a c c (c * m) col := rfl
  -- far-red hypotheses at γ = 1/2
  have hG0 := hG_of_rf (A := (a:ℝ)) hμ hq ha1 hRF
  rw [erd] at hG0
  have hLa : (1 / (a:ℝ)) * (Λ / 2) ≤ 1 / 2 := by
    rw [hΛdef]
    have : (1 / (a:ℝ)) * ((a:ℝ) / c / 2) = 1 / (2 * c) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hea : 0 ≤ 1 / (a:ℝ) := by positivity
  have he0 : e ≤ 1 / 25 := by linarith
  have hG : Q (rC a c c (c * m) col) (Λ / 2) ≤ 1 / 2 + 1 := by linarith
  have hβ0 := hβ_of_rf (A := (a:ℝ)) hμ hq ha1 hRF hb1 (by linarith)
  rw [erd] at hβ0
  have hβ : 1 / 2 - Q (rC a c c (c * m) col) (1 / 2) ≤ (1 / 2) / 8 := by
    have : (1 / (a:ℝ)) * (1 / 2) ≤ 1 / (a:ℝ) := by nlinarith
    linarith
  -- E from the ledger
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
    have h1 : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
        (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col) ≤ 1 / (c:ℝ) := by linarith
    by_contra hh
    rw [not_le] at hh
    have h3 := mul_lt_mul_of_pos_left hh (show (0:ℝ) < 1 / (c:ℝ) by positivity)
    linarith
  have hE : E Λ (rC a c c (c * m) col) ≤ 1 := by
    have := E_le_JK (A := (a:ℝ)) (Λ := Λ) hμ hq hν ha1 (by positivity)
    rw [erd] at this
    linarith
  -- the window
  set w := (x0 - 3 - Λ / 4) / (2 * c + 1) with hwdef
  have h2c : (0:ℝ) < 2 * c + 1 := by linarith
  have hwe : w * (2 * c + 1) = x0 - 3 - Λ / 4 := by rw [hwdef]; field_simp
  have hD : Λ / 4 - 3 ≤ x0 - 3 - Λ / 4 := by linarith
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
  have hNlt : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        < w * ((x0 - w - 2 * (1 / 2 + 1 + Λ / 8)) / 2) := by
    rw [hcost]
    have h1 : 1 / (c:ℝ) < c * w ^ 2 := by
      rw [div_lt_iff₀ hc0]
      nlinarith
    linarith
  exact odd_H1_holds hco hch hca ha2 m col hΛ hβ hG hE hx2 hw0 hu hS hNlt

end AxayCO
