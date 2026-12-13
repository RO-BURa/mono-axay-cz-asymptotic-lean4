/-
  AxayCZ.SOT2Conc — the T₂ term of `tot_ge_split` against the ledger's `T2f` (odd c).

  On the actual object `B_S − R_S = −Pf r_c` and `R_P = Σ 2RRx(r_j, r_{c−j}) = 2Σ RRx(r₋, r₊)`
  for any orientation `σ` (RRx is symmetric). The integrand is `≥ 0`, so for `1 ≤ L ≤ Λ`
    `∫₁^L T2f(S, r₋, r₊, −Pf r_c) ≤ ∫₁^Λ min((B_S − R_S)₊, R_P)`   (`T2_tot`).
-/
import AxayCZ.SOT1Ledger
import AxayCZ.SOT2Steps

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma RRx_orient (M : ℕ) (col σ : ℕ → Bool) (j : ℕ) (ω : ℝ) :
    RRx (rC a c j M col) (rC a c (c - j) M col) ω
      = RRx (rC a c (mnC c σ j) M col)
          (rd a (muC a c (plC c σ j) M col) (qC a c (plC c σ j) M col)) ω := by
  unfold plC mnC
  by_cases hσ : σ j = true
  · simp only [hσ, if_true]; rw [RRx_comm]; rfl
  · simp only [hσ, Bool.false_eq_true, if_false]; rfl

/-- **T₂ of the actual object, from below.** -/
theorem T2_tot (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col σ : ℕ → Bool) {L : ℝ} (hL1 : 1 ≤ L) (hLΛ : L ≤ (a:ℝ) / c) :
    (∫ ω in (1:ℝ)..L, AxaySO.T2f (Finset.Ico 1 (h + 1)) (fmC a c m col σ)
        (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j))
        (fun ω => -Pf (rC a c c (c * m) col) ω) ω)
      ≤ ∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max (BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω) 0)
            (∑ j ∈ Finset.Ico 1 (h + 1),
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
  have hc : 1 ≤ c := by omega
  set S := Finset.Ico 1 (h + 1)
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hr : ∀ j ∈ S, Col (rC a c j (c * m) col) := fun j hj => by
    simp only [S, Finset.mem_Ico] at hj
    exact col_rC hco (by omega) (by omega) hca ha2 _ col
  have hr' : ∀ j ∈ S, Col (rC a c (c - j) (c * m) col) := fun j hj => by
    simp only [S, Finset.mem_Ico] at hj
    exact col_rC hco (by omega) (by omega) hca ha2 _ col
  set F : ℝ → ℝ := fun ω => min (max (BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω) 0)
    (∑ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) with hF
  have eF : ∀ ω, AxaySO.T2f S (fmC a c m col σ)
      (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j))
      (fun ω => -Pf (rC a c c (c * m) col) ω) ω = F ω := by
    intro ω
    unfold AxaySO.T2f
    simp only [hF]
    have e1 : BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω
        = -Pf (rC a c c (c * m) col) ω := by
      have := RR_sub_BB hrc ω; unfold Pf; linarith
    have e2 : ∑ j ∈ S, 2 * RRx (fmC a c m col σ j) (rd a (μpC a c m col σ j) (qpC a c m col σ j)) ω
        = ∑ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω :=
      Finset.sum_congr rfl (fun j _ => by rw [RRx_orient (c * m) col σ j ω]; rfl)
    rw [e1, Finset.mul_sum, e2]
  have hPm : Measurable (fun ω => BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω) := by
    have : Continuous (fun ω => -Pf (rC a c c (c * m) col) ω) := by
      unfold Pf; exact ((continuous_const.mul (continuous_Q hrc)).sub continuous_id).neg
    have e : (fun ω => BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω)
        = fun ω => -Pf (rC a c c (c * m) col) ω := by
      funext ω; have := RR_sub_BB hrc ω; unfold Pf; linarith
    rw [e]; exact this.measurable
  have hRm : Measurable (fun ω => ∑ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
    Finset.measurable_sum _ (fun j hj => (measurable_RRx (hr j hj) (hr' j hj)).const_mul 2)
  have hFm : Measurable F := (hPm.max measurable_const).min hRm
  have hF0 : ∀ ω, 0 ≤ ω → 0 ≤ F ω := fun ω hω => le_min (le_max_right _ _)
    (Finset.sum_nonneg (fun j hj => mul_nonneg (by norm_num) (RRx_nonneg (hr j hj) (hr' j hj) hω)))
  have hFle : ∀ ω, 0 ≤ ω → F ω ≤ S.card * (2 * ω) := fun ω hω => by
    refine (min_le_right _ _).trans ?_
    have h : ∀ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω ≤ 2 * ω :=
      fun j hj => by have := RRx_le (hr j hj) (hr' j hj) hω; linarith
    have := Finset.sum_le_sum h
    rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
  have iF : ∀ u v : ℝ, 0 ≤ u → u ≤ v → IntervalIntegrable F volume u v := fun u v hu huv =>
    ii_of_bound_on hFm huv (C := S.card * (2 * v)) (fun ω hω => by
      have hω0 : 0 ≤ ω := le_trans hu hω.1
      rw [abs_of_nonneg (hF0 ω hω0)]
      have := hFle ω hω0
      have : (S.card : ℝ) * (2 * ω) ≤ S.card * (2 * v) :=
        mul_le_mul_of_nonneg_left (by linarith [hω.2]) (Nat.cast_nonneg _)
      linarith)
  have e : ∫ ω in (1:ℝ)..L, AxaySO.T2f S (fmC a c m col σ)
      (fun j => rd a (μpC a c m col σ j) (qpC a c m col σ j))
      (fun ω => -Pf (rC a c c (c * m) col) ω) ω = ∫ ω in (1:ℝ)..L, F ω :=
    intervalIntegral.integral_congr (fun ω _ => eF ω)
  rw [e, ← intervalIntegral.integral_add_adjacent_intervals (iF 1 L (by norm_num) hL1)
    (iF L _ (by linarith) hLΛ)]
  have : 0 ≤ ∫ ω in L..((a:ℝ) / c), F ω :=
    intervalIntegral.integral_nonneg hLΛ (fun ω hω => hF0 ω (by linarith [hω.1]))
  linarith

end AxayCO
