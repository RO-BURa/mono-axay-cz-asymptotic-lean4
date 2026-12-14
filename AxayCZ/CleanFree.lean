/-
  AxayCZ.CleanFree — the free sums of the odd-`c` ledger dominate the self cost.

  On `ω > 1` the ledger density is `ν·RRall + (1 − ν)·BBall` (`ν = ccG`), and `RRall ≥ RR(r_c)`,
  `BBall ≥ BB(r_c)`; hence
  * `odd_ledger_ge_free` : `∫₁^Λ (ν·RR(r_c) + (1 − ν)·BB(r_c)) ≤ ledger`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanLedger

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **the ledger dominates the free self cost** -/
theorem odd_ledger_ge_free (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) :
    ∫ ω in (1:ℝ)..((a:ℝ) / c), (ccG a c m col ω * RR (rC a c c (c * m) col) ω
        + (1 - ccG a c m col ω) * BB (rC a c c (c * m) col) ω)
      ≤ (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛ1 : (1:ℝ) ≤ Λ := by
    rw [hΛ, le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hX0 : (0:ℝ) ≤ Λ := by linarith
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  set F : ℝ → ℝ := fun ω => (1 / (c:ℝ)) * AxayCK.costK Λ (avg (muC a c c (c * m) col)
      (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω
    + ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
        (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    with hF
  have iK : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable (AxayCK.costK Λ (avg (muC a c c (c * m) col)
      (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col))
      volume x y := fun x y hx hxy =>
    AxayCK.ii_cost2K (Col.avg (hμ c) (hμ c)) hν hcc hcc hx hxy
  have iP : ∀ x y, 0 ≤ x → x ≤ y → ∀ j ∈ Finset.Ico 1 (h + 1), IntervalIntegrable (costP Λ c
      (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
      (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) volume x y := by
    intro x y hx hxy j hj; simp only [Finset.mem_Ico] at hj
    have hjk := ii_costP (Λ := Λ) hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) (le_trans hx hxy)
    exact hjk.mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (le_trans hx hxy)]
      exact Set.Icc_subset_Icc hx le_rfl)
  have iF : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable F volume x y := by
    intro x y hx hxy
    have h1 := (iK x y hx hxy).const_mul (1 / (c:ℝ))
    have h2 : IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c
        (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
        (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) volume x y := by
      have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (iP x y hx hxy)
      simpa [Finset.sum_fn] using this
    exact h1.add h2
  have hFnn : ∀ ω, 0 ≤ ω → 0 ≤ F ω := by
    intro ω hω
    have k := AxayCK.cost2_nonnegK (Λ := Λ) (Col.avg (hμ c) (hμ c)) hν hcc hcc hω
    have p : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j (c * m) col)
        (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
        (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
      apply Finset.sum_nonneg; intro j hj; simp only [Finset.mem_Ico] at hj
      exact costP_nonneg hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω
    simp only [hF]; exact add_nonneg (mul_nonneg (by positivity) k) p
  have hLed : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) = ∫ ω in (0:ℝ)..Λ, F ω := by
    unfold AxayCK.JK LP
    have erd : rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) = rC a c c (c * m) col := rfl
    rw [erd, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum (iP 0 Λ le_rfl hX0),
      ← intervalIntegral.integral_add ((iK 0 Λ le_rfl hX0).const_mul _)
        (by
          have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (iP 0 Λ le_rfl hX0)
          simpa [Finset.sum_fn] using this)]
  rw [hLed]
  have hpt : ∀ ω ∈ Ioo (1:ℝ) Λ, ccG a c m col ω * RR (rC a c c (c * m) col) ω
      + (1 - ccG a c m col ω) * BB (rC a c c (c * m) col) ω ≤ F ω := by
    intro ω hω
    have hne : ¬ ω ≤ 1 := not_le.mpr hω.1
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have R0 := RR_nonneg hcc hω0
    have B0 := BB_nonneg hcc hω0
    set R := RR (rC a c c (c * m) col) ω
    set B := BB (rC a c c (c * m) col) ω
    set n := ccG a c m col ω
    have hn0 : 0 ≤ n := hν.nonneg ω
    have hn1 : n ≤ 1 := hν.le_one ω
    have hK : AxayCK.costK Λ (avg (muC a c c (c * m) col) (muC a c c (c * m) col)) (ccG a c m col)
        (rC a c c (c * m) col) (rC a c c (c * m) col) ω = n * R + (1 - n) * B := by
      unfold AxayCK.costK
      simp only [avg_self, RR2_self, BB2_self, hne, ite_false]; rfl
    have hP : ∀ j ∈ Finset.Ico 1 (h + 1), 2 / (c:ℝ) * (n * R + (1 - n) * B)
        ≤ costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
            (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have hj' := hrc j (by omega) (by omega)
      have hk' := hrc (c - j) (by omega) (by omega)
      unfold costP
      simp only [hne, ite_false]
      have r2 := RRx_nonneg hj' hk' hω0
      have b2 := RRx_nonneg hj'.compl hk'.compl hω0
      have b2' : 0 ≤ BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := b2
      have e1 : 0 ≤ n * (2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
        positivity
      have e2 : 0 ≤ (1 - n) * (2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hsum := Finset.sum_le_sum hP
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    simp only [Nat.add_sub_cancel] at hsum
    have hcR : (c:ℝ) = 2 * h + 1 := by rw [hch]; push_cast; ring
    have e1 : 1 / (c:ℝ) * (n * R + (1 - n) * B) + (h:ℝ) * (2 / (c:ℝ) * (n * R + (1 - n) * B))
        = n * R + (1 - n) * B := by
      field_simp; rw [hcR]; ring
    simp only [hF]; rw [hK]; linarith
  have hG : IntervalIntegrable (fun ω => ccG a c m col ω * RR (rC a c c (c * m) col) ω
      + (1 - ccG a c m col ω) * BB (rC a c c (c * m) col) ω) volume 1 Λ := by
    apply ii_of_bound_on ((hν.meas.mul (measurable_RR hcc)).add
      ((measurable_const.sub hν.meas).mul (measurable_BB hcc))) hΛ1 (C := Λ)
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have r0 := RR_nonneg hcc hω0; have r1 := RR_le hcc hω0
    have b0 := BB_nonneg hcc hω0; have b1 := BB_le hcc hω0
    have := hν.nonneg ω; have := hν.le_one ω
    show |ccG a c m col ω * RR (rC a c c (c * m) col) ω
      + (1 - ccG a c m col ω) * BB (rC a c c (c * m) col) ω| ≤ Λ
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have s1 := intervalIntegral.integral_mono_on_of_le_Ioo hΛ1 hG (iF 1 Λ zero_le_one hΛ1) hpt
  have s2 : ∫ ω in (1:ℝ)..Λ, F ω ≤ ∫ ω in (0:ℝ)..Λ, F ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF 0 1 le_rfl zero_le_one)
      (iF 1 Λ zero_le_one hΛ1)]
    have : 0 ≤ ∫ ω in (0:ℝ)..1, F ω :=
      intervalIntegral.integral_nonneg zero_le_one (fun ω hω => hFnn ω hω.1)
    linarith
  linarith

end AxayCO
