/-
  AxayCZ.CleanFreeE — the free sums of the even-`c` ledger dominate the mean self cost.

  On `ω > 1` the even ledger density is `≥ 2·(ν·S_R + (1 − ν)·S_B)` with
  `S_R = (RR r_c + RR r_h)/2`, `S_B = (BB r_c + BB r_h)/2` (`ν = ccG`):
  * `even_ledger_ge_free` : `∫₁^Λ 2·(ν·S_R + (1 − ν)·S_B) ≤ ledger`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanLedgerE

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **the even ledger dominates the free mean self cost** -/
theorem even_ledger_ge_free (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) :
    ∫ ω in (1:ℝ)..((a:ℝ) / c), 2 * (ccG a c m col ω
          * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2)
        + (1 - ccG a c m col ω)
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2))
      ≤ (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hchr : (c:ℝ) = 2 * h := by rw [hch]; push_cast; ring
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛ1 : (1:ℝ) ≤ Λ := by
    rw [hΛ, le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hX0 : (0:ℝ) ≤ Λ := by linarith
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  have hhh := hrc h hh (by omega)
  set G : ℕ → ℝ → ℝ := fun j ω => costPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
      (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col) ω
    + exE Λ c (muC a c c (c * m) col) (muC a c h (c * m) col) (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col) ω with hG
  set K : ℝ → ℝ := AxayCK.costK Λ (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) with hK
  set F : ℝ → ℝ := fun ω => (2 / (h:ℝ)) * K ω + ∑ j ∈ Finset.Ico 1 h, G j ω with hF
  have iK : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable K volume x y := fun x y hx hxy =>
    AxayCK.ii_cost2K (Col.avg (hμ c) (hμ h)) hν hcc hhh hx hxy
  have iG : ∀ x y, 0 ≤ x → x ≤ y → ∀ j ∈ Finset.Ico 1 h, IntervalIntegrable (G j) volume x y := by
    intro x y hx hxy j hj; simp only [Finset.mem_Ico] at hj
    exact (ii_costPe hc1 (hμ j) (hμ (c - j)) hν hcc hhh (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) hx hxy).add
      (ii_exE hc1 (hμ c) (hμ h) (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega))
        hx hxy)
  have iS : ∀ x y, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 h, G j ω) volume x y := by
    intro x y hx hxy
    have := IntervalIntegrable.sum (Finset.Ico 1 h) (iG x y hx hxy)
    simpa [Finset.sum_fn] using this
  have iF : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable F volume x y := by
    intro x y hx hxy
    exact ((iK x y hx hxy).const_mul (2 / (h:ℝ))).add (iS x y hx hxy)
  have hGnn : ∀ j ∈ Finset.Ico 1 h, ∀ ω, 0 ≤ ω → 0 ≤ G j ω := by
    intro j hj ω hω; simp only [Finset.mem_Ico] at hj
    exact add_nonneg (costPe_nonneg hc1 (hμ j) (hμ (c - j)) hν hcc hhh
      (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω)
      (exE_nonneg hc1 (hμ c) (hμ h) (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω)
  have hFnn : ∀ ω, 0 ≤ ω → 0 ≤ F ω := by
    intro ω hω
    have k := AxayCK.cost2_nonnegK (Λ := Λ) (Col.avg (hμ c) (hμ h)) hν hcc hhh hω
    have p : 0 ≤ ∑ j ∈ Finset.Ico 1 h, G j ω :=
      Finset.sum_nonneg (fun j hj => hGnn j hj ω hω)
    simp only [hF]; exact add_nonneg (mul_nonneg (by positivity) k) p
  have hLed : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) = ∫ ω in (0:ℝ)..Λ, F ω := by
    have e1 : AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col) = ∫ ω in (0:ℝ)..Λ, K ω := rfl
    have e2 : ∀ j, LPe2 Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) = ∫ ω in (0:ℝ)..Λ, G j ω := fun j => rfl
    simp only [e1, e2]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum (iG 0 Λ le_rfl hX0),
      ← intervalIntegral.integral_add ((iK 0 Λ le_rfl hX0).const_mul _) (iS 0 Λ le_rfl hX0)]
  rw [hLed]
  have hpt : ∀ ω ∈ Ioo (1:ℝ) Λ, 2 * (ccG a c m col ω
          * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2)
        + (1 - ccG a c m col ω)
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2)) ≤ F ω := by
    intro ω hω
    have hne : ¬ ω ≤ 1 := not_le.mpr hω.1
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    set Rc := RR (rC a c c (c * m) col) ω
    set Rh := RR (rC a c h (c * m) col) ω
    set Bc := BB (rC a c c (c * m) col) ω
    set Bh := BB (rC a c h (c * m) col) ω
    have r0 := RR_nonneg hcc hω0; have r1 := RR_nonneg hhh hω0
    have b0 := BB_nonneg hcc hω0; have b1 := BB_nonneg hhh hω0
    set n := ccG a c m col ω
    have hn0 : 0 ≤ n := hν.nonneg ω
    have hn1 : n ≤ 1 := hν.le_one ω
    set X := n * ((Rc + Rh) / 2) + (1 - n) * ((Bc + Bh) / 2) with hX
    have hKe : K ω = X := by
      simp only [hK]; unfold AxayCK.costK
      simp only [hne, ite_false]; unfold RR2 BB2; rfl
    have hGj : ∀ j ∈ Finset.Ico 1 h, 2 / (h:ℝ) * X ≤ G j ω := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have hj' := hrc j (by omega) (by omega)
      have hk' := hrc (c - j) (by omega) (by omega)
      have ex := exE_nonneg (Λ := Λ) hc1 (hμ c) (hμ h) hj' hk' hω0
      simp only [hG]
      unfold costPe
      simp only [hne, ite_false]
      have r2 := RRx_nonneg hj' hk' hω0
      have b2 := RRx_nonneg hj'.compl hk'.compl hω0
      have b2' : 0 ≤ BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := b2
      have e1 : 0 ≤ n * (2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
        positivity
      have e2 : 0 ≤ (1 - n) * (2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
        mul_nonneg (by linarith) (by linarith)
      have ec : 2 / (c:ℝ) = 1 / (h:ℝ) := by rw [hchr]; field_simp
      have eX : 2 / (h:ℝ) * X = n * (2 / (c:ℝ) * (Rc + Rh)) + (1 - n) * (2 / (c:ℝ) * (Bc + Bh)) := by
        rw [ec, hX]; field_simp
      rw [eX]
      linarith
    have hsum := Finset.sum_le_sum hGj
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    rw [Nat.cast_sub hh, Nat.cast_one] at hsum
    have e1 : 2 / (h:ℝ) * X + ((h:ℝ) - 1) * (2 / (h:ℝ) * X) = 2 * X := by
      field_simp; ring
    show 2 * X ≤ 2 / (h:ℝ) * K ω + ∑ j ∈ Finset.Ico 1 h, G j ω
    rw [hKe]; linarith
  have hGi : IntervalIntegrable (fun ω => 2 * (ccG a c m col ω
          * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2)
        + (1 - ccG a c m col ω)
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2))) volume 1 Λ := by
    apply ii_of_bound_on (measurable_const.mul ((hν.meas.mul
      (((measurable_RR hcc).add (measurable_RR hhh)).div_const 2)).add
      ((measurable_const.sub hν.meas).mul
      (((measurable_BB hcc).add (measurable_BB hhh)).div_const 2))))
      hΛ1 (C := 2 * Λ)
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have r0 := RR_nonneg hcc hω0; have r1 := RR_le hcc hω0
    have r2 := RR_nonneg hhh hω0; have r3 := RR_le hhh hω0
    have b0 := BB_nonneg hcc hω0; have b1 := BB_le hcc hω0
    have b2 := BB_nonneg hhh hω0; have b3 := BB_le hhh hω0
    have := hν.nonneg ω; have := hν.le_one ω
    show |2 * (ccG a c m col ω
          * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2)
        + (1 - ccG a c m col ω)
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2))| ≤ 2 * Λ
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have s1 := intervalIntegral.integral_mono_on_of_le_Ioo hΛ1 hGi (iF 1 Λ zero_le_one hΛ1) hpt
  have s2 : ∫ ω in (1:ℝ)..Λ, F ω ≤ ∫ ω in (0:ℝ)..Λ, F ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF 0 1 le_rfl zero_le_one)
      (iF 1 Λ zero_le_one hΛ1)]
    have : 0 ≤ ∫ ω in (0:ℝ)..1, F ω :=
      intervalIntegral.integral_nonneg zero_le_one (fun ω hω => hFnn ω hω.1)
    linarith
  linarith

end AxayCO
