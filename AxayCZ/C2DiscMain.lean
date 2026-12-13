/-
  AxayCZ.C2DiscMain — **the discrete lower bound for a x + a y = 2 z** (a odd).
        8 m² · J2  ≤  #mono(a²m) + 7 a² m           (`disc_reduction2`)
  and with the continuum bound `asymptotic_rate_c2`, for every odd a ≥ 262144 and every n,
        (1 − 1600/a) · 4n²/a⁶ − 8n  ≤  M_{a,2}(n).
  The upper bound `MminC_upper_opt` has the same leading term 4n²/a⁶ (c = 2, s = 2).
-/
import AxayCZ.C2DiscStep

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayC2

variable {a m : ℕ} {col : ℕ → Bool}

/-- the step densities of the two classes at scale `M` -/
def rO (a M : ℕ) (col : ℕ → Bool) : ℝ → ℝ := rd a (muS a M (colO col)) (qS a M (colO col))
def rE (a M : ℕ) (col : ℕ → Bool) : ℝ → ℝ := rd a (muS a M (colE col)) (qS a M (colE col))

/-- the sum-cell integral -/
def Ic (a M : ℕ) (col : ℕ → Bool) (s : ℕ) : ℝ :=
  ∫ ω in ((s:ℝ) / M)..(((s:ℝ) + 1) / M),
    cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω)

/-- the discrete term of the sum `z = a (s + 1)` -/
def Dt (a : ℕ) (col : ℕ → Bool) (s : ℕ) : ℝ :=
  fr col (a * (s + 1)) * (2 * Fs col (2 * s + 1) - (2 * s + 1))

lemma free_cell (ha : 1 ≤ a) {M : ℕ} (hM : 1 ≤ M) {s : ℕ} (hs : M ≤ s) :
    2 * (M:ℝ) ^ 2 * Ic a M col s ≤ Dt a col s + (4 * a + 1) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hle : (s:ℝ) / M ≤ ((s:ℝ) + 1) / M := by gcongr; linarith
  unfold Ic
  rw [cell_const hle (fr col (a * (s + 1))) (fun ω h1 h2 => cc_free hM hs h1 h2)]
  have hI := cellQ (A := a) (m := M) ha hM (colO col) (colE col) s
  rw [← rO, ← rE] at hI
  have hsp := Fs_split col s
  have hmo := Fs_mono (colO col) (show s ≤ s + 1 by omega)
  have hf0 := fr_nonneg col (a * (s + 1))
  have hf1 := fr_le_one col (a * (s + 1))
  set f := fr col (a * (s + 1))
  set I := ∫ ω in ((s:ℝ) / M)..(((s:ℝ) + 1) / M), (Q (rO a M col) ω + Q (rE a M col) ω - ω)
  have hB : 2 * ((M:ℝ) ^ 2 * I) ≤ (2 * Fs col (2 * s + 1) - (2 * s + 1)) + (4 * a + 1) := by
    rw [hsp]; linarith
  unfold Dt
  have h1 := mul_le_mul_of_nonneg_left hB hf0
  have h2 : f * (4 * (a:ℝ) + 1) ≤ 4 * a + 1 := by
    have : (0:ℝ) ≤ 4 * a + 1 := by positivity
    nlinarith
  nlinarith

lemma pair_cells (hao : Odd a) (ha : 1 ≤ a) (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    2 * ((2 * m : ℕ) : ℝ) ^ 2 * (Ic a (2 * m) col (2 * k) + Ic a (2 * m) col (2 * k + 1))
      ≤ Dt a col (2 * k) + Dt a col (2 * k + 1) + (8 * a + 3) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hM0 : (0:ℝ) < ((2 * m : ℕ) : ℝ) := by push_cast; linarith
  set κ := (fr col (a * (2 * k + 1)) + fr col (a * (2 * k + 2))) / 2 with hκ
  have hc : ∀ ω, (k:ℝ) / m < ω → ω ≤ ((k:ℝ) + 1) / m → cc a (2 * m) col ω = κ :=
    fun ω h1 h2 => cc_pair hao ha hm hk h1 h2
  have e0 : (((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) = (k:ℝ) / m := by
    push_cast; field_simp
  have e1 : (((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) = ((k:ℝ) + 1) / m := by
    push_cast; field_simp; ring
  have e2 : (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) = (((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) := by
    push_cast; ring
  have hkm : (k:ℝ) / m ≤ (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) := by
    rw [← e0]; gcongr; linarith
  have hle0 : (((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) ≤ (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) := by
    gcongr; linarith
  have hle1 : (((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) := by
    gcongr; linarith
  have hI0 : Ic a (2 * m) col (2 * k) = κ * ∫ ω in ((((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω) := by
    unfold Ic
    apply cell_const hle0 κ
    intro ω h1 h2
    apply hc ω (by rw [← e0]; exact h1)
    have : (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) ≤ ((k:ℝ) + 1) / m := by
      rw [e2, ← e1]; exact hle1
    linarith
  have hI1 : Ic a (2 * m) col (2 * k + 1) = κ * ∫ ω in ((((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω) := by
    unfold Ic
    apply cell_const hle1 κ
    intro ω h1 h2
    apply hc ω _ (by rw [← e1]; exact h2)
    have : (k:ℝ) / m ≤ (((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) := by
      rw [← e2]; exact hkm
    linarith
  have hJ0 := cellQ (A := a) (m := 2 * m) ha (by omega) (colO col) (colE col) (2 * k)
  have hJ1 := cellQ (A := a) (m := 2 * m) ha (by omega) (colO col) (colE col) (2 * k + 1)
  rw [← rO, ← rE] at hJ0 hJ1
  rw [hI0, hI1]
  set J0 := ∫ ω in ((((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω)
  set J1 := ∫ ω in ((((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω)
  have s0 := Fs_split col (2 * k)
  have s1 := Fs_split col (2 * k + 1)
  have m1 := Fs_mono (colO col) (show 2 * k ≤ 2 * k + 1 by omega)
  have m2 := Fs_mono (colO col) (show 2 * k + 1 ≤ 2 * k + 1 + 1 by omega)
  have m3 := Fs_mono (colE col) (show 2 * k ≤ 2 * k + 1 by omega)
  have m4 := Fs_le_add (colE col) (show 2 * k ≤ 2 * k + 1 by omega)
  have hc1 : ((2 * k + 1 - 2 * k : ℕ) : ℝ) = 1 := by
    rw [show 2 * k + 1 - 2 * k = 1 by omega]; simp
  rw [hc1] at m4
  have ec : ((2 * k + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
  have fo0 := fr_nonneg col (a * (2 * k + 1)); have fo1 := fr_le_one col (a * (2 * k + 1))
  have fe0 := fr_nonneg col (a * (2 * k + 2)); have fe1 := fr_le_one col (a * (2 * k + 2))
  set fo := fr col (a * (2 * k + 1))
  set fe := fr col (a * (2 * k + 2))
  set M2 := ((2 * m : ℕ) : ℝ) ^ 2
  -- Bsum
  set Bs : ℝ := Fs (colO col) (2 * k) + Fs (colE col) (2 * k) + 2 * a - ((2 * k : ℕ) : ℝ)
      + (Fs (colO col) (2 * k + 1) + Fs (colE col) (2 * k + 1) + 2 * a - ((2 * k + 1 : ℕ) : ℝ))
  have hJ : M2 * J0 + M2 * J1 ≤ Bs := by linarith
  have eD0 : Dt a col (2 * k) = fo * (2 * (Fs (colO col) (2 * k + 1) + Fs (colE col) (2 * k))
      - (2 * ((2 * k : ℕ) : ℝ) + 1)) := by
    unfold Dt; rw [s0]
  have eD1 : Dt a col (2 * k + 1) = fe * (2 * (Fs (colO col) (2 * k + 1 + 1) + Fs (colE col) (2 * k + 1))
      - (2 * ((2 * k + 1 : ℕ) : ℝ) + 1)) := by
    unfold Dt
    have : a * (2 * k + 1 + 1) = a * (2 * k + 2) := by ring
    rw [s1, this]
  have hBo : Bs ≤ 2 * (Fs (colO col) (2 * k + 1) + Fs (colE col) (2 * k))
      - (2 * ((2 * k : ℕ) : ℝ) + 1) + (4 * a + 1) := by
    simp only [Bs]; rw [ec]; linarith
  have hBe : Bs ≤ 2 * (Fs (colO col) (2 * k + 1 + 1) + Fs (colE col) (2 * k + 1))
      - (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) + (4 * a + 2) := by
    simp only [Bs]; rw [ec]; linarith
  rw [eD0, eD1]
  have hsum0 : 0 ≤ fo + fe := by linarith
  have k1 : 2 * M2 * (κ * J0 + κ * J1) = (fo + fe) * (M2 * J0 + M2 * J1) := by
    rw [hκ]; ring
  rw [k1]
  have k2 := mul_le_mul_of_nonneg_left hJ hsum0
  have k3 := mul_le_mul_of_nonneg_left hBo fo0
  have k4 := mul_le_mul_of_nonneg_left hBe fe0
  have ha0 : (0:ℝ) ≤ a := by positivity
  nlinarith

/-- **term 2** -/
theorem term2c2 (hao : Odd a) (ha : 2 ≤ a) (hm : 1 ≤ m) :
    2 * ((2 * m : ℕ) : ℝ) ^ 2 * ∑ s ∈ range (a * m), Ic a (2 * m) col s
      ≤ ∑ s ∈ range (a * m), Dt a col s + 5 * (a:ℝ) * ((a:ℝ) * m) := by
  obtain ⟨R, hR⟩ : ∃ R, a * m = 2 * m + R := ⟨a * m - 2 * m, by
    have : 2 * m ≤ a * m := Nat.mul_le_mul_right m ha
    omega⟩
  have hRr : (R:ℝ) = (a:ℝ) * m - 2 * m := by
    have : ((a * m : ℕ) : ℝ) = ((2 * m + R : ℕ) : ℝ) := by rw [hR]
    push_cast at this; linarith
  rw [hR, Finset.sum_range_add, Finset.sum_range_add, sum_range_blocks 2 m, sum_range_blocks 2 m]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  have hP : ∑ k ∈ range m, 2 * ((2 * m : ℕ) : ℝ) ^ 2 * (Ic a (2 * m) col (2 * k) + Ic a (2 * m) col (2 * k + 1))
      ≤ ∑ k ∈ range m, (Dt a col (2 * k) + Dt a col (2 * k + 1) + (8 * a + 3)) :=
    Finset.sum_le_sum (fun k hk => pair_cells hao (by omega) hm (Finset.mem_range.mp hk))
  have hF : ∑ i ∈ range R, 2 * ((2 * m : ℕ) : ℝ) ^ 2 * Ic a (2 * m) col (2 * m + i)
      ≤ ∑ i ∈ range R, (Dt a col (2 * m + i) + (4 * a + 1)) :=
    Finset.sum_le_sum (fun i _ => free_cell (by omega) (by omega) (by omega))
  rw [← Finset.mul_sum] at hP hF
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hP hF
  simp only [Finset.sum_add_distrib]
  rw [mul_add, mul_add]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hfin : (m:ℝ) * (8 * a + 3) + (R:ℝ) * (4 * a + 1) ≤ 5 * (a:ℝ) * ((a:ℝ) * m) := by
    rw [hRr]; nlinarith
  linarith

/-- **Lemma 0 for c = 2** (`n = a²m`) -/
theorem disc_reduction2 (hao : Odd a) (ha : 3 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    8 * (m:ℝ) ^ 2 * J2 a (muO a (2 * m) col) (qO a (2 * m) col)
        (muS a (2 * m) (colE col)) (qS a (2 * m) (colE col)) (rhoS a (2 * m) col)
      ≤ (AxayCZ.monoC a 2 (a * a * m) col : ℝ) + 7 * ((a:ℝ) ^ 2 * m) := by
  set M := 2 * m with hMdef
  have ha1 : 1 ≤ a := by omega
  have hM : 1 ≤ M := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  have hMr : ((M : ℕ) : ℝ) = 2 * m := by rw [hMdef]; push_cast; ring
  have h0 : Col (rO a M col) := col_rd_step ha1 M (colO col)
  have h1 : Col (rE a M col) := col_rd_step ha1 M (colE col)
  have hX : (a:ℝ) / 2 = ((a * m : ℕ) : ℝ) / M := by rw [hMr]; push_cast; field_simp
  have hX' : (a:ℝ) / 2 = ((m : ℕ) : ℝ) * a / M := by rw [hMr]; field_simp
  -- J2 = ∫ BB2 + ∫ cc·(Q₀ + Q₁ − ω)
  have hφ : Continuous (fun ω => Q (rO a M col) ω + Q (rE a M col) ω - ω) :=
    ((continuous_Q h0).add (continuous_Q h1)).sub continuous_id
  have hcc : ∀ u v, IntervalIntegrable
      (fun ω => cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω)) volume u v :=
    fun u v => (ii_of_bound (C := 1) (cc_meas a M col) (fun ω => cc_abs ω) u v).mul_continuousOn
      hφ.continuousOn
  have hX0 : (0:ℝ) ≤ a / 2 := by positivity
  have hBB0 : IntervalIntegrable (BB (rO a M col)) volume 0 (a / 2) :=
    ii_of_bound_on (measurable_BB h0) hX0 (C := a / 2) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h0 hω.1)]; exact (BB_le h0 hω.1).trans hω.2)
  have hBB1 : IntervalIntegrable (BB (rE a M col)) volume 0 (a / 2) :=
    ii_of_bound_on (measurable_BB h1) hX0 (C := a / 2) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h1 hω.1)]; exact (BB_le h1 hω.1).trans hω.2)
  have hJ : J2 a (muO a M col) (qO a M col) (muS a M (colE col)) (qS a M (colE col)) (rhoS a M col)
      = ((∫ ω in (0:ℝ)..(a / 2), BB (rO a M col) ω) + ∫ ω in (0:ℝ)..(a / 2), BB (rE a M col) ω) / 2
        + ∫ ω in (0:ℝ)..(a / 2), cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω) := by
    unfold J2
    rw [rdO (by omega) M col]
    have e : ∀ ω, cost2 (a:ℝ) (avg (muO a M col) (muS a M (colE col))) (rhoS a M col)
        (rO a M col) (rE a M col) ω
        = (BB (rO a M col) ω + BB (rE a M col) ω) / 2
          + cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω) := by
      intro ω; rw [cost2_split h0 h1]; rfl
    show ∫ ω in (0:ℝ)..(a / 2), cost2 (a:ℝ) (avg (muO a M col) (muS a M (colE col))) (rhoS a M col)
        (rO a M col) (rE a M col) ω = _
    simp_rw [e]
    rw [intervalIntegral.integral_add ((hBB0.add hBB1).div_const 2) (hcc 0 (a / 2)),
      intervalIntegral.integral_div, intervalIntegral.integral_add hBB0 hBB1]
  -- the three comparisons
  have hT0 := term1K (col := colO col) (A := a) (m := M) ha1 hM (K := m) (by omega)
  have hT1 := term1K (col := colE col) (A := a) (m := M) ha1 hM (K := m) (by omega)
  rw [← hX'] at hT0 hT1
  have hT2 := term2c2 (col := col) hao (by omega) hm
  have hcells := int_cellsN (M := M) (a * m) (hcc)
  rw [← hX] at hcells
  have hdec := mono2_decomp hao (by omega) (a * a * m) col
  have hN : a * a * m / a = a * m := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left (a * m) (by omega)
  rw [hN] at hdec
  have hS := S2_blue_ge (a * m) col
  -- assemble
  have hIc : ∑ s ∈ range (a * m), Ic a M col s
      = ∫ ω in (0:ℝ)..(a / 2), cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω) := by
    rw [hcells]; rfl
  rw [hMdef] at hIc
  rw [← hIc] at hJ
  have hDt : ∑ s ∈ range (a * m), Dt a col s
      = ∑ t ∈ range (a * m), fr col (a * (t + 1)) * (2 * Fs col (2 * t + 1) - (2 * t + 1)) := rfl
  have hM2 : ((2 * m : ℕ) : ℝ) ^ 2 = 4 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hT2
  have hM2' : ((M : ℕ) : ℝ) ^ 2 = 4 * (m:ℝ) ^ 2 := by rw [hMr]; ring
  rw [hM2'] at hT0 hT1
  rw [hJ]
  rw [← rO] at hT0; rw [← rE] at hT1
  rw [← hDt] at hdec
  linarith

lemma monoC_mono (a c : ℕ) {n n' : ℕ} (h : n' ≤ n) (col : ℕ → Bool) :
    AxayCZ.monoC a c n' col ≤ AxayCZ.monoC a c n col := by
  unfold AxayCZ.monoC
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro t ht
  simp only [Finset.mem_product, Finset.mem_Icc] at ht ⊢
  omega

/-- the lower bound at `n = a²m` -/
theorem disc_lower_c2_block (hao : Odd a) (ha : 262144 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 - 1600 / (a:ℝ)) * 4 * (m:ℝ) ^ 2 / (a:ℝ) ^ 2 - 7 * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a 2 (a * a * m) col : ℝ) := by
  have har : (262144:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  have hJ := asymptotic_rate_c2 (a := (a:ℝ)) har (col_muO a (2 * m) col)
    (col_qO (a := a) (by omega) (2 * m) col) (col_muS a (2 * m) (colE col)) (col_qS a (2 * m) (colE col))
    (col_rhoS a (2 * m) col)
  have hR := disc_reduction2 hao (by omega) hm col
  have hm2 : (0:ℝ) ≤ 8 * (m:ℝ) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left hJ hm2
  have e : 8 * (m:ℝ) ^ 2 * ((1 - 1600 / (a:ℝ)) / (2 * (a:ℝ) ^ 2))
      = (1 - 1600 / (a:ℝ)) * 4 * (m:ℝ) ^ 2 / (a:ℝ) ^ 2 := by
    field_simp; ring
  linarith

/-- **the discrete lower bound for a x + a y = 2 z**: for odd `a ≥ 2¹⁸` and every `n`,
    `(1 − 1600/a) · 4n²/a⁶ − 8n ≤ #mono(n)` for every 2-colouring of `[1, n]`. -/
theorem disc_lower_c2 (hao : Odd a) (ha : 262144 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (1 - 1600 / (a:ℝ)) * 4 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 - 8 * n ≤ (AxayCZ.monoC a 2 n col : ℝ) := by
  have har : (262144:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  have hτ0 : 0 ≤ 1 - 1600 / (a:ℝ) := by
    have : 1600 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  have hτ1 : 1 - 1600 / (a:ℝ) ≤ 1 := by
    have : 0 ≤ 1600 / (a:ℝ) := by positivity
    linarith
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hA6 : (0:ℝ) < (a:ℝ) ^ 6 := by positivity
  have ha4 : (8:ℝ) ≤ (a:ℝ) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) har 4]
  set m := n / (a * a) with hmdef
  have hdm : a * a * m + n % (a * a) = n := by rw [hmdef]; exact Nat.div_add_mod n (a * a)
  have hmod := Nat.mod_lt n (show 0 < a * a by positivity)
  have hle : a * a * m ≤ n := Nat.le.intro hdm
  have hle2 : n ≤ a * a * m + a * a := by linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- n < a²: the bound is ≤ 0
    have hn : (n:ℝ) < (a:ℝ) ^ 2 := by
      have : n < a * a := by rw [hm, mul_zero, zero_add] at hdm; rw [← hdm]; exact hmod
      have : (n:ℝ) < ((a * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; nlinarith
    have h1 : (1 - 1600 / (a:ℝ)) * 4 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 ≤ 8 * n := by
      rw [div_le_iff₀ hA6]
      have : (1 - 1600 / (a:ℝ)) * 4 * (n:ℝ) ^ 2 ≤ 4 * (n:ℝ) * (a:ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hτ1 (show (0:ℝ) ≤ 4 * (n:ℝ) ^ 2 by positivity)
        nlinarith
      have h2 : 4 * (n:ℝ) * (a:ℝ) ^ 2 ≤ 8 * n * (a:ℝ) ^ 6 := by
        have : (a:ℝ) ^ 2 ≤ (a:ℝ) ^ 6 := by
          have h1a : (1:ℝ) ≤ a := by linarith
          exact pow_le_pow_right₀ h1a (by norm_num)
        nlinarith
      linarith
    have := (AxayCZ.monoC a 2 n col).cast_nonneg (α := ℝ)
    linarith
  · have hblock := disc_lower_c2_block hao ha hm col
    have hmono := monoC_mono a 2 hle col
    have hmonor : (AxayCZ.monoC a 2 (a * a * m) col : ℝ) ≤ AxayCZ.monoC a 2 n col := by
      exact_mod_cast hmono
    set x : ℝ := (a:ℝ) ^ 2 * m with hx
    have hxn : x ≤ n := by
      have : ((a * a * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
      push_cast at this; rw [hx]; nlinarith
    have hxn2 : (n:ℝ) - (a:ℝ) ^ 2 ≤ x := by
      have : (n:ℝ) ≤ ((a * a * m + a * a : ℕ) : ℝ) := by exact_mod_cast hle2
      push_cast at this; rw [hx]; nlinarith
    have hx0 : 0 ≤ x := by positivity
    -- 4m²/a² = 4x²/a⁶
    have e : (1 - 1600 / (a:ℝ)) * 4 * (m:ℝ) ^ 2 / (a:ℝ) ^ 2
        = (1 - 1600 / (a:ℝ)) * 4 * x ^ 2 / (a:ℝ) ^ 6 := by
      rw [hx]; field_simp
    rw [e] at hblock
    have key : (1 - 1600 / (a:ℝ)) * 4 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6
        - (1 - 1600 / (a:ℝ)) * 4 * x ^ 2 / (a:ℝ) ^ 6 ≤ n := by
      rw [← sub_div, div_le_iff₀ hA6]
      have hd : (n:ℝ) ^ 2 - x ^ 2 ≤ 2 * (a:ℝ) ^ 2 * n := by nlinarith
      have hd0 : 0 ≤ (n:ℝ) ^ 2 - x ^ 2 := by nlinarith
      have h1 : (1 - 1600 / (a:ℝ)) * 4 * (n:ℝ) ^ 2 - (1 - 1600 / (a:ℝ)) * 4 * x ^ 2
          ≤ 4 * ((n:ℝ) ^ 2 - x ^ 2) := by nlinarith
      have h2 : 8 * (a:ℝ) ^ 2 * n ≤ n * (a:ℝ) ^ 6 := by
        have : (a:ℝ) ^ 6 = (a:ℝ) ^ 4 * (a:ℝ) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg (a:ℝ)]
      nlinarith
    have h7 : 7 * x ≤ 7 * n := by linarith
    rw [hx] at h7
    linarith

/-- the same bound for the minimum over colourings -/
theorem MminC_lower_c2 (hao : Odd a) (ha : 262144 ≤ a) (n : ℕ) :
    (1 - 1600 / (a:ℝ)) * 4 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 - 8 * n ≤ (AxayCZ.MminC a 2 n : ℝ) := by
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a 2 n col = AxayCZ.MminC a 2 n :=
    Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a 2 n col = k}) ⟨_, fun _ => true, rfl⟩
  rw [← hcol]
  exact disc_lower_c2 hao ha n col

end AxayC2
