/-
  AxayCZ.CGMain — **the lower bound for a x + a y = c z, c = 2h even, a odd**.
    2 M² · Jν ≤ #mono(a² m) + 13 a² m           (M = c m, Λ = a/c)       `disc_reductionG`
    Jν ≥ (1/h) · JK a Λ …   (the z-colour average ν over the c sums of a cell dominates
                              the two self-paired classes' share)                       `Jnu_ge`
  and with `AxayCK.asymptotic_lower_c2K` this gives #mono(n) ≥ (1 − τ) c³ n² / (2 a⁶) − O(n).
-/
import AxayCZ.CGStep
import AxayCZ.CKMain

open MeasureTheory Set Finset Asym AxayC2

noncomputable section

namespace AxayCG

variable {a h m : ℕ} {col : ℕ → Bool}

/-- the continuum cost with the cell-average z-colour -/
def Jnu (a h m : ℕ) (col : ℕ → Bool) : ℝ :=
  ∫ ω in (0:ℝ)..((a:ℝ) / (2 * h)),
    (BB2 (rO a (2 * h * m) (colS h col)) (rE a (2 * h * m) (colS h col)) ω
      + ccG a (2 * h) m col ω
        * (Q (rO a (2 * h * m) (colS h col)) ω + Q (rE a (2 * h * m) (colS h col)) ω - ω))

/-- **the discrete reduction for even c** (`n = a² m`) -/
theorem disc_reductionG (hh : 1 ≤ h) (ha : 2 * h ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    2 * ((2 * h * m : ℕ) : ℝ) ^ 2 * Jnu a h m col
      ≤ (AxayCZ.monoC a (2 * h) (a * a * m) col : ℝ) + 13 * ((a:ℝ) ^ 2 * m) := by
  set M := 2 * h * m with hMdef
  have ha1 : 1 ≤ a := by omega
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hMr : ((M : ℕ) : ℝ) = 2 * h * m := by rw [hMdef]; push_cast; ring
  set cS := colS h col with hcS
  have h0 : Col (rO a M cS) := col_rd_step ha1 M (colO cS)
  have h1 : Col (rE a M cS) := col_rd_step ha1 M (colE cS)
  have hX : (a:ℝ) / (2 * h) = ((a * m : ℕ) : ℝ) / M := by rw [hMr]; push_cast; field_simp
  have hX' : (a:ℝ) / (2 * h) = ((m : ℕ) : ℝ) * a / M := by rw [hMr]; field_simp
  have hφ : Continuous (fun ω => Q (rO a M cS) ω + Q (rE a M cS) ω - ω) :=
    ((continuous_Q h0).add (continuous_Q h1)).sub continuous_id
  have hcG := col_ccG a (2 * h) m col
  have hcc : ∀ u v, IntervalIntegrable
      (fun ω => ccG a (2 * h) m col ω * (Q (rO a M cS) ω + Q (rE a M cS) ω - ω)) volume u v :=
    fun u v => (ii_of_bound (C := 1) hcG.meas (fun ω => by
      rw [abs_of_nonneg (hcG.nonneg ω)]; exact hcG.le_one ω) u v).mul_continuousOn
      hφ.continuousOn
  have hX0 : (0:ℝ) ≤ a / (2 * h) := by positivity
  have hBB0 : IntervalIntegrable (BB (rO a M cS)) volume 0 (a / (2 * h)) :=
    ii_of_bound_on (measurable_BB h0) hX0 (C := a / (2 * h)) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h0 hω.1)]; exact (BB_le h0 hω.1).trans hω.2)
  have hBB1 : IntervalIntegrable (BB (rE a M cS)) volume 0 (a / (2 * h)) :=
    ii_of_bound_on (measurable_BB h1) hX0 (C := a / (2 * h)) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h1 hω.1)]; exact (BB_le h1 hω.1).trans hω.2)
  have hJ : Jnu a h m col
      = ((∫ ω in (0:ℝ)..(a / (2 * h)), BB (rO a M cS) ω)
          + ∫ ω in (0:ℝ)..(a / (2 * h)), BB (rE a M cS) ω) / 2
        + ∫ ω in (0:ℝ)..(a / (2 * h)),
            ccG a (2 * h) m col ω * (Q (rO a M cS) ω + Q (rE a M cS) ω - ω) := by
    unfold Jnu BB2
    rw [intervalIntegral.integral_add ((hBB0.add hBB1).div_const 2) (hcc 0 (a / (2 * h))),
      intervalIntegral.integral_div, intervalIntegral.integral_add hBB0 hBB1]
  have hT0 := term1K (col := colO cS) (A := a) (m := M) ha1 hM (K := m)
    (by rw [hMdef]; nlinarith)
  have hT1 := term1K (col := colE cS) (A := a) (m := M) ha1 hM (K := m)
    (by rw [hMdef]; nlinarith)
  rw [← hX'] at hT0 hT1
  have hT2 := term2G (col := col) ha hh hm
  have hcells := int_cellsN (M := M) (a * m) hcc
  rw [← hX] at hcells
  have hdec := cntS_decomp a h (a * m) col
  have hle := cntS_le hh ha (a * a * m) col
  have hN : a * a * m / a = a * m := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left (a * m) (by omega)
  rw [hN] at hle
  have hler : (cntS a h (a * m) col : ℝ) ≤ AxayCZ.monoC a (2 * h) (a * a * m) col := by
    exact_mod_cast hle
  have hS := S2_blue_ge (a * m) cS
  have hIc : ∑ s ∈ range (a * m), IcG a h m col s
      = ∫ ω in (0:ℝ)..(a / (2 * h)),
          ccG a (2 * h) m col ω * (Q (rO a M cS) ω + Q (rE a M cS) ω - ω) := by
    rw [hcells]; rfl
  rw [hIc] at hT2
  have hDt : ∑ s ∈ range (a * m), DtG a h col s
      = ∑ t ∈ range (a * m), fr col (a * (t + 1)) * (2 * Fs cS (2 * t + 1) - (2 * t + 1)) := rfl
  rw [← hDt] at hdec
  rw [hJ]
  rw [← rO] at hT0; rw [← rE] at hT1
  have hA2 : ((a:ℕ):ℝ) ^ 2 * (m:ℝ) = (a:ℝ) ^ 2 * m := rfl
  nlinarith


/-- the cell average contains the two self-paired z-colours -/
lemma nuG_pair (hh : 1 ≤ h) (k : ℕ) :
    (fr col (h * (a * (2 * k + 1))) + fr col (h * (a * (2 * k + 2)))) / (2 * h)
        ≤ nuG a (2 * h) col k
      ∧ nuG a (2 * h) col k
        ≤ 1 - (2 - fr col (h * (a * (2 * k + 1))) - fr col (h * (a * (2 * k + 2)))) / (2 * h) := by
  set f : ℕ → ℝ := fun j => fr col (a * (2 * h * k + j + 1)) with hf
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have e1 : f (h - 1) = fr col (h * (a * (2 * k + 1))) := by
    simp only [hf]; congr 1
    rw [Nat.add_assoc, Nat.sub_add_cancel hh]; ring
  have e2 : f (2 * h - 1) = fr col (h * (a * (2 * k + 2))) := by
    simp only [hf]; congr 1
    rw [Nat.add_assoc, Nat.sub_add_cancel (show 1 ≤ 2 * h by omega)]; ring
  have hne : h - 1 ≠ 2 * h - 1 := by omega
  have hsub : ({h - 1, 2 * h - 1} : Finset ℕ) ⊆ range (2 * h) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]; omega
  have hsplit := Finset.sum_sdiff (f := f) hsub
  rw [Finset.sum_pair hne, e1, e2] at hsplit
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_pair hne, Finset.card_range] at hcard
  have hR0 : 0 ≤ ∑ j ∈ range (2 * h) \ {h - 1, 2 * h - 1}, f j :=
    Finset.sum_nonneg (fun j _ => fr_nonneg _ _)
  have hR1 : ∑ j ∈ range (2 * h) \ {h - 1, 2 * h - 1}, f j
      ≤ ((2 * h - 2 : ℕ) : ℝ) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ range (2 * h) \ {h - 1, 2 * h - 1}) =>
      fr_le_one col (a * (2 * h * k + j + 1)))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    have hc : (range (2 * h) \ {h - 1, 2 * h - 1}).card = 2 * h - 2 := by omega
    rw [hc] at this; exact this
  have hc2 : ((2 * h - 2 : ℕ) : ℝ) = 2 * h - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc2] at hR1
  have hν : nuG a (2 * h) col k = (∑ j ∈ range (2 * h), f j) / (2 * h) := by
    unfold nuG; push_cast; rfl
  rw [hν, ← hsplit]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith
  · rw [one_sub_div (by positivity), div_le_div_iff_of_pos_right (by positivity)]; linarith

/-- **the continuum comparison**: the cell-average z-colour dominates the self-paired share -/
theorem Jnu_ge (hao : Odd a) (ha3 : 3 ≤ a) (hh : 1 ≤ h) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / (2 * h)) (muO a (2 * h * m) (colS h col))
        (qO a (2 * h * m) (colS h col)) (muS a (2 * h * m) (colE (colS h col)))
        (qS a (2 * h * m) (colE (colS h col))) (ccG a (2 * h) m col)
      ≤ Jnu a h m col := by
  set M := 2 * h * m with hMdef
  set cS := colS h col with hcS
  set Λ : ℝ := (a:ℝ) / (2 * h) with hΛ
  have ha1 : 1 ≤ a := by omega
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hMr : ((M : ℕ) : ℝ) = 2 * h * m := by rw [hMdef]; push_cast; ring
  have h0 : Col (rO a M cS) := col_rd_step ha1 M (colO cS)
  have h1 : Col (rE a M cS) := col_rd_step ha1 M (colE cS)
  have hcG := col_ccG a (2 * h) m col
  have hχ : Col (avg (muO a M cS) (muS a M (colE cS))) := Col.avg (col_muO a M cS) (col_muS a M _)
  have e0 : rd (a:ℝ) (muO a M cS) (qO a M cS) = rO a M cS := by
    rw [rdO (by omega) M cS]; rfl
  have e1 : rd (a:ℝ) (muS a M (colE cS)) (qS a M (colE cS)) = rE a M cS := rfl
  unfold AxayCK.JK Jnu
  rw [e0, e1, ← intervalIntegral.integral_const_mul]
  have hΛ0 : 0 ≤ Λ := by positivity
  have hφ : Continuous (fun ω => Q (rO a M cS) ω + Q (rE a M cS) ω - ω) :=
    ((continuous_Q h0).add (continuous_Q h1)).sub continuous_id
  have hcc : IntervalIntegrable
      (fun ω => ccG a (2 * h) m col ω * (Q (rO a M cS) ω + Q (rE a M cS) ω - ω)) volume 0 Λ :=
    (ii_of_bound (C := 1) hcG.meas (fun ω => by
      rw [abs_of_nonneg (hcG.nonneg ω)]; exact hcG.le_one ω) 0 Λ).mul_continuousOn
      hφ.continuousOn
  have hB2 : IntervalIntegrable (BB2 (rO a M cS) (rE a M cS)) volume 0 Λ :=
    ii_of_bound_on (measurable_BB2 h0 h1) hΛ0 (C := Λ) (fun ω hω => by
      rw [abs_of_nonneg (BB2_nonneg h0 h1 hω.1)]; exact (BB2_le h0 h1 hω.1).trans hω.2)
  apply intervalIntegral.integral_mono_on_of_le_Ioo hΛ0
  · exact (AxayCK.ii_cost2K hχ hcG h0 h1 le_rfl hΛ0).const_mul _
  · exact hB2.add hcc
  intro ω hω
  have hω0 : 0 < ω := hω.1
  have hRR := RR2_nonneg h0 h1 hω0.le
  have hBB := BB2_nonneg h0 h1 hω0.le
  have hdiff := RR2_sub_BB2 h0 h1 ω
  rw [Q_avg h0 h1] at hdiff
  set RR := RR2 (rO a M cS) (rE a M cS) ω
  set BBv := BB2 (rO a M cS) (rE a M cS) ω
  have hint : BBv + ccG a (2 * h) m col ω * (Q (rO a M cS) ω + Q (rE a M cS) ω - ω)
      = ccG a (2 * h) m col ω * RR + (1 - ccG a (2 * h) m col ω) * BBv := by
    linear_combination (-ccG a (2 * h) m col ω) * hdiff
  show 1 / (h:ℝ) * AxayCK.costK Λ _ _ _ _ ω ≤ _
  rw [hint]
  unfold AxayCK.costK
  split_ifs with hω1
  · -- the coupled range: the m-cell k
    set k := ⌈(m:ℝ) * ω⌉₊ - 1 with hk
    have hpos : 0 < ⌈(m:ℝ) * ω⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hck : ⌈(m:ℝ) * ω⌉₊ = k + 1 := by omega
    have hcb := Nat.ceil_eq_iff (show k + 1 ≠ 0 by omega) |>.mp hck
    rw [Nat.add_sub_cancel] at hcb
    have hk1 : (k:ℝ) / m < ω := by rw [div_lt_iff₀ hm0]; linarith [hcb.1]
    have hk2 : ω ≤ ((k:ℝ) + 1) / m := by rw [le_div_iff₀ hm0]; push_cast at hcb; linarith [hcb.2]
    have hkm : k < m := by
      have : (k:ℝ) < m := by
        have := hcb.1
        nlinarith
      exact_mod_cast this
    rw [ccG_cell hm hkm hk1 hk2]
    have hb : blk a M (Λ * ω) = k + 1 := by
      apply blk_eq ha1 hM
      · rw [hMr, hΛ, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hm0] at hk1
        field_simp; nlinarith
      · rw [hMr, hΛ, le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hm0] at hk2
        field_simp; nlinarith
    have hav : avg (muO a M cS) (muS a M (colE cS)) (Λ * ω)
        = (fr col (h * (a * (2 * k + 1))) + fr col (h * (a * (2 * k + 2)))) / 2 := by
      simp only [avg]; rw [muO_blk hao hb, muE_blk hb]; rfl
    rw [hav]
    obtain ⟨p1, p2⟩ := nuG_pair (a := a) (col := col) hh k
    set g1 := fr col (h * (a * (2 * k + 1)))
    set g2 := fr col (h * (a * (2 * k + 2)))
    set ν := nuG a (2 * h) col k
    have q1 : 1 / (h:ℝ) * ((g1 + g2) / 2) ≤ ν := by
      have : 1 / (h:ℝ) * ((g1 + g2) / 2) = (g1 + g2) / (2 * h) := by field_simp
      linarith
    have q2 : 1 / (h:ℝ) * (1 - (g1 + g2) / 2) ≤ 1 - ν := by
      have : 1 / (h:ℝ) * (1 - (g1 + g2) / 2) = (2 - g1 - g2) / (2 * h) := by field_simp; ring
      linarith
    have r1 := mul_le_mul_of_nonneg_right q1 hRR
    have r2 := mul_le_mul_of_nonneg_right q2 hBB
    nlinarith
  · -- the free range
    have hc0 := hcG.nonneg ω
    have hc1 := hcG.le_one ω
    have hX : 0 ≤ ccG a (2 * h) m col ω * RR + (1 - ccG a (2 * h) m col ω) * BBv := by
      have := mul_nonneg hc0 hRR
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ccG a (2 * h) m col ω) hBB
      linarith
    have hh1 : 1 / (h:ℝ) ≤ 1 := by
      rw [div_le_one hh0]; exact_mod_cast hh
    nlinarith


/-- the lower bound at `n = a² m`, with an explicit `τ = 6400 h²/a` (`c = 2h`) -/
theorem disc_lower_even_block (hao : Odd a) (hh : 1 ≤ h) (ha : 1048576 * h ^ 2 ≤ a) (hm : 1 ≤ m)
    (col : ℕ → Bool) :
    (1 - 6400 * (h:ℝ) ^ 2 / a) * 4 * (h:ℝ) ^ 3 * (m:ℝ) ^ 2 / (a:ℝ) ^ 2 - 13 * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a (2 * h) (a * a * m) col : ℝ) := by
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0:ℝ) < h := by linarith
  have har : (1048576:ℝ) * (h:ℝ) ^ 2 ≤ a := by exact_mod_cast ha
  have hh2 : (1:ℝ) ≤ (h:ℝ) ^ 2 := by nlinarith
  have ha0 : (0:ℝ) < a := by nlinarith
  have ha3 : 3 ≤ a := by nlinarith
  have h2a : 2 * h ≤ a := by nlinarith
  set τ : ℝ := 6400 * (h:ℝ) ^ 2 / a with hτ
  set Λ : ℝ := (a:ℝ) / (2 * h) with hΛ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 / 10 := by
    rw [hτ, div_lt_iff₀ ha0]; nlinarith
  have hΛ0 : 0 < Λ := by positivity
  have hΛa : 2 * Λ ≤ a := by
    rw [hΛ]; rw [show 2 * ((a:ℝ) / (2 * h)) = a / h by field_simp, div_le_iff₀ hh0]
    nlinarith
  have hΛh : (a:ℝ) = 2 * h * Λ := by rw [hΛ]; field_simp
  have hτΛ : τ * Λ ^ 2 = 1600 * a := by
    rw [hτ, hΛ]; field_simp; ring
  have hΛτ : 4 * (a:ℝ) ≤ τ * Λ ^ 2 := by rw [hτΛ]; linarith
  -- a ≥ 2²⁰ h² gives Λ ≥ 2¹⁹ h
  have hΛbig : 524288 * (h:ℝ) ≤ Λ := by
    rw [hΛ, le_div_iff₀ (by positivity)]; nlinarith
  have hΛ4 : 2048 * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    rw [hΛh]
    have : 2048 * (2 * (h:ℝ) * Λ) ^ 2 = 8192 * (h:ℝ) ^ 2 * Λ ^ 2 := by ring
    rw [this]
    have hL2 : (524288 * (h:ℝ)) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by positivity) hΛbig 2
    nlinarith [sq_nonneg Λ, sq_nonneg (h:ℝ)]
  have hΛε : 4 / min (τ / 400) (1 / 65536) ≤ Λ := by
    rcases min_cases (τ / 400) (1 / 65536 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · rw [div_le_iff₀ (by positivity)]
      have : Λ * (τ / 400) = 8 * (h:ℝ) := by
        rw [hτ, hΛ]; field_simp; ring
      rw [this]; linarith
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hJK := AxayCK.asymptotic_lower_c2K hτ0 hτ1 hΛε hΛa hΛτ hΛ4
    (col_muO a (2 * h * m) (colS h col)) (col_qO (a := a) (by omega) (2 * h * m) (colS h col))
    (col_muS a (2 * h * m) (colE (colS h col))) (col_qS a (2 * h * m) (colE (colS h col)))
    (col_ccG a (2 * h) m col)
  have hJn := Jnu_ge hao ha3 hh hm col
  have hR := disc_reductionG hh h2a hm col
  set JKv := AxayCK.JK (a:ℝ) Λ (muO a (2 * h * m) (colS h col)) (qO a (2 * h * m) (colS h col))
    (muS a (2 * h * m) (colE (colS h col))) (qS a (2 * h * m) (colE (colS h col)))
    (ccG a (2 * h) m col)
  have hM2 : ((2 * h * m : ℕ) : ℝ) ^ 2 = 4 * (h:ℝ) ^ 2 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hR
  have hpos : (0:ℝ) ≤ 2 * (4 * (h:ℝ) ^ 2 * (m:ℝ) ^ 2) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hJn hpos
  have k2 : (1 - τ) / (8 * Λ ^ 2) * (2 * (4 * (h:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (h:ℝ)))
      ≤ JKv * (2 * (4 * (h:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (h:ℝ))) :=
    mul_le_mul_of_nonneg_right hJK (by positivity)
  have e : (1 - τ) / (8 * Λ ^ 2) * (2 * (4 * (h:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (h:ℝ)))
      = (1 - τ) * 4 * (h:ℝ) ^ 3 * (m:ℝ) ^ 2 / (a:ℝ) ^ 2 := by
    rw [hΛ]; field_simp; ring
  rw [e] at k2
  nlinarith

/-- **the discrete lower bound for a x + a y = c z, c even**: for odd `a ≥ 2¹⁸ c²` and every `n`,
    `(1 − 1600 c²/a) · c³ n² / (2 a⁶) − 14 n ≤ #mono(n)` for every 2-colouring of `[1, n]`. -/
theorem disc_lower_even {c : ℕ} (hc : Even c) (hc2 : 2 ≤ c) (hao : Odd a)
    (ha : 262144 * c ^ 2 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (1 - 1600 * (c:ℝ) ^ 2 / a) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (2 * (a:ℝ) ^ 6) - 14 * n
      ≤ (AxayCZ.monoC a c n col : ℝ) := by
  obtain ⟨h, hch⟩ := hc
  have hc' : c = 2 * h := by omega
  subst hc'
  have hh : 1 ≤ h := by omega
  have ha' : 1048576 * h ^ 2 ≤ a := by nlinarith
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have har : (1048576:ℝ) * (h:ℝ) ^ 2 ≤ a := by exact_mod_cast ha'
  have ha0 : (0:ℝ) < a := by nlinarith
  have ha1 : (1:ℝ) ≤ a := by nlinarith
  have hha : 2 * (h:ℝ) ≤ a := by nlinarith
  have ec : (1 - 1600 * (((2 * h : ℕ) : ℝ)) ^ 2 / a) * (((2 * h : ℕ) : ℝ)) ^ 3 * (n:ℝ) ^ 2
      / (2 * (a:ℝ) ^ 6) = (1 - 6400 * (h:ℝ) ^ 2 / a) * 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 := by
    push_cast; field_simp; ring
  rw [ec]
  set τ : ℝ := 6400 * (h:ℝ) ^ 2 / a with hτ
  have hτ1 : 1 - τ ≤ 1 := by
    have : 0 ≤ τ := by positivity
    linarith
  have hτ0 : 0 ≤ 1 - τ := by
    have : τ ≤ 1 := by rw [hτ, div_le_one ha0]; nlinarith
    linarith
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hA6 : (0:ℝ) < (a:ℝ) ^ 6 := by positivity
  -- 4 h³ ≤ a⁴ / 2  (crudely)
  have hh3 : 8 * (h:ℝ) ^ 3 ≤ (a:ℝ) ^ 4 := by
    have h8 : 8 * (h:ℝ) ^ 3 ≤ (2 * (h:ℝ)) ^ 3 := by nlinarith
    have : (2 * (h:ℝ)) ^ 3 ≤ (a:ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hha 3
    have : (a:ℝ) ^ 3 ≤ (a:ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
    linarith
  have ha1n : 1 ≤ a := by nlinarith
  set m := n / (a * a) with hmdef
  have hdm : a * a * m + n % (a * a) = n := by rw [hmdef]; exact Nat.div_add_mod n (a * a)
  have hmod := Nat.mod_lt n (show 0 < a * a from Nat.mul_pos (by omega) (by omega))
  have hle : a * a * m ≤ n := Nat.le.intro hdm
  have hle2 : n ≤ a * a * m + a * a := by linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hn : (n:ℝ) < (a:ℝ) ^ 2 := by
      have : n < a * a := by rw [hm, mul_zero, zero_add] at hdm; rw [← hdm]; exact hmod
      have : (n:ℝ) < ((a * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; nlinarith
    have h1 : (1 - τ) * 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 ≤ 14 * n := by
      rw [div_le_iff₀ hA6]
      have hA : (1 - τ) * 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 ≤ 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hτ1 (show (0:ℝ) ≤ 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 by positivity)
        linarith
      have hB : 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 ≤ 4 * (h:ℝ) ^ 3 * n * (a:ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hn.le (show (0:ℝ) ≤ 4 * (h:ℝ) ^ 3 * n by positivity)
        nlinarith
      have hC : 4 * (h:ℝ) ^ 3 * n * (a:ℝ) ^ 2 ≤ 14 * n * (a:ℝ) ^ 6 := by
        have : (a:ℝ) ^ 6 = (a:ℝ) ^ 4 * (a:ℝ) ^ 2 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right hh3 (show (0:ℝ) ≤ n * (a:ℝ) ^ 2 by positivity)
        nlinarith
      linarith
    have := (AxayCZ.monoC a (2 * h) n col).cast_nonneg (α := ℝ)
    linarith
  · have hblock := disc_lower_even_block hao hh ha' hm col
    have hmono := monoC_mono a (2 * h) hle col
    have hmonor : (AxayCZ.monoC a (2 * h) (a * a * m) col : ℝ) ≤ AxayCZ.monoC a (2 * h) n col := by
      exact_mod_cast hmono
    set x : ℝ := (a:ℝ) ^ 2 * m with hx
    have hxn : x ≤ n := by
      have : ((a * a * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
      push_cast at this; rw [hx]; nlinarith
    have hxn2 : (n:ℝ) - (a:ℝ) ^ 2 ≤ x := by
      have : (n:ℝ) ≤ ((a * a * m + a * a : ℕ) : ℝ) := by exact_mod_cast hle2
      push_cast at this; rw [hx]; nlinarith
    have hx0 : 0 ≤ x := by positivity
    have e : (1 - τ) * 4 * (h:ℝ) ^ 3 * (m:ℝ) ^ 2 / (a:ℝ) ^ 2
        = (1 - τ) * 4 * (h:ℝ) ^ 3 * x ^ 2 / (a:ℝ) ^ 6 := by
      rw [hx]; field_simp
    rw [e] at hblock
    have key : (1 - τ) * 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6
        - (1 - τ) * 4 * (h:ℝ) ^ 3 * x ^ 2 / (a:ℝ) ^ 6 ≤ n := by
      rw [← sub_div, div_le_iff₀ hA6]
      have hd : (n:ℝ) ^ 2 - x ^ 2 ≤ 2 * (a:ℝ) ^ 2 * n := by nlinarith
      have hd0 : 0 ≤ (n:ℝ) ^ 2 - x ^ 2 := by nlinarith
      have hD0 : (0:ℝ) ≤ 4 * (h:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2) := mul_nonneg (by positivity) hd0
      have h1 : (1 - τ) * 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 - (1 - τ) * 4 * (h:ℝ) ^ 3 * x ^ 2
          ≤ 4 * (h:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2) := by
        have := mul_le_mul_of_nonneg_right hτ1 hD0
        have e : (1 - τ) * 4 * (h:ℝ) ^ 3 * (n:ℝ) ^ 2 - (1 - τ) * 4 * (h:ℝ) ^ 3 * x ^ 2
            = (1 - τ) * (4 * (h:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2)) := by ring
        rw [e]; linarith
      have h2 : 4 * (h:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2) ≤ 8 * (h:ℝ) ^ 3 * (a:ℝ) ^ 2 * n := by
        have := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 4 * (h:ℝ) ^ 3 by positivity)
        have e : 4 * (h:ℝ) ^ 3 * (2 * (a:ℝ) ^ 2 * n) = 8 * (h:ℝ) ^ 3 * (a:ℝ) ^ 2 * n := by ring
        linarith
      have h3 : 8 * (h:ℝ) ^ 3 * (a:ℝ) ^ 2 * n ≤ n * (a:ℝ) ^ 6 := by
        have := mul_le_mul_of_nonneg_right hh3 (show (0:ℝ) ≤ n * (a:ℝ) ^ 2 by positivity)
        have e1 : 8 * (h:ℝ) ^ 3 * (n * (a:ℝ) ^ 2) = 8 * (h:ℝ) ^ 3 * (a:ℝ) ^ 2 * n := by ring
        have e2 : (a:ℝ) ^ 4 * (n * (a:ℝ) ^ 2) = n * (a:ℝ) ^ 6 := by ring
        linarith
      linarith
    have h13 : 13 * x ≤ 13 * n := by linarith
    rw [hx] at h13
    linarith

/-- the same bound for the minimum over colourings -/
theorem MminC_lower_even {c : ℕ} (hc : Even c) (hc2 : 2 ≤ c) (hao : Odd a)
    (ha : 262144 * c ^ 2 ≤ a) (n : ℕ) :
    (1 - 1600 * (c:ℝ) ^ 2 / a) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (2 * (a:ℝ) ^ 6) - 14 * n
      ≤ (AxayCZ.MminC a c n : ℝ) := by
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = AxayCZ.MminC a c n :=
    Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = k}) ⟨_, fun _ => true, rfl⟩
  rw [← hcol]
  exact disc_lower_even hc hc2 hao ha n col

end AxayCG
