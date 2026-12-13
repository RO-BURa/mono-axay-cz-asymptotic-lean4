/-
  AxayCZ.COMain — **a lower bound for a x + a y = c z for every c ≥ 2** (no parity condition on a).
  Only the multiples of c are used: x = c u, y = c v, u + v = t, z = a t.
    2 M² · Jν ≤ EX + 13 a² m ≤ 2 #mono(a² m) + 15 a² m        (M = c m, Λ = a/c)
    Jν ≥ (1/c) · JK a Λ …   (the cell average of the c z-colours contains col (a c (k+1)))
  and with `AxayCK.asymptotic_lower_c2K` this gives #mono(n) ≥ (1 − 1600 c²/a) c³ n² / (8 a⁶) − 14 n.
-/
import AxayCZ.COStep
import AxayCZ.CKMain

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c m : ℕ} {col : ℕ → Bool}

/-- the continuum cost with the cell-average z-colour -/
def JnuX (a c m : ℕ) (col X : ℕ → Bool) : ℝ :=
  ∫ ω in (0:ℝ)..((a:ℝ) / c),
    (BB2 (rO a (c * m) X) (rE a (c * m) X) ω
      + ccG a c m col ω * (Q (rO a (c * m) X) ω + Q (rE a (c * m) X) ω - ω))

/-- **the discrete reduction** (`n = a² m`) -/
theorem disc_reductionX (hc : 1 ≤ c) (ha : c ≤ a) (hm : 1 ≤ m) (col X : ℕ → Bool) :
    2 * ((c * m : ℕ) : ℝ) ^ 2 * JnuX a c m col X
      ≤ EX a (a * m) col X + 13 * ((a:ℝ) ^ 2 * m) := by
  set M := c * m with hMdef
  have ha1 : 1 ≤ a := by omega
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hMr : ((M : ℕ) : ℝ) = c * m := by rw [hMdef]; push_cast; ring
  have h0 : Col (rO a M X) := col_rd_step ha1 M (colO X)
  have h1 : Col (rE a M X) := col_rd_step ha1 M (colE X)
  have hX : (a:ℝ) / c = ((a * m : ℕ) : ℝ) / M := by rw [hMr]; push_cast; field_simp
  have hX' : (a:ℝ) / c = ((m : ℕ) : ℝ) * a / M := by rw [hMr]; field_simp
  have hφ : Continuous (fun ω => Q (rO a M X) ω + Q (rE a M X) ω - ω) :=
    ((continuous_Q h0).add (continuous_Q h1)).sub continuous_id
  have hcG := col_ccG a c m col
  have hcc : ∀ u v, IntervalIntegrable
      (fun ω => ccG a c m col ω * (Q (rO a M X) ω + Q (rE a M X) ω - ω)) volume u v :=
    fun u v => (ii_of_bound (C := 1) hcG.meas (fun ω => by
      rw [abs_of_nonneg (hcG.nonneg ω)]; exact hcG.le_one ω) u v).mul_continuousOn
      hφ.continuousOn
  have hX0 : (0:ℝ) ≤ a / c := by positivity
  have hBB0 : IntervalIntegrable (BB (rO a M X)) volume 0 (a / c) :=
    ii_of_bound_on (measurable_BB h0) hX0 (C := a / c) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h0 hω.1)]; exact (BB_le h0 hω.1).trans hω.2)
  have hBB1 : IntervalIntegrable (BB (rE a M X)) volume 0 (a / c) :=
    ii_of_bound_on (measurable_BB h1) hX0 (C := a / c) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h1 hω.1)]; exact (BB_le h1 hω.1).trans hω.2)
  have hJ : JnuX a c m col X
      = ((∫ ω in (0:ℝ)..(a / c), BB (rO a M X) ω)
          + ∫ ω in (0:ℝ)..(a / c), BB (rE a M X) ω) / 2
        + ∫ ω in (0:ℝ)..(a / c),
            ccG a c m col ω * (Q (rO a M X) ω + Q (rE a M X) ω - ω) := by
    unfold JnuX BB2
    rw [intervalIntegral.integral_add ((hBB0.add hBB1).div_const 2) (hcc 0 (a / c)),
      intervalIntegral.integral_div, intervalIntegral.integral_add hBB0 hBB1]
  have hT0 := term1K (col := colO X) (A := a) (m := M) ha1 hM (K := m)
    (by rw [hMdef]; nlinarith)
  have hT1 := term1K (col := colE X) (A := a) (m := M) ha1 hM (K := m)
    (by rw [hMdef]; nlinarith)
  rw [← hX'] at hT0 hT1
  have hT2 := term2X (col := col) (X := X) ha hc hm
  have hcells := int_cellsN (M := M) (a * m) hcc
  rw [← hX] at hcells
  have hS := S2_blue_ge (a * m) X
  have hIc : ∑ s ∈ range (a * m), IcX a c m col X s
      = ∫ ω in (0:ℝ)..(a / c),
          ccG a c m col ω * (Q (rO a M X) ω + Q (rE a M X) ω - ω) := by
    rw [hcells]; rfl
  rw [hIc] at hT2
  have hDt : ∑ s ∈ range (a * m), DtX a col X s
      = ∑ t ∈ range (a * m), fr col (a * (t + 1)) * (2 * Fs X (2 * t + 1) - (2 * t + 1)) := rfl
  rw [hDt] at hT2
  unfold EX
  rw [hJ]
  rw [← rO] at hT0; rw [← rE] at hT1
  have hA2 : ((a:ℕ):ℝ) ^ 2 * (m:ℝ) = (a:ℝ) ^ 2 * m := rfl
  nlinarith

/-- the cell average contains the colour of `a c (k + 1)` -/
lemma nuG_one (hc : 1 ≤ c) (k : ℕ) :
    fr col (c * (a * (k + 1))) / c ≤ nuG a c col k
      ∧ nuG a c col k ≤ 1 - (1 - fr col (c * (a * (k + 1)))) / c := by
  set f : ℕ → ℝ := fun j => fr col (a * (c * k + j + 1)) with hf
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have e1 : f (c - 1) = fr col (c * (a * (k + 1))) := by
    simp only [hf]; congr 1
    rw [Nat.add_assoc, Nat.sub_add_cancel hc]; ring
  have hmem : c - 1 ∈ range c := by simp only [Finset.mem_range]; omega
  have hsplit := Finset.add_sum_erase (range c) f hmem
  rw [e1] at hsplit
  have hcard : ((range c).erase (c - 1)).card = c - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_range]
  have hR0 : 0 ≤ ∑ j ∈ (range c).erase (c - 1), f j :=
    Finset.sum_nonneg (fun j _ => fr_nonneg _ _)
  have hR1 : ∑ j ∈ (range c).erase (c - 1), f j ≤ ((c - 1 : ℕ) : ℝ) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (range c).erase (c - 1)) =>
      fr_le_one col (a * (c * k + j + 1)))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [hcard] at this; exact this
  have hc2 : ((c - 1 : ℕ) : ℝ) = c - 1 := by
    rw [Nat.cast_sub hc]; push_cast; ring
  rw [hc2] at hR1
  have hν : nuG a c col k = (∑ j ∈ range c, f j) / c := rfl
  rw [hν, ← hsplit]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith
  · rw [one_sub_div (by positivity), div_le_div_iff_of_pos_right (by positivity)]; linarith

lemma rO_T (a M c : ℕ) (col : ℕ → Bool) : rO a M (colT c col) = rE a M (colT c col) := by
  unfold rO rE; rw [colO_T, colE_T]

/-- **the continuum comparison** -/
theorem Jnu_geX (hc : 1 ≤ c) (ha1 : 1 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muS a (c * m) (colE (colT c col)))
        (qS a (c * m) (colE (colT c col))) (muS a (c * m) (colE (colT c col)))
        (qS a (c * m) (colE (colT c col))) (ccG a c m col)
      ≤ JnuX a c m col (colT c col) := by
  set M := c * m with hMdef
  set X := colT c col with hXd
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hMr : ((M : ℕ) : ℝ) = c * m := by rw [hMdef]; push_cast; ring
  have h1 : Col (rE a M X) := col_rd_step ha1 M (colE X)
  have hOE : rO a M X = rE a M X := rO_T a M c col
  have hcG := col_ccG a c m col
  have hχ : Col (avg (muS a M (colE X)) (muS a M (colE X))) :=
    Col.avg (col_muS a M _) (col_muS a M _)
  have e1 : rd (a:ℝ) (muS a M (colE X)) (qS a M (colE X)) = rE a M X := rfl
  unfold AxayCK.JK JnuX
  rw [e1, hOE, ← intervalIntegral.integral_const_mul]
  have hΛ0 : 0 ≤ Λ := by positivity
  have hφ : Continuous (fun ω => Q (rE a M X) ω + Q (rE a M X) ω - ω) :=
    ((continuous_Q h1).add (continuous_Q h1)).sub continuous_id
  have hcc : IntervalIntegrable
      (fun ω => ccG a c m col ω * (Q (rE a M X) ω + Q (rE a M X) ω - ω)) volume 0 Λ :=
    (ii_of_bound (C := 1) hcG.meas (fun ω => by
      rw [abs_of_nonneg (hcG.nonneg ω)]; exact hcG.le_one ω) 0 Λ).mul_continuousOn
      hφ.continuousOn
  have hB2 : IntervalIntegrable (BB2 (rE a M X) (rE a M X)) volume 0 Λ :=
    ii_of_bound_on (measurable_BB2 h1 h1) hΛ0 (C := Λ) (fun ω hω => by
      rw [abs_of_nonneg (BB2_nonneg h1 h1 hω.1)]; exact (BB2_le h1 h1 hω.1).trans hω.2)
  apply intervalIntegral.integral_mono_on_of_le_Ioo hΛ0
  · exact (AxayCK.ii_cost2K hχ hcG h1 h1 le_rfl hΛ0).const_mul _
  · exact hB2.add hcc
  intro ω hω
  have hω0 : 0 < ω := hω.1
  have hRR := RR2_nonneg h1 h1 hω0.le
  have hBB := BB2_nonneg h1 h1 hω0.le
  have hdiff := RR2_sub_BB2 h1 h1 ω
  rw [Q_avg h1 h1] at hdiff
  set RR := RR2 (rE a M X) (rE a M X) ω
  set BBv := BB2 (rE a M X) (rE a M X) ω
  have hint : BBv + ccG a c m col ω * (Q (rE a M X) ω + Q (rE a M X) ω - ω)
      = ccG a c m col ω * RR + (1 - ccG a c m col ω) * BBv := by
    linear_combination (-ccG a c m col ω) * hdiff
  show 1 / (c:ℝ) * AxayCK.costK Λ _ _ _ _ ω ≤ _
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
    have hmu : muS a M (colE X) (Λ * ω) = fr col (c * (a * (k + 1))) := by
      rw [muE_blk hb, hXd, fr_T c col (show (a * (2 * k + 2) + 1) / 2 = a * (k + 1) by
        rw [show a * (2 * k + 2) = 2 * (a * (k + 1)) by ring]; generalize a * (k + 1) = q; omega)]
      rfl
    have hav : avg (muS a M (colE X)) (muS a M (colE X)) (Λ * ω) = fr col (c * (a * (k + 1))) := by
      simp only [avg]; rw [hmu]; ring
    rw [hav]
    obtain ⟨p1, p2⟩ := nuG_one (a := a) (col := col) hc k
    set g := fr col (c * (a * (k + 1)))
    set ν := nuG a c col k
    have q1 : 1 / (c:ℝ) * g ≤ ν := by
      have : 1 / (c:ℝ) * g = g / c := by field_simp
      linarith
    have q2 : 1 / (c:ℝ) * (1 - g) ≤ 1 - ν := by
      have : 1 / (c:ℝ) * (1 - g) = (1 - g) / c := by field_simp
      linarith
    have r1 := mul_le_mul_of_nonneg_right q1 hRR
    have r2 := mul_le_mul_of_nonneg_right q2 hBB
    nlinarith
  · -- the free range
    have hc0' := hcG.nonneg ω
    have hc1 := hcG.le_one ω
    have hX : 0 ≤ ccG a c m col ω * RR + (1 - ccG a c m col ω) * BBv := by
      have := mul_nonneg hc0' hRR
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ccG a c m col ω) hBB
      linarith
    have hh1 : 1 / (c:ℝ) ≤ 1 := by
      rw [div_le_one hc0]; exact_mod_cast hc
    nlinarith

end AxayCO
