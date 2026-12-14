/-
  AxayCZ.CleanEven — the cleaning bracket of section 36.2 is positive for even `c = 2h`, in both
  branches.

  The two self classes `c, h` enter through their mean `avg r_c r_h` (red-first branch) or
  `avg (1 − r_c) (1 − r_h)` (blue-first branch).  `avg_far_mass` with the free ledger
  `even_ledger_ge_free` bounds the mean red (blue) mass by the front, the blue (red) z-colour of
  the free sums and small terms; `even_cc_total` / `even_ccB_total` bound the coupled mass.
  * `even_bracket_total`, `even_bracket_near`   :
      `(1 − x) − ∫ₓ¹ ccEven − Q (avg r_c r_h) (Λ − x) + ∫₁^Λ (1 − ν) ≥ 1/10 − x`;
  * `even_bracketB_total`, `even_bracketB_near` : the colour-swapped bracket `≥ 1/10 − x`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanFreeE
import AxayCZ.CleanNear
import AxayCZ.CleanBlueNear
import AxayCZ.AvgFarMass

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **the cleaning bracket is positive** (even `c`, red-first mean self class) -/
theorem even_bracket_total (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {b e L x : ℝ}
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b e)
    (hb : 12 / 25 ≤ b) (hb53 : b ≤ 53 / 100) (he : b / a + e ≤ 1 / 2000) (hΛ2 : 2 ≤ (a:ℝ) / c)
    (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 10 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
      - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω) := by
  have hc : 1 ≤ c := by omega
  have hcc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hhh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hν : Col (ccG a c m col) := col_ccG a c m col
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by linarith
  have hrd : avg (rC a c c (c * m) col) (rC a c h (c * m) col) = rd a (avg (muC a c c (c * m) col) (muC a c h (c * m) col)) (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) := by
    funext y; unfold avg rC rd; ring
  -- the free ledger
  have hfree := even_ledger_ge_free hco hch hh hca ha2 m col
  have iA : IntervalIntegrable (fun ω => ccG a c m col ω * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) volume 1 ((a:ℝ) / c) := by
    apply ii_of_bound_on ((hν).meas.mul (((measurable_RR hcc).add (measurable_RR hhh)))) hΛ1
      (C := 2 * ((a:ℝ) / c))
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have k0 := RR_nonneg hcc hω0; have k1 := RR_le hcc hω0
    have k2 := RR_nonneg hhh hω0; have k3 := RR_le hhh hω0
    have := (hν).nonneg ω; have := (hν).le_one ω
    show |ccG a c m col ω * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)| ≤ 2 * ((a:ℝ) / c)
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have iB : IntervalIntegrable (fun ω => 2 * (ccG a c m col ω
          * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2)
        + (1 - ccG a c m col ω)
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2))) volume 1 ((a:ℝ) / c) := by
    apply ii_of_bound_on (measurable_const.mul ((hν.meas.mul
      (((measurable_RR hcc).add (measurable_RR hhh)).div_const 2)).add
      ((measurable_const.sub hν.meas).mul
      (((measurable_BB hcc).add (measurable_BB hhh)).div_const 2))))
      hΛ1 (C := 2 * ((a:ℝ) / c))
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
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2))| ≤ 2 * ((a:ℝ) / c)
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have hcost : ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) ≤ L := by
    have := intervalIntegral.integral_mono_on hΛ1 iA iB (fun ω hω => by
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have k0 := RR_nonneg hcc hω0; have k2 := RR_nonneg hhh hω0
      have b0 := BB_nonneg hcc hω0; have b2 := BB_nonneg hhh hω0
      have := hν.nonneg ω; have := hν.le_one ω
      nlinarith)
    linarith
  have hcost' : ∫ ω in (1:ℝ)..((a:ℝ) / c), (ccG a c m col) ω * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) ≤ L := by
    have e : (fun ω => (ccG a c m col) ω * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω))
        = (fun ω => ccG a c m col ω * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) := by
      funext ω; rfl
    rw [e]; exact hcost
  have hmass := AxayBath.avg_far_mass hcc hhh hν ha1 (Col.avg (col_muC a c c (c * m) col) (col_muC a c h (c * m) col)) (Col.avg (col_qC hco hc le_rfl hca ha2 (c * m) col) (col_qC hco hh (by omega) hca ha2 (c * m) col)) hrd hRF (by linarith) he
    (by linarith) hΛ1 hcost' hx0
  have hSS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (ccG a c m col) ω) = ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω) := by
    rfl
  rw [hSS] at hmass
  have hcc3 := even_cc_total hco hch hh hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (ccEven a c h m col) volume 0 1 :=
    ii_of_bound_on (measurable_ccEven col) zero_le_one (C := 1) (fun ω _ => by
      have := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
      have := ccEven_le_one (a := a) (m := m) hch hh col ω
      show |ccEven a c h m col ω| ≤ 1
      rw [abs_le]; constructor <;> linarith)
  have hsplit : ∫ ω in x..1, ccEven a c h m col ω ≤ ∫ ω in (0:ℝ)..1, ccEven a c h m col ω := by
    have i1 : IntervalIntegrable (ccEven a c h m col) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (ccEven a c h m col) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, ccEven a c h m col ω :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => ccEven_nonneg col ω)
    linarith
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hYa : (a:ℝ) / c / 2 / a = 1 / (2 * c) := by field_simp
  have hc2r : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have h2c : 1 / (2 * (c:ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he' : e ≤ 1 / 2000 := by
    have : 0 ≤ b / a := by positivity
    linarith
  rw [hYa] at hmass
  linarith

/-- **the cleaning bracket is positive** under the hypotheses of `even_near_full`,
    red-first branch -/
theorem even_bracket_near (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 10 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
      - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω) := by
  have hc : 1 ≤ c := by omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have hζ1 : ζ ≤ 1 := by nlinarith
  obtain ⟨n1, n2, -⟩ := near_numbers_cl hc ha34 hb53 hζ0 hζ1
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have ha2 : 2 ≤ a := by
    have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ 2 ^ 34 * c ^ 7 := by nlinarith
    omega
  have hcpos : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < (a:ℝ) / c := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha2
    positivity
  have he : b / a + 2 * c / ((a:ℝ) / c) ≤ 1 / 2000 := by
    have : 2 * (c:ℝ) / ((a:ℝ) / c) ≤ 2 * (2 * c) / ((a:ℝ) / c) := by
      gcongr; linarith
    linarith
  have hΛ2 : 2 ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hcpos]
    have : 2 * c ≤ a := by
      have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
      have : 2 * c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
      omega
    exact_mod_cast this
  exact even_bracket_total hco hch hh hca ha2 m col hRF (by linarith) hb53 he hΛ2 hN n2 hx0 hx1

/-- **the cleaning bracket is positive** (even `c`, blue-first mean self class) -/
theorem even_bracketB_total (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {b e L x : ℝ}
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)) ((a:ℝ) / c / 2) b e)
    (hb : 12 / 25 ≤ b) (hb53 : b ≤ 53 / 100) (he : b / a + e ≤ 1 / 2000) (hΛ2 : 2 ≤ (a:ℝ) / c)
    (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 10 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
      - Q (avg (fun y => 1 - rC a c c (c * m) col y) (fun y => 1 - rC a c h (c * m) col y)) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
  have hc : 1 ≤ c := by omega
  have hcc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hhh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hν : Col (ccG a c m col) := col_ccG a c m col
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by linarith
  have hrd : avg (fun y => 1 - rC a c c (c * m) col y) (fun y => 1 - rC a c h (c * m) col y) = rd a (avg (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - muC a c h (c * m) col y)) (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)) := by
    funext y; unfold avg rC rd; ring
  -- the free ledger
  have hfree := even_ledger_ge_free hco hch hh hca ha2 m col
  have iA : IntervalIntegrable (fun ω => (1 - ccG a c m col ω) * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) volume 1 ((a:ℝ) / c) := by
    apply ii_of_bound_on ((hν.compl).meas.mul (((measurable_BB hcc).add (measurable_BB hhh)))) hΛ1
      (C := 2 * ((a:ℝ) / c))
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have k0 := BB_nonneg hcc hω0; have k1 := BB_le hcc hω0
    have k2 := BB_nonneg hhh hω0; have k3 := BB_le hhh hω0
    have := (hν.compl).nonneg ω; have := (hν.compl).le_one ω
    show |(1 - ccG a c m col ω) * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)| ≤ 2 * ((a:ℝ) / c)
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have iB : IntervalIntegrable (fun ω => 2 * (ccG a c m col ω
          * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2)
        + (1 - ccG a c m col ω)
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2))) volume 1 ((a:ℝ) / c) := by
    apply ii_of_bound_on (measurable_const.mul ((hν.meas.mul
      (((measurable_RR hcc).add (measurable_RR hhh)).div_const 2)).add
      ((measurable_const.sub hν.meas).mul
      (((measurable_BB hcc).add (measurable_BB hhh)).div_const 2))))
      hΛ1 (C := 2 * ((a:ℝ) / c))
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
          * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2))| ≤ 2 * ((a:ℝ) / c)
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have hcost : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω) * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) ≤ L := by
    have := intervalIntegral.integral_mono_on hΛ1 iA iB (fun ω hω => by
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have k0 := RR_nonneg hcc hω0; have k2 := RR_nonneg hhh hω0
      have b0 := BB_nonneg hcc hω0; have b2 := BB_nonneg hhh hω0
      have := hν.nonneg ω; have := hν.le_one ω
      nlinarith)
    linarith
  have hcost' : ∫ ω in (1:ℝ)..((a:ℝ) / c), (fun ω => 1 - ccG a c m col ω) ω * (RR (fun y => 1 - rC a c c (c * m) col y) ω + RR (fun y => 1 - rC a c h (c * m) col y) ω) ≤ L := by
    have e : (fun ω => (fun ω => 1 - ccG a c m col ω) ω * (RR (fun y => 1 - rC a c c (c * m) col y) ω + RR (fun y => 1 - rC a c h (c * m) col y) ω))
        = (fun ω => (1 - ccG a c m col ω) * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) := by
      funext ω; rfl
    rw [e]; exact hcost
  have hmass := AxayBath.avg_far_mass hcc.compl hhh.compl hν.compl ha1 (Col.avg (col_muC a c c (c * m) col).compl (col_muC a c h (c * m) col).compl) (Col.avg (col_qC hco hc le_rfl hca ha2 (c * m) col).compl (col_qC hco hh (by omega) hca ha2 (c * m) col).compl) hrd hRF (by linarith) he
    (by linarith) hΛ1 hcost' hx0
  have hSS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (fun ω => 1 - ccG a c m col ω) ω) = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  rw [hSS] at hmass
  have hcc3 := even_ccB_total hco hch hh hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume 0 1 :=
    ii_of_bound_on (measurable_const.sub (measurable_ccEven col)) zero_le_one (C := 1) (fun ω _ => by
      have := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
      have := ccEven_le_one (a := a) (m := m) hch hh col ω
      show |1 - ccEven a c h m col ω| ≤ 1
      rw [abs_le]; constructor <;> linarith)
  have hsplit : ∫ ω in x..1, (1 - ccEven a c h m col ω) ≤ ∫ ω in (0:ℝ)..1, (1 - ccEven a c h m col ω) := by
    have i1 : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, (1 - ccEven a c h m col ω) :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => (by have := ccEven_le_one (a := a) (m := m) hch hh col ω; linarith))
    linarith
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hYa : (a:ℝ) / c / 2 / a = 1 / (2 * c) := by field_simp
  have hc2r : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have h2c : 1 / (2 * (c:ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he' : e ≤ 1 / 2000 := by
    have : 0 ≤ b / a := by positivity
    linarith
  rw [hYa] at hmass
  linarith

/-- **the cleaning bracket is positive** under the hypotheses of `even_near_full`,
    blue-first branch -/
theorem even_bracketB_near (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)) ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 10 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
      - Q (avg (fun y => 1 - rC a c c (c * m) col y) (fun y => 1 - rC a c h (c * m) col y)) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
  have hc : 1 ≤ c := by omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have hζ1 : ζ ≤ 1 := by nlinarith
  obtain ⟨n1, n2, -⟩ := near_numbers_cl hc ha34 hb53 hζ0 hζ1
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have ha2 : 2 ≤ a := by
    have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ 2 ^ 34 * c ^ 7 := by nlinarith
    omega
  have hcpos : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < (a:ℝ) / c := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha2
    positivity
  have he : b / a + 2 * c / ((a:ℝ) / c) ≤ 1 / 2000 := by
    have : 2 * (c:ℝ) / ((a:ℝ) / c) ≤ 2 * (2 * c) / ((a:ℝ) / c) := by
      gcongr; linarith
    linarith
  have hΛ2 : 2 ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hcpos]
    have : 2 * c ≤ a := by
      have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
      have : 2 * c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
      omega
    exact_mod_cast this
  exact even_bracketB_total hco hch hh hca ha2 m col hRF (by linarith) hb53 he hΛ2 hN n2 hx0 hx1

end AxayCO
