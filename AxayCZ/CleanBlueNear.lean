/-
  AxayCZ.CleanBlueNear — the blue-first branch of `AxayCZ.CleanNear`.

  In the regime of `odd_near_full` / `even_near_full`, the blue-first branch (threshold
  `b ≥ 12/25`) forces the uncoupled mass `∫₀¹ (1 − cc) ≤ 3/50`:
  `odd_ccB_near`, `even_ccB_near` (with the totals `odd_ccB_total`, `even_ccB_total`).
  Together with `odd_cc_near`, `even_cc_near`: in both branches the coupled colour agrees with the
  first colour of the self class on all of `[0, 1]` except for mass `3/50`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanNear
import AxayCZ.CleanBlueE

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

theorem odd_ccB_total (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L : ℝ}
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000)
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) :
    ∫ ω in (0:ℝ)..1, (1 - ccOdd a c h m col ω) ≤ 3 / 50 := by
  have hc : 1 ≤ c := by omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hmin : min (1 / 200 : ℝ) (2 * b - 191 / 200) = 1 / 200 := min_eq_left (by linarith)
  have hκ : 0 < min (1 / 200 : ℝ) (2 * b - 191 / 200) - 2 * (b / a + e) := by
    rw [hmin]; linarith
  have hm := odd_ccB_mass hco hch hca ha2 m col hRF (u := 1 / 200) (p := 191 / 200) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) hκ hL
  rw [hmin] at hm
  have hLed := odd_ledger_ge_ccB hco hch hca ha2 m col
  have hint0 : 0 ≤ ∫ ω in (0:ℝ)..1, (1 - ccOdd a c h m col ω) * BB (rC a c c (c * m) col) ω :=
    intervalIntegral.integral_nonneg zero_le_one (fun ω hω =>
      mul_nonneg (by linarith [ccOdd_le_one (a := a) (h := h) (m := m) hch col ω])
        (BB_nonneg hrc hω.1))
  have hL0 : 0 ≤ L := by linarith
  have hdiv : L / (1 / 200 - 2 * (b / a + e)) ≤ 1 / 400 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hfi : ∀ x y, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => 1 - ccOdd a c h m col ω) volume x y :=
    fun x y _ hxy => ii_of_bound_on (measurable_const.sub (measurable_ccOdd col)) hxy (C := 1)
      (fun ω _ => by
        have := ccOdd_nonneg (a := a) (c := c) (h := h) (m := m) col ω
        have := ccOdd_le_one (a := a) (h := h) (m := m) hch col ω
        show |1 - ccOdd a c h m col ω| ≤ 1
        rw [abs_of_nonneg (by linarith)]; linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (1 / 200) le_rfl (by norm_num))
    (hfi (1 / 200) 1 (by norm_num) (by norm_num))]
  have h0u : ∫ ω in (0:ℝ)..(1 / 200), (1 - ccOdd a c h m col ω) ≤ 1 / 200 := by
    have : ∫ ω in (0:ℝ)..(1 / 200), (1 - ccOdd a c h m col ω) ≤ ∫ ω in (0:ℝ)..(1 / 200), (1:ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hfi 0 _ le_rfl (by norm_num))
        intervalIntegrable_const (fun ω _ => by
          linarith [ccOdd_nonneg (a := a) (c := c) (h := h) (m := m) col ω])
    simpa using this
  linarith

theorem even_ccB_total (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L : ℝ}
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      Y b e)
    (hb : 12 / 25 ≤ b) (he : b / a + e ≤ 1 / 2000)
    (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) :
    ∫ ω in (0:ℝ)..1, (1 - ccEven a c h m col ω) ≤ 3 / 50 := by
  have hc : 1 ≤ c := by omega
  have hcc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hhh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hmin : min (1 / 200 : ℝ) (2 * b - 191 / 200) = 1 / 200 := min_eq_left (by linarith)
  have hκ : 0 < min (1 / 200 : ℝ) (2 * b - 191 / 200) - 2 * (b / a + e) := by
    rw [hmin]; linarith
  have hm := even_ccB_mass hco hch hh hca ha2 m col hRF (u := 1 / 200) (p := 191 / 200)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) hκ hL
  rw [hmin] at hm
  have hLed := even_ledger_ge_ccB hco hch hh hca ha2 m col
  have hint0 : 0 ≤ ∫ ω in (0:ℝ)..1, 2 * (1 - ccEven a c h m col ω)
      * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2) :=
    intervalIntegral.integral_nonneg zero_le_one (fun ω hω => by
      have : 0 ≤ 1 - ccEven a c h m col ω := by
        linarith [ccEven_le_one (a := a) (m := m) hch hh col ω]
      have := BB_nonneg hcc hω.1; have := BB_nonneg hhh hω.1
      positivity)
  have hL0 : 0 ≤ L := by linarith
  have hdiv : L / (2 * (1 / 200 - 2 * (b / a + e))) ≤ 1 / 400 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hfi : ∀ x y, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume x y :=
    fun x y _ hxy => ii_of_bound_on (measurable_const.sub (measurable_ccEven col)) hxy (C := 1)
      (fun ω _ => by
        have := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
        have := ccEven_le_one (a := a) (m := m) hch hh col ω
        show |1 - ccEven a c h m col ω| ≤ 1
        rw [abs_of_nonneg (by linarith)]; linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (1 / 200) le_rfl (by norm_num))
    (hfi (1 / 200) 1 (by norm_num) (by norm_num))]
  have h0u : ∫ ω in (0:ℝ)..(1 / 200), (1 - ccEven a c h m col ω) ≤ 1 / 200 := by
    have : ∫ ω in (0:ℝ)..(1 / 200), (1 - ccEven a c h m col ω)
        ≤ ∫ ω in (0:ℝ)..(1 / 200), (1:ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hfi 0 _ le_rfl (by norm_num))
        intervalIntegrable_const (fun ω _ => by
          linarith [ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω])
    simpa using this
  linarith

theorem odd_ccB_near (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (ha34 : 2 ^ 34 * c ^ 7 ≤ a)
    (m : ℕ) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
      (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) :
    ∫ ω in (0:ℝ)..1, (1 - ccOdd a c h m col ω) ≤ 3 / 50 := by
  have hc : 1 ≤ c := by omega
  have hcr : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hζ1 : ζ ≤ 1 := by nlinarith
  obtain ⟨n1, -, n3⟩ := near_numbers_cl hc ha34 hb53 hζ0 hζ1
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have ha2 : 2 ≤ a := by
    have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ 2 ^ 34 * c ^ 7 := by nlinarith
    omega
  exact odd_ccB_total hco hch hca ha2 m col hRF (by linarith) n1 hN n3

theorem even_ccB_near (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) :
    ∫ ω in (0:ℝ)..1, (1 - ccEven a c h m col ω) ≤ 3 / 50 := by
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
  exact even_ccB_total hco hch hh hca ha2 m col hRF (by linarith) he hN n2

end AxayCO
