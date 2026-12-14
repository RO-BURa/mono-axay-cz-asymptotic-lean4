/-
  AxayCZ.CleanBlueOdd — the cleaning bracket, blue-first branch (odd `c`).

  Colour-swapped `AxayCZ.CleanRedOdd`: with `1 − r_c`, `1 − ν`, `1 − ccOdd`,
  * `odd_blue_mass`      : `Q (1 − r) (Λ − x) ≤ 1/(2c) + b + e + 1/100 + 100·L + ∫₁^Λ ν`;
  * `odd_bracketB_total` / `odd_bracketB_near` :
      `(1 − x) − ∫ₓ¹ (1 − ccOdd) − Q (1 − r) (Λ − x) + ∫₁^Λ ν ≥ 1/5 − x`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanRedOdd
import AxayCZ.CleanBlueNear

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **the blue mass of the self class is paid by the red z-colour of the free sums** -/
theorem odd_blue_mass (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L x : ℝ}
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) Y b e) (hb : 1 / 100 ≤ b)
    (he : b / a + e ≤ 1 / 2000)
    (hY : (a:ℝ) / c / 2 ≤ Y) (hΛ2 : 2 ≤ (a:ℝ) / c)
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L)
    (hx : 0 ≤ x) :
    Q (fun y => 1 - rC a c c (c * m) col y) ((a:ℝ) / c - x)
      ≤ Y / a + b + e + 1 / 100 + 100 * L
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
  have hc : 1 ≤ c := by omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hq : Col (fun y => 1 - qC a c c (c * m) col y) :=
    (col_qC hco hc le_rfl hca ha2 (c * m) col).compl
  have hμ : Col (fun y => 1 - muC a c c (c * m) col y) := (col_muC a c c (c * m) col).compl
  have hν : Col (ccG a c m col) := col_ccG a c m col
  have hρ : Col (fun ω => 1 - ccG a c m col ω) := hν.compl
  have hrb : Col (fun y => 1 - rC a c c (c * m) col y) := hrc.compl
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hrd : (fun y => 1 - rC a c c (c * m) col y)
      = rd a (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - qC a c c (c * m) col y) :=
    compl_rC a c c (c * m) col
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set rb := fun y => 1 - rC a c c (c * m) col y with hrbd
  set S := ∫ ω in (1:ℝ)..Λ, ccG a c m col ω with hS
  have hfree := odd_ledger_ge_free hco hch hca ha2 m col
  have hΛ1 : (1:ℝ) ≤ Λ := by linarith
  have hG : ∀ ω ∈ Icc (1:ℝ) Λ, (1 - ccG a c m col ω) * RR rb ω
      ≤ ccG a c m col ω * RR (rC a c c (c * m) col) ω
        + (1 - ccG a c m col ω) * BB (rC a c c (c * m) col) ω := by
    intro ω hω
    have := mul_nonneg (hν.nonneg ω) (RR_nonneg hrc (show (0:ℝ) ≤ ω by linarith [hω.1]))
    have e : BB (rC a c c (c * m) col) ω = RR rb ω := rfl
    rw [e]; linarith
  have iA : IntervalIntegrable (fun ω => (1 - ccG a c m col ω) * RR rb ω) volume 1 Λ := by
    apply ii_of_bound_on (hρ.meas.mul (measurable_RR hrb)) hΛ1 (C := Λ)
    intro ω hω
    have h0 := RR_nonneg hrb (show (0:ℝ) ≤ ω by linarith [hω.1])
    have h1 := RR_le hrb (show (0:ℝ) ≤ ω by linarith [hω.1])
    show |(1 - ccG a c m col ω) * RR rb ω| ≤ Λ
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    nlinarith [hρ.le_one ω, hρ.nonneg ω, hω.2]
  have iB : IntervalIntegrable (fun ω => ccG a c m col ω * RR (rC a c c (c * m) col) ω
      + (1 - ccG a c m col ω) * BB (rC a c c (c * m) col) ω) volume 1 Λ := by
    apply ii_of_bound_on ((hν.meas.mul (measurable_RR hrc)).add
      ((measurable_const.sub hν.meas).mul (measurable_BB hrc))) hΛ1 (C := Λ)
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have r0 := RR_nonneg hrc hω0; have r1 := RR_le hrc hω0
    have b0 := BB_nonneg hrc hω0; have b1 := BB_le hrc hω0
    have := hν.nonneg ω; have := hν.le_one ω
    show |ccG a c m col ω * RR (rC a c c (c * m) col) ω
      + (1 - ccG a c m col ω) * BB (rC a c c (c * m) col) ω| ≤ Λ
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have hRRL : ∫ ω in (1:ℝ)..Λ, (1 - ccG a c m col ω) * RR rb ω ≤ L := by
    have := intervalIntegral.integral_mono_on hΛ1 iA iB hG
    linarith
  have hL0 : 0 ≤ L := by
    have : 0 ≤ ∫ ω in (1:ℝ)..Λ, (1 - ccG a c m col ω) * RR rb ω :=
      intervalIntegral.integral_nonneg hΛ1 (fun ω hω =>
        mul_nonneg (hρ.nonneg ω) (RR_nonneg hrb (by linarith [hω.1])))
    linarith
  have hfar := AxayBath.far_simple hrb hρ (β := 1 / 100) (u := 1) (v := Λ) (by norm_num)
    (by norm_num) hΛ1
  have hSS : ∫ ω in (1:ℝ)..Λ, (1 - (1 - ccG a c m col ω)) = S := by
    rw [hS]; congr 1; funext ω; ring
  rw [hSS] at hfar
  have hβ : 1 / 200 ≤ Q rb (1 / 100) := by
    have h' := AxayBath.rd_def_sub ha1 hμ hq hRF (x := 0) (y := 1 / 100) le_rfl (by norm_num) hb
    rw [← hrd] at h'
    have hQ0 : Q rb 0 = 0 := by simp [Q]
    rw [hQ0] at h'
    linarith
  have hD : (Q rb (Λ - 1 / 100) - Q rb 1) - S ≤ 100 * L := by
    by_contra hcon
    push_neg at hcon
    have hpos : 0 < (Q rb (Λ - 1 / 100) - Q rb 1) - S := by linarith
    have : 2 * (1 / 200) * ((Q rb (Λ - 1 / 100) - Q rb 1) - S)
        ≤ 2 * Q rb (1 / 100) * ((Q rb (Λ - 1 / 100) - Q rb 1) - S) := by
      apply mul_le_mul_of_nonneg_right _ hpos.le; linarith
    linarith
  have hfront := AxayBath.front_red ha1 hμ hq hRF
  rw [← hrd] at hfront
  have h1Y : (1:ℝ) ≤ Y := by linarith
  have hQ1 : Q rb 1 ≤ Q rb Y := Q_mono hrb h1Y
  have htop : Q rb Λ - Q rb (Λ - 1 / 100) ≤ 1 / 100 := by
    have := Q_lip hrb (show Λ - 1 / 100 ≤ Λ by linarith); linarith
  have hmono : Q rb (Λ - x) ≤ Q rb Λ := Q_mono hrb (by linarith)
  linarith

/-- **the cleaning bracket is positive** (odd `c`, blue-first self class) -/
theorem odd_bracketB_total (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {b e L x : ℝ}
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b e) (hb : 12 / 25 ≤ b)
    (hb53 : b ≤ 53 / 100) (he : b / a + e ≤ 1 / 2000) (hΛ2 : 2 ≤ (a:ℝ) / c)
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
      - Q (fun y => 1 - rC a c c (c * m) col y) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
  have hmass := odd_blue_mass hco hch hca ha2 m col hRF (by linarith) he le_rfl hΛ2 hL hx0
  have hcc := odd_ccB_total hco hch hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (fun ω => 1 - ccOdd a c h m col ω) volume 0 1 :=
    ii_of_bound_on (measurable_const.sub (measurable_ccOdd col)) zero_le_one (C := 1)
      (fun ω _ => by
        have := ccOdd_nonneg (a := a) (c := c) (h := h) (m := m) col ω
        have := ccOdd_le_one (a := a) (h := h) (m := m) hch col ω
        show |1 - ccOdd a c h m col ω| ≤ 1
        rw [abs_le]; constructor <;> linarith)
  have hsplit : ∫ ω in x..1, (1 - ccOdd a c h m col ω)
      ≤ ∫ ω in (0:ℝ)..1, (1 - ccOdd a c h m col ω) := by
    have i1 : IntervalIntegrable (fun ω => 1 - ccOdd a c h m col ω) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (fun ω => 1 - ccOdd a c h m col ω) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, (1 - ccOdd a c h m col ω) :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => by
        have := ccOdd_le_one (a := a) (h := h) (m := m) hch col ω; linarith)
    linarith
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hYa : (a:ℝ) / c / 2 / a = 1 / (2 * c) := by field_simp
  have hc3r : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have h2c : 1 / (2 * (c:ℝ)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he' : e ≤ 1 / 2000 := by
    have : 0 ≤ b / a := by positivity
    linarith
  rw [hYa] at hmass
  linarith

/-- **the cleaning bracket is positive** under the hypotheses of `odd_near_full`,
    blue-first branch -/
theorem odd_bracketB_near (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
      - Q (fun y => 1 - rC a c c (c * m) col y) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
  have hc : 1 ≤ c := by omega
  have hζ1 : ζ ≤ 1 := by
    have : (1:ℝ) ≤ 2 * c - 1 := by
      have : (1:ℝ) ≤ c := by exact_mod_cast hc
      linarith
    nlinarith
  obtain ⟨n1, -, n3⟩ := near_numbers_cl hc ha34 hb53 hζ0 hζ1
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have ha2 : 2 ≤ a := by
    have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ 2 ^ 34 * c ^ 7 := by nlinarith
    omega
  have hΛ2 : 2 ≤ (a:ℝ) / c := by
    have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    rw [le_div_iff₀ hc0]
    have : 2 * c ≤ a := by
      have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
      have : 2 * c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
      omega
    exact_mod_cast this
  exact odd_bracketB_total hco hch hc3 hca ha2 m col hRF (by linarith) hb53 n1 hΛ2 hN n3 hx0 hx1

end AxayCO
