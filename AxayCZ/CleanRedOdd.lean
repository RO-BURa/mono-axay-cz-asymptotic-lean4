/-
  AxayCZ.CleanRedOdd — the cleaning bracket of section 36.2 is positive (odd `c`, red-first
  self class).

  With `r = r_c` (the self class), `ν = ccG` (the z-colour on the free sums) and `Λ = a/c`:
  * `odd_red_mass`    : `Q r (Λ − x) ≤ 1/(2c) + b + e + 1/100 + 100·L + ∫₁^Λ (1 − ν)`.
      Front from `RedFirst` (`front_red`), far sums from `far_simple` with the front `[0, 1/100]`
      and the free ledger `odd_ledger_ge_free`; the last `1/100` is the top edge.
  * `odd_bracket_total`: the bracket
      `(1 − x) − ∫ₓ¹ ccOdd − Q r (Λ − x) + ∫₁^Λ (1 − ν) ≥ 1/5 − x`.
  * `odd_bracket_near` : the same under the hypotheses of `odd_near_full` (red-first branch).
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanFree
import AxayCZ.CleanNear
import AxayCZ.FarSimple
import AxayCZ.FrontRed

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **the red mass of the self class is paid by the blue z-colour of the free sums** -/
theorem odd_red_mass (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L x : ℝ}
    (hRF : RedFirst (qC a c c (c * m) col) Y b e) (hb : 1 / 100 ≤ b) (he : b / a + e ≤ 1 / 2000)
    (hY : (a:ℝ) / c / 2 ≤ Y) (hΛ2 : 2 ≤ (a:ℝ) / c)
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L)
    (hx : 0 ≤ x) :
    Q (rC a c c (c * m) col) ((a:ℝ) / c - x)
      ≤ Y / a + b + e + 1 / 100 + 100 * L
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω) := by
  have hc : 1 ≤ c := by omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hq : Col (qC a c c (c * m) col) := col_qC hco hc le_rfl hca ha2 (c * m) col
  have hμ : Col (muC a c c (c * m) col) := col_muC a c c (c * m) col
  have hν : Col (ccG a c m col) := col_ccG a c m col
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set r := rC a c c (c * m) col with hr
  set S := ∫ ω in (1:ℝ)..Λ, (1 - ccG a c m col ω) with hS
  -- the free ledger
  have hfree := odd_ledger_ge_free hco hch hca ha2 m col
  have hG : ∀ ω ∈ Icc (1:ℝ) Λ, ccG a c m col ω * RR r ω
      ≤ ccG a c m col ω * RR r ω + (1 - ccG a c m col ω) * BB r ω := by
    intro ω hω
    have := mul_nonneg (show 0 ≤ 1 - ccG a c m col ω by linarith [hν.le_one ω])
      (BB_nonneg hrc (show (0:ℝ) ≤ ω by linarith [hω.1]))
    linarith
  have hΛ1 : (1:ℝ) ≤ Λ := by linarith
  have iA : IntervalIntegrable (fun ω => ccG a c m col ω * RR r ω) volume 1 Λ := by
    apply ii_of_bound_on (hν.meas.mul (measurable_RR hrc)) hΛ1 (C := Λ)
    intro ω hω
    have h0 := RR_nonneg hrc (show (0:ℝ) ≤ ω by linarith [hω.1])
    have h1 := RR_le hrc (show (0:ℝ) ≤ ω by linarith [hω.1])
    show |ccG a c m col ω * RR r ω| ≤ Λ
    rw [abs_of_nonneg (mul_nonneg (hν.nonneg ω) h0)]
    nlinarith [hν.le_one ω, hν.nonneg ω, hω.2]
  have iB : IntervalIntegrable (fun ω => ccG a c m col ω * RR r ω
      + (1 - ccG a c m col ω) * BB r ω) volume 1 Λ := by
    apply ii_of_bound_on ((hν.meas.mul (measurable_RR hrc)).add
      ((measurable_const.sub hν.meas).mul (measurable_BB hrc))) hΛ1 (C := Λ)
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have r0 := RR_nonneg hrc hω0; have r1 := RR_le hrc hω0
    have b0 := BB_nonneg hrc hω0; have b1 := BB_le hrc hω0
    have := hν.nonneg ω; have := hν.le_one ω
    show |ccG a c m col ω * RR r ω + (1 - ccG a c m col ω) * BB r ω| ≤ Λ
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have hRRL : ∫ ω in (1:ℝ)..Λ, ccG a c m col ω * RR r ω ≤ L := by
    have := intervalIntegral.integral_mono_on hΛ1 iA iB hG
    linarith
  have hL0 : 0 ≤ L := by
    have : 0 ≤ ∫ ω in (1:ℝ)..Λ, ccG a c m col ω * RR r ω :=
      intervalIntegral.integral_nonneg hΛ1 (fun ω hω =>
        mul_nonneg (hν.nonneg ω) (RR_nonneg hrc (by linarith [hω.1])))
    linarith
  -- far sums
  have hfar := AxayBath.far_simple hrc hν (β := 1 / 100) (u := 1) (v := Λ) (by norm_num)
    (by norm_num) hΛ1
  -- the front pairing mass
  have hβ : 1 / 200 ≤ Q r (1 / 100) := by
    have h' : (1 / 100 - 0) - (Q r (1 / 100) - Q r 0) ≤ b / a + e :=
      AxayBath.rd_def_sub ha1 hμ hq hRF (x := 0) (y := 1 / 100) le_rfl (by norm_num) hb
    have hQ0 : Q r 0 = 0 := by simp [Q]
    rw [hQ0] at h'
    linarith
  have hD : (Q r (Λ - 1 / 100) - Q r 1) - S ≤ 100 * L := by
    by_contra hcon
    push_neg at hcon
    have hpos : 0 < (Q r (Λ - 1 / 100) - Q r 1) - S := by linarith
    have : 2 * (1 / 200) * ((Q r (Λ - 1 / 100) - Q r 1) - S)
        ≤ 2 * Q r (1 / 100) * ((Q r (Λ - 1 / 100) - Q r 1) - S) := by
      apply mul_le_mul_of_nonneg_right _ hpos.le; linarith
    linarith
  -- the front
  have hfront : Q r Y ≤ Y / a + b + e := AxayBath.front_red ha1 hμ hq hRF
  have h1Y : (1:ℝ) ≤ Y := by linarith
  have hQ1 : Q r 1 ≤ Q r Y := Q_mono hrc h1Y
  -- the top edge
  have htop : Q r Λ - Q r (Λ - 1 / 100) ≤ 1 / 100 := by
    have := Q_lip hrc (show Λ - 1 / 100 ≤ Λ by linarith); linarith
  have hmono : Q r (Λ - x) ≤ Q r Λ := Q_mono hrc (by linarith)
  linarith

/-- **the cleaning bracket is positive** (odd `c`, red-first self class) -/
theorem odd_bracket_total (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {b e L x : ℝ}
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b e) (hb : 12 / 25 ≤ b)
    (hb53 : b ≤ 53 / 100) (he : b / a + e ≤ 1 / 2000) (hΛ2 : 2 ≤ (a:ℝ) / c)
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
      - Q (rC a c c (c * m) col) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω) := by
  have hmass := odd_red_mass hco hch hca ha2 m col hRF (by linarith) he le_rfl hΛ2 hL hx0
  have hcc := odd_cc_total hco hch hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (ccOdd a c h m col) volume 0 1 :=
    ii_of_bound_on (measurable_ccOdd col) zero_le_one (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccOdd_nonneg col ω)]; exact ccOdd_le_one hch col ω)
  have hsplit : ∫ ω in x..1, ccOdd a c h m col ω ≤ ∫ ω in (0:ℝ)..1, ccOdd a c h m col ω := by
    have i1 : IntervalIntegrable (ccOdd a c h m col) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (ccOdd a c h m col) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, ccOdd a c h m col ω :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => ccOdd_nonneg col ω)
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
    red-first branch -/
theorem odd_bracket_near (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
      - Q (rC a c c (c * m) col) ((a:ℝ) / c - x)
      + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω) := by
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
  exact odd_bracket_total hco hch hc3 hca ha2 m col hRF (by linarith) hb53 n1 hΛ2 hN n3 hx0 hx1

end AxayCO
