/-
  AxayCZ.CleanPairE — the cleaning bracket of section 36.2 for the J₊ classes (even `c = 2h`).

  Same argument as `CleanPair` with the even ledger `(2/h)·JK + Σ LPe2`:
  * `even_ledger_ge_pair`, `even_pair_parts`: each pair's free cross cost is paid by the ledger;
  * `even_plus_bracket_total/near`, `even_plus_bracketB_total/near`: the J₊ bracket
      `(1 − x) − ∫ₓ¹ ccEven − Q r₋ (Λ − x) + ∫₁^Λ (1 − ν)` (and its colour swap) is `≥ 4/5 − x`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanPair
import AxayCZ.CleanEven

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **every pair ledger is paid by the total ledger** (even `c`) -/
theorem even_ledger_ge_pair (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 h) :
    ∫ ω in (1:ℝ)..((a:ℝ) / c), (ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
      + (1 - ccG a c m col ω)
        * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω)) ≤ (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hc0 : (0:ℝ) < c := by linarith
  have hΛ1 : (1:ℝ) ≤ Λ := by
    rw [hΛ, le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hX0 : (0:ℝ) ≤ Λ := by linarith
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  have hhh := hrc h hh (by omega)
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hjj := hrc j (by omega) (by omega)
  have hkk := hrc (c - j) (by omega) (by omega)
  have hJK : 0 ≤ AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
      (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col) := by
    unfold AxayCK.JK
    exact intervalIntegral.integral_nonneg hX0 (fun ω hω =>
      AxayCK.cost2_nonnegK (Col.avg (hμ c) (hμ h)) hν hcc hhh hω.1)
  have hLPnn : ∀ i ∈ Finset.Ico 1 h, 0 ≤ LPe2 Λ c (muC a c i (c * m) col)
      (muC a c (c - i) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c h (c * m) col) (rC a c i (c * m) col) (rC a c (c - i) (c * m) col)
      (muC a c c (c * m) col) (muC a c h (c * m) col) := by
    intro i hi; simp only [Finset.mem_Ico] at hi
    unfold LPe2
    exact intervalIntegral.integral_nonneg hX0 (fun ω hω => add_nonneg
      (costPe_nonneg hc1 (hμ i) (hμ (c - i)) hν hcc hhh (hrc i (by omega) (by omega))
        (hrc (c - i) (by omega) (by omega)) hω.1)
      (exE_nonneg hc1 (hμ c) (hμ h) (hrc i (by omega) (by omega))
        (hrc (c - i) (by omega) (by omega)) hω.1))
  have hsingle := Finset.single_le_sum (f := fun i => LPe2 Λ c (muC a c i (c * m) col)
      (muC a c (c - i) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c h (c * m) col) (rC a c i (c * m) col) (rC a c (c - i) (c * m) col)
      (muC a c c (c * m) col) (muC a c h (c * m) col)) hLPnn hj
  have hcpos : 0 ≤ (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col)
      (qC a c c (c * m) col) (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col) :=
    mul_nonneg (by positivity) hJK
  have iP : ∀ u v, 0 ≤ u → u ≤ v → IntervalIntegrable (fun ω => costPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
          (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω
        + exE Λ c (muC a c c (c * m) col) (muC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω) volume u v := fun u v hu huv =>
    (ii_costPe hc1 (hμ j) (hμ (c - j)) hν hcc hhh hjj hkk hu huv).add
      (ii_exE hc1 (hμ c) (hμ h) hjj hkk hu huv)
  have iG : IntervalIntegrable (fun ω => ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
      + (1 - ccG a c m col ω)
        * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω)) volume 1 Λ := by
    apply ii_of_bound_on ((hν.meas.mul (measurable_const.mul (AxayCO.measurable_RRx hjj hkk))).add
      ((measurable_const.sub hν.meas).mul
        (measurable_const.mul (AxayCO.measurable_RRx hjj.compl hkk.compl)))) hΛ1 (C := 4 * Λ)
    intro ω hω
    have hω0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    have r0 := AxayCO.RRx_nonneg hjj hkk hω0; have r1 := AxayCO.RRx_le hjj hkk hω0
    have b0 := AxayCO.RRx_nonneg hjj.compl hkk.compl hω0
    have b1 := AxayCO.RRx_le hjj.compl hkk.compl hω0
    have := hν.nonneg ω; have := hν.le_one ω
    show |ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
      + (1 - ccG a c m col ω)
        * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω)| ≤ 4 * Λ
    rw [abs_le]; constructor <;> nlinarith [hω.2]
  have hpt : ∀ ω ∈ Ioo (1:ℝ) Λ, ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
      + (1 - ccG a c m col ω)
        * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω) ≤ costPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
          (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω
        + exE Λ c (muC a c c (c * m) col) (muC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω := by
    intro ω hω
    have hne : ¬ ω ≤ 1 := not_le.mpr hω.1
    have hω0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    have hx := exE_nonneg (Λ := Λ) hc1 (hμ c) (hμ h) hjj hkk hω0
    unfold costPe
    simp only [hne, ite_false]
    have R0 := RR_nonneg hcc hω0; have R1 := RR_nonneg hhh hω0
    have B0 := BB_nonneg hcc hω0; have B1 := BB_nonneg hhh hω0
    have := hν.nonneg ω; have := hν.le_one ω
    have e : AxayCO.BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
        = AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω := rfl
    rw [e]
    have t1 : 0 ≤ ccG a c m col ω * (2 / (c:ℝ) * (RR (rC a c c (c * m) col) ω
        + RR (rC a c h (c * m) col) ω)) :=
      mul_nonneg (hν.nonneg ω) (mul_nonneg (by positivity) (by linarith))
    have t2 : 0 ≤ (1 - ccG a c m col ω) * (2 / (c:ℝ) * (BB (rC a c c (c * m) col) ω
        + BB (rC a c h (c * m) col) ω)) :=
      mul_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
    nlinarith
  have s1 := intervalIntegral.integral_mono_on_of_le_Ioo hΛ1 iG (iP 1 Λ zero_le_one hΛ1) hpt
  have s2 : ∫ ω in (1:ℝ)..Λ, costPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
          (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω
        + exE Λ c (muC a c c (c * m) col) (muC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω
      ≤ LPe2 Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
          (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) (muC a c c (c * m) col) (muC a c h (c * m) col) := by
    unfold LPe2
    rw [← intervalIntegral.integral_add_adjacent_intervals (iP 0 1 le_rfl zero_le_one)
      (iP 1 Λ zero_le_one hΛ1)]
    have : 0 ≤ ∫ ω in (0:ℝ)..1, costPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
          (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω
        + exE Λ c (muC a c c (c * m) col) (muC a c h (c * m) col) (rC a c j (c * m) col)
          (rC a c (c - j) (c * m) col) ω :=
      intervalIntegral.integral_nonneg zero_le_one (fun ω hω => add_nonneg
        (costPe_nonneg hc1 (hμ j) (hμ (c - j)) hν hcc hhh hjj hkk hω.1)
        (exE_nonneg hc1 (hμ c) (hμ h) hjj hkk hω.1))
    linarith
  linarith

/-- the red and the blue part of one pair ledger (even `c`) -/
theorem even_pair_parts (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 h) {L : ℝ}
    (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L) :
    (∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) ≤ L)
    ∧ (∫ ω in (1:ℝ)..((a:ℝ) / c), (fun ω => 1 - ccG a c m col ω) ω
        * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω) ≤ L) := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hjj : Col (rC a c j (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hkk : Col (rC a c (c - j) (c * m) col) :=
    col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hp := even_ledger_ge_pair hco hch hh hca ha2 m col hj
  have i1 := ii_rhoRRx hjj hkk hν hΛ1
  have i2 := ii_rhoRRx hjj.compl hkk.compl hν.compl hΛ1
  rw [intervalIntegral.integral_add i1 i2] at hp
  have p1 : 0 ≤ ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
    intervalIntegral.integral_nonneg hΛ1 (fun ω hω => mul_nonneg (hν.nonneg ω)
      (mul_nonneg (by norm_num) (AxayCO.RRx_nonneg hjj hkk (by linarith [hω.1]))))
  have p2 : 0 ≤ ∫ ω in (1:ℝ)..((a:ℝ) / c), (fun ω => 1 - ccG a c m col ω) ω
        * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω) :=
    intervalIntegral.integral_nonneg hΛ1 (fun ω hω => mul_nonneg (hν.compl.nonneg ω)
      (mul_nonneg (by norm_num) (AxayCO.RRx_nonneg hjj.compl hkk.compl (by linarith [hω.1]))))
  exact ⟨by linarith, by linarith⟩

/-- **the J₊ bracket is positive** (even `c`, red-first branch) -/
theorem even_plus_bracket_total (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L x B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000) (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
        - Q (rC a c (c - j) (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω))
    ∨ (3 / 4 - Q (rC a c (c - j) (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
        - Q (rC a c j (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω)) := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hjj : Col (rC a c j (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hkk : Col (rC a c (c - j) (c * m) col) :=
    col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hcc := even_cc_total hco hch hh hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (ccEven a c h m col) volume 0 1 :=
    ii_of_bound_on (measurable_ccEven col) zero_le_one (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccEven_nonneg col ω)]; exact ccEven_le_one hch hh col ω)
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
  obtain ⟨hR, -⟩ := even_pair_parts hco hch hh hca ha2 m col hj hL
  have hnum : L ≤ 2 * (3 / 128) * (1 / 1000) := by linarith
  rcases hCQ with ⟨-, hJ1, hK2⟩ | ⟨-, hK1, hJ2⟩
  · left
    refine ⟨hJ1, ?_⟩
    have hf := front_of_coarse hjj hJ1 (β := 1 / 32) (by norm_num)
    have hm := pair_mass hjj hkk hν (Λ := (a:ℝ) / c) (β := 1 / 32) (κ := 3 / 128) (E := 1 / 1000)
      (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num) (by norm_num) (by linarith) hK2
      (by linarith) hx0
    linarith
  · right
    refine ⟨hK1, ?_⟩
    have hf := front_of_coarse hkk hK1 (β := 1 / 32) (by norm_num)
    have hR' : ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c (c - j) (c * m) col) (rC a c j (c * m) col) ω) ≤ L := by
      have e : (fun ω => ccG a c m col ω
          * (2 * AxayCO.RRx (rC a c (c - j) (c * m) col) (rC a c j (c * m) col) ω))
          = fun ω => ccG a c m col ω
          * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
        funext ω; rw [AxayCO.RRx_comm]
      rw [e]; exact hR
    have hm := pair_mass hkk hjj hν (Λ := (a:ℝ) / c) (β := 1 / 32) (κ := 3 / 128) (E := 1 / 1000)
      (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num) (by norm_num) (by linarith) hJ2
      (by linarith) hx0
    linarith

/-- **the J₊ bracket is positive** (even `c`, blue-first branch) -/
theorem even_plus_bracketB_total (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L x B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000) (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (fun x => 1 - rC a c j (c * m) col x)
      (fun x => 1 - rC a c (c - j) (c * m) col x))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (fun y => 1 - rC a c j (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
        - Q (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω)
    ∨ (3 / 4 - Q (fun y => 1 - rC a c (c - j) (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
        - Q (fun y => 1 - rC a c j (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω) := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hjj : Col (rC a c j (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hkk : Col (rC a c (c - j) (c * m) col) :=
    col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hcc := even_ccB_total hco hch hh hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume 0 1 :=
    ii_of_bound_on (measurable_const.sub (measurable_ccEven col)) zero_le_one (C := 1)
      (fun ω _ => by
        have := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
        have := ccEven_le_one (a := a) (m := m) hch hh col ω
        show |1 - ccEven a c h m col ω| ≤ 1
        rw [abs_le]; constructor <;> linarith)
  have hsplit : ∫ ω in x..1, (1 - ccEven a c h m col ω)
      ≤ ∫ ω in (0:ℝ)..1, (1 - ccEven a c h m col ω) := by
    have i1 : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, (1 - ccEven a c h m col ω) :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => by
        have := ccEven_le_one (a := a) (m := m) hch hh col ω; linarith)
    linarith
  obtain ⟨-, hR⟩ := even_pair_parts hco hch hh hca ha2 m col hj hL
  have hnum : L ≤ 2 * (3 / 128) * (1 / 1000) := by linarith
  have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (fun ω => 1 - ccG a c m col ω) ω)
      = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  rcases hCQ with ⟨-, hJ1, hK2⟩ | ⟨-, hK1, hJ2⟩
  · left
    refine ⟨hJ1, ?_⟩
    have hf := front_of_coarse hjj.compl hJ1 (β := 1 / 32) (by norm_num)
    have hm := pair_mass hjj.compl hkk.compl hν.compl (Λ := (a:ℝ) / c) (β := 1 / 32)
      (κ := 3 / 128) (E := 1 / 1000) (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num)
      (by norm_num) (by linarith) hK2 (by linarith) hx0
    rw [hS] at hm
    linarith
  · right
    refine ⟨hK1, ?_⟩
    have hf := front_of_coarse hkk.compl hK1 (β := 1 / 32) (by norm_num)
    have hR' : ∫ ω in (1:ℝ)..((a:ℝ) / c), (fun ω => 1 - ccG a c m col ω) ω
        * (2 * AxayCO.RRx (fun x => 1 - rC a c (c - j) (c * m) col x)
            (fun x => 1 - rC a c j (c * m) col x) ω) ≤ L := by
      have e : (fun ω => (fun ω => 1 - ccG a c m col ω) ω
          * (2 * AxayCO.RRx (fun x => 1 - rC a c (c - j) (c * m) col x)
            (fun x => 1 - rC a c j (c * m) col x) ω))
          = fun ω => (fun ω => 1 - ccG a c m col ω) ω
          * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω) := by
        funext ω; rw [AxayCO.RRx_comm]
      rw [e]; exact hR
    have hm := pair_mass hkk.compl hjj.compl hν.compl (Λ := (a:ℝ) / c) (β := 1 / 32)
      (κ := 3 / 128) (E := 1 / 1000) (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num)
      (by norm_num) (by linarith) hJ2 (by linarith) hx0
    rw [hS] at hm
    linarith

lemma near_setupE (hch : c = 2 * h) (hh : 1 ≤ h) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) {ζ b X₁ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) :
    c ≤ a ∧ 2 ≤ a ∧ b / a + 2 * c / ((a:ℝ) / c) ≤ 1 / 2000
      ∧ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2) ≤ 1 / 100000 ∧ X₁ ≤ 1 / 128 := by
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
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hX1' : X₁ ≤ 1 / 128 := by
    have : 1 / (128 * (h:ℝ)) ≤ 1 / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  exact ⟨hca, ha2, he, n2, hX1'⟩

/-- **the J₊ bracket is positive** under the hypotheses of `even_near_full`, red-first branch -/
theorem even_plus_bracket_near (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x B X₁ X₂ : ℝ} {j : ℕ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b
      (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
        - Q (rC a c (c - j) (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω))
    ∨ (3 / 4 - Q (rC a c (c - j) (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
        - Q (rC a c j (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω)) := by
  obtain ⟨hca, ha2, he, n2, hX1'⟩ := near_setupE hch hh ha34 hζ0 hζ hb53 hX1
  exact even_plus_bracket_total hco hch hh hca ha2 m col hRF (by linarith) he hN n2 hj hCQ hX1'
    hX2 hx0 hx1

/-- **the J₊ bracket is positive** under the hypotheses of `even_near_full`, blue-first branch -/
theorem even_plus_bracketB_near (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x B X₁ X₂ : ℝ} {j : ℕ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (fun x => 1 - rC a c j (c * m) col x)
      (fun x => 1 - rC a c (c - j) (c * m) col x))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (fun y => 1 - rC a c j (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
        - Q (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω)
    ∨ (3 / 4 - Q (fun y => 1 - rC a c (c - j) (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
        - Q (fun y => 1 - rC a c j (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω) := by
  obtain ⟨hca, ha2, he, n2, hX1'⟩ := near_setupE hch hh ha34 hζ0 hζ hb53 hX1
  exact even_plus_bracketB_total hco hch hh hca ha2 m col hRF (by linarith) he hN n2 hj hCQ hX1'
    hX2 hx0 hx1

end AxayCO
