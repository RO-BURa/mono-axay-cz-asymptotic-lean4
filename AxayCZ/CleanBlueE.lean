/-
  AxayCZ.CleanBlueE — the colour-swapped form of `AxayCZ.CleanLedgerE` (even `c`).
  * `even_ledger_ge_ccB` : `∫₀¹ 2(1 − ccEven)·(BB r_c + BB r_h)/2 ≤ ledger`;
  * `even_ccB_mass`      : a blue-first mean self class gives
                           `∫ᵤ¹ (1 − ccEven) ≤ (1 − p) + ledger/(2κ)`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanTotalE
import AxayCZ.CleanBlue

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **the even ledger dominates the coupled blue self cost** -/
theorem even_ledger_ge_ccB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) :
    ∫ ω in (0:ℝ)..1, 2 * (1 - ccEven a c h m col ω)
        * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2)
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
  set S : ℝ → ℝ := fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2 with hS
  have hpt : ∀ ω ∈ Icc (0:ℝ) 1, 2 * (1 - ccEven a c h m col ω) * S ω ≤ F ω := by
    intro ω hω
    have hω1 : ω ≤ 1 := hω.2
    have hω0 : 0 ≤ ω := hω.1
    have R0 := RR_nonneg hcc hω0
    have R1 := RR_nonneg hhh hω0
    have B0 := BB_nonneg hcc hω0
    have B1 := BB_nonneg hhh hω0
    have hS0 : 0 ≤ S ω := by simp only [hS]; linarith
    have hKp : (1 - avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω)) * S ω ≤ K ω := by
      simp only [hK]
      unfold AxayCK.costK
      simp only [hω1, ite_true]
      have := (Col.avg (hμ c) (hμ h)).nonneg (Λ * ω)
      have : 0 ≤ avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω)
          * RR2 (rC a c c (c * m) col) (rC a c h (c * m) col) ω :=
        mul_nonneg (by linarith) (by unfold RR2; linarith)
      have eB : BB2 (rC a c c (c * m) col) (rC a c h (c * m) col) ω = S ω := by
        simp only [hS]; rfl
      rw [eB]; linarith
    have hP : ∀ j ∈ Finset.Ico 1 h,
        (1 / (c:ℝ)) * ((2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
          * (2 * S ω)) ≤ G j ω := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have hj' := hrc j (by omega) (by omega)
      have hk' := hrc (c - j) (by omega) (by omega)
      have hex := exE_nonneg (Λ := Λ) hc1 (hμ c) (hμ h) hj' hk' hω0
      simp only [hG]
      unfold costPe
      simp only [hω1, ite_true]
      have r2 := RRx_nonneg hj' hk' hω0
      have b2 := RRx_nonneg hj'.compl hk'.compl hω0
      have b2' : 0 ≤ BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := b2
      have m1 := (hμ j).nonneg (Λ * ω); have m2 := (hμ (c - j)).nonneg (Λ * ω)
      have m3 := (hμ j).le_one (Λ * ω); have m4 := (hμ (c - j)).le_one (Λ * ω)
      have hic : (0:ℝ) ≤ 1 / (c:ℝ) := by positivity
      have e2S : 2 * S ω = BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω := by
        simp only [hS]; ring
      rw [e2S]
      have core : (2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
            * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
          ≤ (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
            * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω
              + 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
          + (2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
            * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω
              + 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
        have e1 : 0 ≤ (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
            * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω
              + 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by positivity
        have e2 : 0 ≤ (2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
            * (2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have := mul_le_mul_of_nonneg_left core hic
      linarith
    have hsum := Finset.sum_le_sum hP
    rw [← Finset.mul_sum] at hsum
    have hhi : (0:ℝ) ≤ 2 / (h:ℝ) := by positivity
    have hKc := mul_le_mul_of_nonneg_left hKp hhi
    have eΛ : (a:ℝ) / c * ω = Λ * ω := by rw [hΛ]
    have hh0 : (h:ℝ) ≠ 0 := by linarith
    have hcast : ((h - 1 : ℕ) : ℝ) = (h:ℝ) - 1 := by rw [Nat.cast_sub hh]; simp
    have esum : ∑ j ∈ Finset.Ico 1 h,
        ((2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω)) * (2 * S ω))
        = 2 * ((h:ℝ) - 1) * (2 * S ω) - (∑ j ∈ Finset.Ico 1 h,
          (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))) * (2 * S ω) := by
      have : ∀ j ∈ Finset.Ico 1 h,
          (2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω)) * (2 * S ω)
          = 2 * (2 * S ω) - (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
            * (2 * S ω) := fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, ← Finset.sum_mul, hcast]; ring
    have ecc : 2 * (1 - ccEven a c h m col ω) * S ω
        = 2 / (h:ℝ) * ((1 - avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω)) * S ω)
        + 1 / (c:ℝ) * ∑ j ∈ Finset.Ico 1 h,
          ((2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
            * (2 * S ω)) := by
      rw [esum]; unfold ccEven avg; rw [eΛ, hchr]; field_simp; ring
    rw [ecc]; simp only [hF]; linarith
  have hmS : Measurable S := by
    simp only [hS]; exact ((measurable_BB hcc).add (measurable_BB hhh)).div_const 2
  have hii : IntervalIntegrable (fun ω => 2 * (1 - ccEven a c h m col ω) * S ω) volume 0 1 := by
    apply ii_of_bound_on ((measurable_const.mul (measurable_const.sub (measurable_ccEven col))).mul
      hmS) zero_le_one (C := 2)
    intro ω hω
    have h0 := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
    have h1 := ccEven_le_one (a := a) (m := m) hch hh col ω
    have r0 := BB_nonneg hcc hω.1
    have r1 : BB (rC a c c (c * m) col) ω ≤ ω := RR_le hcc.compl hω.1
    have r2 := BB_nonneg hhh hω.1
    have r3 : BB (rC a c h (c * m) col) ω ≤ ω := RR_le hhh.compl hω.1
    have hS0 : 0 ≤ S ω := by simp only [hS]; linarith
    have hS1 : S ω ≤ 1 := by simp only [hS]; linarith [hω.2]
    simp only [Pi.mul_apply, Pi.sub_apply]
    have h2 : 0 ≤ 1 - ccEven a c h m col ω := by linarith
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have s1 : ∫ ω in (0:ℝ)..1, 2 * (1 - ccEven a c h m col ω) * S ω ≤ ∫ ω in (0:ℝ)..1, F ω :=
    intervalIntegral.integral_mono_on zero_le_one hii (iF 0 1 le_rfl zero_le_one) hpt
  have s2 : ∫ ω in (0:ℝ)..1, F ω ≤ ∫ ω in (0:ℝ)..Λ, F ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF 0 1 le_rfl zero_le_one)
      (iF 1 Λ zero_le_one hΛ1)]
    have : 0 ≤ ∫ ω in (1:ℝ)..Λ, F ω :=
      intervalIntegral.integral_nonneg hΛ1 (fun ω hω => hFnn ω (by linarith [hω.1]))
    linarith
  linarith

theorem even_ccB_mass (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e u p L : ℝ}
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)) Y b e)
    (hu : 0 ≤ u) (hup : u ≤ p) (hp1 : p ≤ 1) (hp2 : p ≤ 2 * b)
    (hκ : 0 < min u (2 * b - p) - 2 * (b / a + e))
    (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L) :
    ∫ ω in u..1, (1 - ccEven a c h m col ω)
      ≤ (1 - p) + L / (2 * (min u (2 * b - p) - 2 * (b / a + e))) := by
  have hc : 1 ≤ c := by omega
  have hcc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hhh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hqc : Col (qC a c c (c * m) col) := col_qC hco hc le_rfl hca ha2 (c * m) col
  have hqh : Col (qC a c h (c * m) col) := col_qC hco hh (by omega) hca ha2 (c * m) col
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  set κ := min u (2 * b - p) - 2 * (b / a + e) with hκd
  have hdef : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b →
      (y - x) - (Q (avg (fun x => 1 - rC a c c (c * m) col x) (fun x => 1 - rC a c h (c * m) col x)) y
        - Q (avg (fun x => 1 - rC a c c (c * m) col x) (fun x => 1 - rC a c h (c * m) col x)) x)
        ≤ b / a + e := by
    intro x y hx hxy hy
    rw [compl_rC, compl_rC, avg_rd]
    exact AxayBath.rd_def_sub ha1 (Col.avg (col_muC a c c (c * m) col).compl
      (col_muC a c h (c * m) col).compl) (Col.avg hqc.compl hqh.compl) hRF hx hxy hy
  set S : ℝ → ℝ := fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2
    with hS
  have hLed := even_ledger_ge_ccB hco hch hh hca ha2 m col
  have hg : ∀ x ∈ Icc u p, 2 * κ ≤ 2 * S x := by
    intro x hx
    have t := RR2_ge_tent hcc.compl hhh.compl hdef (le_trans hu hx.1) (le_trans hx.2 hp2)
    have : min u (2 * b - p) ≤ min x (2 * b - x) := min_le_min hx.1 (by linarith [hx.2])
    simp only [hS]; unfold BB; rw [hκd]; linarith
  have hfm : Measurable (fun ω => 1 - ccEven a c h m col ω) :=
    measurable_const.sub (measurable_ccEven col)
  have hfi : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume u 1 :=
    ii_of_bound_on hfm (le_trans hup hp1) (C := 1) (fun ω _ => by
      have := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
      have := ccEven_le_one (a := a) (m := m) hch hh col ω
      rw [abs_of_nonneg (by linarith)]; linarith)
  have hmS : Measurable S := by
    simp only [hS]; exact ((measurable_BB hcc).add (measurable_BB hhh)).div_const 2
  have hfg01 : IntervalIntegrable (fun ω => (1 - ccEven a c h m col ω) * (2 * S ω)) volume 0 1 := by
    apply ii_of_bound_on (hfm.mul (measurable_const.mul hmS)) zero_le_one
      (C := 2)
    intro ω hω
    have h0 := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
    have h1 := ccEven_le_one (a := a) (m := m) hch hh col ω
    have r0 := BB_nonneg hcc hω.1
    have r1 : BB (rC a c c (c * m) col) ω ≤ ω := RR_le hcc.compl hω.1
    have r2 := BB_nonneg hhh hω.1
    have r3 : BB (rC a c h (c * m) col) ω ≤ ω := RR_le hhh.compl hω.1
    have hS0 : 0 ≤ S ω := by simp only [hS]; linarith
    have hS1 : S ω ≤ 1 := by simp only [hS]; linarith [hω.2]
    have h2 : 0 ≤ 1 - ccEven a c h m col ω := by linarith
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsub : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable
      (fun ω => (1 - ccEven a c h m col ω) * (2 * S ω)) volume x y := by
    intro x y hx hxy hy
    exact hfg01.mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  have hnn : ∀ ω, 0 ≤ ω → 0 ≤ (1 - ccEven a c h m col ω) * (2 * S ω) := by
    intro ω hω
    have : 0 ≤ S ω := by
      simp only [hS]; linarith [BB_nonneg hcc hω, BB_nonneg hhh hω]
    exact mul_nonneg (by linarith [ccEven_le_one (a := a) (m := m) hch hh col ω]) (by linarith)
  have eq01 : ∫ ω in (0:ℝ)..1, (1 - ccEven a c h m col ω) * (2 * S ω)
      = ∫ ω in (0:ℝ)..1, 2 * (1 - ccEven a c h m col ω)
        * ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω) / 2) := by
    congr 1; funext ω; simp only [hS]; ring
  have hpart : ∫ ω in u..p, (1 - ccEven a c h m col ω) * (2 * S ω) ≤ L := by
    have e := intervalIntegral.integral_add_adjacent_intervals (hsub 0 u le_rfl hu (by linarith))
      (hsub u 1 hu (by linarith) le_rfl)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hsub u p hu hup hp1)
      (hsub p 1 (by linarith) hp1 le_rfl)
    have n1 : 0 ≤ ∫ ω in (0:ℝ)..u, (1 - ccEven a c h m col ω) * (2 * S ω) :=
      intervalIntegral.integral_nonneg hu (fun ω hω => hnn ω hω.1)
    have n2 : 0 ≤ ∫ ω in p..1, (1 - ccEven a c h m col ω) * (2 * S ω) :=
      intervalIntegral.integral_nonneg hp1 (fun ω hω => hnn ω (by linarith [hω.1]))
    linarith
  exact AxayBath.int_le_of_weighted (f := fun ω => 1 - ccEven a c h m col ω) hup hp1
    (by linarith)
    (fun x => by linarith [ccEven_le_one (a := a) (m := m) hch hh col x])
    (fun x => by linarith [ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col x]) hfi
    (hsub u p hu hup hp1) hg hpart

end AxayCO
