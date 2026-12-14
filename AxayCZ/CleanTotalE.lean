/-
  AxayCZ.CleanTotalE — the mass bounds for the even ledger.
  * `even_cc_mass`  : the mean self class red-first on `[0, Y]` (threshold `b`, error `e`) gives,
                      for `0 ≤ u ≤ p ≤ 1`, `p ≤ 2b`, `κ = min u (2b − p) − 2(b/a + e) > 0`,
                      `∫ᵤ¹ ccEven ≤ (1 − p) + ledger/(2κ)`;
  * `even_cc_total` : with `b ≥ 12/25`, `b/a + e ≤ 1/2000` and ledger `≤ 1/10⁵`, `∫₀¹ ccEven ≤ 3/50`.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanLedgerE

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

theorem even_cc_mass (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e u p L : ℝ}
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) Y b e)
    (hu : 0 ≤ u) (hup : u ≤ p) (hp1 : p ≤ 1) (hp2 : p ≤ 2 * b)
    (hκ : 0 < min u (2 * b - p) - 2 * (b / a + e))
    (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L) :
    ∫ ω in u..1, ccEven a c h m col ω
      ≤ (1 - p) + L / (2 * (min u (2 * b - p) - 2 * (b / a + e))) := by
  have hc : 1 ≤ c := by omega
  have hcc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hhh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hqc : Col (qC a c c (c * m) col) := col_qC hco hc le_rfl hca ha2 (c * m) col
  have hqh : Col (qC a c h (c * m) col) := col_qC hco hh (by omega) hca ha2 (c * m) col
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  set κ := min u (2 * b - p) - 2 * (b / a + e) with hκd
  have hdef : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b →
      (y - x) - (Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) y
        - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) x) ≤ b / a + e := by
    intro x y hx hxy hy
    have e1 : avg (rC a c c (c * m) col) (rC a c h (c * m) col)
        = rd a (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
            (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) := avg_rd _ _ _ _ _
    rw [e1]
    exact AxayBath.rd_def_sub ha1 (Col.avg (col_muC a c c (c * m) col) (col_muC a c h (c * m) col))
      (Col.avg hqc hqh) hRF hx hxy hy
  set S : ℝ → ℝ := fun ω => (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2
    with hS
  have hLed := even_ledger_ge_cc hco hch hh hca ha2 m col
  have hg : ∀ x ∈ Icc u p, 2 * κ ≤ 2 * S x := by
    intro x hx
    have t := RR2_ge_tent hcc hhh hdef (le_trans hu hx.1) (le_trans hx.2 hp2)
    have : min u (2 * b - p) ≤ min x (2 * b - x) := min_le_min hx.1 (by linarith [hx.2])
    simp only [hS]; rw [hκd]; linarith
  have hfi : IntervalIntegrable (ccEven a c h m col) volume u 1 :=
    ii_of_bound_on (measurable_ccEven col) (le_trans hup hp1) (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccEven_nonneg col ω)]; exact ccEven_le_one hch hh col ω)
  have hmS : Measurable S := by
    simp only [hS]; exact ((measurable_RR hcc).add (measurable_RR hhh)).div_const 2
  have hfg01 : IntervalIntegrable (fun ω => ccEven a c h m col ω * (2 * S ω)) volume 0 1 := by
    apply ii_of_bound_on ((measurable_ccEven col).mul (measurable_const.mul hmS)) zero_le_one
      (C := 2)
    intro ω hω
    have h0 := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
    have h1 := ccEven_le_one (a := a) (m := m) hch hh col ω
    have r0 := RR_nonneg hcc hω.1; have r1 := RR_le hcc hω.1
    have r2 := RR_nonneg hhh hω.1; have r3 := RR_le hhh hω.1
    have hS0 : 0 ≤ S ω := by simp only [hS]; linarith
    have hS1 : S ω ≤ 1 := by simp only [hS]; linarith [hω.2]
    simp only [Pi.mul_apply]
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsub : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable
      (fun ω => ccEven a c h m col ω * (2 * S ω)) volume x y := by
    intro x y hx hxy hy
    exact hfg01.mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  have hnn : ∀ ω, 0 ≤ ω → 0 ≤ ccEven a c h m col ω * (2 * S ω) := by
    intro ω hω
    have : 0 ≤ S ω := by
      simp only [hS]; linarith [RR_nonneg hcc hω, RR_nonneg hhh hω]
    exact mul_nonneg (ccEven_nonneg col ω) (by linarith)
  have eq01 : ∫ ω in (0:ℝ)..1, ccEven a c h m col ω * (2 * S ω)
      = ∫ ω in (0:ℝ)..1, 2 * ccEven a c h m col ω
        * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2) := by
    congr 1; funext ω; simp only [hS]; ring
  have hpart : ∫ ω in u..p, ccEven a c h m col ω * (2 * S ω) ≤ L := by
    have e := intervalIntegral.integral_add_adjacent_intervals (hsub 0 u le_rfl hu (by linarith))
      (hsub u 1 hu (by linarith) le_rfl)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hsub u p hu hup hp1)
      (hsub p 1 (by linarith) hp1 le_rfl)
    have n1 : 0 ≤ ∫ ω in (0:ℝ)..u, ccEven a c h m col ω * (2 * S ω) :=
      intervalIntegral.integral_nonneg hu (fun ω hω => hnn ω hω.1)
    have n2 : 0 ≤ ∫ ω in p..1, ccEven a c h m col ω * (2 * S ω) :=
      intervalIntegral.integral_nonneg hp1 (fun ω hω => hnn ω (by linarith [hω.1]))
    linarith
  exact AxayBath.int_le_of_weighted hup hp1 (by linarith) (ccEven_nonneg col)
    (ccEven_le_one hch hh col) hfi (hsub u p hu hup hp1) hg hpart

theorem even_cc_total (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L : ℝ}
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) Y b e)
    (hb : 12 / 25 ≤ b) (he : b / a + e ≤ 1 / 2000)
    (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) :
    ∫ ω in (0:ℝ)..1, ccEven a c h m col ω ≤ 3 / 50 := by
  have hc : 1 ≤ c := by omega
  have hcc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hhh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hmin : min (1 / 200 : ℝ) (2 * b - 191 / 200) = 1 / 200 := min_eq_left (by linarith)
  have hκ : 0 < min (1 / 200 : ℝ) (2 * b - 191 / 200) - 2 * (b / a + e) := by
    rw [hmin]; linarith
  have hm := even_cc_mass hco hch hh hca ha2 m col hRF (u := 1 / 200) (p := 191 / 200)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) hκ hL
  rw [hmin] at hm
  have hLed := even_ledger_ge_cc hco hch hh hca ha2 m col
  have hint0 : 0 ≤ ∫ ω in (0:ℝ)..1, 2 * ccEven a c h m col ω
      * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2) :=
    intervalIntegral.integral_nonneg zero_le_one (fun ω hω => by
      have := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
      have := RR_nonneg hcc hω.1; have := RR_nonneg hhh hω.1
      positivity)
  have hL0 : 0 ≤ L := by linarith
  have hdiv : L / (2 * (1 / 200 - 2 * (b / a + e))) ≤ 1 / 400 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hfi : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable (ccEven a c h m col) volume x y :=
    fun x y _ hxy => ii_of_bound_on (measurable_ccEven col) hxy (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccEven_nonneg col ω)]; exact ccEven_le_one hch hh col ω)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (1 / 200) le_rfl (by norm_num))
    (hfi (1 / 200) 1 (by norm_num) (by norm_num))]
  have h0u : ∫ ω in (0:ℝ)..(1 / 200), ccEven a c h m col ω ≤ 1 / 200 := by
    have : ∫ ω in (0:ℝ)..(1 / 200), ccEven a c h m col ω ≤ ∫ ω in (0:ℝ)..(1 / 200), (1:ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hfi 0 _ le_rfl (by norm_num))
        intervalIntegrable_const (fun ω _ => ccEven_le_one hch hh col ω)
    simpa using this
  linarith

end AxayCO
