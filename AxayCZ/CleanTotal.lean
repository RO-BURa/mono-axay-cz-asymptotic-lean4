/-
  AxayCZ.CleanTotal — a numerical form of `odd_cc_mass`.

  `odd_cc_total`: if the self class is red-first with threshold `b ≥ 12/25`, the blue error
  satisfies `b/a + e ≤ 1/2000` and the ledger is at most `1/10⁵`, then the whole coupled mass
  `∫₀¹ ccOdd` is at most `3/50` (take `u = 1/200`, `p = 191/200`).
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanLedger

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

theorem odd_cc_total (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L : ℝ}
    (hRF : RedFirst (qC a c c (c * m) col) Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000)
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L)
    (hL5 : L ≤ 1 / 100000) :
    ∫ ω in (0:ℝ)..1, ccOdd a c h m col ω ≤ 3 / 50 := by
  have hc : 1 ≤ c := by omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hmin : min (1 / 200 : ℝ) (2 * b - 191 / 200) = 1 / 200 :=
    min_eq_left (by linarith)
  have hκ : 0 < min (1 / 200 : ℝ) (2 * b - 191 / 200) - 2 * (b / a + e) := by
    rw [hmin]; linarith
  have hm := odd_cc_mass hco hch hca ha2 m col hRF (u := 1 / 200) (p := 191 / 200) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) hκ hL
  rw [hmin] at hm
  -- the ledger is nonnegative
  have hLed := odd_ledger_ge_cc hco hch hca ha2 m col
  have hint0 : 0 ≤ ∫ ω in (0:ℝ)..1, ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω :=
    intervalIntegral.integral_nonneg zero_le_one (fun ω hω =>
      mul_nonneg (ccOdd_nonneg col ω) (RR_nonneg hrc hω.1))
  have hL0 : 0 ≤ L := by linarith
  have hκ' : 1 / 250 ≤ 1 / 200 - 2 * (b / a + e) := by linarith
  have hdiv : L / (1 / 200 - 2 * (b / a + e)) ≤ 1 / 400 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hfi : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable (ccOdd a c h m col) volume x y :=
    fun x y _ hxy => ii_of_bound_on (measurable_ccOdd col) hxy (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccOdd_nonneg col ω)]; exact ccOdd_le_one hch col ω)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (1 / 200) le_rfl (by norm_num))
    (hfi (1 / 200) 1 (by norm_num) (by norm_num))]
  have h0u : ∫ ω in (0:ℝ)..(1 / 200), ccOdd a c h m col ω ≤ 1 / 200 := by
    have : ∫ ω in (0:ℝ)..(1 / 200), ccOdd a c h m col ω ≤ ∫ ω in (0:ℝ)..(1 / 200), (1:ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hfi 0 _ le_rfl (by norm_num))
        intervalIntegrable_const (fun ω _ => ccOdd_le_one hch col ω)
    simpa using this
  linarith

end AxayCO
