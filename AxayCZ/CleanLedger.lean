/-
  AxayCZ.CleanLedger — the coupled mass of the odd-`c` ledger is small near the red-first
  self class.

  On the coupled sums `ω ≤ 1` the RR coefficient of the self class `c` in the ledger is
  `ccOdd(ω) = (1/c)·Σ_{i=1}^{c} μ_i(Λω)` (`costK` gives `μ_c`, the pair `{j, c − j}` gives
  `μ_j + μ_{c−j}`).  Hence
  * `odd_ledger_ge_cc` : `∫₀¹ ccOdd · RR(r_c) ≤ ledger`;
  * `odd_cc_mass`      : if `q_c` is red-first on `[0, Y]` with threshold `b` and error `e`, then for
                         `0 ≤ u ≤ p ≤ 1`, `p ≤ 2b` and `κ = min u (2b − p) − 2(b/a + e) > 0`
                         `∫ᵤ¹ ccOdd ≤ (1 − p) + ledger/κ`.
  Prepared with an AI Assistant.
-/
import AxayCZ.OddH1
import AxayCZ.CleanBracket

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the coupled RR coefficient of the self class (odd `c`) -/
def ccOdd (a c h m : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ :=
  (1 / (c:ℝ)) * (muC a c c (c * m) col ((a:ℝ) / c * ω)
    + ∑ j ∈ Finset.Ico 1 (h + 1),
        (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)))

lemma ccOdd_nonneg (col : ℕ → Bool) (ω : ℝ) : 0 ≤ ccOdd a c h m col ω := by
  unfold ccOdd
  have := (col_muC a c c (c * m) col).nonneg ((a:ℝ) / c * ω)
  have hs : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1),
      (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) :=
    Finset.sum_nonneg (fun j _ => add_nonneg ((col_muC a c j (c * m) col).nonneg _)
      ((col_muC a c (c - j) (c * m) col).nonneg _))
  have hc : (0:ℝ) ≤ 1 / (c:ℝ) := by positivity
  positivity

lemma ccOdd_le_one (hch : c = 2 * h + 1) (col : ℕ → Bool) (ω : ℝ) : ccOdd a c h m col ω ≤ 1 := by
  unfold ccOdd
  have hc : (c:ℝ) = 2 * h + 1 := by rw [hch]; push_cast; ring
  have hc0 : (0:ℝ) < c := by rw [hc]; positivity
  have h1 := (col_muC a c c (c * m) col).le_one ((a:ℝ) / c * ω)
  have hs : ∑ j ∈ Finset.Ico 1 (h + 1),
      (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω))
      ≤ ∑ _j ∈ Finset.Ico 1 (h + 1), (2:ℝ) :=
    Finset.sum_le_sum (fun j _ => by
      have := (col_muC a c j (c * m) col).le_one ((a:ℝ) / c * ω)
      have := (col_muC a c (c - j) (c * m) col).le_one ((a:ℝ) / c * ω)
      linarith)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hs
  simp only [Nat.add_sub_cancel] at hs
  rw [div_mul_eq_mul_div, one_mul, div_le_one hc0]
  linarith

lemma measurable_ccOdd (col : ℕ → Bool) : Measurable (ccOdd a c h m col) := by
  unfold ccOdd
  have hm : ∀ i, Measurable (fun ω : ℝ => muC a c i (c * m) col ((a:ℝ) / c * ω)) := fun i =>
    (col_muC a c i (c * m) col).meas.comp (measurable_const_mul _)
  have hs : Measurable (fun ω : ℝ => ∑ j ∈ Finset.Ico 1 (h + 1),
      (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω))) :=
    Finset.measurable_sum (Finset.Ico 1 (h + 1)) (fun j _ => (hm j).add (hm (c - j)))
  exact measurable_const.mul ((hm c).add hs)

/-- **the ledger dominates the coupled self cost** -/
theorem odd_ledger_ge_cc (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) :
    ∫ ω in (0:ℝ)..1, ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω
      ≤ (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛ1 : (1:ℝ) ≤ Λ := by
    rw [hΛ, le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hX0 : (0:ℝ) ≤ Λ := by linarith
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  set F : ℝ → ℝ := fun ω => (1 / (c:ℝ)) * AxayCK.costK Λ (avg (muC a c c (c * m) col)
      (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω
    + ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
        (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    with hF
  have iK : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable (AxayCK.costK Λ (avg (muC a c c (c * m) col)
      (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col))
      volume x y := fun x y hx hxy =>
    AxayCK.ii_cost2K (Col.avg (hμ c) (hμ c)) hν hcc hcc hx hxy
  have iP : ∀ x y, 0 ≤ x → x ≤ y → ∀ j ∈ Finset.Ico 1 (h + 1), IntervalIntegrable (costP Λ c
      (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
      (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) volume x y := by
    intro x y hx hxy j hj; simp only [Finset.mem_Ico] at hj
    have hjk := ii_costP (Λ := Λ) hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) (le_trans hx hxy)
    exact hjk.mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (le_trans hx hxy)]
      exact Set.Icc_subset_Icc hx le_rfl)
  have iF : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable F volume x y := by
    intro x y hx hxy
    have h1 := (iK x y hx hxy).const_mul (1 / (c:ℝ))
    have h2 : IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c
        (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
        (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) volume x y := by
      have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (iP x y hx hxy)
      simpa [Finset.sum_fn] using this
    exact h1.add h2
  have hFnn : ∀ ω, 0 ≤ ω → 0 ≤ F ω := by
    intro ω hω
    have k := AxayCK.cost2_nonnegK (Λ := Λ) (Col.avg (hμ c) (hμ c)) hν hcc hcc hω
    have p : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j (c * m) col)
        (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
        (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
      apply Finset.sum_nonneg; intro j hj; simp only [Finset.mem_Ico] at hj
      exact costP_nonneg hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω
    simp only [hF]; exact add_nonneg (mul_nonneg (by positivity) k) p
  have hLed : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) = ∫ ω in (0:ℝ)..Λ, F ω := by
    unfold AxayCK.JK LP
    have erd : rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) = rC a c c (c * m) col := rfl
    rw [erd, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum (iP 0 Λ le_rfl hX0),
      ← intervalIntegral.integral_add ((iK 0 Λ le_rfl hX0).const_mul _)
        (by
          have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (iP 0 Λ le_rfl hX0)
          simpa [Finset.sum_fn] using this)]
  rw [hLed]
  -- pointwise on the coupled sums
  have hpt : ∀ ω ∈ Icc (0:ℝ) 1, ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω ≤ F ω := by
    intro ω hω
    have hω1 : ω ≤ 1 := hω.2
    have hω0 : 0 ≤ ω := hω.1
    have R0 := RR_nonneg hcc hω0
    have B0 := BB_nonneg hcc hω0
    set R := RR (rC a c c (c * m) col) ω
    have hK : muC a c c (c * m) col (Λ * ω) * R ≤ AxayCK.costK Λ (avg (muC a c c (c * m) col)
        (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω := by
      unfold AxayCK.costK
      simp only [avg_self, RR2_self, BB2_self, hω1, ite_true]
      have := (hμ c).le_one (Λ * ω)
      have : 0 ≤ (1 - muC a c c (c * m) col (Λ * ω)) * BB (rC a c c (c * m) col) ω :=
        mul_nonneg (by linarith) B0
      linarith
    have hP : ∀ j ∈ Finset.Ico 1 (h + 1),
        (1 / (c:ℝ)) * ((muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω)) * R)
          ≤ costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
            (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have hj' := hrc j (by omega) (by omega)
      have hk' := hrc (c - j) (by omega) (by omega)
      unfold costP
      simp only [hω1, ite_true]
      have r2 := RRx_nonneg hj' hk' hω0
      have b2 := RRx_nonneg hj'.compl hk'.compl hω0
      have b2' : 0 ≤ BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := b2
      have m1 := (hμ j).nonneg (Λ * ω); have m2 := (hμ (c - j)).nonneg (Λ * ω)
      have m3 := (hμ j).le_one (Λ * ω); have m4 := (hμ (c - j)).le_one (Λ * ω)
      have hic : (0:ℝ) ≤ 1 / (c:ℝ) := by positivity
      apply mul_le_mul_of_nonneg_left _ hic
      have e1 : 0 ≤ (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
          * (2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by positivity
      have e2 : 0 ≤ (2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
          * (BB (rC a c c (c * m) col) ω + 2 * BBx (rC a c j (c * m) col)
            (rC a c (c - j) (c * m) col) ω) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hsum := Finset.sum_le_sum hP
    rw [← Finset.mul_sum] at hsum
    have hic : (0:ℝ) ≤ 1 / (c:ℝ) := by positivity
    have hKc := mul_le_mul_of_nonneg_left hK hic
    have eΛ : (a:ℝ) / c * ω = Λ * ω := by rw [hΛ]
    have ecc : ccOdd a c h m col ω * R = 1 / (c:ℝ) * (muC a c c (c * m) col (Λ * ω) * R)
        + 1 / (c:ℝ) * ∑ j ∈ Finset.Ico 1 (h + 1),
          ((muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω)) * R) := by
      unfold ccOdd; rw [eΛ, ← Finset.sum_mul]; ring
    rw [ecc]; simp only [hF]; linarith
  have hccRR : IntervalIntegrable (fun ω => ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω)
      volume 0 1 := by
    apply ii_of_bound_on ((measurable_ccOdd col).mul (measurable_RR hcc)) zero_le_one (C := 1)
    intro ω hω
    have h0 := ccOdd_nonneg (a := a) (c := c) (h := h) (m := m) col ω
    have h1 := ccOdd_le_one (a := a) (h := h) (m := m) hch col ω
    have r0 := RR_nonneg hcc hω.1
    have r1 := RR_le hcc hω.1
    rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg h0 r0)]
    nlinarith [hω.2]
  have s1 : ∫ ω in (0:ℝ)..1, ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω
      ≤ ∫ ω in (0:ℝ)..1, F ω :=
    intervalIntegral.integral_mono_on zero_le_one hccRR (iF 0 1 le_rfl zero_le_one) hpt
  have s2 : ∫ ω in (0:ℝ)..1, F ω ≤ ∫ ω in (0:ℝ)..Λ, F ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF 0 1 le_rfl zero_le_one)
      (iF 1 Λ zero_le_one hΛ1)]
    have : 0 ≤ ∫ ω in (1:ℝ)..Λ, F ω :=
      intervalIntegral.integral_nonneg hΛ1 (fun ω hω => hFnn ω (by linarith [hω.1]))
    linarith
  linarith

/-- **the coupled mass is small**: a red-first self class and a small ledger force
    `∫ᵤ¹ ccOdd ≤ (1 − p) + ledger/κ` -/
theorem odd_cc_mass (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e u p L : ℝ}
    (hRF : RedFirst (qC a c c (c * m) col) Y b e) (hu : 0 ≤ u) (hup : u ≤ p) (hp1 : p ≤ 1)
    (hp2 : p ≤ 2 * b)
    (hκ : 0 < min u (2 * b - p) - 2 * (b / a + e))
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L) :
    ∫ ω in u..1, ccOdd a c h m col ω
      ≤ (1 - p) + L / (min u (2 * b - p) - 2 * (b / a + e)) := by
  have hc : 1 ≤ c := by omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  have hq : Col (qC a c c (c * m) col) := col_qC hco hc le_rfl hca ha2 (c * m) col
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  set κ := min u (2 * b - p) - 2 * (b / a + e) with hκd
  have hdef : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b →
      (y - x) - (Q (rC a c c (c * m) col) y - Q (rC a c c (c * m) col) x) ≤ b / a + e :=
    fun x y hx hxy hy => AxayBath.rd_def_sub ha1 (col_muC a c c (c * m) col) hq hRF hx hxy hy
  have hLed := odd_ledger_ge_cc hco hch hca ha2 m col
  have hg : ∀ x ∈ Icc u p, κ ≤ RR (rC a c c (c * m) col) x := by
    intro x hx
    have t := AxayBath.RR_ge_tent hrc hdef (le_trans hu hx.1) (le_trans hx.2 hp2)
    have : min u (2 * b - p) ≤ min x (2 * b - x) :=
      min_le_min hx.1 (by linarith [hx.2])
    rw [hκd]; linarith
  have hfi : IntervalIntegrable (ccOdd a c h m col) volume u 1 :=
    ii_of_bound_on (measurable_ccOdd col) (le_trans hup hp1) (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccOdd_nonneg col ω)]; exact ccOdd_le_one hch col ω)
  have hfgi01 : IntervalIntegrable (fun ω => ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω)
      volume 0 1 :=
    ii_of_bound_on ((measurable_ccOdd col).mul (measurable_RR hrc)) zero_le_one (C := 1)
      (fun ω hω => by
        have h0 := ccOdd_nonneg (a := a) (c := c) (h := h) (m := m) col ω
        have h1 := ccOdd_le_one (a := a) (h := h) (m := m) hch col ω
        have r0 := RR_nonneg hrc hω.1
        have r1 := RR_le hrc hω.1
        rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg h0 r0)]
        nlinarith [hω.2])
  have hsub : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable
      (fun ω => ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω) volume x y := by
    intro x y hx hxy hy
    exact hfgi01.mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  have hnn : ∀ ω, 0 ≤ ω → 0 ≤ ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω :=
    fun ω hω => mul_nonneg (ccOdd_nonneg col ω) (RR_nonneg hrc hω)
  have hpart : ∫ ω in u..p, ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω ≤ L := by
    have e := intervalIntegral.integral_add_adjacent_intervals (hsub 0 u le_rfl hu (by linarith))
      (hsub u 1 hu (by linarith) le_rfl)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hsub u p hu hup hp1)
      (hsub p 1 (by linarith) hp1 le_rfl)
    have n1 : 0 ≤ ∫ ω in (0:ℝ)..u, ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω :=
      intervalIntegral.integral_nonneg hu (fun ω hω => hnn ω hω.1)
    have n2 : 0 ≤ ∫ ω in p..1, ccOdd a c h m col ω * RR (rC a c c (c * m) col) ω :=
      intervalIntegral.integral_nonneg hp1 (fun ω hω => hnn ω (by linarith [hω.1]))
    linarith
  exact AxayBath.int_le_of_weighted hup hp1 hκ (ccOdd_nonneg col) (ccOdd_le_one hch col) hfi
    (hsub u p hu hup hp1) hg hpart

end AxayCO
