/-
  AxayCZ.CleanLedgerE — the even-`c` form of `AxayCZ.CleanLedger`.

  For `c = 2h` the two self classes `c, h` enter the coupled ledger through
  `S(ω) = (RR r_c ω + RR r_h ω)/2` with coefficient `2·ccEven(ω)`,
  `ccEven(ω) = (1/c)·(μ_c + μ_h + Σ_{j<h} (μ_j + μ_{c−j}))(Λω)` (the mean coupled colour).
  * `RR2_ge_tent`       : the tent bound for `S` from the blue mass of the mean density;
  * `even_ledger_ge_cc` : `∫₀¹ 2·ccEven·S ≤ ledger`;
  * `even_cc_mass`      : a red-first mean self class gives `∫ᵤ¹ ccEven ≤ (1 − p) + ledger/(2κ)`;
  * `even_cc_total`     : with `b ≥ 12/25`, `b/a + e ≤ 1/2000`, ledger `≤ 1/10⁵`: `∫₀¹ ccEven ≤ 3/50`.
  Prepared with an AI Assistant.
-/
import AxayCZ.EvenH1
import AxayCZ.CleanBracket

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- tent bound for the mean of two RR's -/
lemma RR2_ge_tent {r0 r1 : ℝ → ℝ} (h0 : Col r0) (h1 : Col r1) {b e ω : ℝ}
    (hdef : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b → (y - x) - (Q (avg r0 r1) y - Q (avg r0 r1) x) ≤ e)
    (hω0 : 0 ≤ ω) (hω2 : ω ≤ 2 * b) :
    min ω (2 * b - ω) - 2 * e ≤ (RR r0 ω + RR r1 ω) / 2 := by
  have hQ : ∀ x, Q (avg r0 r1) x = (Q r0 x + Q r1 x) / 2 := fun x => Q_avg h0 h1 x
  simp only [hQ] at hdef
  by_cases hωb : ω ≤ b
  · have a0 := RR_ge h0 hω0
    have a1 := RR_ge h1 hω0
    have d := hdef 0 ω le_rfl hω0 hωb
    have q0 : Q r0 0 = 0 := by unfold Q; simp
    have q1 : Q r1 0 = 0 := by unfold Q; simp
    rw [q0, q1] at d
    have : min ω (2 * b - ω) ≤ ω := min_le_left _ _
    linarith
  · push_neg at hωb
    have a0 := RR_ge_window h0 hωb.le hω2
    have a1 := RR_ge_window h1 hωb.le hω2
    have d := hdef (ω - b) b (by linarith) (by linarith) le_rfl
    have : min ω (2 * b - ω) ≤ 2 * b - ω := min_le_right _ _
    linarith

/-- the mean coupled colour, even `c` -/
def ccEven (a c h m : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ :=
  (1 / (c:ℝ)) * (muC a c c (c * m) col ((a:ℝ) / c * ω) + muC a c h (c * m) col ((a:ℝ) / c * ω)
    + ∑ j ∈ Finset.Ico 1 h,
        (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)))

lemma ccEven_nonneg (col : ℕ → Bool) (ω : ℝ) : 0 ≤ ccEven a c h m col ω := by
  unfold ccEven
  have := (col_muC a c c (c * m) col).nonneg ((a:ℝ) / c * ω)
  have := (col_muC a c h (c * m) col).nonneg ((a:ℝ) / c * ω)
  have hs : 0 ≤ ∑ j ∈ Finset.Ico 1 h,
      (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) :=
    Finset.sum_nonneg (fun j _ => add_nonneg ((col_muC a c j (c * m) col).nonneg _)
      ((col_muC a c (c - j) (c * m) col).nonneg _))
  have hc : (0:ℝ) ≤ 1 / (c:ℝ) := by positivity
  positivity

lemma ccEven_le_one (hch : c = 2 * h) (hh : 1 ≤ h) (col : ℕ → Bool) (ω : ℝ) :
    ccEven a c h m col ω ≤ 1 := by
  unfold ccEven
  have hc : (c:ℝ) = 2 * h := by rw [hch]; push_cast; ring
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hc0 : (0:ℝ) < c := by rw [hc]; linarith
  have h1 := (col_muC a c c (c * m) col).le_one ((a:ℝ) / c * ω)
  have h2 := (col_muC a c h (c * m) col).le_one ((a:ℝ) / c * ω)
  have hs : ∑ j ∈ Finset.Ico 1 h,
      (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω))
      ≤ ∑ _j ∈ Finset.Ico 1 h, (2:ℝ) :=
    Finset.sum_le_sum (fun j _ => by
      have := (col_muC a c j (c * m) col).le_one ((a:ℝ) / c * ω)
      have := (col_muC a c (c - j) (c * m) col).le_one ((a:ℝ) / c * ω)
      linarith)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hs
  have hcast : ((h - 1 : ℕ) : ℝ) = (h:ℝ) - 1 := by rw [Nat.cast_sub hh]; simp
  rw [hcast] at hs
  rw [div_mul_eq_mul_div, one_mul, div_le_one hc0]
  linarith

lemma measurable_ccEven (col : ℕ → Bool) : Measurable (ccEven a c h m col) := by
  unfold ccEven
  have hm : ∀ i, Measurable (fun ω : ℝ => muC a c i (c * m) col ((a:ℝ) / c * ω)) := fun i =>
    (col_muC a c i (c * m) col).meas.comp (measurable_const_mul _)
  have hs : Measurable (fun ω : ℝ => ∑ j ∈ Finset.Ico 1 h,
      (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω))) :=
    Finset.measurable_sum (Finset.Ico 1 h) (fun j _ => (hm j).add (hm (c - j)))
  exact measurable_const.mul (((hm c).add (hm h)).add hs)

/-- **the even ledger dominates the coupled self cost** -/
theorem even_ledger_ge_cc (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) :
    ∫ ω in (0:ℝ)..1, 2 * ccEven a c h m col ω
        * ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2)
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
  set S : ℝ → ℝ := fun ω => (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) / 2 with hS
  have hpt : ∀ ω ∈ Icc (0:ℝ) 1, 2 * ccEven a c h m col ω * S ω ≤ F ω := by
    intro ω hω
    have hω1 : ω ≤ 1 := hω.2
    have hω0 : 0 ≤ ω := hω.1
    have R0 := RR_nonneg hcc hω0
    have R1 := RR_nonneg hhh hω0
    have B0 := BB_nonneg hcc hω0
    have B1 := BB_nonneg hhh hω0
    have hS0 : 0 ≤ S ω := by simp only [hS]; linarith
    have hKp : avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω) * S ω ≤ K ω := by
      simp only [hK]
      unfold AxayCK.costK
      simp only [hω1, ite_true]
      have := (Col.avg (hμ c) (hμ h)).le_one (Λ * ω)
      have : 0 ≤ (1 - avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω))
          * BB2 (rC a c c (c * m) col) (rC a c h (c * m) col) ω :=
        mul_nonneg (by linarith) (by unfold BB2; linarith)
      have eR : RR2 (rC a c c (c * m) col) (rC a c h (c * m) col) ω = S ω := by
        simp only [hS]; rfl
      rw [eR]; linarith
    have hP : ∀ j ∈ Finset.Ico 1 h,
        (1 / (c:ℝ)) * ((muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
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
      have e2S : 2 * S ω = RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω := by
        simp only [hS]; ring
      rw [e2S]
      have core : (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
            * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
          ≤ (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
            * (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω
              + 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
          + (2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
            * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω
              + 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
        have e1 : 0 ≤ (muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω))
            * (2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by positivity
        have e2 : 0 ≤ (2 - muC a c j (c * m) col (Λ * ω) - muC a c (c - j) (c * m) col (Λ * ω))
            * (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω
              + 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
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
    have ecc : 2 * ccEven a c h m col ω * S ω
        = 2 / (h:ℝ) * (avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω) * S ω)
        + 1 / (c:ℝ) * ∑ j ∈ Finset.Ico 1 h,
          ((muC a c j (c * m) col (Λ * ω) + muC a c (c - j) (c * m) col (Λ * ω)) * (2 * S ω)) := by
      unfold ccEven avg; rw [eΛ, ← Finset.sum_mul, hchr]; field_simp
    rw [ecc]; simp only [hF]; linarith
  have hmS : Measurable S := by
    simp only [hS]; exact ((measurable_RR hcc).add (measurable_RR hhh)).div_const 2
  have hii : IntervalIntegrable (fun ω => 2 * ccEven a c h m col ω * S ω) volume 0 1 := by
    apply ii_of_bound_on ((measurable_const.mul (measurable_ccEven col)).mul hmS) zero_le_one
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
  have s1 : ∫ ω in (0:ℝ)..1, 2 * ccEven a c h m col ω * S ω ≤ ∫ ω in (0:ℝ)..1, F ω :=
    intervalIntegral.integral_mono_on zero_le_one hii (iF 0 1 le_rfl zero_le_one) hpt
  have s2 : ∫ ω in (0:ℝ)..1, F ω ≤ ∫ ω in (0:ℝ)..Λ, F ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF 0 1 le_rfl zero_le_one)
      (iF 1 Λ zero_le_one hΛ1)]
    have : 0 ≤ ∫ ω in (1:ℝ)..Λ, F ω :=
      intervalIntegral.integral_nonneg hΛ1 (fun ω hω => hFnn ω (by linarith [hω.1]))
    linarith
  linarith

end AxayCO
