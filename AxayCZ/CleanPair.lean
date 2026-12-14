/-
  AxayCZ.CleanPair — the cleaning bracket of section 36.2 for the J₊ classes (odd `c`).

  For a pair `(j, c − j)` the J₊ class is the one that is red on `[0, 3/4]` (up to `X₁`), the
  J₋ class the one whose red mass on `[0, 1]` is at most `X₂` (`CoarseQ`).  The bracket of the
  J₊ class carries the red mass of its partner, the J₋ class:
  * `pair_mass`        : the far red mass of `s` is paid by the blue z-colour, using the red front
      `[0, β]` of `r` and the cross term `RRx r s` of the free sums (`far_cross`).
  * `odd_ledger_ge_pair`: `∫₁^Λ (ν·2·RRx + (1 − ν)·2·BBx) ≤ ledger` for every pair.
  * `odd_plus_bracket_total`, `odd_plus_bracketB_total`: the J₊ bracket is at least `4/5 − x`
      in both branches.
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanBlueOdd
import AxayCZ.FarCross

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the coarse structure of a pair; the same proposition as `CoarseQ` of `AllCOddNear5`
    (restated here, since that file and `CleanNear` both name a lemma `near_numbers_cl`) -/
def CoarseQc (Λ B X₁ X₂ : ℝ) (rj rk : ℝ → ℝ) : Prop :=
  (1 / (96 * Λ) ≤ 2 * B / Λ - Q rk (2 * B / Λ) ∧ 3 / 4 - Q rj (3 / 4) ≤ X₁ ∧ Q rk 1 ≤ X₂)
    ∨ (1 / (96 * Λ) ≤ 2 * B / Λ - Q rj (2 * B / Λ) ∧ 3 / 4 - Q rk (3 / 4) ≤ X₁ ∧ Q rj 1 ≤ X₂)

/-- **the red mass of the partner is paid by the blue z-colour** -/
theorem pair_mass {r s ρ : ℝ → ℝ} (hr : Col r) (hs : Col s) (hρ : Col ρ) {Λ β κ X₂ E x : ℝ}
    (hΛ1 : 1 ≤ Λ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hκ : 0 < κ) (hκQ : κ ≤ Q r β)
    (hX2 : Q s 1 ≤ X₂) (hL : ∫ ω in (1:ℝ)..Λ, ρ ω * (2 * AxayCO.RRx r s ω) ≤ 2 * κ * E)
    (hx : 0 ≤ x) :
    Q s (Λ - x) ≤ X₂ + β + E + ∫ ω in (1:ℝ)..Λ, (1 - ρ ω) := by
  have hB : IntervalIntegrable (fun ω => ρ ω * AxayCO.RRx r s ω) volume 1 Λ := by
    apply ii_of_bound_on (hρ.meas.mul (AxayCO.measurable_RRx hr hs)) hΛ1 (C := Λ)
    intro ω hω
    have hω0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    have h0 := AxayCO.RRx_nonneg hr hs hω0
    have h1 := AxayCO.RRx_le hr hs hω0
    show |ρ ω * AxayCO.RRx r s ω| ≤ Λ
    rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) h0)]
    nlinarith [hρ.le_one ω, hρ.nonneg ω, hω.2]
  have hf := AxayBath.far_cross hr hs hρ (β := β) (u := 1) (v := Λ) hβ0 hβ1 hΛ1 hB
  have e1 : ∫ ω in (1:ℝ)..Λ, ρ ω * (∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ))
      = ∫ ω in (1:ℝ)..Λ, ρ ω * AxayCO.RRx r s ω := rfl
  rw [e1] at hf
  have e2 : ∫ ω in (1:ℝ)..Λ, ρ ω * (2 * AxayCO.RRx r s ω)
      = 2 * ∫ ω in (1:ℝ)..Λ, ρ ω * AxayCO.RRx r s ω := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext ω; ring
  rw [e2] at hL
  set S := ∫ ω in (1:ℝ)..Λ, (1 - ρ ω)
  set D := (Q s (Λ - β) - Q s 1) - S with hD
  have hDE : D ≤ E := by
    by_contra hcon
    push_neg at hcon
    have hDp : 0 < D := by
      have : 0 ≤ E := by
        by_contra hE; push_neg at hE
        have : ∫ ω in (1:ℝ)..Λ, ρ ω * AxayCO.RRx r s ω < 0 := by nlinarith
        have : 0 ≤ ∫ ω in (1:ℝ)..Λ, ρ ω * AxayCO.RRx r s ω :=
          intervalIntegral.integral_nonneg hΛ1 (fun ω hω =>
            mul_nonneg (hρ.nonneg ω) (AxayCO.RRx_nonneg hr hs (by linarith [hω.1])))
        linarith
      linarith
    have k1 : κ * D ≤ Q r β * D := mul_le_mul_of_nonneg_right hκQ hDp.le
    have k2 : κ * E < κ * D := mul_lt_mul_of_pos_left hcon hκ
    linarith
  have hmono : Q s (Λ - x) ≤ Q s Λ := Q_mono hs (by linarith)
  have hlip : Q s Λ - Q s (Λ - β) ≤ β := by
    have := Q_lip hs (show Λ - β ≤ Λ by linarith); linarith
  linarith

/-- a class that is red on `[0, 3/4]` up to `X₁` is red on `[0, β]` up to `X₁` -/
lemma front_of_coarse {r : ℝ → ℝ} (hr : Col r) {X₁ β : ℝ} (h : 3 / 4 - Q r (3 / 4) ≤ X₁)
    (hβ : β ≤ 3 / 4) : β - X₁ ≤ Q r β := by
  have := Q_lip hr hβ; linarith

/-- **every pair ledger is paid by the total ledger** (odd `c`) -/
theorem odd_ledger_ge_pair (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 (h + 1)) :
    ∫ ω in (1:ℝ)..((a:ℝ) / c), (ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
      + (1 - ccG a c m col ω)
        * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω))
      ≤ (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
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
  simp only [Finset.mem_Ico] at hj
  have hjj := hrc j (by omega) (by omega)
  have hkk := hrc (c - j) (by omega) (by omega)
  -- the total ledger dominates one pair ledger
  have hJK : 0 ≤ AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
      (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col) := by
    unfold AxayCK.JK
    exact intervalIntegral.integral_nonneg hX0 (fun ω hω =>
      AxayCK.cost2_nonnegK (Col.avg (hμ c) (hμ c)) hν hcc hcc hω.1)
  have hLPnn : ∀ i ∈ Finset.Ico 1 (h + 1), 0 ≤ LP Λ c (muC a c i (c * m) col)
      (muC a c (c - i) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c i (c * m) col) (rC a c (c - i) (c * m) col) := by
    intro i hi; simp only [Finset.mem_Ico] at hi
    unfold LP
    exact intervalIntegral.integral_nonneg hX0 (fun ω hω =>
      costP_nonneg hc1 (hμ i) (hμ (c - i)) hν hcc (hrc i (by omega) (by omega))
        (hrc (c - i) (by omega) (by omega)) hω.1)
  have hsingle := Finset.single_le_sum (f := fun i => LP Λ c (muC a c i (c * m) col)
      (muC a c (c - i) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c i (c * m) col) (rC a c (c - i) (c * m) col)) hLPnn
      (Finset.mem_Ico.mpr ⟨hj.1, hj.2⟩)
  have hcpos : 0 ≤ (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col)
      (qC a c c (c * m) col) (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col) :=
    mul_nonneg (by positivity) hJK
  -- the pair ledger dominates its free part
  have iP := ii_costP (Λ := Λ) hc1 (hμ j) (hμ (c - j)) hν hcc hjj hkk hX0
  have iP1 : IntervalIntegrable (costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
      (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
      volume 1 Λ := iP.mono_set (by
        rw [Set.uIcc_of_le hΛ1, Set.uIcc_of_le hX0]; exact Icc_subset_Icc zero_le_one le_rfl)
  have iP0 : IntervalIntegrable (costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
      (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
      volume 0 1 := iP.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hX0]; exact Icc_subset_Icc le_rfl hΛ1)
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
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω)
      ≤ costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
          (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
    intro ω hω
    have hne : ¬ ω ≤ 1 := not_le.mpr hω.1
    have hω0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    unfold costP
    simp only [hne, ite_false]
    have R0 := RR_nonneg hcc hω0
    have B0 := BB_nonneg hcc hω0
    have := hν.nonneg ω; have := hν.le_one ω
    have e : AxayCO.BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
        = AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω := rfl
    rw [e]
    have t1 : 0 ≤ ccG a c m col ω * (2 / (c:ℝ) * RR (rC a c c (c * m) col) ω) :=
      mul_nonneg (hν.nonneg ω) (mul_nonneg (by positivity) R0)
    have t2 : 0 ≤ (1 - ccG a c m col ω) * (2 / (c:ℝ) * BB (rC a c c (c * m) col) ω) :=
      mul_nonneg (by linarith) (mul_nonneg (by positivity) B0)
    nlinarith
  have s1 := intervalIntegral.integral_mono_on_of_le_Ioo hΛ1 iG iP1 hpt
  have s2 : ∫ ω in (1:ℝ)..Λ, costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
      (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
      ≤ LP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
          (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
    unfold LP
    rw [← intervalIntegral.integral_add_adjacent_intervals iP0 iP1]
    have : 0 ≤ ∫ ω in (0:ℝ)..1, costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
        (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col)
        (rC a c (c - j) (c * m) col) ω :=
      intervalIntegral.integral_nonneg zero_le_one (fun ω hω =>
        costP_nonneg hc1 (hμ j) (hμ (c - j)) hν hcc hjj hkk hω.1)
    linarith
  linarith

lemma ii_rhoRRx {r s ρ : ℝ → ℝ} (hr : Col r) (hs : Col s) (hρ : Col ρ) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    IntervalIntegrable (fun ω => ρ ω * (2 * AxayCO.RRx r s ω)) volume 1 Λ := by
  apply ii_of_bound_on (hρ.meas.mul (measurable_const.mul (AxayCO.measurable_RRx hr hs))) hΛ1
    (C := 2 * Λ)
  intro ω hω
  have hω0 : (0:ℝ) ≤ ω := by linarith [hω.1]
  have h0 := AxayCO.RRx_nonneg hr hs hω0
  have h1 := AxayCO.RRx_le hr hs hω0
  show |ρ ω * (2 * AxayCO.RRx r s ω)| ≤ 2 * Λ
  rw [abs_of_nonneg (mul_nonneg (hρ.nonneg ω) (by linarith))]
  nlinarith [hρ.le_one ω, hρ.nonneg ω, hω.2]

/-- the red and the blue part of one pair ledger, each paid by the total ledger -/
theorem odd_pair_parts (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 (h + 1)) {L : ℝ}
    (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L) :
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
  have hp := odd_ledger_ge_pair hco hch hca ha2 m col hj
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

/-- **the J₊ bracket is positive** (odd `c`, red-first branch) -/
theorem odd_plus_bracket_total (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L x B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (qC a c c (c * m) col) Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000) (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
        - Q (rC a c (c - j) (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω))
    ∨ (3 / 4 - Q (rC a c (c - j) (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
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
  obtain ⟨hR, -⟩ := odd_pair_parts hco hch hca ha2 m col hj hL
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

/-- **the J₊ bracket is positive** (odd `c`, blue-first branch) -/
theorem odd_plus_bracketB_total (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L x B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000) (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂
      (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
      (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
        (fun x => 1 - qC a c (c - j) (c * m) col x)))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (fun y => 1 - rC a c j (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
        - Q (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω)
    ∨ (3 / 4 - Q (fun y => 1 - rC a c (c - j) (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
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
  rw [← compl_rC, ← compl_rC] at hCQ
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
  obtain ⟨-, hR⟩ := odd_pair_parts hco hch hca ha2 m col hj hL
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

lemma near_setup (hch : c = 2 * h + 1) (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) {ζ b X₁ X₂ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48) :
    c ≤ a ∧ 2 ≤ a ∧ b / a + 2 * (2 * c) / ((a:ℝ) / c) ≤ 1 / 2000
      ∧ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2) ≤ 1 / 100000
      ∧ X₁ ≤ 1 / 128 ∧ X₂ ≤ 1 / 48 := by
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
  have hh : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hX1' : X₁ ≤ 1 / 128 := by
    have : 1 / (128 * (h:ℝ)) ≤ 1 / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hX2' : X₂ ≤ 1 / 48 := by
    rcases le_or_gt X₂ 0 with hneg | hpos
    · linarith
    · nlinarith
  exact ⟨hca, ha2, n1, n3, hX1', hX2'⟩

/-- **the J₊ bracket is positive** under the hypotheses of `odd_near_full`, red-first branch -/
theorem odd_plus_bracket_near (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x B X₁ X₂ : ℝ} {j : ℕ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
        - Q (rC a c (c - j) (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω))
    ∨ (3 / 4 - Q (rC a c (c - j) (c * m) col) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
        - Q (rC a c j (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω)) := by
  obtain ⟨hca, ha2, n1, n3, hX1', hX2'⟩ := near_setup hch hc3 ha34 hζ0 hζ hb53 hX1 hX2
  exact odd_plus_bracket_total hco hch hca ha2 m col hRF (by linarith) n1 hN n3 hj hCQ hX1' hX2'
    hx0 hx1

/-- **the J₊ bracket is positive** under the hypotheses of `odd_near_full`, blue-first branch -/
theorem odd_plus_bracketB_near (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b x B X₁ X₂ : ℝ} {j : ℕ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
      (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂
      (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
      (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
        (fun x => 1 - qC a c (c - j) (c * m) col x)))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 - Q (fun y => 1 - rC a c j (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
        - Q (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω)
    ∨ (3 / 4 - Q (fun y => 1 - rC a c (c - j) (c * m) col y) (3 / 4) ≤ X₁
      ∧ 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
        - Q (fun y => 1 - rC a c j (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω) := by
  obtain ⟨hca, ha2, n1, n3, hX1', hX2'⟩ := near_setup hch hc3 ha34 hζ0 hζ hb53 hX1 hX2
  exact odd_plus_bracketB_total hco hch hca ha2 m col hRF (by linarith) n1 hN n3 hj hCQ hX1' hX2'
    hx0 hx1

end AxayCO
