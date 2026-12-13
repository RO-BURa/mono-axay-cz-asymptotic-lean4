/-
  AxayCZ.SODecompC — the exact decomposition (A) on the concrete continuum object
  (odd `c = 2h + 1`, gcd(a, c) = 1), and the two pointwise facts used by the pair ledger:
    * `decompA_conc`  : pointwise, the total-cost integrand `ccG·RRall + (1 − ccG)·BBall`
                        dominates T₀ + T₁ (resp. T₂ for ω > 1) + T₃ written with the class-c
                        functions and the pair cross terms;
    * `P_conc_eq`     : the linear part `RRall − BBall` is `(2 Q_c − ω) + Σ 2 (Q_j + Q_{c−j} − ω)`,
                        and each pair term is exactly `Q_k − β_j` (L1 with Q₋ kept);
    * `ccG_ge_mu`, `ccG_ge_pair` : for ω ≤ 1 the z-colour average dominates `(1/c)·μ_i`
                        and `(1/c)(μ_j + μ_{c−j})`.
-/
import AxayCZ.PairLedger
import AxayCZ.SOBasic

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the linear part of the pair sums is the sum of the class linear parts -/
theorem P_conc_eq (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    RRall a c M col ω - BBall a c M col ω
      = (2 * Q (rC a c c M col) ω - ω)
        + ∑ j ∈ Finset.Ico 1 (h + 1),
            2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
  have hc : 1 ≤ c := by omega
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  rw [RRall_pairs hch M col ω, BBall_pairs hch M col ω]
  have e0 := RR_sub_BB (hrc c hc le_rfl) ω
  have e1 : ∀ j ∈ Finset.Ico 1 (h + 1),
      2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
        - 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
      = 2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    have := RRx_sub_BBx (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) ω
    linarith
  have := Finset.sum_congr rfl e1
  rw [Finset.sum_sub_distrib] at this
  linarith

/-- **L1 with Q₋ kept**: the pair term is exactly `Q_k − β_j` (`β_j = ω − Q_j`) -/
lemma pair_term_eq (Qj Qk ω : ℝ) : Qj + Qk - ω = Qk - (ω - Qj) := by ring

/-- **decomposition (A), pointwise, on the concrete object** -/
theorem decompA_conc (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) :
    let M := c * m
    let RS := RR (rC a c c M col) ω
    let BS := BB (rC a c c M col) ω
    let RP := ∑ j ∈ Finset.Ico 1 (h + 1), 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
    let BP := ∑ j ∈ Finset.Ico 1 (h + 1), 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
    let χ := ccG a c m col ω
    min RS BS
      + (if ω ≤ 1 then min (max (RS - BS) 0) BP else min (max (BS - RS) 0) RP)
      + (if ω ≤ 1 then χ * max ((RS + RP) - (BS + BP)) 0 + (1 - χ) * max ((BS + BP) - (RS + RP)) 0
          else 0)
      ≤ χ * RRall a c M col ω + (1 - χ) * BBall a c M col ω := by
  intro M RS BS RP BP χ
  have hc : 1 ≤ c := by omega
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hRP : 0 ≤ RP := Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact mul_nonneg (by norm_num) (RRx_nonneg (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) hω))
  have hBP : 0 ≤ BP := Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact mul_nonneg (by norm_num) (RRx_nonneg (hrc j (by omega) (by omega)).compl
      (hrc (c - j) (by omega) (by omega)).compl hω))
  have eR : RRall a c M col ω = RS + RP := RRall_pairs hch M col ω
  have eB : BBall a c M col ω = BS + BP := BBall_pairs hch M col ω
  have hχ0 : 0 ≤ χ := (col_ccG a c m col).nonneg ω
  have hχ1 : χ ≤ 1 := (col_ccG a c m col).le_one ω
  rw [eR, eB]
  split_ifs with hω1
  · have := AxaySO.decompA_point (RS := RS) (BS := BS) hχ0 hχ1 hRP hBP
    linarith
  · have h1 := AxaySO.decompA_point' (RS := RS) (BS := BS) hRP hBP
    have h2 : min (RS + RP) (BS + BP) ≤ χ * (RS + RP) + (1 - χ) * (BS + BP) := by
      rcases le_total (RS + RP) (BS + BP) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    linarith

/-- **the z-colour average dominates one class colour** (ω ≤ 1) -/
theorem ccG_ge_mu (hco : Nat.Coprime a c) (hc : 1 ≤ c) (ha : 1 ≤ a) (hm : 1 ≤ m)
    (col : ℕ → Bool) {ω : ℝ} (hω1 : ω ≤ 1) {i : ℕ} (hi : i ∈ Finset.Icc 1 c) :
    (1 / (c:ℝ)) * muC a c i (c * m) col ((a:ℝ) / c * ω) ≤ ccG a c m col ω := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  rw [ccG_split hco hc ha hm col hω1, one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hc0.le
  exact Finset.single_le_sum (f := fun i => muC a c i (c * m) col ((a:ℝ) / c * ω))
    (fun k _ => (col_muC a c k (c * m) col).nonneg _) hi

/-- **the z-colour average dominates a pair's colours** (ω ≤ 1, odd c) -/
theorem ccG_ge_pair (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (ha : 1 ≤ a) (hm : 1 ≤ m)
    (col : ℕ → Bool) {ω : ℝ} (hω1 : ω ≤ 1) {j : ℕ} (hj : j ∈ Finset.Ico 1 (h + 1)) :
    (1 / (c:ℝ)) * (muC a c j (c * m) col ((a:ℝ) / c * ω)
        + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) ≤ ccG a c m col ω := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  simp only [Finset.mem_Ico] at hj
  rw [ccG_split hco hc ha hm col hω1, one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hc0.le
  have hsub : ({j, c - j} : Finset ℕ) ⊆ Finset.Icc 1 c := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]; omega
  have hne : j ≠ c - j := by omega
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i => muC a c i (c * m) col ((a:ℝ) / c * ω))
    (fun k _ _ => (col_muC a c k (c * m) col).nonneg _)
  rw [Finset.sum_pair hne] at this
  exact this

end AxayCO
