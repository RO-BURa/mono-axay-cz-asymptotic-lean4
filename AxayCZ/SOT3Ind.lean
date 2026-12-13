/-
  AxayCZ.SOT3Ind — the T₃ split of `SOT3Split` with the self-class shares used only on chosen
  ranges (red share on ω ≤ u, blue share on ω ≥ v); elsewhere the self share is dropped (it is
  nonnegative). This is the form the self ledger reads: red on [0, γ/λ], blue on [2γ, 1].
-/
import AxayCZ.SOT3Split

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the allocation with switches -/
lemma alloc_ind {k m0 S n0 S' X P eR eB : ℝ} {pR pB : Prop} [Decidable pR] [Decidable pB]
    (hk : 0 < k) (hm0 : 0 ≤ m0) (hS : 0 ≤ S) (hn0 : 0 ≤ n0) (hS' : 0 ≤ S')
    (lo : P - eR ≤ X) (hi : X ≤ P + eB) (heR : 0 ≤ eR) (heB : 0 ≤ eB) :
    (if pR then (m0 / k) * (max P 0 - eR) else 0)
      + (if pB then (n0 / k) * (max (-P) 0 - eB) else 0)
      + ((S / k) * max X 0 + (S' / k) * max (-X) 0)
      ≤ ((m0 + S) / k) * max X 0 + ((n0 + S') / k) * max (-X) 0 := by
  have r1 := T3_alloc_red hk hm0 hS heR lo
  have r2 := T3_alloc_blue hk hn0 hS' heB hi
  have z1 : 0 ≤ (m0 / k) * max X 0 := mul_nonneg (div_nonneg hm0 hk.le) (le_max_right _ _)
  have z2 : 0 ≤ (n0 / k) * max (-X) 0 := mul_nonneg (div_nonneg hn0 hk.le) (le_max_right _ _)
  have e1 : ((m0 + S) / k) * max X 0 = (m0 / k) * max X 0 + (S / k) * max X 0 := by ring
  have e2 : ((n0 + S') / k) * max (-X) 0 = (n0 / k) * max (-X) 0 + (S' / k) * max (-X) 0 := by
    ring
  split_ifs <;> linarith

/-- **the T₃ split with the self shares switched on only where used** -/
theorem T3_split_ind (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (u v : ℝ) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i => muC a c i M col (Λ * ω)
    let X := RRall a c M col ω - BBall a c M col ω
    let Pc := 2 * Q (rC a c c M col) ω - ω
    let eR := 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    (if ω ≤ u then (μ c / c) * (max Pc 0 - eR) else 0)
      + (if v ≤ ω then ((1 - μ c) / c) * (max (-Pc) 0 - eB) else 0)
      + ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j + μ (c - j)) / c) * max X 0 + ((2 - μ j - μ (c - j)) / c) * max (-X) 0)
      ≤ ccG a c m col ω * max X 0 + (1 - ccG a c m col ω) * max (-X) 0 := by
  intro M Λ μ X Pc eR eB
  have hc : 1 ≤ c := by omega
  have ha : 1 ≤ a := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  -- the colour average
  have hχ : ccG a c m col ω = (μ c + ∑ j ∈ Finset.Ico 1 (h + 1), (μ j + μ (c - j))) / c := by
    rw [ccG_split hco hc ha hm col hω1, sum_Icc_pairs hch]
  have hS : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), (μ j + μ (c - j)) :=
    Finset.sum_nonneg (fun j _ => add_nonneg ((col_muC a c j M col).nonneg _)
      ((col_muC a c (c - j) M col).nonneg _))
  have hμc0 : 0 ≤ μ c := (col_muC a c c M col).nonneg _
  have hμc1 : μ c ≤ 1 := (col_muC a c c M col).le_one _
  -- the card of the pair index set
  have hcard : ((Finset.Ico 1 (h + 1)).card : ℝ) = h := by simp
  have hcR : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  -- the linear part
  have hX := P_conc_eq hco hch hca ha2 M col ω
  have lo : Pc - eR ≤ X := by
    have : ∀ j ∈ Finset.Ico 1 (h + 1),
        -(2 * min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω))
          ≤ 2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have := (pair_lin_bounds (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω).1
      linarith
    have s := Finset.sum_le_sum this
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at s
    show 2 * Q (rC a c c M col) ω - ω - eR ≤ X
    simp only [X, eR]; rw [hX]; linarith
  have hi : X ≤ Pc + eB := by
    have : ∀ j ∈ Finset.Ico 1 (h + 1),
        2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω)
          ≤ 2 * min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω) := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have := (pair_lin_bounds (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω).2
      linarith
    have s := Finset.sum_le_sum this
    have e3 : ∑ j ∈ Finset.Ico 1 (h + 1),
        2 * min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
        = 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
          min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω) := by rw [Finset.mul_sum]
    show RRall a c M col ω - BBall a c M col ω ≤ 2 * Q (rC a c c M col) ω - ω + eB
    simp only [eB]; rw [hX]; linarith
  have eR0 : 0 ≤ eR := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact le_min (by linarith [Q_le (hrc j (by omega) (by omega)) hω])
      (by linarith [Q_le (hrc (c - j) (by omega) (by omega)) hω])))
  have eB0 : 0 ≤ eB := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact le_min (Q_nonneg (hrc j (by omega) (by omega)) hω)
      (Q_nonneg (hrc (c - j) (by omega) (by omega)) hω)))
  -- blue side: 1 − χ = ((1 − μ_c) + Σ(2 − μ_j − μ_{c−j}))/c
  have hS' : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j)) :=
    Finset.sum_nonneg (fun j _ => by
      linarith [(col_muC a c j M col).le_one (Λ * ω), (col_muC a c (c - j) M col).le_one (Λ * ω)])
  have r := alloc_ind (k := (c:ℝ)) (m0 := μ c)
    (S := ∑ j ∈ Finset.Ico 1 (h + 1), (μ j + μ (c - j))) (n0 := 1 - μ c)
    (S' := ∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j))) (X := X) (P := Pc)
    (pR := ω ≤ u) (pB := v ≤ ω) hc0 hμc0 hS (by linarith) hS' lo hi eR0 eB0
  have e1 : 1 - ccG a c m col ω = ((1 - μ c) + ∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j))) / c := by
    rw [hχ]
    have : ∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j))
        = 2 * (h:ℝ) - ∑ j ∈ Finset.Ico 1 (h + 1), (μ j + μ (c - j)) := by
      rw [show (2:ℝ) * h = ∑ j ∈ Finset.Ico 1 (h + 1), (2:ℝ) by simp; ring,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this]; field_simp; rw [hcR]; ring
  have e2 : ∑ j ∈ Finset.Ico 1 (h + 1),
      (((μ j + μ (c - j)) / c) * max X 0 + ((2 - μ j - μ (c - j)) / c) * max (-X) 0)
      = ((∑ j ∈ Finset.Ico 1 (h + 1), (μ j + μ (c - j))) / c) * max X 0
        + ((∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j))) / c) * max (-X) 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  rw [e2, e1, hχ]
  linarith

end AxayCO
