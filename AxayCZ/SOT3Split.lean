/-
  AxayCZ.SOT3Split — the T₃ integrand of decomposition (A), split exactly by z-class
  (odd `c = 2h + 1`, ω ≤ 1), and the self-class share bounded below by its own linear part:
    χ X₊ + (1 − χ) X₋
      ≥ (μ_c/c)(P_c₊ − e_R) + (ν_c/c)(P_c₋ − e_B)
        + Σ_pairs [((μ_j + μ_{c−j})/c) X₊ + ((2 − μ_j − μ_{c−j})/c) X₋],
  X = RRall − BBall, P_c = 2Q_c − ω, e_R = 2Σ min(β_j, β_{c−j}), e_B = 2Σ min(Q_j, Q_{c−j}).
-/
import AxayCZ.SODecompC
import AxayCZ.SOLink

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the class-colour sum over `[1, c]` as the self class plus the pairs (odd c) -/
lemma sum_Icc_pairs (hch : c = 2 * h + 1) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 c, f i = f c + ∑ j ∈ Finset.Ico 1 (h + 1), (f j + f (c - j)) := by
  have hc : 1 ≤ c := by omega
  rw [← Finset.insert_right_Ico hc, Finset.sum_insert (by simp)]
  congr 1
  subst hch
  exact sum_pairs h f

/-- one pair's linear term is at least minus the smaller blue mass, at most the smaller red mass -/
lemma pair_lin_bounds {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) {ω : ℝ} (hω : 0 ≤ ω) :
    -min (ω - Q r ω) (ω - Q s ω) ≤ Q r ω + Q s ω - ω
      ∧ Q r ω + Q s ω - ω ≤ min (Q r ω) (Q s ω) := by
  have a1 := Q_nonneg hr hω; have a2 := Q_nonneg hs hω
  have b1 := Q_le hr hω; have b2 := Q_le hs hω
  refine ⟨?_, ?_⟩
  · rcases le_total (ω - Q r ω) (ω - Q s ω) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total (Q r ω) (Q s ω) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

/-- **the T₃ split** (pointwise, ω ∈ [0, 1], odd c) -/
theorem T3_split (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i => muC a c i M col (Λ * ω)
    let X := RRall a c M col ω - BBall a c M col ω
    let Pc := 2 * Q (rC a c c M col) ω - ω
    let eR := 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    (μ c / c) * (max Pc 0 - eR) + ((1 - μ c) / c) * (max (-Pc) 0 - eB)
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
  have r1 := T3_alloc_red (k := (c:ℝ)) (m₀ := μ c)
    (S := ∑ j ∈ Finset.Ico 1 (h + 1), (μ j + μ (c - j))) hc0 hμc0 hS eR0 lo
  -- blue side: 1 − χ = ((1 − μ_c) + Σ(2 − μ_j − μ_{c−j}))/c
  have hS' : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j)) :=
    Finset.sum_nonneg (fun j _ => by
      linarith [(col_muC a c j M col).le_one (Λ * ω), (col_muC a c (c - j) M col).le_one (Λ * ω)])
  have r2 := T3_alloc_blue (k := (c:ℝ)) (n₀ := 1 - μ c)
    (S := ∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j))) hc0 (by linarith) hS' eB0 hi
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
