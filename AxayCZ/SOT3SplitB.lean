/-
  AxayCZ.SOT3SplitB — the T₃ split and the total split with the exact pair term on the blue side:
  e_B' = 2 Σ_pairs (Q_j + Q_{c−j} − ω)₊ (≤ the old e_B), and the self blue share kept as
  (1/c)(1 − μ_c)(P_c₋ − e_B')₊ (≥ the old (P_c₋ − e_B)).
-/
import AxayCZ.SOTotSplit

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}



/-- the allocation with switches -/
lemma alloc_indB {k m0 S n0 S' X P eR eB : ℝ} {pR pB : Prop} [Decidable pR] [Decidable pB]
    (hk : 0 < k) (hm0 : 0 ≤ m0) (hS : 0 ≤ S) (hn0 : 0 ≤ n0) (hS' : 0 ≤ S')
    (lo : P - eR ≤ X) (hi : X ≤ P + eB) (heR : 0 ≤ eR) (heB : 0 ≤ eB) :
    (if pR then (m0 / k) * (max P 0 - eR) else 0)
      + (if pB then (n0 / k) * max (-P - eB) 0 else 0)
      + ((S / k) * max X 0 + (S' / k) * max (-X) 0)
      ≤ ((m0 + S) / k) * max X 0 + ((n0 + S') / k) * max (-X) 0 := by
  have r1 := T3_alloc_red hk hm0 hS heR lo
  have r2 : (n0 / k) * max (-P - eB) 0 ≤ (n0 / k) * max (-X) 0 :=
    mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (div_nonneg hn0 hk.le)
  have z1 : 0 ≤ (m0 / k) * max X 0 := mul_nonneg (div_nonneg hm0 hk.le) (le_max_right _ _)
  have z2 : 0 ≤ (n0 / k) * max (-X) 0 := mul_nonneg (div_nonneg hn0 hk.le) (le_max_right _ _)
  have e1 : ((m0 + S) / k) * max X 0 = (m0 / k) * max X 0 + (S / k) * max X 0 := by ring
  have e2 : ((n0 + S') / k) * max (-X) 0 = (n0 / k) * max (-X) 0 + (S' / k) * max (-X) 0 := by
    ring
  split_ifs <;> linarith

/-- **the T₃ split with the self shares switched on only where used** -/
theorem T3_split_indB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (u v : ℝ) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i => muC a c i M col (Λ * ω)
    let X := RRall a c M col ω - BBall a c M col ω
    let Pc := 2 * Q (rC a c c M col) ω - ω
    let eR := 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
    (if ω ≤ u then (μ c / c) * (max Pc 0 - eR) else 0)
      + (if v ≤ ω then ((1 - μ c) / c) * max (-Pc - eB) 0 else 0)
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
          ≤ 2 * max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0 := by
      intro j _
      have := le_max_left (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
      linarith
    have s := Finset.sum_le_sum this
    have e3 : ∑ j ∈ Finset.Ico 1 (h + 1),
        2 * max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
        = 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
          max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0 := by rw [Finset.mul_sum]
    show RRall a c M col ω - BBall a c M col ω ≤ 2 * Q (rC a c c M col) ω - ω + eB
    simp only [eB]; rw [hX]; linarith
  have eR0 : 0 ≤ eR := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact le_min (by linarith [Q_le (hrc j (by omega) (by omega)) hω])
      (by linarith [Q_le (hrc (c - j) (by omega) (by omega)) hω])))
  have eB0 : 0 ≤ eB := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => le_max_right _ _))
  -- blue side: 1 − χ = ((1 − μ_c) + Σ(2 − μ_j − μ_{c−j}))/c
  have hS' : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), (2 - μ j - μ (c - j)) :=
    Finset.sum_nonneg (fun j _ => by
      linarith [(col_muC a c j M col).le_one (Λ * ω), (col_muC a c (c - j) M col).le_one (Λ * ω)])
  have r := alloc_indB (k := (c:ℝ)) (m0 := μ c)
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


theorem T3_intB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let Pc := fun ω => 2 * Q (rC a c c M col) ω - ω
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
    (∫ ω in (0:ℝ)..u, (μ c ω / c) * (max (Pc ω) 0 - eR ω))
      + (∫ ω in v..1, ((1 - μ c ω) / c) * max (-Pc ω - eB ω) 0)
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in (0:ℝ)..1, (ccG a c m col ω * max (X ω) 0 + (1 - ccG a c m col ω) * max (-X ω) 0) := by
  intro M Λ μ X Pc eR eB
  have hc : 1 ≤ c := by omega
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hμ : ∀ i, Col (μ i) := fun i => col_scale (col_muC a c i M col) Λ
  -- continuity of the linear parts
  have cQ : ∀ i, 1 ≤ i → i ≤ c → Continuous (Q (rC a c i M col)) := fun i h1 h2 =>
    continuous_Q (hrc i h1 h2)
  have cPc : Continuous Pc := (continuous_const.mul (cQ c hc le_rfl)).sub continuous_id
  have cpair : ∀ j ∈ Finset.Ico 1 (h + 1), 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have cX : Continuous X := by
    have e : X = fun ω => (2 * Q (rC a c c M col) ω - ω)
        + ∑ j ∈ Finset.Ico 1 (h + 1),
            2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
      funext ω; exact P_conc_eq hco hch hca ha2 M col ω
    rw [e]
    refine ((continuous_const.mul (cQ c hc le_rfl)).sub continuous_id).add
      (continuous_finsetSum _ (fun j hj => ?_))
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact continuous_const.mul (((cQ j h1 h2).add (cQ (c - j) h3 h4)).sub continuous_id)
  have ceR : Continuous eR := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (continuous_id.sub (cQ j h1 h2)).min (continuous_id.sub (cQ (c - j) h3 h4))))
  have ceB : Continuous eB := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (((cQ j h1 h2).add (cQ (c - j) h3 h4)).sub continuous_id).max (continuous_const (y := (0:ℝ)))))
  have cXp : Continuous (fun ω => max (X ω) 0) := cX.max continuous_const
  have cXm : Continuous (fun ω => max (-X ω) 0) := cX.neg.max continuous_const
  -- integrability
  have iS : ∀ p q : ℝ, IntervalIntegrable (fun ω => (μ c ω / c) * (max (Pc ω) 0 - eR ω)) volume p q :=
    fun p q => ((ii_col (hμ c) p q).div_const _).mul_continuousOn
      ((cPc.max continuous_const).sub ceR).continuousOn
  have iB : ∀ p q : ℝ, IntervalIntegrable
      (fun ω => ((1 - μ c ω) / c) * max (-Pc ω - eB ω) 0) volume p q :=
    fun p q => ((ii_col (hμ c).compl p q).div_const _).mul_continuousOn
      ((cPc.neg.sub ceB).max continuous_const).continuousOn
  have iPj : ∀ j, ∀ p q : ℝ, IntervalIntegrable (fun ω =>
      ((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
        + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) volume p q := by
    intro j p q
    have i1 : IntervalIntegrable (fun ω => μ j ω + μ (c - j) ω) volume p q :=
      (ii_col (hμ j) p q).add (ii_col (hμ (c - j)) p q)
    have i2 : IntervalIntegrable (fun ω => 2 - μ j ω - μ (c - j) ω) volume p q :=
      (intervalIntegrable_const.sub (ii_col (hμ j) p q)).sub (ii_col (hμ (c - j)) p q)
    exact ((i1.div_const _).mul_continuousOn cXp.continuousOn).add
      ((i2.div_const _).mul_continuousOn cXm.continuousOn)
  have iP : ∀ p q : ℝ, IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
      (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
        + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0)) volume p q := by
    intro p q
    have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (fun j _ => iPj j p q)
    rw [Finset.sum_fn] at this; exact this
  have iT : ∀ p q : ℝ, IntervalIntegrable (fun ω => ccG a c m col ω * max (X ω) 0
      + (1 - ccG a c m col ω) * max (-X ω) 0) volume p q := by
    intro p q
    exact ((ii_col (col_ccG a c m col) p q).mul_continuousOn cXp.continuousOn).add
      ((ii_col (col_ccG a c m col).compl p q).mul_continuousOn cXm.continuousOn)
  -- split [0, 1] at u and v
  rw [← intervalIntegral.integral_add_adjacent_intervals (iT 0 u) (iT u 1),
    ← intervalIntegral.integral_add_adjacent_intervals (iT u v) (iT v 1),
    ← intervalIntegral.integral_add_adjacent_intervals (iP 0 u) (iP u 1),
    ← intervalIntegral.integral_add_adjacent_intervals (iP u v) (iP v 1)]
  have A : (∫ ω in (0:ℝ)..u, (μ c ω / c) * (max (Pc ω) 0 - eR ω))
      + (∫ ω in (0:ℝ)..u, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in (0:ℝ)..u, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    rw [← intervalIntegral.integral_add (iS 0 u) (iP 0 u)]
    apply intervalIntegral.integral_mono_on hu ((iS 0 u).add (iP 0 u)) (iT 0 u)
    intro ω hω
    have p := T3_split_indB hco hch hca ha2 hm col hω.1 (by linarith [hω.2]) u 2
    simp only at p
    rw [if_pos hω.2, if_neg (by linarith [hω.2])] at p
    linarith
  have B : (∫ ω in u..v, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in u..v, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_mono_on huv (iP u v) (iT u v)
    intro ω hω
    have p := T3_split_indB (ω := ω) hco hch hca ha2 hm col (by linarith [hω.1]) (by linarith [hω.2]) (-1) 2
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_neg (by linarith [hω.2])] at p
    linarith
  have C : (∫ ω in v..1, ((1 - μ c ω) / c) * max (-Pc ω - eB ω) 0)
      + (∫ ω in v..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in v..1, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    rw [← intervalIntegral.integral_add (iB v 1) (iP v 1)]
    apply intervalIntegral.integral_mono_on hv ((iB v 1).add (iP v 1)) (iT v 1)
    intro ω hω
    have p := T3_split_indB (ω := ω) hco hch hca ha2 hm col (by linarith [hω.1]) hω.2 (-1) v
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_pos hω.1] at p
    linarith
  linarith





theorem tot_ge_splitB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let rc := rC a c c M col
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let RS := fun ω => RR rc ω
    let BS := fun ω => BB rc ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
      2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
      2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
    E Λ rc
      + (∫ ω in (0:ℝ)..1, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in (0:ℝ)..u, (μ c ω / c) * (max (Pf rc ω) 0 - eR ω))
      + (∫ ω in v..1, ((1 - μ c ω) / c) * max (-Pf rc ω - eB ω) 0)
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  intro M Λ rc μ RS BS RP BP X eR eB
  have D := tot_ge_decompA (m := m) hco hch hca ha2 col
  have T := T3_intB hco hch hca ha2 hm col hu huv hv
  simp only at D T
  have hRB : ∀ ω, RS ω + RP ω - (BS ω + BP ω) = X ω := fun ω => by
    show RR rc ω + RP ω - (BB rc ω + BP ω) = RRall a c M col ω - BBall a c M col ω
    rw [RRall_pairs hch, BBall_pairs hch]
  have e3 : (∫ ω in (0:ℝ)..1, (ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      = ∫ ω in (0:ℝ)..1, (ccG a c m col ω * max (X ω) 0
        + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_congr; intro ω _
    show ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0
      = ccG a c m col ω * max (X ω) 0 + (1 - ccG a c m col ω) * max (-X ω) 0
    rw [← hRB, neg_sub]
  have eE : E Λ rc = ∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω) := rfl
  have ePf : ∀ ω, Pf rc ω = 2 * Q rc ω - ω := fun ω => rfl
  simp only [ePf]
  rw [eE]
  linarith

end AxayCO
