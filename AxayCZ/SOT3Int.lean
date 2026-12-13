/-
  AxayCZ.SOT3Int — the T₃ split integrated over [0, 1] (odd c):
    ∫₀^1 [χ X₊ + (1 − χ) X₋]
      ≥ (1/c)∫₀^u μ_c(Λω)(P_c₊ − e_R) + (1/c)∫_v^1 (1 − μ_c(Λω))(P_c₋ − e_B)
        + ∫₀^1 Σ_pairs [((μ_j + μ_{c−j})/c) X₊ + ((2 − μ_j − μ_{c−j})/c) X₋]
  for 0 ≤ u ≤ v ≤ 1.
-/
import AxayCZ.SOT3Ind

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma col_scale {f : ℝ → ℝ} (hf : Col f) (Λ : ℝ) : Col (fun ω => f (Λ * ω)) :=
  ⟨hf.meas.comp (measurable_const_mul Λ), fun _ => hf.nonneg _, fun _ => hf.le_one _⟩

theorem T3_int (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let Pc := fun ω => 2 * Q (rC a c c M col) ω - ω
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    (∫ ω in (0:ℝ)..u, (μ c ω / c) * (max (Pc ω) 0 - eR ω))
      + (∫ ω in v..1, ((1 - μ c ω) / c) * (max (-Pc ω) 0 - eB ω))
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
    exact (cQ j h1 h2).min (cQ (c - j) h3 h4)))
  have cXp : Continuous (fun ω => max (X ω) 0) := cX.max continuous_const
  have cXm : Continuous (fun ω => max (-X ω) 0) := cX.neg.max continuous_const
  -- integrability
  have iS : ∀ p q : ℝ, IntervalIntegrable (fun ω => (μ c ω / c) * (max (Pc ω) 0 - eR ω)) volume p q :=
    fun p q => ((ii_col (hμ c) p q).div_const _).mul_continuousOn
      ((cPc.max continuous_const).sub ceR).continuousOn
  have iB : ∀ p q : ℝ, IntervalIntegrable
      (fun ω => ((1 - μ c ω) / c) * (max (-Pc ω) 0 - eB ω)) volume p q :=
    fun p q => ((ii_col (hμ c).compl p q).div_const _).mul_continuousOn
      ((cPc.neg.max continuous_const).sub ceB).continuousOn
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
    have p := T3_split_ind hco hch hca ha2 hm col hω.1 (by linarith [hω.2]) u 2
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
    have p := T3_split_ind (ω := ω) hco hch hca ha2 hm col (by linarith [hω.1]) (by linarith [hω.2]) (-1) 2
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_neg (by linarith [hω.2])] at p
    linarith
  have C : (∫ ω in v..1, ((1 - μ c ω) / c) * (max (-Pc ω) 0 - eB ω))
      + (∫ ω in v..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in v..1, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    rw [← intervalIntegral.integral_add (iB v 1) (iP v 1)]
    apply intervalIntegral.integral_mono_on hv ((iB v 1).add (iP v 1)) (iT v 1)
    intro ω hω
    have p := T3_split_ind (ω := ω) hco hch hca ha2 hm col (by linarith [hω.1]) hω.2 (-1) v
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_pos hω.1] at p
    linarith
  linarith

end AxayCO
