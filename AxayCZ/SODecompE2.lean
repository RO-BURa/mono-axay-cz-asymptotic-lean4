/-
  AxayCZ.SODecompE2 — the even T₃ split integrated over [0, 1], and the total split
  (`tot_ge_splitE`): for even `c = 2h`,
    JOC + Σ JPC ≥ 2 E2_Λ(r_c, r_h) + T₁ + T₂
      + (1/c)∫₀^u (μ_c + μ_h)(P_S₊ − e_R) + (1/c)∫_v^1 (2 − μ_c − μ_h)(P_S₋ − e_B)
      + ∫₀^1 Σ_pairs [((μ_j + μ_{c−j})/c) X₊ + ((2 − μ_j − μ_{c−j})/c) X₋].
-/
import AxayCZ.SODecompE

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

theorem T3_intE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let Pc := fun ω => (2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω)
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * (max (Pc ω) 0 - eR ω))
      + (∫ ω in v..1, ((2 - μ c ω - μ h ω) / c) * (max (-Pc ω) 0 - eB ω))
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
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
  have cPc : Continuous Pc := ((continuous_const.mul (cQ c hc le_rfl)).sub continuous_id).add
    ((continuous_const.mul (cQ h hh (by omega))).sub continuous_id)
  have cpair : ∀ j ∈ Finset.Ico 1 h, 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have cX : Continuous X := by
    have e : X = fun ω => ((2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω))
        + ∑ j ∈ Finset.Ico 1 h,
            2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
      funext ω; exact P_conc_eqE hco hch hh hca ha2 M col ω
    rw [e]
    refine (((continuous_const.mul (cQ c hc le_rfl)).sub continuous_id).add
      ((continuous_const.mul (cQ h hh (by omega))).sub continuous_id)).add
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
  have iS : ∀ p q : ℝ, IntervalIntegrable (fun ω => ((μ c ω + μ h ω) / c) * (max (Pc ω) 0 - eR ω)) volume p q :=
    fun p q => (((ii_col (hμ c) p q).add (ii_col (hμ h) p q)).div_const _).mul_continuousOn
      ((cPc.max continuous_const).sub ceR).continuousOn
  have iB : ∀ p q : ℝ, IntervalIntegrable
      (fun ω => ((2 - μ c ω - μ h ω) / c) * (max (-Pc ω) 0 - eB ω)) volume p q :=
    fun p q => (((intervalIntegrable_const.sub (ii_col (hμ c) p q)).sub (ii_col (hμ h) p q)).div_const _).mul_continuousOn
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
  have iP : ∀ p q : ℝ, IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 h,
      (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
        + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0)) volume p q := by
    intro p q
    have := IntervalIntegrable.sum (Finset.Ico 1 h) (fun j _ => iPj j p q)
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
  have A : (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * (max (Pc ω) 0 - eR ω))
      + (∫ ω in (0:ℝ)..u, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in (0:ℝ)..u, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    rw [← intervalIntegral.integral_add (iS 0 u) (iP 0 u)]
    apply intervalIntegral.integral_mono_on hu ((iS 0 u).add (iP 0 u)) (iT 0 u)
    intro ω hω
    have p := T3_split_indE hco hch hh hca ha2 hm col hω.1 (by linarith [hω.2]) u 2
    simp only at p
    rw [if_pos hω.2, if_neg (by linarith [hω.2])] at p
    linarith
  have B : (∫ ω in u..v, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in u..v, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_mono_on huv (iP u v) (iT u v)
    intro ω hω
    have p := T3_split_indE (ω := ω) hco hch hh hca ha2 hm col (by linarith [hω.1]) (by linarith [hω.2]) (-1) 2
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_neg (by linarith [hω.2])] at p
    linarith
  have C : (∫ ω in v..1, ((2 - μ c ω - μ h ω) / c) * (max (-Pc ω) 0 - eB ω))
      + (∫ ω in v..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in v..1, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    rw [← intervalIntegral.integral_add (iB v 1) (iP v 1)]
    apply intervalIntegral.integral_mono_on hv ((iB v 1).add (iP v 1)) (iT v 1)
    intro ω hω
    have p := T3_split_indE (ω := ω) hco hch hh hca ha2 hm col (by linarith [hω.1]) hω.2 (-1) v
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_pos hω.1] at p
    linarith
  linarith

/-- the self energy of the two self classes: `∫₀^Λ min(R_S, B_S) = 2 E2_Λ(r_c, r_h)` -/
lemma int_min_S (r0 r1 : ℝ → ℝ) (Λ : ℝ) :
    ∫ ω in (0:ℝ)..Λ, min (RR r0 ω + RR r1 ω) (BB r0 ω + BB r1 ω) = 2 * E2 Λ r0 r1 := by
  unfold E2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro ω _
  simp only [RR2, BB2]
  rcases le_total (RR r0 ω + RR r1 ω) (BB r0 ω + BB r1 ω) with hle | hle
  · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
  · rw [min_eq_right hle, min_eq_right (by linarith)]; ring

theorem tot_ge_splitE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let rc := rC a c c M col
    let rh := rC a c h M col
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let RS := fun ω => RR rc ω + RR rh ω
    let BS := fun ω => BB rc ω + BB rh ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let Ps := fun ω => (2 * Q rc ω - ω) + (2 * Q rh ω - ω)
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    2 * E2 Λ rc rh
      + (∫ ω in (0:ℝ)..1, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * (max (Ps ω) 0 - eR ω))
      + (∫ ω in v..1, ((2 - μ c ω - μ h ω) / c) * (max (-Ps ω) 0 - eB ω))
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  intro M Λ rc rh μ RS BS RP BP X Ps eR eB
  have D := tot_ge_decompAE (m := m) hco hch hh hca ha2 col
  have T := T3_intE hco hch hh hca ha2 hm col hu huv hv
  simp only at D T
  have hRB : ∀ ω, RS ω + RP ω - (BS ω + BP ω) = X ω := fun ω => by
    show RR rc ω + RR rh ω + RP ω - (BB rc ω + BB rh ω + BP ω)
      = RRall a c M col ω - BBall a c M col ω
    rw [RRall_pairsE hch hh, BBall_pairsE hch hh]
  have e3 : (∫ ω in (0:ℝ)..1, (ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      = ∫ ω in (0:ℝ)..1, (ccG a c m col ω * max (X ω) 0
        + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_congr; intro ω _
    show ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0
      = ccG a c m col ω * max (X ω) 0 + (1 - ccG a c m col ω) * max (-X ω) 0
    rw [← hRB, neg_sub]
  have eE : 2 * E2 Λ rc rh = ∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω) := (int_min_S rc rh Λ).symm
  rw [eE]
  linarith

end AxayCO
