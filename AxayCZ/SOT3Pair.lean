/-
  AxayCZ.SOT3Pair — the pair T₃ shares of `T3_int` on the actual object feed `loss0_by_T3`.

  Odd `c = 2h + 1`, `Λ = a/c`. The pair shares of `T3_int` are
    `∫₀¹ Σ_j [((μ_j + μ_{c−j})/c) X₊ + ((2 − μ_j − μ_{c−j})/c) X₋]`.
  With the orientation `σ` (`+` member `pl j`, `−` member `mn j`), `P_conc_eq` gives exactly
    `X = Pf r_c − 2E + 2F`,  `E = Σ_j (ω − Q r_{pl j})`,  `F = Σ_j Q r_{mn j}`.
  * `ccP`: the pair red multiples `Σ_j (μ_j + μ_{c−j})/c`, a density (`≤ 2h/c < 1`).
  * `pair_T3_red_conc`: `T3_red_signed` with `μ = ccP` bounds the pair shares from below by the
    old W0 bound, minus `(2/Λ)E(1/Λ)`, plus the J₋ red gain `2∫₀^{1/Λ} ccP(Λω)·F(ω)`.
  * `pair_T3_loss0`: that gain pays `loss₀` of every pair at once (`loss0_by_T3` with
    `cc = ccP(Λ·)`, `ν = 1 − μ_{pl j}`), up to the β terms `(2/a)Q₋(t₀)Qν(¾)`.
-/
import AxayCZ.SOT3Int
import AxayCZ.SOT1Tot
import AxayCZ.SOSignedW0
import AxayCZ.SOLossZero

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the pair red multiples at position `x` -/
def ccP (a c h M : ℕ) (col : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (h + 1), (muC a c j M col x + muC a c (c - j) M col x) / c

lemma col_ccP (hch : c = 2 * h + 1) (M : ℕ) (col : ℕ → Bool) : Col (ccP a c h M col) := by
  have hc0 : (0:ℝ) < c := by have : 1 ≤ c := by omega
                             exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · unfold ccP
    exact Finset.measurable_sum _ (fun j _ =>
      ((col_muC a c j M col).meas.add (col_muC a c (c - j) M col).meas).div_const _)
  · intro x; unfold ccP
    exact Finset.sum_nonneg (fun j _ => div_nonneg (add_nonneg ((col_muC a c j M col).nonneg x)
      ((col_muC a c (c - j) M col).nonneg x)) hc0.le)
  · intro x; unfold ccP
    have h1 : ∀ j ∈ Finset.Ico 1 (h + 1),
        (muC a c j M col x + muC a c (c - j) M col x) / c ≤ 2 / c := by
      intro j _
      apply div_le_div_of_nonneg_right _ hc0.le
      linarith [(col_muC a c j M col).le_one x, (col_muC a c (c - j) M col).le_one x]
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
    have e : ((h + 1 - 1 : ℕ) : ℝ) = h := by simp
    rw [e] at h2
    have hcR : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
    have : (h:ℝ) * (2 / c) ≤ 1 := by
      rw [hcR, mul_div_assoc', div_le_one (by positivity)]; linarith
    linarith

/-- J₊ blue near `0`, summed over the pairs -/
def EpC (a c h M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (ω : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (h + 1), (ω - Q (rC a c (plC c σ j) M col) ω)

/-- J₋ red near `0`, summed over the pairs -/
def FmC (a c h M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (ω : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (h + 1), Q (rC a c (mnC c σ j) M col) ω

lemma pair_Q_orient (M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (j : ℕ) (ω : ℝ) :
    Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω
      = Q (rC a c (plC c σ j) M col) ω + Q (rC a c (mnC c σ j) M col) ω := by
  unfold plC mnC
  by_cases hs : σ j
  · simp [hs]
  · simp [hs]; ring

/-- `X = Pf r_c − 2E + 2F` on the actual object -/
theorem X_orient_eq (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (ω : ℝ) :
    RRall a c M col ω - BBall a c M col ω
      = Pf (rC a c c M col) ω - 2 * EpC a c h M col σ ω + 2 * FmC a c h M col σ ω := by
  rw [P_conc_eq hco hch hca ha2 M col ω]
  unfold Pf EpC FmC
  rw [Finset.mul_sum, Finset.mul_sum]
  have e : ∑ j ∈ Finset.Ico 1 (h + 1), 2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω)
      = ∑ j ∈ Finset.Ico 1 (h + 1), 2 * Q (rC a c (mnC c σ j) M col) ω
        - ∑ j ∈ Finset.Ico 1 (h + 1), 2 * (ω - Q (rC a c (plC c σ j) M col) ω) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pair_Q_orient M col σ j ω]; ring
  rw [e]; ring

/-- **the pair T₃ shares, red side, with the J₋ red kept** -/
theorem pair_T3_red_conc (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) (σ : ℕ → Bool) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    (1 / Λ) * (∫ x in (0:ℝ)..1, ccP a c h M col x * (x / Λ))
        - 2 * (1 / Λ) * (1 / Λ - Q (rC a c c M col) (1 / Λ))
        - 2 * (1 / Λ) * EpC a c h M col σ (1 / Λ)
        + 2 * (∫ ω in (0:ℝ)..(1 / Λ), ccP a c h M col (Λ * ω) * FmC a c h M col σ ω)
      ≤ ∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) := by
  intro M Λ μ X
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hΛ1 : (1:ℝ) ≤ Λ := by
    show (1:ℝ) ≤ (a:ℝ) / c
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hΛ0 : 0 < Λ := by linarith
  have hiΛ : 1 / Λ ≤ 1 := by rw [div_le_one hΛ0]; exact hΛ1
  have hiΛ0 : (0:ℝ) ≤ 1 / Λ := by positivity
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hcc := col_ccP (a := a) hch M col
  have hpl : ∀ j ∈ Finset.Ico 1 (h + 1), Col (rC a c (plC c σ j) M col) := fun j hj =>
    hrc _ (plC_mem hch σ hj).1 (plC_mem hch σ hj).2
  have hmn : ∀ j ∈ Finset.Ico 1 (h + 1), Col (rC a c (mnC c σ j) M col) := fun j hj =>
    hrc _ (mnC_mem hch σ hj).1 (mnC_mem hch σ hj).2
  have cE : Continuous (EpC a c h M col σ) := by
    unfold EpC
    exact continuous_finsetSum _ (fun j hj => continuous_id.sub (continuous_Q (hpl j hj)))
  have cF : Continuous (FmC a c h M col σ) := by
    unfold FmC
    exact continuous_finsetSum _ (fun j hj => continuous_Q (hmn j hj))
  set Y : ℝ → ℝ := fun ω => Pf (rC a c c M col) ω - 2 * EpC a c h M col σ ω
    + 2 * FmC a c h M col σ ω with hY
  have cY : Continuous Y := ((continuous_Pf (hrc c hc le_rfl)).sub (continuous_const.mul cE)).add
    (continuous_const.mul cF)
  have eXY : ∀ ω, X ω = Y ω := fun ω => X_orient_eq hco hch hca ha2 M col σ ω
  -- step 1: T3_red_signed
  have h1 := T3_red_signed (a := Λ) (μ := ccP a c h M col) (r := rC a c c M col) hcc
    (hrc c hc le_rfl) hΛ1 (E := EpC a c h M col σ) (F := FmC a c h M col σ) (X := Y) cE cF cY
    (fun ω hω => Finset.sum_nonneg (fun j hj => by
      have := Q_le (hpl j hj) hω.1; linarith))
    (fun ω hω => Finset.sum_le_sum (fun j hj => blue_mono (hpl j hj) hω.2))
    (fun ω _ => le_refl _)
  -- step 2: extend to [0, 1]
  have cYp : Continuous fun ω => max (Y ω) 0 := cY.max continuous_const
  have iA : ∀ p q : ℝ, IntervalIntegrable (fun ω => ccP a c h M col (Λ * ω) * max (Y ω) 0)
      volume p q := fun p q =>
    (ii_col (col_scale hcc Λ) p q).mul_continuousOn cYp.continuousOn
  have h2 : ∫ ω in (0:ℝ)..(1 / Λ), ccP a c h M col (Λ * ω) * max (Y ω) 0
      ≤ ∫ ω in (0:ℝ)..1, ccP a c h M col (Λ * ω) * max (Y ω) 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iA 0 (1 / Λ)) (iA (1 / Λ) 1)]
    have : 0 ≤ ∫ ω in (1 / Λ)..1, ccP a c h M col (Λ * ω) * max (Y ω) 0 :=
      intervalIntegral.integral_nonneg hiΛ (fun ω _ =>
        mul_nonneg (hcc.nonneg _) (le_max_right _ _))
    linarith
  -- step 3: pointwise against the pair shares
  have hμ : ∀ i, Col (μ i) := fun i => col_scale (col_muC a c i M col) Λ
  have iP : IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
      (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
        + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0)) volume 0 1 := by
    have cXp : Continuous fun ω => max (X ω) 0 := by
      have : (fun ω => max (X ω) 0) = fun ω => max (Y ω) 0 := funext fun ω => by rw [eXY ω]
      rw [this]; exact cYp
    have cXm : Continuous fun ω => max (-X ω) 0 := by
      have : (fun ω => max (-X ω) 0) = fun ω => max (-Y ω) 0 := funext fun ω => by rw [eXY ω]
      rw [this]; exact cY.neg.max continuous_const
    have each : ∀ j ∈ Finset.Ico 1 (h + 1), IntervalIntegrable (fun ω =>
        ((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
          + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) volume 0 1 := by
      intro j _
      have i1 : IntervalIntegrable (fun ω => μ j ω + μ (c - j) ω) volume 0 1 :=
        (ii_col (hμ j) 0 1).add (ii_col (hμ (c - j)) 0 1)
      have i2 : IntervalIntegrable (fun ω => 2 - μ j ω - μ (c - j) ω) volume 0 1 :=
        ((intervalIntegrable_const).sub (ii_col (hμ j) 0 1)).sub (ii_col (hμ (c - j)) 0 1)
      exact ((i1.div_const _).mul_continuousOn cXp.continuousOn).add
        ((i2.div_const _).mul_continuousOn cXm.continuousOn)
    have hs := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := 1) (Finset.Ico 1 (h + 1)) each
    convert hs using 1
    funext ω
    simp only [Finset.sum_apply]
  have h3 : ∫ ω in (0:ℝ)..1, ccP a c h M col (Λ * ω) * max (Y ω) 0
      ≤ ∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (iA 0 1) iP
    intro ω _
    rw [← eXY ω]
    unfold ccP
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have hm1 := (hμ j).le_one ω
    have hm2 := (hμ (c - j)).le_one ω
    have hX0 : 0 ≤ max (-X ω) 0 := le_max_right _ _
    have hcoef : 0 ≤ (2 - μ j ω - μ (c - j) ω) / c := div_nonneg (by linarith) hc0.le
    have : 0 ≤ (2 - μ j ω - μ (c - j) ω) / c * max (-X ω) 0 := mul_nonneg hcoef hX0
    show (muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω)) / c * max (X ω) 0 ≤ _
    linarith
  linarith

/-- **the J₋ red gain of the pair T₃ shares pays `loss₀` of every pair.** `mm` is the window top
  (`¾ ≤ mm ≤ 1`), `t₀` the common depth with `Λ t₀ ≤ mm/2`. -/
theorem pair_T3_loss0 (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) (σ : ℕ → Bool) {mm t₀ : ℝ}
    (hmm : 3 / 4 ≤ mm) (hmm1 : mm ≤ 1) (ht0 : 0 ≤ t₀) (hpm : (a:ℝ) / c * t₀ ≤ mm / 2) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let ν := fun j x => 1 - muC a c (plC c σ j) M col x
    (1 / Λ) * (∫ x in (0:ℝ)..1, ccP a c h M col x * (x / Λ))
        - 2 * (1 / Λ) * (1 / Λ - Q (rC a c c M col) (1 / Λ))
        - 2 * (1 / Λ) * EpC a c h M col σ (1 / Λ)
        + ∑ j ∈ Finset.Ico 1 (h + 1), 2 / (a:ℝ) * ∫ s in (0:ℝ)..(mm - 3 / 4),
            ν j (mm - s) * Q (rC a c (mnC c σ j) M col) (min s t₀)
      ≤ (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
        + ∑ j ∈ Finset.Ico 1 (h + 1),
            2 / (a:ℝ) * Q (rC a c (mnC c σ j) M col) t₀ * Q (ν j) (3 / 4) := by
  intro M Λ μ X ν
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have ha0 : (0:ℝ) < a := by have : 0 < a := by omega
                             exact_mod_cast this
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hcc := col_ccP (a := a) hch M col
  have hccΛ : Col (fun ω => ccP a c h M col (Λ * ω)) := col_scale hcc Λ
  have hmn : ∀ j ∈ Finset.Ico 1 (h + 1), Col (rC a c (mnC c σ j) M col) := fun j hj =>
    hrc _ (mnC_mem hch σ hj).1 (mnC_mem hch σ hj).2
  have hΛ0 : 0 < Λ := div_pos ha0 hc0
  have hT : (1 / Λ) * (∫ x in (0:ℝ)..1, ccP a c h M col x * (x / Λ))
        - 2 * (1 / Λ) * (1 / Λ - Q (rC a c c M col) (1 / Λ))
        - 2 * (1 / Λ) * EpC a c h M col σ (1 / Λ)
        + 2 * (∫ ω in (0:ℝ)..(1 / Λ), ccP a c h M col (Λ * ω) * FmC a c h M col σ ω)
      ≤ ∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) :=
    pair_T3_red_conc hco hch hca ha2 hm col σ
  -- each pair's loss₀
  have hL : ∀ j ∈ Finset.Ico 1 (h + 1),
      2 / (a:ℝ) * ∫ s in (0:ℝ)..(mm - 3 / 4), ν j (mm - s) * Q (rC a c (mnC c σ j) M col) (min s t₀)
        ≤ 2 * (∫ ω in (0:ℝ)..(1 / Λ), ccP a c h M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω)
          + 2 / (a:ℝ) * Q (rC a c (mnC c σ j) M col) t₀ * Q (ν j) (3 / 4) := by
    intro j hj
    have hνj : Col (ν j) := (col_muC a c (plC c σ j) M col).compl
    exact AxaySO.loss0_by_T3 (a := (a:ℝ)) (c := (c:ℝ)) hνj (hmn j hj) hccΛ ha0 hc0 hmm hmm1 ht0 hpm
      (by
        show mm / ((a:ℝ) / c) ≤ 1 / Λ
        have : mm / Λ ≤ 1 / Λ := div_le_div_of_nonneg_right hmm1 hΛ0.le
        exact this)
      (fun ω _ => by
        show (1 / (c:ℝ)) * (1 - (1 - muC a c (plC c σ j) M col ((a:ℝ) / c * ω)))
          ≤ ccP a c h M col (Λ * ω)
        have e : (1 / (c:ℝ)) * (1 - (1 - muC a c (plC c σ j) M col ((a:ℝ) / c * ω)))
            = muC a c (plC c σ j) M col (Λ * ω) / c := by ring
        rw [e]
        unfold ccP
        have hterm : muC a c (plC c σ j) M col (Λ * ω) / c
            ≤ (muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω)) / c := by
          apply div_le_div_of_nonneg_right _ hc0.le
          have h1 := (col_muC a c j M col).nonneg (Λ * ω)
          have h2 := (col_muC a c (c - j) M col).nonneg (Λ * ω)
          unfold plC; split_ifs <;> linarith
        exact hterm.trans (Finset.single_le_sum (f := fun j =>
          (muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω)) / c)
          (fun i _ => div_nonneg (add_nonneg ((col_muC a c i M col).nonneg _)
            ((col_muC a c (c - i) M col).nonneg _)) hc0.le) hj))
  have hsum := Finset.sum_le_sum hL
  rw [Finset.sum_add_distrib] at hsum
  -- the T₃ gain is the sum of the per-pair gains
  have iG : ∀ j ∈ Finset.Ico 1 (h + 1), IntervalIntegrable
      (fun ω => ccP a c h M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω) volume 0 (1 / Λ) :=
    fun j hj => (ii_col hccΛ _ _).mul_continuousOn (continuous_Q (hmn j hj)).continuousOn
  have eG : 2 * (∫ ω in (0:ℝ)..(1 / Λ), ccP a c h M col (Λ * ω) * FmC a c h M col σ ω)
      = ∑ j ∈ Finset.Ico 1 (h + 1),
          2 * (∫ ω in (0:ℝ)..(1 / Λ), ccP a c h M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω) := by
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum iG]
    congr 1
    apply intervalIntegral.integral_congr
    intro ω _
    simp only [FmC, Finset.mul_sum]
  linarith

end AxayCO
