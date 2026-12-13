import AxayCZ.SOT3Pair
import AxayCZ.SODecompE3

/-!
Even `c = 2h`: the pair `T₃` shares, red side, with the `J₋` red kept (as `pair_T3_red_conc`),
and the diagonal lower bound used by the per-pair inequality (★).
The second self class `h` enters the error as `E' = E + (ω − Q r_h ω)`.
-/

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma plC_memE (hch : c = 2 * h) (σ : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 h) :
    1 ≤ plC c σ j ∧ plC c σ j ≤ c := by
  simp only [Finset.mem_Ico] at hj
  unfold plC; split_ifs <;> omega

lemma mnC_memE (hch : c = 2 * h) (σ : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 h) :
    1 ≤ mnC c σ j ∧ mnC c σ j ≤ c := by
  simp only [Finset.mem_Ico] at hj
  unfold mnC; split_ifs <;> omega

/-- the pair red multiples at position `x` (even `c`) -/
def ccPE (a c h M : ℕ) (col : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 h, (muC a c j M col x + muC a c (c - j) M col x) / c

lemma col_ccPE (hch : c = 2 * h) (hh : 1 ≤ h) (M : ℕ) (col : ℕ → Bool) : Col (ccPE a c h M col) := by
  have hc0 : (0:ℝ) < c := by have : 1 ≤ c := by omega
                             exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · unfold ccPE
    exact Finset.measurable_sum _ (fun j _ =>
      ((col_muC a c j M col).meas.add (col_muC a c (c - j) M col).meas).div_const _)
  · intro x; unfold ccPE
    exact Finset.sum_nonneg (fun j _ => div_nonneg (add_nonneg ((col_muC a c j M col).nonneg x)
      ((col_muC a c (c - j) M col).nonneg x)) hc0.le)
  · intro x; unfold ccPE
    have h1 : ∀ j ∈ Finset.Ico 1 h,
        (muC a c j M col x + muC a c (c - j) M col x) / c ≤ 2 / c := by
      intro j _
      apply div_le_div_of_nonneg_right _ hc0.le
      linarith [(col_muC a c j M col).le_one x, (col_muC a c (c - j) M col).le_one x]
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
    have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
    have e : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
    have : ((h - 1 : ℕ) : ℝ) * (2 / c) ≤ 1 := by
      rw [hcR, mul_div_assoc', div_le_one (by positivity)]; linarith
    linarith

/-- J₊ blue near `0`, summed over the pairs (even `c`) -/
def EpCE (a c h M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (ω : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 h, (ω - Q (rC a c (plC c σ j) M col) ω)

/-- J₋ red near `0`, summed over the pairs (even `c`) -/
def FmCE (a c h M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (ω : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 h, Q (rC a c (mnC c σ j) M col) ω

theorem X_orient_eqE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (ω : ℝ) :
    RRall a c M col ω - BBall a c M col ω
      = Pf (rC a c c M col) ω + Pf (rC a c h M col) ω
        - 2 * EpCE a c h M col σ ω + 2 * FmCE a c h M col σ ω := by
  rw [P_conc_eqE hco hch hh hca ha2 M col ω]
  unfold Pf EpCE FmCE
  rw [Finset.mul_sum, Finset.mul_sum]
  have e : ∑ j ∈ Finset.Ico 1 h, 2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω)
      = ∑ j ∈ Finset.Ico 1 h, 2 * Q (rC a c (mnC c σ j) M col) ω
        - ∑ j ∈ Finset.Ico 1 h, 2 * (ω - Q (rC a c (plC c σ j) M col) ω) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pair_Q_orient M col σ j ω]; ring
  rw [e]; ring

/-- **the pair T₃ shares, red side, with the J₋ red kept** (even `c`). -/
theorem pair_T3_red_concE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col : ℕ → Bool) (σ : ℕ → Bool) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    (1 / Λ) * (∫ x in (0:ℝ)..1, ccPE a c h M col x * (x / Λ))
        - 2 * (1 / Λ) * (1 / Λ - Q (rC a c c M col) (1 / Λ))
        - 2 * (1 / Λ) * (EpCE a c h M col σ (1 / Λ) + (1 / Λ - Q (rC a c h M col) (1 / Λ)))
        + 2 * (∫ ω in (0:ℝ)..(1 / Λ), ccPE a c h M col (Λ * ω) * FmCE a c h M col σ ω)
      ≤ ∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) := by
  intro M Λ μ X
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hΛ1 : (1:ℝ) ≤ Λ := by
    show (1:ℝ) ≤ (a:ℝ) / c
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hiΛ : 1 / Λ ≤ 1 := by rw [div_le_one (by linarith)]; exact hΛ1
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hcc := col_ccPE (a := a) hch hh M col
  have hrh := hrc h hh (by omega)
  have hpl : ∀ j ∈ Finset.Ico 1 h, Col (rC a c (plC c σ j) M col) := fun j hj =>
    hrc _ (plC_memE hch σ hj).1 (plC_memE hch σ hj).2
  have hmn : ∀ j ∈ Finset.Ico 1 h, Col (rC a c (mnC c σ j) M col) := fun j hj =>
    hrc _ (mnC_memE hch σ hj).1 (mnC_memE hch σ hj).2
  set E' : ℝ → ℝ := fun ω => EpCE a c h M col σ ω + (ω - Q (rC a c h M col) ω) with hE'
  have cE : Continuous E' := by
    simp only [hE']; unfold EpCE
    exact (continuous_finsetSum _ (fun j hj => continuous_id.sub (continuous_Q (hpl j hj)))).add
      (continuous_id.sub (continuous_Q hrh))
  have cF : Continuous (FmCE a c h M col σ) := by
    unfold FmCE
    exact continuous_finsetSum _ (fun j hj => continuous_Q (hmn j hj))
  have cX : Continuous X := by
    have e : X = fun ω => Pf (rC a c c M col) ω + Pf (rC a c h M col) ω
        - 2 * EpCE a c h M col σ ω + 2 * FmCE a c h M col σ ω :=
      funext fun ω => X_orient_eqE hco hch hh hca ha2 M col σ ω
    rw [e]
    unfold EpCE
    exact (((continuous_Pf (hrc c hc le_rfl)).add (continuous_Pf hrh)).sub
      (continuous_const.mul (continuous_finsetSum _ (fun j hj =>
        continuous_id.sub (continuous_Q (hpl j hj)))))).add (continuous_const.mul cF)
  have h1 := T3_red_signed (a := Λ) (μ := ccPE a c h M col) (r := rC a c c M col) hcc
    (hrc c hc le_rfl) hΛ1 (E := E') (F := FmCE a c h M col σ) (X := X) cE cF cX
    (fun ω hω => by
      simp only [hE']
      have h0 : 0 ≤ EpCE a c h M col σ ω := Finset.sum_nonneg (fun j hj => by
        have := Q_le (hpl j hj) hω.1; linarith)
      have := Q_le hrh hω.1; linarith)
    (fun ω hω => by
      simp only [hE']
      have h0 : EpCE a c h M col σ ω ≤ EpCE a c h M col σ (1 / Λ) :=
        Finset.sum_le_sum (fun j hj => blue_mono (hpl j hj) hω.2)
      have := blue_mono hrh hω.2; linarith)
    (fun ω hω => by
      change _ ≤ RRall a c M col ω - BBall a c M col ω
      rw [X_orient_eqE hco hch hh hca ha2 M col σ ω]
      simp only [hE']
      have : Pf (rC a c h M col) ω ≥ -2 * (ω - Q (rC a c h M col) ω) := by
        unfold Pf; have := Q_nonneg hrh hω.1; linarith [hω.1]
      linarith)
  -- extend to [0, 1]
  have cXp : Continuous fun ω => max (X ω) 0 := cX.max continuous_const
  have iA : ∀ p q : ℝ, IntervalIntegrable (fun ω => ccPE a c h M col (Λ * ω) * max (X ω) 0)
      volume p q := fun p q =>
    (ii_col (col_scale hcc Λ) p q).mul_continuousOn cXp.continuousOn
  have h2 : ∫ ω in (0:ℝ)..(1 / Λ), ccPE a c h M col (Λ * ω) * max (X ω) 0
      ≤ ∫ ω in (0:ℝ)..1, ccPE a c h M col (Λ * ω) * max (X ω) 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iA 0 (1 / Λ)) (iA (1 / Λ) 1)]
    have : 0 ≤ ∫ ω in (1 / Λ)..1, ccPE a c h M col (Λ * ω) * max (X ω) 0 :=
      intervalIntegral.integral_nonneg hiΛ (fun ω _ =>
        mul_nonneg (hcc.nonneg _) (le_max_right _ _))
    linarith
  have hμ : ∀ i, Col (μ i) := fun i => col_scale (col_muC a c i M col) Λ
  have cXm : Continuous fun ω => max (-X ω) 0 := cX.neg.max continuous_const
  have iP : IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 h,
      (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
        + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0)) volume 0 1 := by
    have each : ∀ j ∈ Finset.Ico 1 h, IntervalIntegrable (fun ω =>
        ((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
          + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) volume 0 1 := by
      intro j _
      have i1 : IntervalIntegrable (fun ω => μ j ω + μ (c - j) ω) volume 0 1 :=
        (ii_col (hμ j) 0 1).add (ii_col (hμ (c - j)) 0 1)
      have i2 : IntervalIntegrable (fun ω => 2 - μ j ω - μ (c - j) ω) volume 0 1 :=
        ((intervalIntegrable_const).sub (ii_col (hμ j) 0 1)).sub (ii_col (hμ (c - j)) 0 1)
      exact ((i1.div_const _).mul_continuousOn cXp.continuousOn).add
        ((i2.div_const _).mul_continuousOn cXm.continuousOn)
    have hs := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := 1) (Finset.Ico 1 h) each
    convert hs using 1
    funext ω
    simp only [Finset.sum_apply]
  have h3 : ∫ ω in (0:ℝ)..1, ccPE a c h M col (Λ * ω) * max (X ω) 0
      ≤ ∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (iA 0 1) iP
    intro ω _
    unfold ccPE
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
  simp only [hE'] at h1
  linarith

/-- the diagonal of `2∫ ccP(Λω) F(ω)`: each pair's `J₊` multiple against its own `J₋` red. -/
theorem pair_T3_diagE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col : ℕ → Bool) (σ : ℕ → Bool) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    ∑ j ∈ Finset.Ico 1 h, 2 / (c:ℝ) * (∫ ω in (0:ℝ)..(1 / Λ),
        muC a c (plC c σ j) M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω)
      ≤ 2 * (∫ ω in (0:ℝ)..(1 / Λ), ccPE a c h M col (Λ * ω) * FmCE a c h M col σ ω) := by
  intro M Λ
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have ha0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hΛ0 : 0 < Λ := by show 0 < (a:ℝ) / c; positivity
  have h0 : (0:ℝ) ≤ 1 / Λ := by positivity
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hmn : ∀ j ∈ Finset.Ico 1 h, Col (rC a c (mnC c σ j) M col) := fun j hj =>
    hrc _ (mnC_memE hch σ hj).1 (mnC_memE hch σ hj).2
  have hcc := col_ccPE (a := a) hch hh M col
  have cF : Continuous (FmCE a c h M col σ) := by
    unfold FmCE
    exact continuous_finsetSum _ (fun j hj => continuous_Q (hmn j hj))
  have iD : ∀ j ∈ Finset.Ico 1 h, IntervalIntegrable (fun ω =>
      2 / (c:ℝ) * (muC a c (plC c σ j) M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω))
      volume 0 (1 / Λ) := fun j hj =>
    ((ii_col (col_scale (col_muC a c (plC c σ j) M col) Λ) 0 (1 / Λ)).mul_continuousOn
      (continuous_Q (hmn j hj)).continuousOn).const_mul _
  have e1 : ∑ j ∈ Finset.Ico 1 h, 2 / (c:ℝ) * (∫ ω in (0:ℝ)..(1 / Λ),
        muC a c (plC c σ j) M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω)
      = ∫ ω in (0:ℝ)..(1 / Λ), ∑ j ∈ Finset.Ico 1 h,
          2 / (c:ℝ) * (muC a c (plC c σ j) M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω) := by
    rw [intervalIntegral.integral_finsetSum iD]
    exact Finset.sum_congr rfl (fun j _ => (intervalIntegral.integral_const_mul _ _).symm)
  rw [e1, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h0
  · have := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := 1 / Λ) (Finset.Ico 1 h) iD
    convert this using 1; funext ω; simp only [Finset.sum_apply]
  · exact (((ii_col (col_scale hcc Λ) 0 (1 / Λ)).mul_continuousOn cF.continuousOn).const_mul 2)
  · intro ω hω
    unfold ccPE FmCE
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hQ : ∀ i ∈ Finset.Ico 1 h, 0 ≤ Q (rC a c (mnC c σ i) M col) ω := fun i hi =>
      Q_nonneg (hmn i hi) hω.1
    have hFj : Q (rC a c (mnC c σ j) M col) ω ≤ ∑ i ∈ Finset.Ico 1 h, Q (rC a c (mnC c σ i) M col) ω :=
      Finset.single_le_sum hQ hj
    have hmu : muC a c (plC c σ j) M col (Λ * ω)
        ≤ muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω) := by
      have := (col_muC a c j M col).nonneg (Λ * ω)
      have := (col_muC a c (c - j) M col).nonneg (Λ * ω)
      unfold plC; split_ifs <;> linarith
    have hm0 := (col_muC a c (plC c σ j) M col).nonneg (Λ * ω)
    have hQj := hQ j hj
    have k1 : muC a c (plC c σ j) M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω
        ≤ (muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω))
          * ∑ i ∈ Finset.Ico 1 h, Q (rC a c (mnC c σ i) M col) ω :=
      mul_le_mul hmu hFj hQj (by linarith)
    have k2 : 2 / (c:ℝ) * (muC a c (plC c σ j) M col (Λ * ω) * Q (rC a c (mnC c σ j) M col) ω)
        ≤ 2 / (c:ℝ) * ((muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω))
          * ∑ i ∈ Finset.Ico 1 h, Q (rC a c (mnC c σ i) M col) ω) :=
      mul_le_mul_of_nonneg_left k1 (by positivity)
    calc _ ≤ _ := k2
      _ = 2 * ((muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω)) / c
          * ∑ i ∈ Finset.Ico 1 h, Q (rC a c (mnC c σ i) M col) ω) := by ring

end AxayCO
