/-
  AxayCZ.SOPairSideE1 — pieces of the pair side for even `c = 2h`.

  * `pair_win_num3E`: the class tradeoff with the even window weight `α = 2c/a²`, `κ = 2/a`,
    so `t_s = a m/(a + c)` and the main term per pair is `c m²/(a(a + c))`.
  * `T3_red_signed2`, `pair_T3_red_concE2`: the pair `T₃` red side with both self slopes
    (`X = Pf r_c + Pf r_h − 2E + 2F`), giving `2(1/Λ)∫ccPE·x/Λ`.
  * `ccP_geE`: the red multiples of the `+` members are part of that term.
-/
import AxayCZ.SOPairSide
import AxayCZ.SOT3PairE

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- **the class tradeoff, even `c`.** -/
theorem pair_win_num3E {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i ∈ S, Col (ν i))
    (hu : ∀ i ∈ S, Col (u i)) {a c m X₀ c1 : ℝ} (hc : 1 ≤ c) (ha : 200 * c ≤ a)
    (hk : (S.card : ℝ) = (c - 2) / 2)
    (hm1 : 12 / 13 ≤ m) (hm2 : m ≤ 1) (hX0 : 0 ≤ X₀) (hX0' : X₀ ≤ 27 / 100)
    (hc1' : c1 ≤ 55 / 100)
    (hε : 2 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4)) ≤ 1 / 64) :
    (c - 2) / 2 * (c * m ^ 2 / (a * (a + c)))
      ≤ ∑ i ∈ S, ((∫ x in (0:ℝ)..m, (2 * c / a ^ 2 * x * (1 - ν i x) + 2 / a * (m - x) * ν i x))
            + 2 * (1 - 1 / a) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x)))
        - c1 * ∑ i ∈ S, (1 / a * Q (ν i) X₀ + (1 - 1 / a) * Q (u i) X₀)
        - 8 * (2 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4))) ^ 2
        - (2 * c / a ^ 2 + 2 / a) * (∑ i ∈ S, ∫ x in (3 / 4 : ℝ)..(a * m / (a + c)),
            ν i x * (a * m / (a + c) - x))
        - 1 / 12 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4)) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hac : 0 < a + c := by linarith
  set ts := a * m / (a + c) with htsd
  have eT : ts = m - c * m / (a + c) := by rw [htsd]; field_simp; ring
  have hcm : c * m / (a + c) ≤ c / a := by
    rw [div_le_div_iff₀ hac ha0]
    have : 0 ≤ c * a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm2 this]
  have hca : c / a ≤ 1 / 200 := by rw [div_le_iff₀ ha0]; linarith
  have hcm0 : 0 ≤ c * m / (a + c) := by
    have : 0 < m := by linarith
    positivity
  have hts1 : 11 / 12 ≤ ts := by rw [eT]; linarith
  have htsm : ts ≤ m := by rw [eT]; linarith
  have hts : ts * (2 * c / a ^ 2 + 2 / a) = 2 / a * m := by
    rw [htsd]; field_simp; ring
  have hw1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have hwA : ∀ c1' X' : ℝ, 0 ≤ ts - X' → c1' + 1 / 3 ≤ 2 * (ts - X') →
      (c1' + 1 / 3) * (1 / a) ≤ (2 * c / a ^ 2 + 2 / a) * (ts - X') := by
    intro c1' X' hX h
    have h1 : (c1' + 1 / 3) * (1 / a) ≤ 2 / a * (ts - X') := by
      rw [show (c1' + 1 / 3) * (1 / a) = (c1' + 1 / 3) / a by ring,
        show 2 / a * (ts - X') = 2 * (ts - X') / a by ring]
      exact div_le_div_of_nonneg_right h ha0.le
    have h2 : 0 ≤ 2 * c / a ^ 2 * (ts - X') := mul_nonneg (by positivity) hX
    nlinarith
  have main := pair_acct_win3S S ν u hν hu (c1 := c1) hk (by positivity : 0 < 2 * c / a ^ 2)
    (by positivity : 0 < 2 / a) (by positivity) hw1 hts hX0 (by linarith) (by linarith) htsm
    (hwA c1 X₀ (by linarith) (by linarith))
    (by have := hwA 0 (3 / 4) (by linarith) (by linarith); linarith)
    (by linarith) (by linarith) hε
  have etri : (c - 2) / 2 * (2 * c / a ^ 2 * (2 / a) * m ^ 2 / (2 * (2 * c / a ^ 2 + 2 / a)))
      = (c - 2) / 2 * (c * m ^ 2 / (a * (a + c))) := by
    field_simp; ring
  rw [etri] at main
  exact main

/-- **the red side of T₃ with two self slopes.** -/
theorem T3_red_signed2 {μ r₁ r₂ : ℝ → ℝ} {a : ℝ} (hμ : Col μ) (hr₁ : Col r₁) (hr₂ : Col r₂)
    (ha : 1 ≤ a) {E F X : ℝ → ℝ}
    (hE : Continuous E) (hF : Continuous F) (hX : Continuous X)
    (hE0 : ∀ ω ∈ Icc (0:ℝ) (1 / a), 0 ≤ E ω) (hEm : ∀ ω ∈ Icc (0:ℝ) (1 / a), E ω ≤ E (1 / a))
    (hPX : ∀ ω ∈ Icc (0:ℝ) (1 / a), Pf r₁ ω + Pf r₂ ω - 2 * E ω + 2 * F ω ≤ X ω) :
    2 * ((1 / a) * (∫ x in (0:ℝ)..1, μ x * (x / a))) - 2 * (1 / a) * (1 / a - Q r₁ (1 / a))
        - 2 * (1 / a) * (1 / a - Q r₂ (1 / a))
        - 2 * (1 / a) * E (1 / a) + 2 * (∫ ω in (0:ℝ)..(1 / a), μ (a * ω) * F ω)
      ≤ ∫ ω in (0:ℝ)..(1 / a), μ (a * ω) * max (X ω) 0 := by
  have ha0 : 0 < a := by linarith
  have h1a : (0:ℝ) ≤ 1 / a := by positivity
  have hW1 := W0_signed hμ hr₁ ha (c := 1) zero_le_one
  have hW2 := W0_signed hμ hr₂ ha (c := 1) zero_le_one
  have iP1 := ii_mu_cont (a := a) hμ (continuous_Pf hr₁) 0 (1 / a)
  have iP2 := ii_mu_cont (a := a) hμ (continuous_Pf hr₂) 0 (1 / a)
  have iF := ii_mu_cont (a := a) hμ hF 0 (1 / a)
  have iX := ii_mu_cont (a := a) hμ (g := fun ω => max (X ω) 0) (hX.max continuous_const) 0 (1 / a)
  have iR : IntervalIntegrable (fun ω => μ (a * ω) * Pf r₁ ω + μ (a * ω) * Pf r₂ ω
      - 2 * E (1 / a) + 2 * (μ (a * ω) * F ω)) volume 0 (1 / a) :=
    ((iP1.add iP2).sub intervalIntegrable_const).add (iF.const_mul 2)
  have hmono : ∫ ω in (0:ℝ)..(1 / a), (μ (a * ω) * Pf r₁ ω + μ (a * ω) * Pf r₂ ω
        - 2 * E (1 / a) + 2 * (μ (a * ω) * F ω))
      ≤ ∫ ω in (0:ℝ)..(1 / a), μ (a * ω) * max (X ω) 0 := by
    apply intervalIntegral.integral_mono_on h1a iR iX
    intro ω hω
    have hm0 := hμ.nonneg (a * ω)
    have hm1 := hμ.le_one (a * ω)
    have h1 : μ (a * ω) * X ω ≤ μ (a * ω) * max (X ω) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hm0
    have h2 : μ (a * ω) * (Pf r₁ ω + Pf r₂ ω - 2 * E ω + 2 * F ω) ≤ μ (a * ω) * X ω :=
      mul_le_mul_of_nonneg_left (hPX ω hω) hm0
    have h3 : μ (a * ω) * E ω ≤ E (1 / a) := by
      have := hE0 ω hω; have := hEm ω hω; nlinarith
    nlinarith
  rw [intervalIntegral.integral_add ((iP1.add iP2).sub intervalIntegrable_const) (iF.const_mul 2),
    intervalIntegral.integral_sub (iP1.add iP2) intervalIntegrable_const,
    intervalIntegral.integral_add iP1 iP2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at hmono
  simp only [smul_eq_mul, sub_zero] at hmono
  simp only [div_self ha0.ne', one_div] at hW1 hW2
  simp only [one_div] at hmono ⊢
  have e1 : a⁻¹ * (2 * E a⁻¹) = 2 * a⁻¹ * E a⁻¹ := by ring
  linarith

theorem pair_T3_red_concE2 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col : ℕ → Bool) (σ : ℕ → Bool) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    2 * ((1 / Λ) * (∫ x in (0:ℝ)..1, ccPE a c h M col x * (x / Λ)))
        - 2 * (1 / Λ) * (1 / Λ - Q (rC a c c M col) (1 / Λ))
        - 2 * (1 / Λ) * (1 / Λ - Q (rC a c h M col) (1 / Λ))
        - 2 * (1 / Λ) * EpCE a c h M col σ (1 / Λ)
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
  have cE : Continuous (EpCE a c h M col σ) := by
    unfold EpCE
    exact continuous_finsetSum _ (fun j hj => continuous_id.sub (continuous_Q (hpl j hj)))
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
  have h1 := T3_red_signed2 (a := Λ) (μ := ccPE a c h M col) (r₁ := rC a c c M col)
    (r₂ := rC a c h M col) hcc (hrc c hc le_rfl) hrh hΛ1 (E := EpCE a c h M col σ)
    (F := FmCE a c h M col σ) (X := X) cE cF cX
    (fun ω hω => Finset.sum_nonneg (fun j hj => by
        have := Q_le (hpl j hj) hω.1; linarith))
    (fun ω hω => Finset.sum_le_sum (fun j hj => blue_mono (hpl j hj) hω.2))
    (fun ω hω => by
      change _ ≤ RRall a c M col ω - BBall a c M col ω
      rw [X_orient_eqE hco hch hh hca ha2 M col σ ω])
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
  linarith


variable {a c h m : ℕ}

lemma ccP_geE (hch : c = 2 * h) (hh : 1 ≤ h) (ha0 : (0:ℝ) < a) (col σ : ℕ → Bool) {mm : ℝ}
    (hmm0 : 0 ≤ mm) (hmm : mm ≤ 1) :
    ∑ j ∈ Finset.Ico 1 h, (c:ℝ) / (a:ℝ) ^ 2 * ∫ x in (0:ℝ)..mm, x * μpC a c m col σ j x
      ≤ (1 / ((a:ℝ) / c)) * (∫ x in (0:ℝ)..1, ccPE a c h (c * m) col x * (x / ((a:ℝ) / c))) := by
  have hc0 : (0:ℝ) < c := by
    have : 1 ≤ c := by omega
    exact_mod_cast this
  set S := Finset.Ico 1 h
  have cx : Continuous fun x : ℝ => x := continuous_id
  have iμ : ∀ i : ℕ, ∀ u v : ℝ, IntervalIntegrable (fun x => x * muC a c i (c * m) col x) volume u v :=
    fun i u v => ((ii_col (col_muC a c i (c * m) col) u v).continuousOn_mul cx.continuousOn)
  -- the right side as a sum
  have eR : (1 / ((a:ℝ) / c)) * (∫ x in (0:ℝ)..1, ccPE a c h (c * m) col x * (x / ((a:ℝ) / c)))
      = ∑ j ∈ S, (c:ℝ) / (a:ℝ) ^ 2 * ((∫ x in (0:ℝ)..1, x * muC a c j (c * m) col x)
          + ∫ x in (0:ℝ)..1, x * muC a c (c - j) (c * m) col x) := by
    rw [← intervalIntegral.integral_const_mul]
    have e1 : ∀ x, 1 / ((a:ℝ) / c) * (ccPE a c h (c * m) col x * (x / ((a:ℝ) / c)))
        = ∑ j ∈ S, (c:ℝ) / (a:ℝ) ^ 2 * (x * muC a c j (c * m) col x
            + x * muC a c (c - j) (c * m) col x) := by
      intro x; unfold ccPE
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      field_simp
    simp_rw [e1]
    rw [intervalIntegral.integral_finsetSum (fun j _ => ((iμ j 0 1).add (iμ (c - j) 0 1)).const_mul _)]
    apply Finset.sum_congr rfl; intro j _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iμ j 0 1) (iμ (c - j) 0 1)]
  rw [eR]
  apply Finset.sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have n1 : ∀ i : ℕ, 0 ≤ ∫ x in (0:ℝ)..1, x * muC a c i (c * m) col x :=
    fun i => intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg hx.1 ((col_muC a c i (c * m) col).nonneg x))
  have hmono : ∀ i : ℕ, (∫ x in (0:ℝ)..mm, x * muC a c i (c * m) col x)
      ≤ ∫ x in (0:ℝ)..1, x * muC a c i (c * m) col x := fun i =>
    intervalIntegral.integral_mono_interval le_rfl hmm0 hmm
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall (fun x hx => by
        simp only [Pi.zero_apply]
        exact mul_nonneg (by linarith [hx.1]) ((col_muC a c i (c * m) col).nonneg x))))
      (iμ i 0 1)
  unfold μpC plC
  by_cases hσ : σ j = true
  · simp only [hσ, if_true]; linarith [hmono j, n1 (c - j)]
  · simp only [hσ, Bool.false_eq_true, if_false]; linarith [hmono (c - j), n1 j]


lemma BPC_orientG (S : Finset ℕ) (σ col : ℕ → Bool) (ω : ℝ) :
    BPC S (a:ℝ) (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ω
      = ∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
  unfold BPC μpC qpC fmC
  apply Finset.sum_congr rfl
  intro j _
  rw [BBx_orient (c * m) col σ j ω]



/-- `μ` made red on `[0, 3/4]` -/
def muR (μ : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 3 / 4 then 1 else μ x

lemma col_muR {μ : ℝ → ℝ} (hμ : Col μ) : Col (muR μ) := by
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const hμ.meas
  · unfold muR; split_ifs <;> simp [hμ.nonneg x]
  · unfold muR; split_ifs <;> simp [hμ.le_one x]

lemma muR_one {μ : ℝ → ℝ} {x : ℝ} (hx : x ≤ 3 / 4) : muR μ x = 1 := by
  unfold muR; simp [hx]

lemma muR_ge {μ : ℝ → ℝ} (hμ : Col μ) (x : ℝ) : μ x ≤ muR μ x := by
  unfold muR; split_ifs
  · exact hμ.le_one x
  · exact le_rfl

/-- the cost of making the multiples red on `[0, 3/4]` in the diagonal `T₃` term -/
lemma muR_cost {μ r : ℝ → ℝ} (hμ : Col μ) (hr : Col r) {Λ : ℝ} (hΛ : 0 < Λ) :
    (∫ ω in (0:ℝ)..(1 / Λ), muR μ (Λ * ω) * Q r ω)
      ≤ (∫ ω in (0:ℝ)..(1 / Λ), μ (Λ * ω) * Q r ω)
        + (1 / Λ) ^ 2 * Q (fun x => 1 - μ x) (3 / 4) := by
  have h0 : (0:ℝ) ≤ 1 / Λ := by positivity
  have hR := col_muR hμ
  have cQ := continuous_Q hr
  have iA : IntervalIntegrable (fun ω => muR μ (Λ * ω) * Q r ω) volume 0 (1 / Λ) :=
    (ii_col (col_scale hR Λ) 0 (1 / Λ)).mul_continuousOn cQ.continuousOn
  have iB : IntervalIntegrable (fun ω => μ (Λ * ω) * Q r ω) volume 0 (1 / Λ) :=
    (ii_col (col_scale hμ Λ) 0 (1 / Λ)).mul_continuousOn cQ.continuousOn
  have iD : IntervalIntegrable (fun ω => muR μ (Λ * ω) - μ (Λ * ω)) volume 0 (1 / Λ) :=
    (ii_col (col_scale hR Λ) 0 (1 / Λ)).sub (ii_col (col_scale hμ Λ) 0 (1 / Λ))
  have hpt : ∀ ω ∈ Icc (0:ℝ) (1 / Λ), muR μ (Λ * ω) * Q r ω
      ≤ μ (Λ * ω) * Q r ω + 1 / Λ * (muR μ (Λ * ω) - μ (Λ * ω)) := by
    intro ω hω
    have hd : 0 ≤ muR μ (Λ * ω) - μ (Λ * ω) := by linarith [muR_ge hμ (Λ * ω)]
    have hq0 : 0 ≤ Q r ω := Q_nonneg hr hω.1
    have hq1 : Q r ω ≤ 1 / Λ := (Q_le hr hω.1).trans hω.2
    nlinarith
  have hmono := intervalIntegral.integral_mono_on h0 iA (iB.add (iD.const_mul (1 / Λ))) hpt
  rw [intervalIntegral.integral_add iB (iD.const_mul _), intervalIntegral.integral_const_mul]
    at hmono
  -- the change of variables
  have hcv : (∫ ω in (0:ℝ)..(1 / Λ), (muR μ (Λ * ω) - μ (Λ * ω)))
      = 1 / Λ * ∫ x in (0:ℝ)..1, (muR μ x - μ x) := by
    have := intervalIntegral.integral_comp_mul_left (fun x => muR μ x - μ x) (ne_of_gt hΛ)
      (a := 0) (b := 1 / Λ)
    simp only [mul_zero] at this
    rw [this, show Λ * (1 / Λ) = 1 by field_simp, smul_eq_mul, one_div]
  have i1 : ∀ p q : ℝ, IntervalIntegrable (fun x => muR μ x - μ x) volume p q := fun p q =>
    (ii_col hR p q).sub (ii_col hμ p q)
  have hsplit : (∫ x in (0:ℝ)..1, (muR μ x - μ x)) = Q (fun x => 1 - μ x) (3 / 4) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1 0 (3 / 4)) (i1 (3 / 4) 1)]
    have e1 : (∫ x in (0:ℝ)..(3 / 4), (muR μ x - μ x)) = Q (fun x => 1 - μ x) (3 / 4) := by
      unfold Q
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [muR_one hx.2]
    have e2 : (∫ x in (3 / 4 : ℝ)..1, (muR μ x - μ x)) = 0 := by
      rw [show (0:ℝ) = ∫ x in (3 / 4 : ℝ)..1, (0:ℝ) by simp]
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le (by norm_num)] at hx
      unfold muR
      simp [not_le.mpr hx.1]
    rw [e1, e2, add_zero]
  rw [hcv, hsplit] at hmono
  have : 1 / Λ * (1 / Λ * Q (fun x => 1 - μ x) (3 / 4))
      = (1 / Λ) ^ 2 * Q (fun x => 1 - μ x) (3 / 4) := by ring
  linarith

/-- the `T₂` integrand identity: `min(x, R) + min((R − x)₊, B) = min(R, x + B)` -/
lemma T2_pt_id {x R B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) :
    min x R + min (max (R - x) 0) B = min R (x + B) := by
  rcases le_total x R with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    rcases le_total (R - x) B with h2 | h2
    · rw [min_eq_left h2, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h2, min_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith), min_eq_left (by linarith : R ≤ x + B)]
    simp [min_eq_left hB]

/-- **`T₂ + T₂'` from below:** the joint min on `[1, W]` and the plain `T₂` on `[W, L]`. -/
theorem T2_split_int {Y RP BP : ℝ → ℝ} (hY : Measurable Y) (hRP : Measurable RP)
    (hBP : Measurable BP) {W L Λ K : ℝ} (h1W : 1 ≤ W) (hWL : W ≤ L) (hLΛ : L ≤ Λ)
    (hb : ∀ ω ∈ Icc (1:ℝ) Λ, 0 ≤ RP ω ∧ RP ω ≤ K ∧ 0 ≤ BP ω ∧ BP ω ≤ K) :
    (∫ ω in (1:ℝ)..W, min (RP ω) (max (Y ω) 0 + BP ω))
        + (∫ ω in W..L, min (max (Y ω) 0) (RP ω))
      ≤ (∫ ω in (1:ℝ)..Λ, min (max (Y ω) 0) (RP ω))
        + (∫ ω in (1:ℝ)..Λ, min (max (RP ω - max (Y ω) 0) 0) (BP ω)) := by
  have h1L : 1 ≤ L := h1W.trans hWL
  have h1Λ : 1 ≤ Λ := h1L.trans hLΛ
  have mA : Measurable fun ω => min (max (Y ω) 0) (RP ω) := (hY.max measurable_const).min hRP
  have mB : Measurable fun ω => min (max (RP ω - max (Y ω) 0) 0) (BP ω) :=
    ((hRP.sub (hY.max measurable_const)).max measurable_const).min hBP
  have bA : ∀ ω ∈ Icc (1:ℝ) Λ, 0 ≤ min (max (Y ω) 0) (RP ω) ∧ min (max (Y ω) 0) (RP ω) ≤ K :=
    fun ω hω => ⟨le_min (le_max_right _ _) (hb ω hω).1, (min_le_right _ _).trans (hb ω hω).2.1⟩
  have bB : ∀ ω ∈ Icc (1:ℝ) Λ, 0 ≤ min (max (RP ω - max (Y ω) 0) 0) (BP ω)
      ∧ min (max (RP ω - max (Y ω) 0) 0) (BP ω) ≤ K :=
    fun ω hω => ⟨le_min (le_max_right _ _) (hb ω hω).2.2.1,
      (min_le_right _ _).trans (hb ω hω).2.2.2⟩
  have iA : ∀ p q, 1 ≤ p → p ≤ q → q ≤ Λ →
      IntervalIntegrable (fun ω => min (max (Y ω) 0) (RP ω)) volume p q := by
    intro p q hp hpq hq
    refine ii_of_bound_on mA hpq (C := K) (fun ω hω => ?_)
    have := bA ω ⟨hp.trans hω.1, hω.2.trans hq⟩
    rw [abs_of_nonneg this.1]; exact this.2
  have iB : ∀ p q, 1 ≤ p → p ≤ q → q ≤ Λ →
      IntervalIntegrable (fun ω => min (max (RP ω - max (Y ω) 0) 0) (BP ω)) volume p q := by
    intro p q hp hpq hq
    refine ii_of_bound_on mB hpq (C := K) (fun ω hω => ?_)
    have := bB ω ⟨hp.trans hω.1, hω.2.trans hq⟩
    rw [abs_of_nonneg this.1]; exact this.2
  have hWΛ : W ≤ Λ := hWL.trans hLΛ
  rw [← intervalIntegral.integral_add_adjacent_intervals (iA 1 W le_rfl h1W hWΛ)
      (iA W Λ h1W hWΛ le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (iA W L h1W hWL hLΛ)
      (iA L Λ h1L hLΛ le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (iB 1 W le_rfl h1W hWΛ)
      (iB W Λ h1W hWΛ le_rfl)]
  have eJ : (∫ ω in (1:ℝ)..W, min (RP ω) (max (Y ω) 0 + BP ω))
      = (∫ ω in (1:ℝ)..W, min (max (Y ω) 0) (RP ω))
        + ∫ ω in (1:ℝ)..W, min (max (RP ω - max (Y ω) 0) 0) (BP ω) := by
    rw [← intervalIntegral.integral_add (iA 1 W le_rfl h1W hWΛ) (iB 1 W le_rfl h1W hWΛ)]
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le h1W] at hω
    have hb' := hb ω ⟨hω.1, hω.2.trans hWΛ⟩
    exact (T2_pt_id (le_max_right _ _) hb'.2.2.1).symm
  have n1 : 0 ≤ ∫ ω in L..Λ, min (max (Y ω) 0) (RP ω) :=
    intervalIntegral.integral_nonneg hLΛ (fun ω hω => (bA ω ⟨h1L.trans hω.1, hω.2⟩).1)
  have n2 : 0 ≤ ∫ ω in W..Λ, min (max (RP ω - max (Y ω) 0) 0) (BP ω) :=
    intervalIntegral.integral_nonneg hWΛ (fun ω hω => (bB ω ⟨h1W.trans hω.1, hω.2⟩).1)
  rw [eJ]
  linarith

end AxayCO
