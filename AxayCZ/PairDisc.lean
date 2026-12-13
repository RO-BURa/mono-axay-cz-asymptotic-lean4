/-
  AxayCZ.PairDisc — the residue pair (j, c − j) of a x + a y = c z in the continuum.
  Two colour densities r, s:  RRx r s ω = ∫₀^ω r(ξ) s(ω − ξ),  BBx = RRx (1 − r) (1 − s).
  Fubini on the triangle and the block comparison of `AxayC2.term1K` for two colourings.
-/
import AxayCZ.PairCount
import AxayCZ.COMain

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {r s : ℝ → ℝ}

def RRx (r s : ℝ → ℝ) (ω : ℝ) : ℝ := ∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ)
def BBx (r s : ℝ → ℝ) (ω : ℝ) : ℝ := RRx (fun x => 1 - r x) (fun x => 1 - s x) ω

def Tx (r s : ℝ → ℝ) (ω ξ : ℝ) : ℝ := if ξ ≤ ω then r ξ * s (ω - ξ) else 0

lemma Tx_meas (hr : Col r) (hs : Col s) : Measurable (fun p : ℝ × ℝ => Tx r s p.1 p.2) := by
  unfold Tx
  refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
  exact (hr.meas.comp measurable_snd).mul (hs.meas.comp (measurable_fst.sub measurable_snd))

lemma Tx_abs (hr : Col r) (hs : Col s) (ω ξ : ℝ) : |Tx r s ω ξ| ≤ 1 := by
  unfold Tx; split_ifs
  · exact abs_mul_le_one (hr.abs_le ξ) (hs.abs_le (ω - ξ))
  · simp

lemma Tx_int_ξ (hr : Col r) (hs : Col s) {X ω : ℝ} (hω0 : 0 ≤ ω) (hωX : ω ≤ X) :
    ∫ ξ in (0:ℝ)..X, Tx r s ω ξ = RRx r s ω := by
  have hi : ∀ u v, IntervalIntegrable (fun ξ => Tx r s ω ξ) volume u v := fun u v =>
    ii_of_bound ((Tx_meas hr hs).comp (measurable_const.prodMk measurable_id))
      (fun ξ => Tx_abs hr hs ω ξ) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ω) (hi ω X)]
  have h2 : ∫ ξ in ω..X, Tx r s ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hωX] at hξ
    simp only [Tx]; rw [if_neg (by linarith [hξ.1])]
  rw [h2, add_zero]
  unfold RRx
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hω0] at hξ
  simp only [Tx]; rw [if_pos hξ.2]

lemma Tx_int_ω (hr : Col r) (hs : Col s) {X ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξX : ξ ≤ X) :
    ∫ ω in (0:ℝ)..X, Tx r s ω ξ = r ξ * Q s (X - ξ) := by
  have hi : ∀ u v, IntervalIntegrable (fun ω => Tx r s ω ξ) volume u v := fun u v =>
    ii_of_bound ((Tx_meas hr hs).comp (measurable_id.prodMk measurable_const))
      (fun ω => Tx_abs hr hs ω ξ) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ξ) (hi ξ X)]
  have h1 : ∫ ω in (0:ℝ)..ξ, Tx r s ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    filter_upwards [(Set.countable_singleton ξ).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le hξ0] at hmem
    have hne : ω ≠ ξ := by simpa using hω
    have hlt : ω < ξ := lt_of_le_of_ne hmem.2 hne
    simp only [Tx]; rw [if_neg (by linarith)]
  have h2 : ∫ ω in ξ..X, Tx r s ω ξ = ∫ ω in ξ..X, r ξ * s (ω - ξ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le hξX] at hω
    simp only [Tx]; rw [if_pos hω.1.le]
  rw [h1, h2, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => s x) ξ, sub_self]
  rfl

/-- **Fubini on the triangle** for two densities -/
theorem int_RRx_tri (hr : Col r) (hs : Col s) {X : ℝ} (hX : 0 ≤ X) :
    ∫ ω in (0:ℝ)..X, RRx r s ω = ∫ ξ in (0:ℝ)..X, r ξ * Q s (X - ξ) := by
  have e1 : ∫ ω in (0:ℝ)..X, RRx r s ω = ∫ ω in (0:ℝ)..X, ∫ ξ in (0:ℝ)..X, Tx r s ω ξ := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le hX] at hω
    exact (Tx_int_ξ hr hs hω.1 hω.2).symm
  have hsw : ∫ ω in (0:ℝ)..X, ∫ ξ in (0:ℝ)..X, Tx r s ω ξ
      = ∫ ξ in (0:ℝ)..X, ∫ ω in (0:ℝ)..X, Tx r s ω ξ := by
    apply intervalIntegral_intervalIntegral_swap
    refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      refine ENNReal.mul_ne_top ?_ ?_ <;>
        · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · exact (Tx_meas hr hs).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun p => by
        simpa [Real.norm_eq_abs, Function.uncurry] using Tx_abs hr hs p.1 p.2)
  rw [e1, hsw]
  apply intervalIntegral.integral_congr
  intro ξ hξ
  rw [Set.uIcc_of_le hX] at hξ
  exact Tx_int_ω hr hs hξ.1 hξ.2

lemma measurable_RRx (hr : Col r) (hs : Col s) : Measurable (RRx r s) := by
  unfold RRx
  exact measurable_pint (F := fun ξ ω => r ξ * s (ω - ξ))
    ((hr.meas.comp measurable_snd).mul (hs.meas.comp (measurable_fst.sub measurable_snd)))

lemma RRx_nonneg (hr : Col r) (hs : Col s) {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ RRx r s ω :=
  intervalIntegral.integral_nonneg hω (fun _ _ => mul_nonneg (hr.nonneg _) (hs.nonneg _))

lemma RRx_le (hr : Col r) (hs : Col s) {ω : ℝ} (hω : 0 ≤ ω) : RRx r s ω ≤ ω := by
  have hi : IntervalIntegrable (fun ξ => r ξ * s (ω - ξ)) volume 0 ω :=
    ii_of_bound (hr.meas.mul (hs.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hr.abs_le ξ) (hs.abs_le (ω - ξ))) 0 ω
  have h : RRx r s ω ≤ ∫ ξ in (0:ℝ)..ω, (1:ℝ) :=
    intervalIntegral.integral_mono_on hω hi intervalIntegrable_const
      (fun _ _ => mul_le_one_of (hr.le_one _) (hs.nonneg _) (hs.le_one _))
  simpa using h

variable {A m : ℕ}

/-- **term 1 for two colourings** -/
theorem term1P (c1 c2 : ℕ → Bool) (hA : 1 ≤ A) (hm : 1 ≤ m) {K : ℕ} (hK : K ≤ m) :
    (m:ℝ) ^ 2 * ∫ ω in (0:ℝ)..((K:ℝ) * A / m),
        BBx (rd A (muS A m c1) (qS A m c1)) (rd A (muS A m c2) (qS A m c2)) ω
      ≤ ∑ i ∈ range (A * K), (1 - fr c1 (i + 1)) * Gs c2 (A * K - (i + 1))
        + (A:ℝ) ^ 2 * K := by
  set r := rd A (muS A m c1) (qS A m c1) with hr_def
  set s := rd A (muS A m c2) (qS A m c2) with hs_def
  have hr : Col r := col_rd_step hA m c1
  have hs : Col s := col_rd_step hA m c2
  have hb : Col (fun x => 1 - r x) := hr.compl
  have hbs : Col (fun x => 1 - s x) := hs.compl
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set X : ℝ := (K:ℝ) * A / m with hX
  have hX0 : 0 ≤ X := by positivity
  have hF : ∫ ω in (0:ℝ)..X, BBx r s ω
      = ∫ ξ in (0:ℝ)..X, (1 - r ξ) * Q (fun x => 1 - s x) (X - ξ) :=
    int_RRx_tri hb hbs hX0
  have hcQ : Continuous (fun ξ => Q (fun x => 1 - s x) (X - ξ)) :=
    (continuous_Q hbs).comp (continuous_const.sub continuous_id)
  have hi : ∀ u v, IntervalIntegrable (fun ξ => (1 - r ξ) * Q (fun x => 1 - s x) (X - ξ))
      volume u v := fun u v => (ii_col hb u v).mul_continuousOn hcQ.continuousOn
  rw [hF, hX, int_blocksK hm K hi, Finset.mul_sum]
  rw [sum_range_blocks A K (fun i => (1 - fr c1 (i + 1)) * Gs c2 (A * K - (i + 1)))]
  have hAm : (A:ℝ) ^ 2 * K = ∑ k ∈ range K, (A:ℝ) ^ 2 := by simp; ring
  rw [hAm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  simp only [Finset.mem_range] at hk
  have hle : (k:ℝ) * A / m ≤ ((k:ℝ) + 1) * A / m := by gcongr; linarith
  have hbl : ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
        (1 - r ξ) * Q (fun x => 1 - s x) (X - ξ)
      ≤ (A / m) * ((1 - rb A c1 (k + 1)) * Q (fun x => 1 - s x) (X - k * A / m)) := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun ξ => (1 - rb A c1 (k + 1)) * Q (fun x => 1 - s x) (X - ξ)) ?_]
    · have h := intervalIntegral.integral_mono_on hle
        ((intervalIntegrable_const (μ := volume)).mul_continuousOn hcQ.continuousOn)
        (intervalIntegrable_const
          (c := (1 - rb A c1 (k + 1)) * Q (fun x => 1 - s x) (X - k * A / m)))
        (fun ξ hξ => mul_le_mul_of_nonneg_left
          (Q_mono hbs (by linarith [hξ.1])) (by linarith [rb_le_one (col := c1) hA k]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : ((k:ℝ) + 1) * A / m - k * A / m = A / m := by ring
      rw [e] at h
      exact h
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hle] at hξ
    show (1 - r ξ) * _ = _
    rw [hr_def, rd_on_block hA hm hξ.1 hξ.2]
  have hQ : Q (fun x => 1 - s x) (X - k * A / m) = Gs c2 (A * (K - k)) / m := by
    have e : X - k * A / m = ((K - k : ℕ) : ℝ) * A / m := by
      rw [hX, Nat.cast_sub hk.le]; ring
    rw [e, hs_def, Qb_blk hA hm]
  have hblock : (A:ℝ) * (1 - rb A c1 (k + 1)) = ∑ j ∈ range A, (1 - fr c1 (A * k + j + 1)) := by
    rw [mul_sub, mul_one, rb_mul hA, Finset.sum_sub_distrib]; simp
  have hdisc : (∑ j ∈ range A, (1 - fr c1 (A * k + j + 1))) * Gs c2 (A * (K - k))
      ≤ ∑ j ∈ range A, (1 - fr c1 (A * k + j + 1)) * Gs c2 (A * K - (A * k + j + 1))
        + (A:ℝ) ^ 2 := by
    have h1 : ∀ j ∈ range A, (1 - fr c1 (A * k + j + 1)) * Gs c2 (A * (K - k))
        ≤ (1 - fr c1 (A * k + j + 1)) * Gs c2 (A * K - (A * k + j + 1))
          + (1 - fr c1 (A * k + j + 1)) * A := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hkm : A * k + j + 1 ≤ A * K := by
        have : A * (k + 1) ≤ A * K := Nat.mul_le_mul_left A hk
        nlinarith
      have hle' : A * K - (A * k + j + 1) ≤ A * (K - k) := by
        rw [Nat.mul_sub]; omega
      have hG := Gs_le_add c2 hle'
      have hd : ((A * (K - k) - (A * K - (A * k + j + 1)) : ℕ) : ℝ) ≤ A := by
        have : A * (K - k) - (A * K - (A * k + j + 1)) ≤ A := by rw [Nat.mul_sub]; omega
        exact_mod_cast this
      have hg0 : 0 ≤ 1 - fr c1 (A * k + j + 1) := by linarith [fr_le_one c1 (A * k + j + 1)]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hg0
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at h2
    rw [Finset.sum_mul]
    have h3 : ∑ j ∈ range A, (1 - fr c1 (A * k + j + 1)) * (A:ℝ) ≤ (A:ℝ) ^ 2 := by
      rw [← Finset.sum_mul]
      have := sum_range_gr_le c1 (A * k) A
      have := sum_range_gr_nonneg c1 (A * k) A
      nlinarith
    linarith
  have hcomb : (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A c1 (k + 1)) * Q (fun x => 1 - s x) (X - k * A / m)))
      = (∑ j ∈ range A, (1 - fr c1 (A * k + j + 1))) * Gs c2 (A * (K - k)) := by
    rw [hQ, ← hblock]; field_simp
  have hm2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  calc (m:ℝ) ^ 2 * ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
          (1 - r ξ) * Q (fun x => 1 - s x) (X - ξ)
      ≤ (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A c1 (k + 1)) * Q (fun x => 1 - s x) (X - k * A / m))) :=
        mul_le_mul_of_nonneg_left hbl hm2
    _ = (∑ j ∈ range A, (1 - fr c1 (A * k + j + 1))) * Gs c2 (A * (K - k)) := hcomb
    _ ≤ _ := hdisc

/-! ## The interleaved colouring of a residue pair -/

/-- odd places carry the class `j`, even places the class `c − j` -/
def colI (c j : ℕ) (col : ℕ → Bool) (w : ℕ) : Bool :=
  if w % 2 = 1 then col (c * ((w + 1) / 2 - 1) + j) else col (c * (w / 2 - 1) + (c - j))

lemma colO_I (c j : ℕ) (col : ℕ → Bool) (i : ℕ) :
    colO (colI c j col) (i + 1) = colJ c j col i := by
  unfold colO colI colJ
  have h1 : (2 * (i + 1) - 1) % 2 = 1 := by omega
  have h2 : (2 * (i + 1) - 1 + 1) / 2 - 1 = i := by omega
  rw [if_pos h1, h2]

lemma colE_I (c j : ℕ) (col : ℕ → Bool) (i : ℕ) :
    colE (colI c j col) (i + 1) = colJ c (c - j) col i := by
  unfold colE colI colJ
  have h1 : ¬ (2 * (i + 1)) % 2 = 1 := by omega
  have h2 : 2 * (i + 1) / 2 - 1 = i := by omega
  rw [if_neg h1, h2]

lemma frO_I (c j : ℕ) (col : ℕ → Bool) (i : ℕ) :
    fr (colO (colI c j col)) (i + 1) = fr (colJ c j col) i := by
  unfold fr; rw [colO_I]

lemma frE_I (c j : ℕ) (col : ℕ → Bool) (i : ℕ) :
    fr (colE (colI c j col)) (i + 1) = fr (colJ c (c - j) col) i := by
  unfold fr; rw [colE_I]

lemma FsO_I (c j : ℕ) (col : ℕ → Bool) (t : ℕ) :
    Fs (colO (colI c j col)) t = FJ c j col t := by
  unfold Fs FJ; exact Finset.sum_congr rfl (fun i _ => frO_I c j col i)

lemma FsE_I (c j : ℕ) (col : ℕ → Bool) (t : ℕ) :
    Fs (colE (colI c j col)) t = FJ c (c - j) col t := by
  unfold Fs FJ; exact Finset.sum_congr rfl (fun i _ => frE_I c j col i)

/-- triangle reindexing -/
lemma sum_tri (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ t ∈ range N, ∑ i ∈ range (t + 1), φ i (t - i)
      = ∑ i ∈ range N, ∑ l ∈ range (N - i), φ i l := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => ∑ l ∈ range (N + 1 - i), φ i l)]
    have e : ∀ i ∈ range N, ∑ l ∈ range (N + 1 - i), φ i l
        = ∑ l ∈ range (N - i), φ i l + φ i (N - i) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [show N + 1 - i = N - i + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_range_succ (fun i => φ i (N - i))]
    simp; ring

/-- the term-1 sum of the interleaved colouring is at most the blue pair sum -/
lemma term1_le_BP (c j : ℕ) (col : ℕ → Bool) (N : ℕ) :
    ∑ i ∈ range N, (1 - fr (colO (colI c j col)) (i + 1))
        * Gs (colE (colI c j col)) (N - (i + 1))
      ≤ ∑ t ∈ range N, BP c j col (t + 1) := by
  unfold BP
  simp only [Nat.add_sub_cancel]
  rw [sum_tri N (fun i l => (1 - fr (colJ c j col) i) * (1 - fr (colJ c (c - j) col) l))]
  apply Finset.sum_le_sum
  intro i hi
  rw [frO_I, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by linarith [fr_le_one (colJ c j col) i])
  unfold Gs
  simp only [frE_I]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x; simp only [Finset.mem_range]; omega
  · intro l _ _; linarith [fr_le_one (colJ c (c - j) col) l]

/-- the continuum cost of the residue pair `(j, c − j)` -/
def JnuP (a c m j : ℕ) (col : ℕ → Bool) : ℝ :=
  ∫ ω in (0:ℝ)..((a:ℝ) / c),
    (BBx (rO a (c * m) (colI c j col)) (rE a (c * m) (colI c j col)) ω
      + ccG a c m col ω * (Q (rO a (c * m) (colI c j col)) ω
          + Q (rE a (c * m) (colI c j col)) ω - ω))

/-- **the discrete reduction of a residue pair** (`n = a² m`, scale `M = c m`) -/
theorem pair_reduction {a c m j : ℕ} (hc : 1 ≤ c) (ha : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    ((c * m : ℕ) : ℝ) ^ 2 * JnuP a c m j col
      ≤ (cntP a c j (a * m) col : ℝ) + 7 * ((a:ℝ) ^ 2 * m) := by
  set M := c * m with hMdef
  set X := colI c j col with hXd
  have ha1 : 1 ≤ a := by omega
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hMr : ((M : ℕ) : ℝ) = c * m := by rw [hMdef]; push_cast; ring
  have h0 : Col (rO a M X) := col_rd_step ha1 M (colO X)
  have h1 : Col (rE a M X) := col_rd_step ha1 M (colE X)
  have hX : (a:ℝ) / c = ((a * m : ℕ) : ℝ) / M := by rw [hMr]; push_cast; field_simp
  have hX' : (a:ℝ) / c = ((m : ℕ) : ℝ) * a / M := by rw [hMr]; field_simp
  have hφ : Continuous (fun ω => Q (rO a M X) ω + Q (rE a M X) ω - ω) :=
    ((continuous_Q h0).add (continuous_Q h1)).sub continuous_id
  have hcG := col_ccG a c m col
  have hcc : ∀ u v, IntervalIntegrable
      (fun ω => ccG a c m col ω * (Q (rO a M X) ω + Q (rE a M X) ω - ω)) volume u v :=
    fun u v => (ii_of_bound (C := 1) hcG.meas (fun ω => by
      rw [abs_of_nonneg (hcG.nonneg ω)]; exact hcG.le_one ω) u v).mul_continuousOn
      hφ.continuousOn
  have hX0 : (0:ℝ) ≤ a / c := by positivity
  have hBBx : IntervalIntegrable (BBx (rO a M X) (rE a M X)) volume 0 (a / c) := by
    have hb0 := h0.compl; have hb1 := h1.compl
    refine ii_of_bound_on (C := a / c) (measurable_RRx hb0 hb1) hX0 (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := hω.1
    rw [abs_of_nonneg (RRx_nonneg hb0 hb1 hω0)]
    exact (RRx_le hb0 hb1 hω0).trans hω.2
  have hJ : JnuP a c m j col
      = (∫ ω in (0:ℝ)..(a / c), BBx (rO a M X) (rE a M X) ω)
        + ∫ ω in (0:ℝ)..(a / c),
            ccG a c m col ω * (Q (rO a M X) ω + Q (rE a M X) ω - ω) := by
    unfold JnuP
    rw [intervalIntegral.integral_add hBBx (hcc 0 (a / c))]
  -- term 1
  have hT1 := term1P (colO X) (colE X) (A := a) (m := M) ha1 hM (K := m)
    (by rw [hMdef]; nlinarith)
  rw [← hX'] at hT1
  have hT1' : ((M:ℕ):ℝ) ^ 2 * ∫ ω in (0:ℝ)..(a / c), BBx (rO a M X) (rE a M X) ω
      ≤ ∑ i ∈ range (a * m), (1 - fr (colO X) (i + 1)) * Gs (colE X) (a * m - (i + 1))
        + (a:ℝ) ^ 2 * m := hT1
  have hBP := term1_le_BP c j col (a * m)
  rw [← hXd] at hBP
  -- term 2
  have hT2 := term2X (col := col) (X := X) ha hc hm
  rw [← hMdef] at hT2
  have hcells := int_cellsN (M := M) (a * m) hcc
  rw [← hX] at hcells
  have hIc : ∑ s ∈ range (a * m), IcX a c m col X s
      = ∫ ω in (0:ℝ)..(a / c),
          ccG a c m col ω * (Q (rO a M X) ω + Q (rE a M X) ω - ω) := by
    rw [hcells]; rfl
  rw [hIc] at hT2
  have hDt : ∀ s ∈ range (a * m), DtX a col X s
      ≤ 2 * (fr col (a * (s + 1))
          * (FJ c j col (s + 1) + FJ c (c - j) col (s + 1) - ((s:ℝ) + 1))) + 1 := by
    intro s _
    unfold DtX
    rw [Fs_split, FsO_I, FsE_I]
    have hmono : FJ c (c - j) col s ≤ FJ c (c - j) col (s + 1) := by
      unfold FJ; rw [Finset.sum_range_succ]; linarith [fr_nonneg (colJ c (c - j) col) s]
    have f0 := fr_nonneg col (a * (s + 1)); have f1 := fr_le_one col (a * (s + 1))
    push_cast
    nlinarith
  have hDs := Finset.sum_le_sum hDt
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hDs
  have hdec := cntP_decomp a c j (a * m) col
  rw [hJ]
  have ham : ((a * m : ℕ) : ℝ) ≤ (a:ℝ) ^ 2 * m := by
    have h1a : (1:ℝ) ≤ a := by exact_mod_cast ha1
    have := mul_le_mul_of_nonneg_right h1a (show (0:ℝ) ≤ a * m by positivity)
    push_cast; nlinarith
  rw [mul_add]
  have e2 : ((M:ℕ):ℝ) ^ 2 * ∫ ω in (0:ℝ)..(a / c),
        ccG a c m col ω * (Q (rO a M X) ω + Q (rE a M X) ω - ω)
      ≤ (∑ s ∈ range (a * m), DtX a col X s + 11 * (a:ℝ) * ((a:ℝ) * m)) / 2 := by linarith
  have e3 : ((a * m : ℕ) : ℝ) = (a:ℝ) * m := by push_cast; ring
  rw [e3] at hDs ham
  linarith

end AxayCO
