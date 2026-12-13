/-
  AxayCZ.C2DiscStep — the discrete–continuum comparison for a x + a y = 2 z (a odd ≥ 3).

  n = a²m, scale M = 2m.  Class O: odd numbers x = 2u − 1;  class E: even numbers x = 2u.
  In each class the reindexed integers u fall into blocks of a (block k = 2a(k−1) < x ≤ 2ak),
  and each block holds exactly one multiple of a: a(2k − 1) (class O) and 2ak (class E).
  The continuum datum is the c = 1 step colouring of `Asym.DiscStep` per class (scale M),
  except that the class-O multiple colour μ_O is read at the true multiple a(2k − 1);
  this leaves the block average unchanged (`rdO`).  Then
        8 m² · J2  ≤  #mono + 7 a² m.
-/
import AxayCZ.C2DiscCount
import AxayCZ.C2Main
import Asym.DiscBound

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayC2

variable {a M m A : ℕ} {col : ℕ → Bool}

/-! ## The class-O datum -/

/-- the non-multiples of block `k` of class O (the multiple is the index `a/2`) -/
def offB (a : ℕ) (c : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ j ∈ (range a).erase (a / 2), fr c (a * (k - 1) + j + 1)

def muO (a M : ℕ) (col : ℕ → Bool) (ξ : ℝ) : ℝ :=
  if blk a M ξ = 0 then muS a M (colO col) ξ
  else fr (colO col) (a * (blk a M ξ - 1) + a / 2 + 1)

def qO (a M : ℕ) (col : ℕ → Bool) (ξ : ℝ) : ℝ :=
  if blk a M ξ = 0 then qS a M (colO col) ξ
  else offB a (colO col) (blk a M ξ) / ((a:ℝ) - 1)

lemma meas_blk0 (a M : ℕ) : MeasurableSet {ξ : ℝ | blk a M ξ = 0} :=
  (measurable_blk a M) (measurableSet_singleton 0)

lemma col_muO (a M : ℕ) (col : ℕ → Bool) : Col (muO a M col) := by
  refine ⟨?_, fun ξ => ?_, fun ξ => ?_⟩
  · exact Measurable.ite (meas_blk0 a M) (col_muS a M (colO col)).meas
      ((measurable_from_nat (f := fun k => fr (colO col) (a * (k - 1) + a / 2 + 1))).comp
        (measurable_blk a M))
  · unfold muO; split_ifs
    · exact (col_muS a M _).nonneg ξ
    · exact fr_nonneg _ _
  · unfold muO; split_ifs
    · exact (col_muS a M _).le_one ξ
    · exact fr_le_one _ _

lemma offB_nonneg (a : ℕ) (c : ℕ → Bool) (k : ℕ) : 0 ≤ offB a c k :=
  Finset.sum_nonneg (fun _ _ => fr_nonneg _ _)

lemma offB_le (ha : 1 ≤ a) (c : ℕ → Bool) (k : ℕ) : offB a c k ≤ (a:ℝ) - 1 := by
  unfold offB
  have h := Finset.sum_le_sum
    (fun j (_ : j ∈ (range a).erase (a / 2)) => fr_le_one c (a * (k - 1) + j + 1))
  rw [Finset.sum_const, Finset.card_erase_of_mem (by simp; omega), card_range,
    nsmul_eq_mul, mul_one, Nat.cast_sub ha] at h
  simpa using h

lemma col_qO (ha : 2 ≤ a) (M : ℕ) (col : ℕ → Bool) : Col (qO a M col) := by
  have ha1 : (0:ℝ) < (a:ℝ) - 1 := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  refine ⟨?_, fun ξ => ?_, fun ξ => ?_⟩
  · exact Measurable.ite (meas_blk0 a M) (col_qS a M (colO col)).meas
      ((measurable_from_nat (f := fun k => offB a (colO col) k / ((a:ℝ) - 1))).comp
        (measurable_blk a M))
  · unfold qO; split_ifs
    · exact (col_qS a M _).nonneg ξ
    · exact div_nonneg (offB_nonneg _ _ _) ha1.le
  · unfold qO; split_ifs
    · exact (col_qS a M _).le_one ξ
    · rw [div_le_one ha1]; exact offB_le (by omega) _ _

/-- the class-O datum has the block averages of the class-O step colouring -/
lemma rdO (ha : 2 ≤ a) (M : ℕ) (col : ℕ → Bool) :
    rd (a:ℝ) (muO a M col) (qO a M col) = rd a (muS a M (colO col)) (qS a M (colO col)) := by
  funext ξ
  by_cases h : blk a M ξ = 0
  · simp only [rd, muO, qO, h, if_true]
  · have hk : 1 ≤ blk a M ξ := Nat.one_le_iff_ne_zero.mpr h
    have e1 : rd (a:ℝ) (muS a M (colO col)) (qS a M (colO col)) ξ
        = rb a (colO col) (blk a M ξ) := by
      unfold rd muS qS; exact rd_blk (by omega) hk
    rw [e1]
    simp only [rd, muO, qO, h, if_false]
    have hsum : fr (colO col) (a * (blk a M ξ - 1) + a / 2 + 1) + offB a (colO col) (blk a M ξ)
        = ∑ j ∈ range a, fr (colO col) (a * (blk a M ξ - 1) + j + 1) := by
      unfold offB
      exact Finset.add_sum_erase (range a)
        (fun j => fr (colO col) (a * (blk a M ξ - 1) + j + 1)) (by simp; omega)
    unfold rb
    have ha0 : (a:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have ha1 : (a:ℝ) ≠ 0 := by
      have : (2:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    rw [← hsum]; field_simp

/-- the class-O multiple of block `k + 1` is `a(2k + 1)` -/
lemma muO_blk (hao : Odd a) {k : ℕ} {ξ : ℝ} (hb : blk a M ξ = k + 1) :
    muO a M col ξ = fr col (a * (2 * k + 1)) := by
  have ho : a % 2 = 1 := Nat.odd_iff.mp hao
  simp only [muO, hb, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k)]
  show fr col (2 * (a * k + a / 2 + 1) - 1) = _
  obtain ⟨P, hP⟩ : ∃ P, P = a * k := ⟨_, rfl⟩
  have e : 2 * (a * k + a / 2 + 1) - 1 = a * (2 * k + 1) := by
    rw [← hP, show a * (2 * k + 1) = 2 * P + a by rw [hP]; ring]; omega
  rw [e]

lemma muE_blk {k : ℕ} {ξ : ℝ} (hb : blk a M ξ = k + 1) :
    muS a M (colE col) ξ = fr col (a * (2 * k + 2)) := by
  simp only [muS, hb]
  show fr col (2 * (a * (k + 1))) = _
  rw [show 2 * (a * (k + 1)) = a * (2 * k + 2) by ring]

/-! ## The colour of the sums -/

/-- colour of the sum `ω` -/
def cc (a M : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then avg (muO a M col) (muS a M (colE col)) ((a:ℝ) / 2 * ω) else rhoS a M col ω

lemma cc_meas (a M : ℕ) (col : ℕ → Bool) : Measurable (cc a M col) := by
  unfold cc
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    ((Col.avg (col_muO a M col) (col_muS a M (colE col))).meas.comp
      (measurable_id.const_mul _))
    (col_rhoS a M col).meas

lemma cc_abs (ω : ℝ) : |cc a M col ω| ≤ 1 := by
  have h := Col.avg (col_muO a M col) (col_muS a M (colE col))
  have hr := col_rhoS a M col
  unfold cc
  split_ifs
  · rw [abs_of_nonneg (h.nonneg _)]; exact h.le_one _
  · rw [abs_of_nonneg (hr.nonneg _)]; exact hr.le_one _

lemma cc_free (hM : 1 ≤ M) {s : ℕ} (hs : M ≤ s) {ω : ℝ} (h1 : (s:ℝ) / M < ω)
    (h2 : ω ≤ ((s:ℝ) + 1) / M) : cc a M col ω = fr col (a * (s + 1)) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hω : ¬ ω ≤ 1 := by
    have : (1:ℝ) ≤ s / M := by
      rw [le_div_iff₀ hM0]; have : (M:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    linarith
  simp only [cc, if_neg hω]
  exact cS_on_cell hM h1 h2

lemma cc_pair (hao : Odd a) (ha : 1 ≤ a) (hm : 1 ≤ m) {k : ℕ} (hk : k < m) {ω : ℝ}
    (h1 : (k:ℝ) / m < ω) (h2 : ω ≤ ((k:ℝ) + 1) / m) :
    cc a (2 * m) col ω = (fr col (a * (2 * k + 1)) + fr col (a * (2 * k + 2))) / 2 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hω : ω ≤ 1 := by
    have : ((k:ℝ) + 1) / m ≤ 1 := by
      rw [div_le_one hm0]; have : k + 1 ≤ m := hk
      exact_mod_cast this
    linarith
  have hb : blk a (2 * m) ((a:ℝ) / 2 * ω) = k + 1 := by
    apply blk_eq ha (by omega)
    · push_cast
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hm0] at h1
      nlinarith
    · push_cast
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hm0] at h2
      nlinarith
  simp only [cc, if_pos hω, avg]
  rw [muO_blk hao hb, muE_blk hb]

/-! ## Splitting the cost -/

lemma cost2_split {χ ρ r0 r1 : ℝ → ℝ} (h0 : Col r0) (h1 : Col r1) (b ω : ℝ) :
    cost2 b χ ρ r0 r1 ω
      = BB2 r0 r1 ω + (if ω ≤ 1 then χ (b / 2 * ω) else ρ ω) * (Q r0 ω + Q r1 ω - ω) := by
  have h := RR2_sub_BB2 h0 h1 ω
  rw [Q_avg h0 h1] at h
  unfold cost2
  split_ifs
  · linear_combination (χ (b / 2 * ω)) * h
  · linear_combination (ρ ω) * h

/-! ## Interval bookkeeping -/

lemma int_blocksK (hm : 1 ≤ m) (K : ℕ) {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) :
    ∫ x in (0:ℝ)..((K:ℝ) * A / m)
      , f x = ∑ k ∈ range K, ∫ x in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m), f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => (k:ℝ) * A / m) (n := K) (fun k _ => hf _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div] at h
  exact h.symm

lemma int_cellsN (N : ℕ) {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) :
    ∫ x in (0:ℝ)..((N:ℝ) / M), f x
      = ∑ s ∈ range N, ∫ x in ((s:ℝ) / M)..(((s:ℝ) + 1) / M), f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun s : ℕ => (s:ℝ) / M) (n := N) (fun k _ => hf _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div] at h
  exact h.symm

/-! ## Term 1 on `K` blocks -/

theorem term1K (hA : 1 ≤ A) (hm : 1 ≤ m) {K : ℕ} (hK : K ≤ m) :
    (m:ℝ) ^ 2 * ∫ ω in (0:ℝ)..((K:ℝ) * A / m), BB (rd A (muS A m col) (qS A m col)) ω
      ≤ ∑ i ∈ range (A * K), (1 - fr col (i + 1)) * Gs col (A * K - (i + 1))
        + (A:ℝ) ^ 2 * K := by
  set r := rd A (muS A m col) (qS A m col) with hr_def
  have hr : Col r := col_rd_step hA m col
  have hb : Col (fun x => 1 - r x) := hr.compl
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set X : ℝ := (K:ℝ) * A / m with hX
  have hX0 : 0 ≤ X := by positivity
  have hF : ∫ ω in (0:ℝ)..X, BB r ω
      = ∫ ξ in (0:ℝ)..X, (1 - r ξ) * Q (fun x => 1 - r x) (X - ξ) :=
    int_RR_tri hb hX0
  have hcQ : Continuous (fun ξ => Q (fun x => 1 - r x) (X - ξ)) :=
    (continuous_Q hb).comp (continuous_const.sub continuous_id)
  have hi : ∀ u v, IntervalIntegrable (fun ξ => (1 - r ξ) * Q (fun x => 1 - r x) (X - ξ))
      volume u v := fun u v => (ii_col hb u v).mul_continuousOn hcQ.continuousOn
  rw [hF, hX, int_blocksK hm K hi, Finset.mul_sum]
  rw [sum_range_blocks A K (fun i => (1 - fr col (i + 1)) * Gs col (A * K - (i + 1)))]
  have hAm : (A:ℝ) ^ 2 * K = ∑ k ∈ range K, (A:ℝ) ^ 2 := by simp; ring
  rw [hAm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  simp only [Finset.mem_range] at hk
  have hle : (k:ℝ) * A / m ≤ ((k:ℝ) + 1) * A / m := by gcongr; linarith
  have hbl : ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
        (1 - r ξ) * Q (fun x => 1 - r x) (X - ξ)
      ≤ (A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - k * A / m)) := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun ξ => (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - ξ)) ?_]
    · have h := intervalIntegral.integral_mono_on hle
        ((intervalIntegrable_const (μ := volume)).mul_continuousOn hcQ.continuousOn)
        (intervalIntegrable_const
          (c := (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - k * A / m)))
        (fun ξ hξ => mul_le_mul_of_nonneg_left
          (Q_mono hb (by linarith [hξ.1])) (by linarith [rb_le_one (col := col) hA k]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : ((k:ℝ) + 1) * A / m - k * A / m = A / m := by ring
      rw [e] at h
      exact h
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hle] at hξ
    show (1 - r ξ) * _ = _
    rw [hr_def, rd_on_block hA hm hξ.1 hξ.2]
  have hQ : Q (fun x => 1 - r x) (X - k * A / m) = Gs col (A * (K - k)) / m := by
    have e : X - k * A / m = ((K - k : ℕ) : ℝ) * A / m := by
      rw [hX, Nat.cast_sub hk.le]; ring
    rw [e, hr_def, Qb_blk hA hm]
  have hblock : (A:ℝ) * (1 - rb A col (k + 1)) = ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) := by
    rw [mul_sub, mul_one, rb_mul hA, Finset.sum_sub_distrib]; simp
  have hdisc : (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (K - k))
      ≤ ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * K - (A * k + j + 1))
        + (A:ℝ) ^ 2 := by
    have h1 : ∀ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * (K - k))
        ≤ (1 - fr col (A * k + j + 1)) * Gs col (A * K - (A * k + j + 1))
          + (1 - fr col (A * k + j + 1)) * A := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hkm : A * k + j + 1 ≤ A * K := by
        have : A * (k + 1) ≤ A * K := Nat.mul_le_mul_left A hk
        nlinarith
      have hle' : A * K - (A * k + j + 1) ≤ A * (K - k) := by
        rw [Nat.mul_sub]; omega
      have hG := Gs_le_add col hle'
      have hd : ((A * (K - k) - (A * K - (A * k + j + 1)) : ℕ) : ℝ) ≤ A := by
        have : A * (K - k) - (A * K - (A * k + j + 1)) ≤ A := by rw [Nat.mul_sub]; omega
        exact_mod_cast this
      have hg0 : 0 ≤ 1 - fr col (A * k + j + 1) := by linarith [fr_le_one col (A * k + j + 1)]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hg0
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at h2
    rw [Finset.sum_mul]
    have h3 : ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * (A:ℝ) ≤ (A:ℝ) ^ 2 := by
      rw [← Finset.sum_mul]
      have := sum_range_gr_le col (A * k) A
      have := sum_range_gr_nonneg col (A * k) A
      nlinarith
    linarith
  have hcomb : (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - k * A / m)))
      = (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (K - k)) := by
    rw [hQ, ← hblock]; field_simp
  have hm2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  calc (m:ℝ) ^ 2 * ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
          (1 - r ξ) * Q (fun x => 1 - r x) (X - ξ)
      ≤ (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - k * A / m))) :=
        mul_le_mul_of_nonneg_left hbl hm2
    _ = (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (K - k)) := hcomb
    _ ≤ _ := hdisc

/-! ## Term 2: the sums -/

/-- red mass up to the next block end -/
lemma MQ_le (hA : 1 ≤ A) (hm : 1 ≤ m) (c : ℕ → Bool) (s : ℕ) :
    (m:ℝ) * Q (rd A (muS A m c) (qS A m c)) (((s:ℝ) + 1) / m) ≤ Fs c s + A := by
  set r := rd A (muS A m c) (qS A m c) with hr_def
  have hr : Col r := col_rd_step hA m c
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hdm := Nat.div_add_mod (s + A) A
  have hmod := Nat.mod_lt (s + A) (show 0 < A by omega)
  set k := (s + A) / A with hk
  have hk1 : s + 1 ≤ A * k := by omega
  have hk2 : A * k ≤ s + A := by omega
  have h1 : Q r (((s:ℝ) + 1) / m) ≤ Q r ((k:ℝ) * A / m) := by
    apply Q_mono hr
    have : ((s:ℝ) + 1) ≤ (k:ℝ) * A := by
      have : (s + 1 : ℕ) ≤ k * A := by rw [mul_comm]; exact hk1
      exact_mod_cast this
    gcongr
  rw [hr_def, Q_blk hA hm k] at h1
  have h2 := Fs_le_add c (show s ≤ A * k by omega)
  have h3 : ((A * k - s : ℕ) : ℝ) ≤ A := by
    have : A * k - s ≤ A := by omega
    exact_mod_cast this
  rw [← hr_def] at h1
  have h4 : (m:ℝ) * Q r (((s:ℝ) + 1) / m) ≤ Fs c (A * k) := by
    have := mul_le_mul_of_nonneg_left h1 hm0.le
    rwa [mul_div_cancel₀ _ hm0.ne'] at this
  linarith

/-- the integral of `Q₀ + Q₁ − ω` over a sum cell -/
lemma cellQ (hA : 1 ≤ A) (hm : 1 ≤ m) (c0 c1 : ℕ → Bool) (s : ℕ) :
    (m:ℝ) ^ 2 * ∫ ω in ((s:ℝ) / m)..(((s:ℝ) + 1) / m),
        (Q (rd A (muS A m c0) (qS A m c0)) ω + Q (rd A (muS A m c1) (qS A m c1)) ω - ω)
      ≤ Fs c0 s + Fs c1 s + 2 * A - s := by
  set r0 := rd A (muS A m c0) (qS A m c0) with hr0d
  set r1 := rd A (muS A m c1) (qS A m c1) with hr1d
  have hr0 : Col r0 := col_rd_step hA m c0
  have hr1 : Col r1 := col_rd_step hA m c1
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hc : Continuous (fun ω => Q r0 ω + Q r1 ω - ω) :=
    ((continuous_Q hr0).add (continuous_Q hr1)).sub continuous_id
  have hle : (s:ℝ) / m ≤ ((s:ℝ) + 1) / m := by gcongr; linarith
  have h := intervalIntegral.integral_mono_on hle (hc.intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const
      (c := Q r0 (((s:ℝ) + 1) / m) + Q r1 (((s:ℝ) + 1) / m) - s / m))
    (fun ω hω => by linarith [Q_mono hr0 hω.2, Q_mono hr1 hω.2, hω.1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have e : ((s:ℝ) + 1) / m - s / m = 1 / m := by ring
  rw [e] at h
  have h0 := MQ_le hA hm c0 s
  have h1 := MQ_le hA hm c1 s
  rw [← hr0d] at h0; rw [← hr1d] at h1
  have hM2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hM2
  have e2 : (m:ℝ) ^ 2 * (1 / m * (Q r0 (((s:ℝ) + 1) / m) + Q r1 (((s:ℝ) + 1) / m) - s / m))
      = m * Q r0 (((s:ℝ) + 1) / m) + m * Q r1 (((s:ℝ) + 1) / m) - s := by
    field_simp
  linarith

lemma cell_const {f c : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (κ : ℝ)
    (hc : ∀ ω, u < ω → ω ≤ v → c ω = κ) :
    ∫ ω in u..v, c ω * f ω = κ * ∫ ω in u..v, f ω := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ω hω => ?_)
  rw [Set.uIoc_of_le huv] at hω
  rw [hc ω hω.1 hω.2]

lemma Fs_split (col : ℕ → Bool) (s : ℕ) :
    Fs col (2 * s + 1) = Fs (colO col) (s + 1) + Fs (colE col) s := by
  induction s with
  | zero => simp [Fs]; rfl
  | succ s ih =>
    have h1 : Fs col (2 * (s + 1) + 1)
        = Fs col (2 * s + 1) + fr col (2 * s + 2) + fr col (2 * s + 3) := by
      unfold Fs
      rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
    have h2 : Fs (colO col) (s + 1 + 1) = Fs (colO col) (s + 1) + fr col (2 * s + 3) := by
      unfold Fs
      rw [Finset.sum_range_succ]
      congr 1
    have h3 : Fs (colE col) (s + 1) = Fs (colE col) s + fr col (2 * s + 2) := by
      unfold Fs
      rw [Finset.sum_range_succ]
      congr 1
    rw [h1, h2, h3, ih]; ring

end AxayC2
