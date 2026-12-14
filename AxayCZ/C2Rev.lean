/-
  AxayCZ.C2Rev — the discrete–continuum comparison for a x + a y = 2 z (a odd) in the other
  direction, for the upper bound:  with the step data of `AxayCZ.C2DiscStep` (n = a²m, M = 2m),
        #mono(a²m)  ≤  8 m² · J2 + 10 a² m          (`disc_reduction2_rev`).
  Same bookkeeping as `disc_reduction2`, each block or cell bounded by the value at its other
  end (as in `Asym.DiscRev`); the blue pairs are at most the two class sums plus the last
  odd row (`S2_blue_le`).
-/
import AxayCZ.C2DiscMain
import Asym.DiscRev

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayC2

variable {a M m A : ℕ} {col : ℕ → Bool}

/-! ## Term 1 on `K` blocks, the other direction -/

theorem term1K_rev (hA : 1 ≤ A) (hm : 1 ≤ m) {K : ℕ} (hK : K ≤ m) :
    ∑ i ∈ range (A * K), (1 - fr col (i + 1)) * Gs col (A * K - (i + 1))
      ≤ (m:ℝ) ^ 2 * (∫ ω in (0:ℝ)..((K:ℝ) * A / m), BB (rd A (muS A m col) (qS A m col)) ω)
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
  have hbl : (A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - ((k:ℝ) + 1) * A / m))
      ≤ ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
        (1 - r ξ) * Q (fun x => 1 - r x) (X - ξ) := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun ξ => (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - ξ)) ?_]
    · have h := intervalIntegral.integral_mono_on hle
        (intervalIntegrable_const
          (c := (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (X - ((k:ℝ) + 1) * A / m)))
        ((intervalIntegrable_const (μ := volume)).mul_continuousOn hcQ.continuousOn)
        (fun ξ hξ => mul_le_mul_of_nonneg_left
          (Q_mono hb (by linarith [hξ.2])) (by linarith [rb_le_one (col := col) hA k]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : ((k:ℝ) + 1) * A / m - k * A / m = A / m := by ring
      rw [e] at h
      exact h
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hle] at hξ
    show (1 - r ξ) * _ = _
    rw [hr_def, rd_on_block hA hm hξ.1 hξ.2]
  have hQ : Q (fun x => 1 - r x) (X - ((k:ℝ) + 1) * A / m) = Gs col (A * (K - (k + 1))) / m := by
    have e : X - ((k:ℝ) + 1) * A / m = ((K - (k + 1) : ℕ) : ℝ) * A / m := by
      rw [hX, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, hr_def, Qb_blk hA hm]
  have hblock : (A:ℝ) * (1 - rb A col (k + 1)) = ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) := by
    rw [mul_sub, mul_one, rb_mul hA, Finset.sum_sub_distrib]; simp
  have hdisc : ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * K - (A * k + j + 1))
      ≤ (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (K - (k + 1)))
        + (A:ℝ) ^ 2 := by
    have h1 : ∀ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * K - (A * k + j + 1))
        ≤ (1 - fr col (A * k + j + 1)) * Gs col (A * (K - (k + 1)))
          + (1 - fr col (A * k + j + 1)) * A := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have e1 : A * (k + 1) = A * k + A := by ring
      have hkm : A * (k + 1) ≤ A * K := Nat.mul_le_mul_left A hk
      have hle' : A * (K - (k + 1)) ≤ A * K - (A * k + j + 1) := by
        rw [Nat.mul_sub]; omega
      have hG := Gs_le_add col hle'
      have hd : ((A * K - (A * k + j + 1) - A * (K - (k + 1)) : ℕ) : ℝ) ≤ A := by
        have : A * K - (A * k + j + 1) - A * (K - (k + 1)) ≤ A := by rw [Nat.mul_sub]; omega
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
  have hcomb : (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A col (k + 1))
        * Q (fun x => 1 - r x) (X - ((k:ℝ) + 1) * A / m)))
      = (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (K - (k + 1))) := by
    rw [hQ, ← hblock]; field_simp
  have hm2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hbl hm2
  calc ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * K - (A * k + j + 1))
      ≤ (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (K - (k + 1)))
          + (A:ℝ) ^ 2 := hdisc
    _ ≤ (m:ℝ) ^ 2 * (∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
          (1 - r ξ) * Q (fun x => 1 - r x) (X - ξ)) + (A:ℝ) ^ 2 := by
        rw [← hcomb]; linarith

/-! ## The blue pairs, from above -/

lemma sum_union_le_nonneg {s t : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- **the blue pairs are at most the two class sums plus the last row** -/
theorem S2_blue_le (N : ℕ) (col : ℕ → Bool) :
    ∑ p ∈ S2 N, (1 - fr col p.2) * (1 - fr col (2 * p.1 - p.2))
      ≤ ∑ i ∈ range N, (1 - fr (colE col) (i + 1)) * Gs (colE col) (N - (i + 1))
        + ∑ i ∈ range N, (1 - fr (colO col) (i + 1)) * Gs (colO col) (N - (i + 1))
        + 2 * (N:ℝ) := by
  rw [class_sum, class_sum]
  set ψ : ℕ × ℕ → ℝ := fun p => (1 - fr col p.2) * (1 - fr col (2 * p.1 - p.2)) with hψ
  have hψ0 : ∀ p, 0 ≤ ψ p := fun p =>
    mul_nonneg (by linarith [fr_le_one col p.2]) (by linarith [fr_le_one col (2 * p.1 - p.2)])
  have hψ1 : ∀ p, ψ p ≤ 1 := fun p => by
    simp only [hψ]
    have := fr_nonneg col p.2; have := fr_le_one col p.2
    have := fr_nonneg col (2 * p.1 - p.2); have := fr_le_one col (2 * p.1 - p.2)
    nlinarith
  set eM : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + p.2, 2 * p.1) with heM
  set oM : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + p.2 - 1, 2 * p.1 - 1) with hoM
  have memT : ∀ p ∈ solP 1 N, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ N := by
    intro p hp
    simp only [solP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, one_mul] at hp
    omega
  have hE : ∀ p ∈ solP 1 N, (1 - fr (colE col) p.1) * (1 - fr (colE col) p.2) = ψ (eM p) := by
    intro p hp
    have e : 2 * (p.1 + p.2) - 2 * p.1 = 2 * p.2 := by omega
    simp only [hψ, heM, e]; rfl
  have hO : ∀ p ∈ solP 1 N, (1 - fr (colO col) p.1) * (1 - fr (colO col) p.2) = ψ (oM p) := by
    intro p hp
    have := memT p hp
    have e : 2 * (p.1 + p.2 - 1) - (2 * p.1 - 1) = 2 * p.2 - 1 := by omega
    simp only [hψ, hoM, e]; rfl
  rw [Finset.sum_congr rfl hE, Finset.sum_congr rfl hO]
  have iE : Set.InjOn eM (solP 1 N) := by
    intro p hp q hq h
    simp only [heM, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have iO : Set.InjOn oM (solP 1 N) := by
    intro p hp q hq h
    have := memT p hp; have := memT q hq
    simp only [hoM, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  rw [← Finset.sum_image iE, ← Finset.sum_image iO]
  set X : Finset (ℕ × ℕ) := ({N} : Finset ℕ) ×ˢ Finset.range (2 * N) with hXdef
  have hsub : S2 N ⊆ ((solP 1 N).image eM ∪ (solP 1 N).image oM) ∪ X := by
    rintro ⟨t, x⟩ hw
    simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw
    obtain ⟨⟨⟨t1, t2⟩, x1, x2⟩, hx⟩ := hw
    obtain ⟨u, hu | hu⟩ := Nat.even_or_odd' x
    · refine Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(u, t - u), ?_, ?_⟩))
      · simp only [solP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, one_mul]; omega
      · simp only [heM, Prod.mk.injEq]; omega
    · by_cases htN : t < N
      · refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u + 1, t - u), ?_, ?_⟩))
        · simp only [solP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, one_mul]; omega
        · simp only [hoM, Prod.mk.injEq]; omega
      · refine Finset.mem_union_right _ ?_
        simp only [hXdef, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]; omega
  have h1 : ∑ p ∈ S2 N, ψ p ≤ ∑ p ∈ ((solP 1 N).image eM ∪ (solP 1 N).image oM) ∪ X, ψ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hψ0 w)
  have h2 := sum_union_le_nonneg (s := (solP 1 N).image eM ∪ (solP 1 N).image oM) (t := X) hψ0
  have h3 := sum_union_le_nonneg (s := (solP 1 N).image eM) (t := (solP 1 N).image oM) hψ0
  have h4 : ∑ p ∈ X, ψ p ≤ 2 * (N:ℝ) := by
    have := Finset.sum_le_sum (fun p (_ : p ∈ X) => hψ1 p)
    simp only [Finset.sum_const, hXdef, Finset.card_product, Finset.card_singleton,
      Finset.card_range, one_mul, nsmul_eq_mul, mul_one] at this
    push_cast at this
    linarith
  show ∑ p ∈ S2 N, ψ p ≤ _
  linarith

/-! ## Term 2, the other direction -/

lemma MQ_ge (hA : 1 ≤ A) (hm : 1 ≤ m) (c : ℕ → Bool) (s : ℕ) :
    Fs c s - A ≤ (m:ℝ) * Q (rd A (muS A m c) (qS A m c)) ((s:ℝ) / m) := by
  set r := rd A (muS A m c) (qS A m c) with hr_def
  have hr : Col r := col_rd_step hA m c
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hdm := Nat.div_add_mod s A
  have hmod := Nat.mod_lt s (show 0 < A by omega)
  set k := s / A with hk
  have hk1 : A * k ≤ s := by omega
  have h1 : Q r ((k:ℝ) * A / m) ≤ Q r (s / m) := by
    apply Q_mono hr
    have : (k:ℝ) * A ≤ s := by
      have : k * A ≤ s := by rw [mul_comm]; exact hk1
      exact_mod_cast this
    gcongr
  rw [hr_def, Q_blk hA hm k] at h1
  have h2 := Fs_le_add c hk1
  have h3 : ((s - A * k : ℕ) : ℝ) ≤ A := by
    have : s - A * k ≤ A := by omega
    exact_mod_cast this
  rw [← hr_def] at h1
  have h4 : Fs c (A * k) ≤ (m:ℝ) * Q r (s / m) := by
    have := mul_le_mul_of_nonneg_left h1 hm0.le
    rwa [mul_div_cancel₀ _ hm0.ne'] at this
  linarith

lemma cellQ_rev (hA : 1 ≤ A) (hm : 1 ≤ m) (c0 c1 : ℕ → Bool) (s : ℕ) :
    Fs c0 s + Fs c1 s - 2 * A - s - 1
      ≤ (m:ℝ) ^ 2 * ∫ ω in ((s:ℝ) / m)..(((s:ℝ) + 1) / m),
        (Q (rd A (muS A m c0) (qS A m c0)) ω + Q (rd A (muS A m c1) (qS A m c1)) ω - ω) := by
  set r0 := rd A (muS A m c0) (qS A m c0) with hr0d
  set r1 := rd A (muS A m c1) (qS A m c1) with hr1d
  have hr0 : Col r0 := col_rd_step hA m c0
  have hr1 : Col r1 := col_rd_step hA m c1
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hc : Continuous (fun ω => Q r0 ω + Q r1 ω - ω) :=
    ((continuous_Q hr0).add (continuous_Q hr1)).sub continuous_id
  have hle : (s:ℝ) / m ≤ ((s:ℝ) + 1) / m := by gcongr; linarith
  have h := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const
      (c := Q r0 ((s:ℝ) / m) + Q r1 ((s:ℝ) / m) - ((s:ℝ) + 1) / m))
    (hc.intervalIntegrable (μ := volume) _ _)
    (fun ω hω => by linarith [Q_mono hr0 hω.1, Q_mono hr1 hω.1, hω.2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have e : ((s:ℝ) + 1) / m - s / m = 1 / m := by ring
  rw [e] at h
  have h0 := MQ_ge hA hm c0 s
  have h1 := MQ_ge hA hm c1 s
  rw [← hr0d] at h0; rw [← hr1d] at h1
  have hM2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hM2
  have e2 : (m:ℝ) ^ 2 * (1 / m * (Q r0 ((s:ℝ) / m) + Q r1 ((s:ℝ) / m) - ((s:ℝ) + 1) / m))
      = m * Q r0 ((s:ℝ) / m) + m * Q r1 ((s:ℝ) / m) - (s + 1) := by
    field_simp
  linarith

lemma Fs_succ_le (c : ℕ → Bool) (t : ℕ) : Fs c (t + 1) ≤ Fs c t + 1 := by
  unfold Fs; rw [Finset.sum_range_succ]; linarith [fr_le_one c (t + 1)]

lemma free_cell_rev (ha : 1 ≤ a) {M : ℕ} (hM : 1 ≤ M) {s : ℕ} (hs : M ≤ s) :
    Dt a col s ≤ 2 * (M:ℝ) ^ 2 * Ic a M col s + (4 * a + 3) := by
  have hle : (s:ℝ) / M ≤ ((s:ℝ) + 1) / M := by gcongr; linarith
  unfold Ic
  rw [cell_const hle (fr col (a * (s + 1))) (fun ω h1 h2 => cc_free hM hs h1 h2)]
  have hI := cellQ_rev (A := a) (m := M) ha hM (colO col) (colE col) s
  rw [← rO, ← rE] at hI
  have hsp := Fs_split col s
  have hmo := Fs_succ_le (colO col) s
  have hf0 := fr_nonneg col (a * (s + 1))
  have hf1 := fr_le_one col (a * (s + 1))
  set f := fr col (a * (s + 1))
  set I := ∫ ω in ((s:ℝ) / M)..(((s:ℝ) + 1) / M), (Q (rO a M col) ω + Q (rE a M col) ω - ω)
  have hB : (2 * Fs col (2 * s + 1) - (2 * s + 1)) ≤ 2 * ((M:ℝ) ^ 2 * I) + (4 * a + 3) := by
    rw [hsp]; linarith
  unfold Dt
  have h1 := mul_le_mul_of_nonneg_left hB hf0
  have h2 : f * (4 * (a:ℝ) + 3) ≤ 4 * a + 3 := by
    have : (0:ℝ) ≤ 4 * a + 3 := by positivity
    nlinarith
  nlinarith

lemma pair_cells_rev (hao : Odd a) (ha : 1 ≤ a) (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    Dt a col (2 * k) + Dt a col (2 * k + 1)
      ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * (Ic a (2 * m) col (2 * k) + Ic a (2 * m) col (2 * k + 1))
        + (8 * a + 8) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hM0 : (0:ℝ) < ((2 * m : ℕ) : ℝ) := by push_cast; linarith
  set κ := (fr col (a * (2 * k + 1)) + fr col (a * (2 * k + 2))) / 2 with hκ
  have hc : ∀ ω, (k:ℝ) / m < ω → ω ≤ ((k:ℝ) + 1) / m → cc a (2 * m) col ω = κ :=
    fun ω h1 h2 => cc_pair hao ha hm hk h1 h2
  have e0 : (((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) = (k:ℝ) / m := by
    push_cast; field_simp
  have e1 : (((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) = ((k:ℝ) + 1) / m := by
    push_cast; field_simp; ring
  have e2 : (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) = (((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) := by
    push_cast; ring
  have hkm : (k:ℝ) / m ≤ (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) := by
    rw [← e0]; gcongr; linarith
  have hle0 : (((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) ≤ (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) := by
    gcongr; linarith
  have hle1 : (((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) := by
    gcongr; linarith
  have hI0 : Ic a (2 * m) col (2 * k) = κ * ∫ ω in ((((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω) := by
    unfold Ic
    apply cell_const hle0 κ
    intro ω h1 h2
    apply hc ω (by rw [← e0]; exact h1)
    have : (((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) ≤ ((k:ℝ) + 1) / m := by
      rw [e2, ← e1]; exact hle1
    linarith
  have hI1 : Ic a (2 * m) col (2 * k + 1) = κ * ∫ ω in ((((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω) := by
    unfold Ic
    apply cell_const hle1 κ
    intro ω h1 h2
    apply hc ω _ (by rw [← e1]; exact h2)
    have : (k:ℝ) / m ≤ (((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) := by
      rw [← e2]; exact hkm
    linarith
  have hJ0 := cellQ_rev (A := a) (m := 2 * m) ha (by omega) (colO col) (colE col) (2 * k)
  have hJ1 := cellQ_rev (A := a) (m := 2 * m) ha (by omega) (colO col) (colE col) (2 * k + 1)
  rw [← rO, ← rE] at hJ0 hJ1
  rw [hI0, hI1]
  set J0 := ∫ ω in ((((2 * k : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω)
  set J1 := ∫ ω in ((((2 * k + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))..((((2 * k + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ)),
      (Q (rO a (2 * m) col) ω + Q (rE a (2 * m) col) ω - ω)
  have s0 := Fs_split col (2 * k)
  have s1 := Fs_split col (2 * k + 1)
  have m1 := Fs_succ_le (colO col) (2 * k)
  have m2 := Fs_succ_le (colO col) (2 * k + 1)
  have m3 := Fs_mono (colE col) (show 2 * k ≤ 2 * k + 1 by omega)
  have m4 := Fs_succ_le (colE col) (2 * k)
  have ec : ((2 * k + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
  have fo0 := fr_nonneg col (a * (2 * k + 1)); have fo1 := fr_le_one col (a * (2 * k + 1))
  have fe0 := fr_nonneg col (a * (2 * k + 2)); have fe1 := fr_le_one col (a * (2 * k + 2))
  set fo := fr col (a * (2 * k + 1))
  set fe := fr col (a * (2 * k + 2))
  set M2 := ((2 * m : ℕ) : ℝ) ^ 2
  set Bs : ℝ := Fs (colO col) (2 * k) + Fs (colE col) (2 * k) - 2 * a - ((2 * k : ℕ) : ℝ) - 1
      + (Fs (colO col) (2 * k + 1) + Fs (colE col) (2 * k + 1) - 2 * a - ((2 * k + 1 : ℕ) : ℝ) - 1)
  have hJ : Bs ≤ M2 * J0 + M2 * J1 := by linarith
  have eD0 : Dt a col (2 * k) = fo * (2 * (Fs (colO col) (2 * k + 1) + Fs (colE col) (2 * k))
      - (2 * ((2 * k : ℕ) : ℝ) + 1)) := by
    unfold Dt; rw [s0]
  have eD1 : Dt a col (2 * k + 1) = fe * (2 * (Fs (colO col) (2 * k + 1 + 1) + Fs (colE col) (2 * k + 1))
      - (2 * ((2 * k + 1 : ℕ) : ℝ) + 1)) := by
    unfold Dt
    have : a * (2 * k + 1 + 1) = a * (2 * k + 2) := by ring
    rw [s1, this]
  have hBo : 2 * (Fs (colO col) (2 * k + 1) + Fs (colE col) (2 * k))
      - (2 * ((2 * k : ℕ) : ℝ) + 1) ≤ Bs + (4 * a + 4) := by
    simp only [Bs]; rw [ec]; linarith
  have hBe : 2 * (Fs (colO col) (2 * k + 1 + 1) + Fs (colE col) (2 * k + 1))
      - (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) ≤ Bs + (4 * a + 4) := by
    simp only [Bs]; rw [ec]; linarith
  rw [eD0, eD1]
  have hsum0 : 0 ≤ fo + fe := by linarith
  have k1 : 2 * M2 * (κ * J0 + κ * J1) = (fo + fe) * (M2 * J0 + M2 * J1) := by
    rw [hκ]; ring
  rw [k1]
  have k2 := mul_le_mul_of_nonneg_left hJ hsum0
  have k3 := mul_le_mul_of_nonneg_left hBo fo0
  have k4 := mul_le_mul_of_nonneg_left hBe fe0
  have ha0 : (0:ℝ) ≤ a := by positivity
  nlinarith

/-- **term 2, the other direction** -/
theorem term2c2_rev (hao : Odd a) (ha : 2 ≤ a) (hm : 1 ≤ m) :
    ∑ s ∈ range (a * m), Dt a col s
      ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * ∑ s ∈ range (a * m), Ic a (2 * m) col s
        + 6 * (a:ℝ) * ((a:ℝ) * m) := by
  obtain ⟨R, hR⟩ : ∃ R, a * m = 2 * m + R := ⟨a * m - 2 * m, by
    have : 2 * m ≤ a * m := Nat.mul_le_mul_right m ha
    omega⟩
  have hRr : (R:ℝ) = (a:ℝ) * m - 2 * m := by
    have : ((a * m : ℕ) : ℝ) = ((2 * m + R : ℕ) : ℝ) := by rw [hR]
    push_cast at this; linarith
  rw [hR, Finset.sum_range_add, Finset.sum_range_add, sum_range_blocks 2 m, sum_range_blocks 2 m]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  have hP : ∑ k ∈ range m, (Dt a col (2 * k) + Dt a col (2 * k + 1))
      ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2
          * ∑ k ∈ range m, (Ic a (2 * m) col (2 * k) + Ic a (2 * m) col (2 * k + 1))
        + (m:ℝ) * (8 * a + 8) := by
    calc _ ≤ ∑ k ∈ range m, (2 * ((2 * m : ℕ) : ℝ) ^ 2
          * (Ic a (2 * m) col (2 * k) + Ic a (2 * m) col (2 * k + 1)) + (8 * a + 8)) :=
          Finset.sum_le_sum (fun k hk => pair_cells_rev hao (by omega) hm (Finset.mem_range.mp hk))
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
  have hF : ∑ i ∈ range R, Dt a col (2 * m + i)
      ≤ 2 * ((2 * m : ℕ) : ℝ) ^ 2 * ∑ i ∈ range R, Ic a (2 * m) col (2 * m + i)
        + (R:ℝ) * (4 * a + 3) := by
    calc _ ≤ ∑ i ∈ range R, (2 * ((2 * m : ℕ) : ℝ) ^ 2 * Ic a (2 * m) col (2 * m + i)
          + (4 * a + 3)) :=
          Finset.sum_le_sum (fun i _ => free_cell_rev (by omega) (by omega) (by omega))
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
  rw [mul_add]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hfin : (m:ℝ) * (8 * a + 8) + (R:ℝ) * (4 * a + 3) ≤ 6 * (a:ℝ) * ((a:ℝ) * m) := by
    rw [hRr]; nlinarith
  linarith

/-! ## The comparison -/

/-- **Lemma 0 for c = 2, the other direction** (`n = a²m`) -/
theorem disc_reduction2_rev (hao : Odd a) (ha : 3 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (AxayCZ.monoC a 2 (a * a * m) col : ℝ)
      ≤ 8 * (m:ℝ) ^ 2 * J2 a (muO a (2 * m) col) (qO a (2 * m) col)
          (muS a (2 * m) (colE col)) (qS a (2 * m) (colE col)) (rhoS a (2 * m) col)
        + 10 * ((a:ℝ) ^ 2 * m) := by
  set M := 2 * m with hMdef
  have ha1 : 1 ≤ a := by omega
  have hM : 1 ≤ M := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  have hMr : ((M : ℕ) : ℝ) = 2 * m := by rw [hMdef]; push_cast; ring
  have h0 : Col (rO a M col) := col_rd_step ha1 M (colO col)
  have h1 : Col (rE a M col) := col_rd_step ha1 M (colE col)
  have hX : (a:ℝ) / 2 = ((a * m : ℕ) : ℝ) / M := by rw [hMr]; push_cast; field_simp
  have hX' : (a:ℝ) / 2 = ((m : ℕ) : ℝ) * a / M := by rw [hMr]; field_simp
  have hφ : Continuous (fun ω => Q (rO a M col) ω + Q (rE a M col) ω - ω) :=
    ((continuous_Q h0).add (continuous_Q h1)).sub continuous_id
  have hcc : ∀ u v, IntervalIntegrable
      (fun ω => cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω)) volume u v :=
    fun u v => (ii_of_bound (C := 1) (cc_meas a M col) (fun ω => cc_abs ω) u v).mul_continuousOn
      hφ.continuousOn
  have hX0 : (0:ℝ) ≤ a / 2 := by positivity
  have hBB0 : IntervalIntegrable (BB (rO a M col)) volume 0 (a / 2) :=
    ii_of_bound_on (measurable_BB h0) hX0 (C := a / 2) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h0 hω.1)]; exact (BB_le h0 hω.1).trans hω.2)
  have hBB1 : IntervalIntegrable (BB (rE a M col)) volume 0 (a / 2) :=
    ii_of_bound_on (measurable_BB h1) hX0 (C := a / 2) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg h1 hω.1)]; exact (BB_le h1 hω.1).trans hω.2)
  have hJ : J2 a (muO a M col) (qO a M col) (muS a M (colE col)) (qS a M (colE col)) (rhoS a M col)
      = ((∫ ω in (0:ℝ)..(a / 2), BB (rO a M col) ω) + ∫ ω in (0:ℝ)..(a / 2), BB (rE a M col) ω) / 2
        + ∫ ω in (0:ℝ)..(a / 2), cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω) := by
    unfold J2
    rw [rdO (by omega) M col]
    have e : ∀ ω, cost2 (a:ℝ) (avg (muO a M col) (muS a M (colE col))) (rhoS a M col)
        (rO a M col) (rE a M col) ω
        = (BB (rO a M col) ω + BB (rE a M col) ω) / 2
          + cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω) := by
      intro ω; rw [cost2_split h0 h1]; rfl
    show ∫ ω in (0:ℝ)..(a / 2), cost2 (a:ℝ) (avg (muO a M col) (muS a M (colE col))) (rhoS a M col)
        (rO a M col) (rE a M col) ω = _
    simp_rw [e]
    rw [intervalIntegral.integral_add ((hBB0.add hBB1).div_const 2) (hcc 0 (a / 2)),
      intervalIntegral.integral_div, intervalIntegral.integral_add hBB0 hBB1]
  have hT0 := term1K_rev (col := colO col) (A := a) (m := M) ha1 hM (K := m) (by omega)
  have hT1 := term1K_rev (col := colE col) (A := a) (m := M) ha1 hM (K := m) (by omega)
  rw [← hX'] at hT0 hT1
  have hT2 := term2c2_rev (col := col) hao (by omega) hm
  have hcells := int_cellsN (M := M) (a * m) (hcc)
  rw [← hX] at hcells
  have hdec := mono2_decomp hao (by omega) (a * a * m) col
  have hN : a * a * m / a = a * m := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left (a * m) (by omega)
  rw [hN] at hdec
  have hS := S2_blue_le (a * m) col
  have hIc : ∑ s ∈ range (a * m), Ic a M col s
      = ∫ ω in (0:ℝ)..(a / 2), cc a M col ω * (Q (rO a M col) ω + Q (rE a M col) ω - ω) := by
    rw [hcells]; rfl
  rw [hMdef] at hIc
  rw [← hIc] at hJ
  have hDt : ∑ s ∈ range (a * m), Dt a col s
      = ∑ t ∈ range (a * m), fr col (a * (t + 1)) * (2 * Fs col (2 * t + 1) - (2 * t + 1)) := rfl
  have hM2 : ((2 * m : ℕ) : ℝ) ^ 2 = 4 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hT2
  have hM2' : ((M : ℕ) : ℝ) ^ 2 = 4 * (m:ℝ) ^ 2 := by rw [hMr]; ring
  rw [hM2'] at hT0 hT1
  rw [hJ]
  rw [← rO] at hT0; rw [← rE] at hT1
  rw [← hDt] at hdec
  have ham : ((a * m : ℕ) : ℝ) ≤ (a:ℝ) ^ 2 * m := by
    push_cast
    have : (1:ℝ) ≤ a := by exact_mod_cast ha1
    have h1 : (a:ℝ) ≤ (a:ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hm0.le]
  push_cast at hS ham
  linarith

end AxayC2
