/-
  AxayCZ.C2LemmaR — **Lemma 5.3′** for a x + a y = 2 z: red on a long initial segment is expensive.

  If a ≥ 64, L ∈ [a/32, a/16], Blue_{q̄}[0,L] ≤ L/32 and Blue_{q̄}[0,1/16] ≤ 1/1024
  (q̄ the mean of the two classes), then JK ≥ L²/(64a²) = L²/(256 λ²), λ = a/2.
  The blue multiples of each class in A = [L/4, L/2] pair up inside their class; the mass bound
  for the mean comes from convexity, ½(N₀² + N₁²) ≥ N̄².
-/
import AxayCZ.CKLemmaH

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {μ q μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a Λ : ℝ}

/-- `RR2 ≥ ω − 2(ω/a + Blue_{q̄}[0,ω])` -/
lemma RR2_ge_blueK (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 1 ≤ a)
    {ω : ℝ} (hω0 : 0 ≤ ω) :
    ω - 2 * (ω / a + (ω - Q (avg q0 q1) ω)) ≤ RR2 (rd a μ0 q0) (rd a μ1 q1) ω := by
  have h0 := Col.rd ha hμ0 hq0
  have h1 := Col.rd ha hμ1 hq1
  have k := RR2_ge h0 h1 hω0
  rw [Q_avg h0 h1] at k
  have b0 := blue_rd_le ha hμ0 hq0 hω0
  have b1 := blue_rd_le ha hμ1 hq1 hω0
  rw [Q_avg hq0 hq1]
  linarith

set_option maxHeartbeats 4000000 in
/-- one class: the blue multiples in `A = (L/4, L/2)` make blue sums in `[L/2, L]` -/
lemma blueA_windowK (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {L : ℝ} (hL0 : 0 < L) :
    ∃ g : ℝ → ℝ, (∀ ω ∈ Icc (L / 2) L, g ω ≤ BB (rd a μ q) ω) ∧
      (∀ ω, 0 ≤ ω → g ω ≤ L / 4) ∧ IntervalIntegrable g volume (L / 2) L ∧
      (∫ x in (L / 4)..(L / 2), (1 - μ x)) ^ 2 / a ^ 2 ≤ ∫ ω in (L / 2)..L, g ω := by
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  set νA : ℝ → ℝ := fun x => if L / 4 < x ∧ x < L / 2 then 1 - μ x else 0 with hνA
  have hνA_m : Measurable νA :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) (measurable_const.sub hμ.meas) measurable_const
  have hνA0 : ∀ x, 0 ≤ νA x := by
    intro x; simp only [hνA]; split_ifs
    · linarith [hμ.le_one x]
    · exact le_rfl
  have hνA1 : ∀ x, νA x ≤ 1 := by
    intro x; simp only [hνA]; split_ifs
    · linarith [hμ.nonneg x]
    · norm_num
  have hνAc : Col νA := ⟨hνA_m, hνA0, hνA1⟩
  have hνA_le : ∀ x, νA x ≤ 1 - μ x := by
    intro x; simp only [hνA]; split_ifs
    · exact le_rfl
    · linarith [hμ.le_one x]
  have hνA_out1 : ∀ x, x ≤ L / 4 → νA x = 0 := by
    intro x hx; simp only [hνA]; rw [if_neg (by intro h; linarith [h.1])]
  have hνA_out2 : ∀ x, L / 2 ≤ x → νA x = 0 := by
    intro x hx; simp only [hνA]; rw [if_neg (by intro h; linarith [h.2])]
  set NA := ∫ x in (L / 4)..(L / 2), (1 - μ x) with hNA
  have hNA_eq : ∫ x in (L / 4)..(L / 2), νA x = NA := by
    rw [hNA]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (L / 2)).ae_notMem volume] with x hx hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hne : x ≠ L / 2 := by simpa using hx
    simp only [hνA]; rw [if_pos ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
  set g₂ : ℝ → ℝ := fun ω => (1 / a ^ 2) * ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) with hg₂
  have hconv_le : ∀ ω, 0 ≤ ω → ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) ≤ L / 4 := by
    intro ω hω
    by_cases hωL : ω ≤ L / 4
    · have : ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le hω] at hξ
        simp only; rw [hνA_out1 ξ (by linarith [hξ.2]), zero_mul]
      rw [this]; linarith
    · push_neg at hωL
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω 0 (L / 4))
        (ii_conv hνAc ω (L / 4) ω)]
      have h1 : ∫ ξ in (0:ℝ)..(L / 4), νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ
        simp only; rw [hνA_out1 ξ hξ.2, zero_mul]
      have h2 : ∫ ξ in (L / 4)..ω, νA ξ * νA (ω - ξ) ≤ ∫ ξ in (L / 4)..ω, νA ξ := by
        apply intervalIntegral.integral_mono_on hωL.le (ii_conv hνAc ω _ _) (ii_col hνAc _ _)
        intro ξ _; have := hνA0 ξ; have := hνA1 (ω - ξ); have := hνA0 (ω - ξ); nlinarith
      have h3 : ∫ ξ in (L / 4)..ω, νA ξ ≤ L / 4 := by
        by_cases hω2 : ω ≤ L / 2
        · have : ∫ ξ in (L / 4)..ω, νA ξ ≤ ∫ ξ in (L / 4)..ω, (1:ℝ) :=
            intervalIntegral.integral_mono_on hωL.le (ii_col hνAc _ _) intervalIntegrable_const
              (fun ξ _ => hνA1 ξ)
          simp at this; linarith
        · push_neg at hω2
          rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc (L / 4) (L / 2))
            (ii_col hνAc (L / 2) ω)]
          have : ∫ ξ in (L / 2)..ω, νA ξ = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
            intro ξ hξ; rw [Set.uIcc_of_le hω2.le] at hξ; exact hνA_out2 ξ hξ.1
          have h4 : ∫ ξ in (L / 4)..(L / 2), νA ξ ≤ ∫ ξ in (L / 4)..(L / 2), (1:ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (ii_col hνAc _ _) intervalIntegrable_const
              (fun ξ _ => hνA1 ξ)
          simp at h4; linarith
      linarith
  have hBBpt : ∀ ω ∈ Icc (L / 2) L, g₂ ω ≤ BB r ω := by
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    simp only [hg₂]; unfold BB RR
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hω0 ((ii_conv hνAc ω 0 ω).const_mul _)
      (ii_conv hr.compl ω 0 ω)
    intro ξ _
    have k1 : νA ξ / a ≤ 1 - r ξ := le_trans (by gcongr; exact hνA_le ξ)
      (one_sub_rd_ge ha hμ hq ξ)
    have k2 : νA (ω - ξ) / a ≤ 1 - r (ω - ξ) := le_trans (by gcongr; exact hνA_le (ω - ξ))
      (one_sub_rd_ge ha hμ hq (ω - ξ))
    have e : 1 / a ^ 2 * (νA ξ * νA (ω - ξ)) = (νA ξ / a) * (νA (ω - ξ) / a) := by
      field_simp
    rw [e]
    exact mul_le_mul k1 k2 (by have := hνA0 (ω - ξ); positivity) (by linarith [hr.le_one ξ])
  have hgle : ∀ ω, 0 ≤ ω → g₂ ω ≤ L / 4 := by
    intro ω hω0
    have hconv0 : 0 ≤ ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) :=
      intervalIntegral.integral_nonneg hω0 (fun ξ _ => mul_nonneg (hνA0 _) (hνA0 _))
    have hc := hconv_le ω hω0
    have : 1 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    simp only [hg₂]
    nlinarith
  have hg₂i : IntervalIntegrable g₂ volume (L / 2) L := by
    refine ii_of_bound_on ?_ (by linarith) (C := L) (fun ω hω => ?_)
    · exact (measurable_pint (F := fun ξ ω => νA ξ * νA (ω - ξ))
        ((hνA_m.comp measurable_snd).mul (hνA_m.comp (measurable_fst.sub measurable_snd)))).const_mul _
    · have hω0 : 0 ≤ ω := by linarith [hω.1]
      have hconv0 : 0 ≤ ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) :=
        intervalIntegral.integral_nonneg hω0 (fun ξ _ => mul_nonneg (hνA0 _) (hνA0 _))
      have hc := hconv_le ω hω0
      have : 1 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      simp only [hg₂]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
  have hI2 : NA ^ 2 / a ^ 2 ≤ ∫ ω in (L / 2)..L, g₂ ω := by
    have hA : ∀ ω ∈ uIcc (L / 2) L, g₂ ω = (1 / a ^ 2) * ∫ ξ in (L / 4)..(L / 2), νA ξ * νA (ω - ξ) := by
      intro ω hω
      rw [Set.uIcc_of_le (by linarith)] at hω
      simp only [hg₂]; congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω 0 (L / 4))
          (ii_conv hνAc ω (L / 4) ω),
        ← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω (L / 4) (L / 2))
          (ii_conv hνAc ω (L / 2) ω)]
      have h1 : ∫ ξ in (0:ℝ)..(L / 4), νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ
        simp only; rw [hνA_out1 ξ hξ.2, zero_mul]
      have h3 : ∫ ξ in (L / 2)..ω, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le hω.1] at hξ
        simp only; rw [hνA_out2 ξ hξ.1, zero_mul]
      rw [h1, h3]; ring
    rw [intervalIntegral.integral_congr hA, intervalIntegral.integral_const_mul,
      intervalIntegral_intervalIntegral_swap]
    · have hin : ∀ ξ ∈ uIcc (L / 4) (L / 2), ∫ ω in (L / 2)..L, νA ξ * νA (ω - ξ) = νA ξ * NA := by
        intro ξ hξ
        rw [Set.uIcc_of_le (by linarith)] at hξ
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
          (fun u => νA u) ξ]
        congr 1
        rw [← hNA_eq,
          ← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc (L / 2 - ξ) (L / 4))
            (ii_col hνAc (L / 4) (L - ξ)),
          ← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc (L / 4) (L / 2))
            (ii_col hνAc (L / 2) (L - ξ))]
        have z1 : ∫ u in (L / 2 - ξ)..(L / 4), νA u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
          intro u hu; rw [Set.uIcc_of_le (by linarith [hξ.1])] at hu
          exact hνA_out1 u hu.2
        have z2 : ∫ u in (L / 2)..(L - ξ), νA u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
          intro u hu; rw [Set.uIcc_of_le (by linarith [hξ.2])] at hu
          exact hνA_out2 u hu.1
        rw [z1, z2]; ring
      rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_mul_const, hNA_eq]
      rw [div_eq_mul_inv, one_div]; nlinarith [sq_nonneg NA]
    · refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
      · rw [Measure.volume_eq_prod, Measure.prod_prod]
        refine ENNReal.mul_ne_top ?_ ?_ <;>
          · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      · exact ((hνA_m.comp measurable_snd).mul
          (hνA_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun p => by
          simpa [Real.norm_eq_abs, Function.uncurry] using
            abs_mul_le_one (hνAc.abs_le p.2) (hνAc.abs_le (p.1 - p.2)))
  exact ⟨g₂, hBBpt, hgle, hg₂i, hI2⟩

set_option maxHeartbeats 4000000 in
/-- **Lemma 5.3′** -/
theorem lemmaR2K (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 64 ≤ a) (hΛ1 : 1 ≤ Λ) (hΛa : 2 * Λ ≤ a) {L : ℝ} (hL1 : Λ / 16 ≤ L) (hL2 : L ≤ Λ / 8)
    (hblL : L - Q (avg q0 q1) L ≤ L / 32)
    (hbl16 : 1 / 16 - Q (avg q0 q1) (1 / 16) ≤ 1 / 1024) :
    L ^ 2 / (64 * a ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set r0 := rd a μ0 q0 with hr0def
  set r1 := rd a μ1 q1 with hr1def
  have hr0 : Col r0 := Col.rd ha1 hμ0 hq0
  have hr1 : Col r1 := Col.rd ha1 hμ1 hq1
  set χ := avg μ0 μ1 with hχdef
  have hχ : Col χ := Col.avg hμ0 hμ1
  have hχx : ∀ x, χ x = (μ0 x + μ1 x) / 2 := fun x => rfl
  have hqb : Col (avg q0 q1) := Col.avg hq0 hq1
  set MA := ∫ x in (L / 4)..(L / 2), χ x with hMA
  set NA := ∫ x in (L / 4)..(L / 2), (1 - χ x) with hNA
  set N0 := ∫ x in (L / 4)..(L / 2), (1 - μ0 x) with hN0
  set N1 := ∫ x in (L / 4)..(L / 2), (1 - μ1 x) with hN1
  have hsum : MA + NA = L / 4 := by
    rw [hMA, hNA, ← intervalIntegral.integral_add (ii_col hχ _ _)
      (intervalIntegrable_const.sub (ii_col hχ _ _))]
    simp only [add_sub_cancel, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hNsplit : NA = (N0 + N1) / 2 := by
    rw [hNA, hN0, hN1, ← intervalIntegral.integral_add (intervalIntegrable_const.sub (ii_col hμ0 _ _))
      (intervalIntegrable_const.sub (ii_col hμ1 _ _)), ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hχx]; ring
  -- window 1: coupled sums ω ∈ [L/(2a), L/a] ⊆ [1/64, 1/16]
  have hw1a : 1 / 64 ≤ L / (4 * Λ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hw1b : L / (2 * Λ) ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hw1ab : L / (4 * Λ) ≤ L / (2 * Λ) := by
    apply div_le_div_of_nonneg_left hL0.le (by positivity); linarith
  set g₁ : ℝ → ℝ := fun ω => χ (Λ * ω) * (ω / 2) with hg₁
  have hg₁c : ∀ ω ∈ Icc (L / (4 * Λ)) (L / (2 * Λ)), g₁ ω ≤ costK Λ χ ρ r0 r1 ω := by
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have hω1 : ω ≤ 1 := by linarith [hω.2]
    have hR := RR2_ge_blueK hμ0 hq0 hμ1 hq1 ha1 hω0
    have hbq := blue_mono hqb (show ω ≤ 1 / 16 by linarith [hω.2])
    have hRR : ω / 2 ≤ RR2 r0 r1 ω := by
      have : ω / a ≤ ω / 64 := by gcongr
      linarith [hω.1]
    unfold costK; rw [if_pos hω1]
    have hm0 := hχ.nonneg (Λ * ω); have hm1 := hχ.le_one (Λ * ω)
    have hBB := BB2_nonneg hr0 hr1 hω0
    have h1 : χ (Λ * ω) * (ω / 2) ≤ χ (Λ * ω) * RR2 r0 r1 ω :=
      mul_le_mul_of_nonneg_left hRR hm0
    have h2 : 0 ≤ (1 - χ (Λ * ω)) * BB2 r0 r1 ω := mul_nonneg (by linarith) hBB
    simp only [hg₁]; linarith
  have hg₁i : ∀ u v, IntervalIntegrable g₁ volume u v := fun u v =>
    (ii_of_bound (hχ.meas.comp (measurable_const_mul (Λ))) (fun x => hχ.abs_le _) u v).mul_continuousOn
      (continuous_id.div_const 2).continuousOn
  have hI1 : (L / (8 * Λ ^ 2)) * MA ≤ ∫ ω in (L / (4 * Λ))..(L / (2 * Λ)), g₁ ω := by
    have hs := intervalIntegral.smul_integral_comp_mul_left (fun x => χ x * (x / (Λ) / 2)) (Λ)
      (a := L / (4 * Λ)) (b := L / (2 * Λ))
    have e1 : Λ * (L / (4 * Λ)) = L / 4 := by field_simp
    have e2 : Λ * (L / (2 * Λ)) = L / 2 := by field_simp
    have e3 : ∀ x, χ (Λ * x) * (Λ * x / (Λ) / 2) = g₁ x := by
      intro x; simp only [hg₁]; congr 1; field_simp
    simp only [e1, e2, e3, smul_eq_mul] at hs
    have hlow : ∫ x in (L / 4)..(L / 2), χ x * ((L / 4) / (Λ) / 2)
        ≤ ∫ x in (L / 4)..(L / 2), χ x * (x / (Λ) / 2) := by
      apply intervalIntegral.integral_mono_on (by linarith) ((ii_col hχ _ _).mul_const _)
        ((ii_col hχ _ _).mul_continuousOn ((continuous_id.div_const _).div_const 2).continuousOn)
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hχ.nonneg x)
      show L / 4 / (Λ) / 2 ≤ x / (Λ) / 2
      have hx1 : L / 4 ≤ x := hx.1
      gcongr
    rw [intervalIntegral.integral_mul_const] at hlow
    have e4 : (L / (8 * Λ ^ 2)) * MA = (1 / (Λ)) * (MA * (L / 4 / (Λ) / 2)) := by
      field_simp; ring
    rw [e4]
    have : ∫ ω in (L / (4 * Λ))..(L / (2 * Λ)), g₁ ω
        = (1 / (Λ)) * ∫ x in (L / 4)..(L / 2), χ x * (x / (Λ) / 2) := by
      rw [← hs]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  -- window 2: sums ω ∈ [L/2, L], blue pairs in each class
  obtain ⟨G0, hG0BB, hG0le, hG0i, hG0I⟩ := blueA_windowK hμ0 hq0 ha1 hL0
  obtain ⟨G1, hG1BB, hG1le, hG1i, hG1I⟩ := blueA_windowK hμ1 hq1 ha1 hL0
  set g₂ : ℝ → ℝ := fun ω => (G0 ω + G1 ω) / 2 with hg₂
  have hg₂i : IntervalIntegrable g₂ volume (L / 2) L := (hG0i.add hG1i).div_const 2
  have hg₂c : ∀ ω ∈ Icc (L / 2) L, g₂ ω ≤ costK Λ χ ρ r0 r1 ω := by
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have hR := RR2_ge_blueK hμ0 hq0 hμ1 hq1 ha1 hω0
    have hbq := blue_mono hqb hω.2
    have hRR : ω / 2 ≤ RR2 r0 r1 ω := by
      have : ω / a ≤ ω / 64 := by gcongr
      linarith [hω.1]
    have k0 := hG0BB ω hω; have k1 := hG1BB ω hω
    have l0 := hG0le ω hω0; have l1 := hG1le ω hω0
    refine le_trans (le_min ?_ ?_) (cost2_ge_minK hχ hρ ω)
    · simp only [hg₂]; linarith [hω.1]
    · simp only [hg₂]; unfold BB2; linarith
  have hI2 : NA ^ 2 / a ^ 2 ≤ ∫ ω in (L / 2)..L, g₂ ω := by
    simp only [hg₂]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hG0i hG1i]
    have hconv : NA ^ 2 ≤ (N0 ^ 2 + N1 ^ 2) / 2 := by
      rw [hNsplit]; nlinarith [sq_nonneg (N0 - N1)]
    have hd : NA ^ 2 / a ^ 2 ≤ ((N0 ^ 2 + N1 ^ 2) / 2) / a ^ 2 := by gcongr
    have e : ((N0 ^ 2 + N1 ^ 2) / 2) / a ^ 2 = (N0 ^ 2 / a ^ 2 + N1 ^ 2 / a ^ 2) / 2 := by ring
    linarith
  -- assemble
  have hJ := J2_ge_twoK hμ0 hq0 hμ1 hq1 hρ ha1 (u₁ := L / (4 * Λ)) (v₁ := L / (2 * Λ)) (u₂ := L / 2) (v₂ := L)
    (by positivity) hw1ab (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    (by linarith) (by linarith) (hg₁i _ _) hg₂i hg₁c hg₂c
  have hNA0 : 0 ≤ NA := intervalIntegral.integral_nonneg (by linarith)
    (fun x _ => by linarith [hχ.le_one x])
  have hMA0 : 0 ≤ MA := intervalIntegral.integral_nonneg (by linarith) (fun x _ => hχ.nonneg x)
  have hcmp : (L / (2 * a ^ 2)) * MA ≤ (L / (8 * Λ ^ 2)) * MA := by
    apply mul_le_mul_of_nonneg_right _ hMA0
    apply div_le_div_of_nonneg_left hL0.le (by positivity)
    nlinarith
  have hfin : L ^ 2 / (64 * a ^ 2) ≤ (L / (2 * a ^ 2)) * MA + NA ^ 2 / a ^ 2 := by
    have ha2 : 0 < a ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have e1 : ((L / (2 * a ^ 2)) * MA + NA ^ 2 / a ^ 2) * (64 * a ^ 2) = 32 * L * MA + 64 * NA ^ 2 := by
      field_simp; ring
    rw [e1]
    rcases le_total (L / 8) NA with h | h
    · have h1 : L ^ 2 ≤ 64 * NA ^ 2 := by nlinarith [mul_le_mul h h (by positivity) hNA0]
      nlinarith [mul_nonneg hL0.le hMA0]
    · have h1 : L ^ 2 ≤ 8 * L * MA := by
        nlinarith [mul_le_mul_of_nonneg_left (show L / 8 ≤ MA by linarith) hL0.le]
      nlinarith [sq_nonneg NA]
  linarith

end AxayCK
