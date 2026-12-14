/-
  AxayCZ.PairFront — the front of the pair classes: a pointwise lower bound that is an equality
  on the family.
  Prepared with an AI Assistant.

  A pair class `j` (density `r_j = rd a μ q`) whose partner `c − j` is almost blue on `[0, 1]`
  (`r_{c−j} ≤ ε`) has, on the z region `[0, 1]`,
    BBx(r_j, r_{c−j})(ω) ≥ ((1 − ε)/a) ∫₀^ω (1 − μ)   (`BBx_front`, and `BBx_front'` for the
  mirror term), so the two pair terms of the class together cost at least
    (2(1 − ε)/a) ∫₀¹ (1 − ν(ω)) ∫₀^ω (1 − μ) = (2(1 − ε)/a) ∫₀¹ (1 − μ(x)) Ŵ(x) dx,
  Ŵ(x) = ∫ₓ¹ (1 − ν)   (Fubini on the triangle, `wswap`).
  The front multiples of the class also pay the z-colour coupling `κ ∫₀¹ μ(x) x dx`.  The sum is
  linear in `μ`, so pointwise (`front_min`)
    A ∫₀¹ (1 − μ) Ŵ + κ ∫₀¹ μ x ≥ ∫₀¹ min(A Ŵ(x), κ x).
  `pair_front` puts this together for one class and its partner.
-/
import AxayCZ.CleanTot

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {μ q ν W s : ℝ → ℝ}

/-- **Fubini on `0 ≤ ξ ≤ ω ≤ 1`**: `∫₀¹ W(ω) ∫₀^ω (1 − μ) = ∫₀¹ (1 − μ(ξ)) ∫_ξ^1 W` -/
lemma wswap (hW : Col W) (hμ : Col μ) :
    ∫ ω in (0:ℝ)..1, W ω * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ)
      = ∫ ξ in (0:ℝ)..1, (1 - μ ξ) * ∫ ω in ξ..1, W ω := by
  have hG : Measurable (fun p : ℝ × ℝ => W p.1 * (1 - μ p.2)) :=
    (hW.meas.comp measurable_fst).mul (measurable_const.sub (hμ.meas.comp measurable_snd))
  have hGM : ∀ ω ξ, |W ω * (1 - μ ξ)| ≤ 1 := fun ω ξ =>
    abs_mul_le_one (hW.abs_le ω) (hμ.compl.abs_le ξ)
  have key := AxayBath.tri_swap (G := fun ω ξ => W ω * (1 - μ ξ)) hG zero_le_one hGM 1
  have hL : ∫ ω in (0:ℝ)..1, ∫ ξ in (0:ℝ)..1, AxayBath.triK (fun ω ξ => W ω * (1 - μ ξ)) ω ξ
      = ∫ ω in (0:ℝ)..1, W ω * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le zero_le_one] at hω
    simp only
    rw [AxayBath.triK_int_ξ hG zero_le_one hGM hω.1 hω.2, intervalIntegral.integral_const_mul]
  have hR : ∫ ξ in (0:ℝ)..1, ∫ ω in (0:ℝ)..1, AxayBath.triK (fun ω ξ => W ω * (1 - μ ξ)) ω ξ
      = ∫ ξ in (0:ℝ)..1, (1 - μ ξ) * ∫ ω in ξ..1, W ω := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [Set.uIcc_of_le zero_le_one] at hξ
    simp only
    rw [AxayBath.triK_int_ω hG zero_le_one hGM hξ.1 hξ.2, intervalIntegral.integral_mul_const,
      mul_comm]
  rw [← hL, key, hR]

/-- the tail weight `Ŵ(x) = ∫ₓ¹ W` is continuous -/
lemma cont_tailW (hW : Col W) : Continuous (fun x => ∫ ω in x..1, W ω) := by
  have hc := intervalIntegral.continuous_primitive (fun u v => ii_col hW u v) 0
  have e : (fun x => ∫ ω in x..1, W ω) = fun x => (∫ ω in (0:ℝ)..1, W ω) - ∫ ω in (0:ℝ)..x, W ω := by
    funext x
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hW 0 x) (ii_col hW x 1)]
    ring
  rw [e]
  exact continuous_const.sub hc

/-- **the pointwise front bound**: a convex combination is at least the minimum -/
lemma front_min (hμ : Col μ) {Wh : ℝ → ℝ} (hWc : Continuous Wh) (A κ : ℝ) :
    ∫ x in (0:ℝ)..1, min (A * Wh x) (κ * x)
      ≤ A * (∫ x in (0:ℝ)..1, (1 - μ x) * Wh x) + κ * ∫ x in (0:ℝ)..1, μ x * x := by
  have i1 : IntervalIntegrable (fun x => (1 - μ x) * Wh x) volume 0 1 :=
    (ii_col hμ.compl 0 1).mul_continuousOn hWc.continuousOn
  have i2 : IntervalIntegrable (fun x => μ x * x) volume 0 1 :=
    (ii_col hμ 0 1).mul_continuousOn continuous_id.continuousOn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul A) (i2.const_mul κ)]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hWc.const_smul A |>.min (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    ((i1.const_mul A).add (i2.const_mul κ))
  intro x _
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, id_eq]
  have h0 := hμ.nonneg x; have h1 := hμ.le_one x
  have m1 : min (A * Wh x) (κ * x) ≤ A * Wh x := min_le_left _ _
  have m2 : min (A * Wh x) (κ * x) ≤ κ * x := min_le_right _ _
  have := add_le_add (mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ 1 - μ x))
    (mul_le_mul_of_nonneg_left m2 h0)
  nlinarith

/-- the blue product of a pair class and an almost-blue partner -/
lemma BBx_front {a ε : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hs : Col s)
    (hsε : ∀ x ∈ Icc (0:ℝ) 1, s x ≤ ε) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (1 - ε) / a * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) ≤ BBx (rd a μ q) s ω := by
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  unfold BBx RRx
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hω0
    ((ii_col hμ.compl 0 ω).const_mul _)
    (ii_of_bound ((hr.compl.meas).mul (hs.compl.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hr.compl.abs_le ξ) (hs.compl.abs_le (ω - ξ))) 0 ω)
  intro ξ hξ
  have e1 : (1 - μ ξ) / a ≤ 1 - rd a μ q ξ := by
    unfold rd
    have := hq.le_one ξ
    have : 0 ≤ (1 - 1 / a) * (1 - q ξ) := mul_nonneg (by
      rw [sub_nonneg, div_le_one ha0]; exact ha) (by linarith)
    have e : 1 - (μ ξ / a + (1 - 1 / a) * q ξ) = (1 - μ ξ) / a + (1 - 1 / a) * (1 - q ξ) := by
      field_simp; ring
    rw [e]; linarith
  have e0 : 0 ≤ (1 - μ ξ) / a := div_nonneg (by linarith [hμ.le_one ξ]) ha0.le
  have e2 : 1 - ε ≤ 1 - s (ω - ξ) := by
    have := hsε (ω - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    linarith
  have e3 : 0 ≤ 1 - s (ω - ξ) := by linarith [hs.le_one (ω - ξ)]
  calc (1 - ε) / a * (1 - μ ξ) = (1 - μ ξ) / a * (1 - ε) := by ring
    _ ≤ (1 - μ ξ) / a * (1 - s (ω - ξ)) := mul_le_mul_of_nonneg_left e2 e0
    _ ≤ (1 - rd a μ q ξ) * (1 - s (ω - ξ)) := mul_le_mul_of_nonneg_right e1 e3

/-- the mirror term `BBx(r_{c−j}, r_j)` -/
lemma BBx_front' {a ε : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hs : Col s)
    (hsε : ∀ x ∈ Icc (0:ℝ) 1, s x ≤ ε) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (1 - ε) / a * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) ≤ BBx s (rd a μ q) ω := by
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hsub : ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) = ∫ ξ in (0:ℝ)..ω, (1 - μ (ω - ξ)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => 1 - μ x) ω]
    simp
  rw [hsub]
  unfold BBx RRx
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hω0
    (ii_of_bound (measurable_const.mul (measurable_const.sub
      (hμ.meas.comp (measurable_const.sub measurable_id))))
      (C := |(1 - ε) / a|) (fun ξ => by
        show |(1 - ε) / a * (1 - μ (ω - ξ))| ≤ |(1 - ε) / a|
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hμ.compl.abs_le (ω - ξ))) 0 ω)
    (ii_of_bound ((hs.compl.meas).mul (hr.compl.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hs.compl.abs_le ξ) (hr.compl.abs_le (ω - ξ))) 0 ω)
  intro ξ hξ
  have e1 : (1 - μ (ω - ξ)) / a ≤ 1 - rd a μ q (ω - ξ) := by
    unfold rd
    have := hq.le_one (ω - ξ)
    have : 0 ≤ (1 - 1 / a) * (1 - q (ω - ξ)) := mul_nonneg (by
      rw [sub_nonneg, div_le_one ha0]; exact ha) (by linarith)
    have e : 1 - (μ (ω - ξ) / a + (1 - 1 / a) * q (ω - ξ))
        = (1 - μ (ω - ξ)) / a + (1 - 1 / a) * (1 - q (ω - ξ)) := by
      field_simp; ring
    rw [e]; linarith
  have e0 : 0 ≤ (1 - μ (ω - ξ)) / a := div_nonneg (by linarith [hμ.le_one (ω - ξ)]) ha0.le
  have e2 : 1 - ε ≤ 1 - s ξ := by
    have := hsε ξ ⟨hξ.1, by linarith [hξ.2]⟩
    linarith
  have e3 : 0 ≤ 1 - s ξ := by linarith [hs.le_one ξ]
  calc (1 - ε) / a * (1 - μ (ω - ξ)) = (1 - μ (ω - ξ)) / a * (1 - ε) := by ring
    _ ≤ (1 - μ (ω - ξ)) / a * (1 - s ξ) := mul_le_mul_of_nonneg_left e2 e0
    _ ≤ (1 - rd a μ q (ω - ξ)) * (1 - s ξ) := mul_le_mul_of_nonneg_right e1 e3
    _ = (1 - s ξ) * (1 - rd a μ q (ω - ξ)) := by ring

variable {c : ℕ} {r : ℕ → ℝ → ℝ}

/-- a pair term over `[0, Λ]` is at least its blue part over `[0, 1]`, with any smaller blue
    product -/
lemma pairF_ge_front (hν : Col ν) {j : ℕ} (hj : Col (r j)) (hk : Col (r (c - j))) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) {B : ℝ → ℝ} (hB : ∀ ω ∈ Icc (0:ℝ) 1, B ω ≤ BBx (r j) (r (c - j)) ω)
    (hBi : IntervalIntegrable (fun ω => (1 - ν ω) * B ω) volume 0 1) :
    ∫ ω in (0:ℝ)..1, (1 - ν ω) * B ω ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
  have i0 := ii_pairF (c := c) hν hj hk (zero_le_one)
  have iΛ := ii_pairF (c := c) hν hj hk (show (0:ℝ) ≤ Λ by linarith)
  have i1 : IntervalIntegrable (pairF c ν r j) volume 1 Λ :=
    iΛ.mono_set (by
      rw [Set.uIcc_of_le hΛ, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1]
  have hpos : ∀ ω, 0 ≤ ω → 0 ≤ pairF c ν r j ω := by
    intro ω hω
    unfold pairF
    exact add_nonneg (mul_nonneg (hν.nonneg ω) (RRx_nonneg hj hk hω))
      (mul_nonneg (by linarith [hν.le_one ω]) (RRx_nonneg hj.compl hk.compl hω))
  have h2 : 0 ≤ ∫ ω in (1:ℝ)..Λ, pairF c ν r j ω :=
    intervalIntegral.integral_nonneg hΛ (fun ω hω => hpos ω (by linarith [hω.1]))
  have h1 : ∫ ω in (0:ℝ)..1, (1 - ν ω) * B ω ≤ ∫ ω in (0:ℝ)..1, pairF c ν r j ω := by
    apply intervalIntegral.integral_mono_on zero_le_one hBi i0
    intro ω hω
    unfold pairF
    have := hB ω hω
    have k1 : 0 ≤ ν ω * RRx (r j) (r (c - j)) ω := mul_nonneg (hν.nonneg ω) (RRx_nonneg hj hk hω.1)
    have k2 : (1 - ν ω) * B ω ≤ (1 - ν ω) * BBx (r j) (r (c - j)) ω :=
      mul_le_mul_of_nonneg_left this (by linarith [hν.le_one ω])
    linarith
  linarith

/-- **the front of one pair class and its partner** -/
theorem pair_front (hν : Col ν) (hμ : Col μ) (hq : Col q) {a ε Λ κ : ℝ} (ha : 1 ≤ a)
    (hΛ : 1 ≤ Λ) {j : ℕ} (hjc : j ≤ c) (hrj : r j = rd a μ q)
    (hk : Col (r (c - j))) (hkε : ∀ x ∈ Icc (0:ℝ) 1, r (c - j) x ≤ ε) :
    ∫ x in (0:ℝ)..1, min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ν ω)) (κ * x)
      ≤ (∫ ω in (0:ℝ)..Λ, pairF c ν r j ω) + (∫ ω in (0:ℝ)..Λ, pairF c ν r (c - j) ω)
        + κ * ∫ x in (0:ℝ)..1, μ x * x := by
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hcj : c - (c - j) = j := by omega
  set G : ℝ → ℝ := fun ω => (1 - ε) / a * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) with hGdef
  have hGc : Continuous G := continuous_const.mul
    (intervalIntegral.continuous_primitive (fun u v => ii_col hμ.compl u v) 0)
  have hGi : IntervalIntegrable (fun ω => (1 - ν ω) * G ω) volume 0 1 :=
    (ii_col hν.compl 0 1).mul_continuousOn hGc.continuousOn
  have p1 : ∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
    apply pairF_ge_front hν (by rw [hrj]; exact hr) hk hΛ _ hGi
    intro ω hω
    rw [hrj]; exact BBx_front ha hμ hq hk hkε hω.1 hω.2
  have p2 : ∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r (c - j) ω := by
    apply pairF_ge_front hν hk (by rw [hcj, hrj]; exact hr) hΛ _ hGi
    intro ω hω
    rw [hcj, hrj]; exact BBx_front' ha hμ hq hk hkε hω.1 hω.2
  have hsw := wswap hν.compl hμ
  have e : ∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω
      = (1 - ε) / a * ∫ x in (0:ℝ)..1, (1 - μ x) * ∫ ω in x..1, (1 - ν ω) := by
    rw [← hsw, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ω _
    simp only [hGdef]; ring
  have hm := front_min hμ (cont_tailW hν.compl) (2 * (1 - ε) / a) κ
  have e2 : 2 * (1 - ε) / a * ∫ x in (0:ℝ)..1, (1 - μ x) * ∫ ω in x..1, (1 - ν ω)
      = 2 * ((1 - ε) / a * ∫ x in (0:ℝ)..1, (1 - μ x) * ∫ ω in x..1, (1 - ν ω)) := by ring
  rw [e2, ← e] at hm
  linarith

end AxayCO
