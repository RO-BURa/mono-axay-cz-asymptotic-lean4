/-
  AxayCZ.SOT1RampNet — the high ramp of T₁ measured on NET window multiples.

  `T1_pairs` charges the ramp `8(Yh − (2γ − m)/8)₊²` with `Yh ≥ YhiC` (all blue multiples of
  `J₊` in `(¾, m]`).  Only the part of `YhiC` that is not cancelled by `QmC` matters:
    `YhiC − QmC ≤ 2Σ_j (Q kh_j − RRx(kh_j, f_j))`,
  the multiples that meet `J₋` BLUE.  For one pair at any `ω ≤ m` (`ν(s) = 1 − μ₊(m − s)`):
    `(Q kh(ω) − RRx(kh, f)(ω))² ≤ (2/a²) ∫₀^{m−¾} ν(s)(s − Q f(min(s, ξ)))`   (`net_pair`),
  by `tri_sq` on the shifted window.  The right side is `(1/a)·` the window share with depth
  `t₀ = 0`.  So the high ramp costs at most `(64k/a²)Σ_j P_j` (`T1_pairs_net`): no Lemma R,
  no high-blue gain needed.
-/
import AxayCZ.SOTriSq

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {a : ℝ} {μ f : ℝ → ℝ}

/-- the window share function with depth 0 -/
def shareP (μ f : ℝ → ℝ) (m ξs : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..(m - 3 / 4), (1 - μ (m - s)) * (s - Q f (min s ξs))

lemma shareP_nonneg (hμ : Col μ) (hf : Col f) {m ξs : ℝ} (hm : 3 / 4 ≤ m) (hξ : 0 ≤ ξs) :
    0 ≤ shareP μ f m ξs := by
  unfold shareP
  apply intervalIntegral.integral_nonneg (by linarith)
  intro s hs
  apply mul_nonneg (by linarith [hμ.le_one (m - s)])
  have h1 := Q_mono hf (min_le_left s ξs)
  have h2 := Q_le hf hs.1
  linarith

theorem net_pair (ha : 1 ≤ a) (hμ : Col μ) (hf : Col f) {m ω ξs : ℝ} (hm : 3 / 4 ≤ m)
    (hω0 : 0 ≤ ω) (hωm : ω ≤ m) (hξ : 0 ≤ ξs) :
    (Q (khF a μ m) ω - RRx (khF a μ m) f ω) ^ 2 ≤ 2 / a ^ 2 * shareP μ f m ξs := by
  have ha0 : 0 < a := by linarith
  set D : ℝ := m - 3 / 4 with hDdef
  set δ : ℝ := m - ω with hδdef
  have hD : 0 ≤ D := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hδm : δ ≤ m := by linarith
  have hkh := col_khF ha hμ m
  -- step 1: the difference is one integral
  have e1 : Q (khF a μ m) ω - RRx (khF a μ m) f ω
      = ∫ ξ in (0:ℝ)..ω, khF a μ m ξ * (1 - f (ω - ξ)) := by
    unfold Q RRx
    rw [← intervalIntegral.integral_sub (ii_col hkh 0 ω) (ii_prod hkh hf ω 0 ω)]
    congr 1; funext ξ; ring
  -- step 2: substitute ξ = m − s
  set H : ℝ → ℝ := fun ξ => khF a μ m ξ * (1 - f (ω - ξ)) with hH
  have e2 : (∫ ξ in (0:ℝ)..ω, H ξ) = ∫ s in δ..m, H (m - s) := by
    rw [intervalIntegral.integral_comp_sub_left H m]
    congr 1 <;> simp [hδdef]
  -- step 3: the window function
  set φ : ℝ → ℝ := fun s => if δ < s ∧ s < D then (1 - μ (m - s)) * (1 - f (s - δ)) else 0
    with hφ
  have hφc : Col φ := by
    refine ⟨?_, ?_, ?_⟩
    · exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const))
        ((hμ.compl.meas.comp (measurable_const.sub measurable_id)).mul
          (hf.compl.meas.comp (measurable_id.sub measurable_const))) measurable_const
    · intro s; simp only [hφ]; split_ifs
      · exact mul_nonneg (by linarith [hμ.le_one (m - s)]) (by linarith [hf.le_one (s - δ)])
      · exact le_refl _
    · intro s; simp only [hφ]; split_ifs
      · exact mul_le_one₀ (by linarith [hμ.nonneg (m - s)])
          (by linarith [hf.le_one (s - δ)]) (by linarith [hf.nonneg (s - δ)])
      · norm_num
  have e3 : (∫ s in δ..m, H (m - s)) = (1 / a) * ∫ s in δ..m, φ s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [uIoc_of_le hδm] at hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    simp only [hH, hφ, khF, winF]
    have ews : ω - (m - s) = s - δ := by rw [hδdef]; ring
    rw [ews]
    by_cases hsD : s < D
    · have c1 : 3 / 4 < m - s ∧ m - s ≤ m := ⟨by rw [hDdef] at hsD; linarith, by linarith⟩
      rw [if_pos c1, if_pos ⟨hs.1, hsD⟩]; ring
    · have c1 : ¬ (3 / 4 < m - s ∧ m - s ≤ m) := by
        rintro ⟨h1, _⟩; apply hsD; rw [hDdef]; linarith
      rw [if_neg c1, if_neg (fun h => hsD h.2)]; ring
  have e4 : (∫ s in δ..m, φ s) = ∫ s in (0:ℝ)..D, φ s := by
    have z1 : (∫ s in (0:ℝ)..δ, φ s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
      intro s hs; rw [uIcc_of_le hδ0] at hs
      simp only [hφ]; rw [if_neg (fun h => absurd h.1 (not_lt.2 hs.2))]
    have z2 : (∫ s in D..m, φ s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
      intro s hs; rw [uIcc_of_le (by linarith : D ≤ m)] at hs
      simp only [hφ]; rw [if_neg (fun h => absurd h.2 (not_lt.2 hs.1))]
    have a1 := intervalIntegral.integral_add_adjacent_intervals (ii_col hφc 0 δ) (ii_col hφc δ m)
    have a2 := intervalIntegral.integral_add_adjacent_intervals (ii_col hφc 0 D) (ii_col hφc D m)
    linarith
  -- step 4: tri_sq_le
  set ψ : ℝ → ℝ := fun s => 1 - μ (m - s) with hψ
  set B : ℝ → ℝ := fun s => s - Q f (min s ξs) with hB
  have hψc : Col ψ := ⟨hμ.compl.meas.comp (measurable_const.sub measurable_id),
    fun s => hμ.compl.nonneg _, fun s => hμ.compl.le_one _⟩
  have cB : Continuous B := continuous_id.sub ((continuous_Q hf).comp (continuous_id.min continuous_const))
  have iψB : IntervalIntegrable (fun u => ψ u * B u) volume 0 D :=
    (ii_col hψc 0 D).mul_continuousOn cB.continuousOn
  have hφψ : ∀ u ∈ Icc 0 D, φ u ≤ ψ u := by
    intro u _; simp only [hφ, hψ]; split_ifs
    · exact mul_le_of_le_one_right (by linarith [hμ.le_one (m - u)]) (by linarith [hf.nonneg (u - δ)])
    · linarith [hμ.le_one (m - u)]
  have hQB : ∀ u ∈ Icc 0 D, Q φ u ≤ B u := by
    intro u hu
    set χ : ℝ → ℝ := fun s => if δ < s then 1 - f (s - δ) else 0 with hχ
    have hχc : Col χ := by
      refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (hf.compl.meas.comp (measurable_id.sub measurable_const)) measurable_const, ?_, ?_⟩
      · intro s; simp only [hχ]; split_ifs
        · linarith [hf.le_one (s - δ)]
        · exact le_refl _
      · intro s; simp only [hχ]; split_ifs
        · linarith [hf.nonneg (s - δ)]
        · norm_num
    have h1 : Q φ u ≤ Q χ u := by
      unfold Q
      apply intervalIntegral.integral_mono_on hu.1 (ii_col hφc 0 u) (ii_col hχc 0 u)
      intro s _
      simp only [hφ, hχ]
      split_ifs with h1 h2
      · exact mul_le_of_le_one_left (by linarith [hf.le_one (s - δ)]) (by linarith [hμ.nonneg (m - s)])
      · exact absurd h1.1 h2
      · linarith [hf.le_one (s - δ)]
      · exact le_refl _
    have hBge : u - Q f u ≤ B u := by
      simp only [hB]; linarith [Q_mono hf (min_le_left u ξs)]
    rcases le_total u δ with hud | hud
    · have hz : Q χ u = 0 := by
        unfold Q
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro s hs; rw [uIcc_of_le hu.1] at hs
        simp only [hχ]; rw [if_neg (not_lt.2 (hs.2.trans hud))]
      have := Q_le hf hu.1
      linarith
    · have hsplit : Q χ u = ∫ s in δ..u, χ s := by
        rw [← Q_sub hχc]
        have : Q χ δ = 0 := by
          unfold Q
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
          intro s hs; rw [uIcc_of_le hδ0] at hs
          simp only [hχ]; rw [if_neg (not_lt.2 hs.2)]
        linarith
      have hshift : (∫ s in δ..u, χ s) = (u - δ) - Q f (u - δ) := by
        rw [intervalIntegral.integral_congr_ae (g := fun s => 1 - f (s - δ)) ?_]
        · rw [intervalIntegral.integral_comp_sub_right (fun s => 1 - f s) δ, sub_self,
            intervalIntegral.integral_sub intervalIntegrable_const (ii_col hf 0 (u - δ))]
          simp [Q]
        · refine Filter.Eventually.of_forall (fun s hs => ?_)
          rw [uIoc_of_le hud] at hs
          simp only [hχ]; rw [if_pos hs.1]
      have hbm := blue_mono hf (show u - δ ≤ u by linarith)
      linarith
  have key := tri_sq_le hφc hD iψB hφψ hQB
  rw [e1, e2, e3, e4, mul_pow]
  have hs : shareP μ f m ξs = ∫ u in (0:ℝ)..D, ψ u * B u := rfl
  rw [hs]
  have : (1 / a) ^ 2 = 1 / a ^ 2 := by ring
  rw [this]
  have hpos : 0 ≤ 1 / a ^ 2 := by positivity
  calc 1 / a ^ 2 * (∫ s in (0:ℝ)..D, φ s) ^ 2 ≤ 1 / a ^ 2 * (2 * ∫ u in (0:ℝ)..D, ψ u * B u) :=
        mul_le_mul_of_nonneg_left key hpos
    _ = 2 / a ^ 2 * ∫ u in (0:ℝ)..D, ψ u * B u := by ring

end AxayCO
