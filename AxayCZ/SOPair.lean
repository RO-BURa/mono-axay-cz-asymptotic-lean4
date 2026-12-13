/-
  AxayCZ.SOPair — the pair-side bound on T₁ with the bad set handled exactly.

  On [0, m] (m ≤ 2γ) the integrand of T₁ is min(P₊, B_P) with P = P₀ = 2Q₀ − ω.
  B_P ≥ Y − Qm where Y = Y_lo + Y_hi is the pair blue that is kept (all blue below ω*, blue
  multiples above ω*) and Qm = 2ΣQ₋. The loss against ∫Y is cut into three pieces:
  [0, x₁] (P may be small: loss ≤ Y ≤ Yx), [x₁, γ] (P ≥ Y: no loss) and [γ, m], where
  P = (2γ − ω) − 2ρ with 0 ≤ ρ ≤ 2γ − ω and the loss is at most two ramps and (5/4)ρ.
-/
import AxayCZ.SOSelfX

open MeasureTheory Set

noncomputable section

namespace AxaySO

/-- pointwise: min(P₊, B) ≥ Y − Qm − (Y − P)₊ when B ≥ Y − Qm and Qm ≥ 0 -/
lemma pt_min_ge {P B Y Qm : ℝ} (hQ : 0 ≤ Qm) (hB : Y - Qm ≤ B) :
    Y - Qm - max (Y - P) 0 ≤ min (max P 0) B := by
  have h1 : P ≤ max P 0 := le_max_left _ _
  have h2 : Y - P ≤ max (Y - P) 0 := le_max_left _ _
  have h3 : 0 ≤ max (Y - P) 0 := le_max_right _ _
  rcases le_total (max P 0) B with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- pointwise, upper part: with P = D − 2ρ, 0 ≤ ρ ≤ D, the loss splits into two ramps and
  (5/4)ρ -/
lemma pt_hi_split {Y₁ Y₂ ρ D : ℝ} (hρ0 : 0 ≤ ρ) (hρD : ρ ≤ D) :
    max (Y₁ + Y₂ - (D - 2 * ρ)) 0
      ≤ max (Y₁ - D / 8) 0 + max (Y₂ - D / 8) 0 + (5 / 4) * ρ := by
  have a1 : Y₁ - D / 8 ≤ max (Y₁ - D / 8) 0 := le_max_left _ _
  have a2 : Y₂ - D / 8 ≤ max (Y₂ - D / 8) 0 := le_max_left _ _
  have b1 : 0 ≤ max (Y₁ - D / 8) 0 := le_max_right _ _
  have b2 : 0 ≤ max (Y₂ - D / 8) 0 := le_max_right _ _
  apply max_le
  · linarith
  · linarith

/-- a ramp of height `ε` and slope `1/8` ending at `m` has integral at most `8ε²` -/
lemma ramp_int {ε s m : ℝ} (hε : 0 ≤ ε) (hsm : s ≤ m) :
    ∫ ω in s..m, max (ε - (m - ω) / 8) 0 ≤ 8 * ε ^ 2 := by
  have hc : Continuous fun ω : ℝ => max (ε - (m - ω) / 8) 0 := by fun_prop
  have hle : ∀ ω ∈ Icc s m, max (ε - (m - ω) / 8) 0 ≤ ε := by
    intro ω hω
    apply max_le
    · have : 0 ≤ (m - ω) / 8 := by have := hω.2; have : 0 ≤ m - ω := by linarith
                                   positivity
      linarith
    · exact hε
  rcases le_total (m - 8 * ε) s with h | h
  · have := intervalIntegral.integral_mono_on (μ := volume) hsm (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := ε)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith
  · set p := m - 8 * ε with hp
    have hpm : p ≤ m := by rw [hp]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s p)
      (hc.intervalIntegrable p m)]
    have h0 : ∫ ω in s..p, max (ε - (m - ω) / 8) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro ω hω
        rw [uIcc_of_le h] at hω
        simp only
        apply max_eq_right
        have := hω.2
        rw [hp] at this
        linarith
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hpm (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := ε))
      (fun ω hω => hle ω ⟨by linarith [hω.1], hω.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [h0]
    have : (m - p) * ε = 8 * ε ^ 2 := by rw [hp]; ring
    linarith

lemma pt1 {P B Y Qm Qmax Yx : ℝ} (hY : 0 ≤ Y) (hQ0 : 0 ≤ Qm) (hQ : Qm ≤ Qmax) (hYx : Y ≤ Yx)
    (hB : Y - Qm ≤ B) : Y - (Qmax + Yx) ≤ min (max P 0) B := by
  apply le_min
  · have : 0 ≤ max P 0 := le_max_right _ _; linarith
  · linarith

lemma pt2 {P B Y Qm Qmax : ℝ} (hQ0 : 0 ≤ Qm) (hQ : Qm ≤ Qmax) (hYP : Y ≤ P)
    (hB : Y - Qm ≤ B) : Y - Qmax ≤ min (max P 0) B := by
  apply le_min
  · have : P ≤ max P 0 := le_max_left _ _; linarith
  · linarith

lemma pt3 {P B Y₁ Y₂ Qm Qmax ρ D u ε Yh : ℝ} (hQ0 : 0 ≤ Qm) (hQ : Qm ≤ Qmax)
    (hB : Y₁ + Y₂ - Qm ≤ B) (hP : P = D - 2 * ρ) (hρ0 : 0 ≤ ρ) (hρD : ρ ≤ D) (hu : u ≤ D)
    (h1 : Y₁ ≤ ε) (h2 : Y₂ ≤ Yh) :
    Y₁ + Y₂ - Qmax - max (ε - u / 8) 0 - max (Yh - u / 8) 0 - (5 / 4) * ρ
      ≤ min (max P 0) B := by
  have hm := pt_min_ge (P := P) hQ0 hB
  have hs := pt_hi_split (Y₁ := Y₁) (Y₂ := Y₂) hρ0 hρD
  rw [← hP] at hs
  have r1 : max (Y₁ - D / 8) 0 ≤ max (ε - u / 8) 0 := max_le_max (by linarith) le_rfl
  have r2 : max (Y₂ - D / 8) 0 ≤ max (Yh - u / 8) 0 := max_le_max (by linarith) le_rfl
  linarith

/-- **T₁ with the bad set.** Integral form of the three-piece bound. -/
theorem T1_bad {P B Ylo Yhi Qm ρ : ℝ → ℝ} {γ m x₁ ε Yh Yx Qmax : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ)
    (hε : 0 ≤ ε) (hYh : 0 ≤ Yh)
    (iF : IntervalIntegrable (fun ω => min (max (P ω) 0) (B ω)) volume 0 m)
    (iYlo : IntervalIntegrable Ylo volume 0 m) (iYhi : IntervalIntegrable Yhi volume 0 m)
    (iρ : IntervalIntegrable ρ volume γ m)
    (hB : ∀ ω ∈ Icc 0 m, Ylo ω + Yhi ω - Qm ω ≤ B ω)
    (hQ0 : ∀ ω ∈ Icc 0 m, 0 ≤ Qm ω) (hQ : ∀ ω ∈ Icc 0 m, Qm ω ≤ Qmax)
    (hY0 : ∀ ω ∈ Icc 0 x₁, 0 ≤ Ylo ω + Yhi ω)
    (hYx : ∀ ω ∈ Icc 0 x₁, Ylo ω + Yhi ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ, Ylo ω + Yhi ω ≤ P ω)
    (hYlo : ∀ ω ∈ Icc γ m, Ylo ω ≤ ε) (hYhi : ∀ ω ∈ Icc γ m, Yhi ω ≤ Yh)
    (hP : ∀ ω ∈ Icc γ m, P ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..m, (Ylo ω + Yhi ω)) - m * Qmax - x₁ * Yx - 8 * ε ^ 2 - 8 * Yh ^ 2
        - (5 / 4) * ∫ ω in γ..m, ρ ω
      ≤ ∫ ω in (0:ℝ)..m, min (max (P ω) 0) (B ω) := by
  have hγ0 : 0 ≤ γ := le_trans hx₁0 hx₁γ
  have hm0 : 0 ≤ m := le_trans hγ0 hγm
  have hx₁m : x₁ ≤ m := le_trans hx₁γ hγm
  have iY : IntervalIntegrable (fun ω => Ylo ω + Yhi ω) volume 0 m := iYlo.add iYhi
  have sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ m → ∀ {f : ℝ → ℝ},
      IntervalIntegrable f volume 0 m → IntervalIntegrable f volume u v := by
    intro u v hu huv hv f hf
    exact hf.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hm0]; exact Icc_subset_Icc hu hv)
  have eF : ∫ ω in (0:ℝ)..m, min (max (P ω) 0) (B ω)
      = (∫ ω in (0:ℝ)..x₁, min (max (P ω) 0) (B ω)) + (∫ ω in x₁..γ, min (max (P ω) 0) (B ω))
        + ∫ ω in γ..m, min (max (P ω) 0) (B ω) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hx₁0 hx₁m iF)
      (sub hx₁0 hx₁γ hγm iF), intervalIntegral.integral_add_adjacent_intervals
      (sub le_rfl hγ0 hγm iF) (sub hγ0 hγm le_rfl iF)]
  have eY : ∫ ω in (0:ℝ)..m, (Ylo ω + Yhi ω)
      = (∫ ω in (0:ℝ)..x₁, (Ylo ω + Yhi ω)) + (∫ ω in x₁..γ, (Ylo ω + Yhi ω))
        + ∫ ω in γ..m, (Ylo ω + Yhi ω) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hx₁0 hx₁m iY)
      (sub hx₁0 hx₁γ hγm iY), intervalIntegral.integral_add_adjacent_intervals
      (sub le_rfl hγ0 hγm iY) (sub hγ0 hγm le_rfl iY)]
  -- piece 1: [0, x₁]
  have p1 : (∫ ω in (0:ℝ)..x₁, (Ylo ω + Yhi ω)) - x₁ * (Qmax + Yx)
      ≤ ∫ ω in (0:ℝ)..x₁, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hx₁0
      ((sub le_rfl hx₁0 hx₁m iY).sub (intervalIntegrable_const (c := Qmax + Yx)))
      (sub le_rfl hx₁0 hx₁m iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨hω.1, le_trans hω.2 hx₁m⟩
        exact pt1 (hY0 ω hω) (hQ0 ω hωm) (hQ ω hωm) (hYx ω hω) (hB ω hωm))
    rw [intervalIntegral.integral_sub (sub le_rfl hx₁0 hx₁m iY) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  -- piece 2: [x₁, γ]
  have p2 : (∫ ω in x₁..γ, (Ylo ω + Yhi ω)) - (γ - x₁) * Qmax
      ≤ ∫ ω in x₁..γ, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hx₁γ
      ((sub hx₁0 hx₁γ hγm iY).sub (intervalIntegrable_const (c := Qmax)))
      (sub hx₁0 hx₁γ hγm iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hx₁0 hω.1, le_trans hω.2 hγm⟩
        exact pt2 (hQ0 ω hωm) (hQ ω hωm) (hlow ω hω) (hB ω hωm))
    rw [intervalIntegral.integral_sub (sub hx₁0 hx₁γ hγm iY) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  -- piece 3: [γ, m]
  have c1 : Continuous fun ω : ℝ => max (ε - (m - ω) / 8) 0 := by fun_prop
  have c2 : Continuous fun ω : ℝ => max (Yh - (m - ω) / 8) 0 := by fun_prop
  have i3 : IntervalIntegrable (fun ω => Ylo ω + Yhi ω) volume γ m := sub hγ0 hγm le_rfl iY
  have iA : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax) volume γ m :=
    i3.sub intervalIntegrable_const
  have iB : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax - max (ε - (m - ω) / 8) 0)
      volume γ m := iA.sub (c1.intervalIntegrable _ _)
  have iC : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax - max (ε - (m - ω) / 8) 0
      - max (Yh - (m - ω) / 8) 0) volume γ m := iB.sub (c2.intervalIntegrable _ _)
  have iL : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax - max (ε - (m - ω) / 8) 0
      - max (Yh - (m - ω) / 8) 0 - (5 / 4) * ρ ω) volume γ m := iC.sub (iρ.const_mul _)
  have p3 : (∫ ω in γ..m, (Ylo ω + Yhi ω)) - (m - γ) * Qmax
        - (∫ ω in γ..m, max (ε - (m - ω) / 8) 0) - (∫ ω in γ..m, max (Yh - (m - ω) / 8) 0)
        - (5 / 4) * ∫ ω in γ..m, ρ ω
      ≤ ∫ ω in γ..m, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hγm iL (sub hγ0 hγm le_rfl iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hγ0 hω.1, hω.2⟩
        exact pt3 (hQ0 ω hωm) (hQ ω hωm) (hB ω hωm) (hP ω hω) (hρ0 ω hω) (hρD ω hω)
          (by linarith [hω.1]) (hYlo ω hω) (hYhi ω hω))
    rw [intervalIntegral.integral_sub iC (iρ.const_mul _),
      intervalIntegral.integral_sub iB (c2.intervalIntegrable _ _),
      intervalIntegral.integral_sub iA (c1.intervalIntegrable _ _),
      intervalIntegral.integral_sub i3 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h
    linarith
  have r1 := ramp_int hε hγm
  have r2 := ramp_int hYh hγm
  rw [eF, eY]
  have hQm0 : 0 ≤ Qmax := le_trans (hQ0 0 ⟨le_rfl, hm0⟩) (hQ 0 ⟨le_rfl, hm0⟩)
  nlinarith

end AxaySO
