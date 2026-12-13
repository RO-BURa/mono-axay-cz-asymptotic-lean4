/-
  AxayCZ.SORampShift — `T1_bad` with the ramps measured from `2γ − ω`.

  For γ > ½ the distance D = 2γ − ω to the balance point never falls below 2γ − m = 2δ_b, so
  the high ramp `(Y_h − D/8)₊` is zero once `Y_h ≤ δ_b/4`.  This removes the double use of the
  κ excess (ramp and window bathtub) in that regime.
-/
import AxayCZ.SOPair

open MeasureTheory Set

noncomputable section

namespace AxaySO

/-- a ramp measured from `2γ − ω` on `[γ, m]` (`m ≤ 2γ`) costs `8 (ε − (2γ − m)/8)₊²` -/
lemma ramp_int_shift {ε γ m : ℝ} (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ) :
    ∫ ω in γ..m, max (ε - (2 * γ - ω) / 8) 0 ≤ 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2 := by
  set e := max (ε - (2 * γ - m) / 8) 0 with he
  have he0 : 0 ≤ e := le_max_right _ _
  have c1 : Continuous fun ω : ℝ => max (ε - (2 * γ - ω) / 8) 0 := by fun_prop
  have c2 : Continuous fun ω : ℝ => max (e - (m - ω) / 8) 0 := by fun_prop
  have hle : ∫ ω in γ..m, max (ε - (2 * γ - ω) / 8) 0 ≤ ∫ ω in γ..m, max (e - (m - ω) / 8) 0 := by
    apply intervalIntegral.integral_mono_on hγm (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
    intro ω _
    apply max_le_max _ le_rfl
    have : ε - (2 * γ - m) / 8 ≤ e := le_max_left _ _
    linarith
  exact hle.trans (ramp_int he0 hγm)

/-- **T₁ with the bad set, shifted ramps.** As `T1_bad`, but the two ramps are measured
  from `2γ − ω` instead of `m − ω`, so each costs only `8 (ε − (2γ − m)/8)₊²`.  For `γ > ½`
  (`m = 1`, `2γ − m = 2δ_b`) the high ramp vanishes as soon as `Y_h ≤ δ_b / 4`. -/
theorem T1_bad_shift {P B Ylo Yhi Qm ρ : ℝ → ℝ} {γ m x₁ ε Yh Yx Qmax : ℝ}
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
    (∫ ω in (0:ℝ)..m, (Ylo ω + Yhi ω)) - m * Qmax - x₁ * Yx - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2 - 8 * (max (Yh - (2 * γ - m) / 8) 0) ^ 2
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
  have c1 : Continuous fun ω : ℝ => max (ε - (2 * γ - ω) / 8) 0 := by fun_prop
  have c2 : Continuous fun ω : ℝ => max (Yh - (2 * γ - ω) / 8) 0 := by fun_prop
  have i3 : IntervalIntegrable (fun ω => Ylo ω + Yhi ω) volume γ m := sub hγ0 hγm le_rfl iY
  have iA : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax) volume γ m :=
    i3.sub intervalIntegrable_const
  have iB : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax - max (ε - (2 * γ - ω) / 8) 0)
      volume γ m := iA.sub (c1.intervalIntegrable _ _)
  have iC : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax - max (ε - (2 * γ - ω) / 8) 0
      - max (Yh - (2 * γ - ω) / 8) 0) volume γ m := iB.sub (c2.intervalIntegrable _ _)
  have iL : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax - max (ε - (2 * γ - ω) / 8) 0
      - max (Yh - (2 * γ - ω) / 8) 0 - (5 / 4) * ρ ω) volume γ m := iC.sub (iρ.const_mul _)
  have p3 : (∫ ω in γ..m, (Ylo ω + Yhi ω)) - (m - γ) * Qmax
        - (∫ ω in γ..m, max (ε - (2 * γ - ω) / 8) 0) - (∫ ω in γ..m, max (Yh - (2 * γ - ω) / 8) 0)
        - (5 / 4) * ∫ ω in γ..m, ρ ω
      ≤ ∫ ω in γ..m, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hγm iL (sub hγ0 hγm le_rfl iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hγ0 hω.1, hω.2⟩
        exact pt3 (hQ0 ω hωm) (hQ ω hωm) (hB ω hωm) (hP ω hω) (hρ0 ω hω) (hρD ω hω)
          le_rfl (hYlo ω hω) (hYhi ω hω))
    rw [intervalIntegral.integral_sub iC (iρ.const_mul _),
      intervalIntegral.integral_sub iB (c2.intervalIntegrable _ _),
      intervalIntegral.integral_sub iA (c1.intervalIntegrable _ _),
      intervalIntegral.integral_sub i3 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h
    linarith
  have r1 := ramp_int_shift (ε := ε) hγm hm2
  have r2 := ramp_int_shift (ε := Yh) hγm hm2
  rw [eF, eY]
  have hQm0 : 0 ≤ Qmax := le_trans (hQ0 0 ⟨le_rfl, hm0⟩) (hQ 0 ⟨le_rfl, hm0⟩)
  nlinarith

end AxaySO
