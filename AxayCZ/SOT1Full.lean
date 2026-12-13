/-
  AxayCZ.SOT1Full — `T1_bad_hb` with the `−` red loss kept as an integral (as `T1_bad_int`).

  `T1_bad_hb` loses `m · Qmax`; `T1_bad_int` keeps `∫₀^m Qm` but has neither the shifted slope
  nor the high-blue gain. This file has all three: loss `∫₀^m Qm`, slope
  `8(ε − (2γ − m)/8)₊² + 8(Yh − (2γ − m)/8)₊²`, coefficient `4/3` on `∫ρ`, and the gain
  `∫_γ^m min(Yhb, (2γ − ω)/12)`.
-/
import AxayCZ.SOT1High

open MeasureTheory Set

noncomputable section

namespace AxaySO

/-- **T₁ lower bound, full form.** -/
theorem T1_bad_full {P B Ylo Yhi Qm ρ Yhb : ℝ → ℝ} {γ m x₁ ε Yh Yx : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ)
    (iF : IntervalIntegrable (fun ω => min (max (P ω) 0) (B ω)) volume 0 m)
    (iYlo : IntervalIntegrable Ylo volume 0 m) (iYhi : IntervalIntegrable Yhi volume 0 m)
    (iQ : IntervalIntegrable Qm volume 0 m)
    (iρ : IntervalIntegrable ρ volume γ m)
    (hB : ∀ ω ∈ Icc 0 m, Ylo ω + Yhi ω - Qm ω ≤ B ω)
    (hQ0 : ∀ ω ∈ Icc 0 m, 0 ≤ Qm ω)
    (hY0 : ∀ ω ∈ Icc 0 x₁, 0 ≤ Ylo ω + Yhi ω)
    (hYx : ∀ ω ∈ Icc 0 x₁, Ylo ω + Yhi ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ, Ylo ω + Yhi ω ≤ P ω)
    (hYlo : ∀ ω ∈ Icc γ m, Ylo ω ≤ ε) (hYhi : ∀ ω ∈ Icc γ m, Yhi ω ≤ Yh)
    (hP : ∀ ω ∈ Icc γ m, P ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω)
    (hBh : ∀ ω ∈ Icc γ m, Ylo ω + Yhi ω + Yhb ω - Qm ω ≤ B ω)
    (iM : IntervalIntegrable (fun ω => min (Yhb ω) ((2 * γ - ω) / 12)) volume γ m) :
    (∫ ω in (0:ℝ)..m, (Ylo ω + Yhi ω)) - (∫ ω in (0:ℝ)..m, Qm ω) - x₁ * Yx
        - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2 - 8 * (max (Yh - (2 * γ - m) / 8) 0) ^ 2
        - (4 / 3) * (∫ ω in γ..m, ρ ω) + ∫ ω in γ..m, min (Yhb ω) ((2 * γ - ω) / 12)
      ≤ ∫ ω in (0:ℝ)..m, min (max (P ω) 0) (B ω) := by
  have hγ0 : 0 ≤ γ := le_trans hx₁0 hx₁γ
  have hm0 : 0 ≤ m := le_trans hγ0 hγm
  have hx₁m : x₁ ≤ m := le_trans hx₁γ hγm
  have iY : IntervalIntegrable (fun ω => Ylo ω + Yhi ω) volume 0 m := iYlo.add iYhi
  have sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ m → ∀ {f : ℝ → ℝ},
      IntervalIntegrable f volume 0 m → IntervalIntegrable f volume u v := by
    intro u v hu huv hv f hf
    exact hf.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hm0]; exact Icc_subset_Icc hu hv)
  have split3 : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 m →
      ∫ ω in (0:ℝ)..m, f ω = (∫ ω in (0:ℝ)..x₁, f ω) + (∫ ω in x₁..γ, f ω) + ∫ ω in γ..m, f ω := by
    intro f hf
    rw [intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hx₁0 hx₁m hf)
      (sub hx₁0 hx₁γ hγm hf), intervalIntegral.integral_add_adjacent_intervals
      (sub le_rfl hγ0 hγm hf) (sub hγ0 hγm le_rfl hf)]
  -- piece 1
  have p1 : (∫ ω in (0:ℝ)..x₁, (Ylo ω + Yhi ω)) - (∫ ω in (0:ℝ)..x₁, Qm ω) - x₁ * Yx
      ≤ ∫ ω in (0:ℝ)..x₁, min (max (P ω) 0) (B ω) := by
    have iA := ((sub le_rfl hx₁0 hx₁m iY).sub (sub le_rfl hx₁0 hx₁m iQ)).sub
      (intervalIntegrable_const (c := Yx))
    have h := intervalIntegral.integral_mono_on (μ := volume) hx₁0 iA
      (sub le_rfl hx₁0 hx₁m iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨hω.1, le_trans hω.2 hx₁m⟩
        have := pt1 (P := P ω) (hY0 ω hω) (hQ0 ω hωm) le_rfl (hYx ω hω) (hB ω hωm)
        show Ylo ω + Yhi ω - Qm ω - Yx ≤ _
        linarith)
    rw [intervalIntegral.integral_sub ((sub le_rfl hx₁0 hx₁m iY).sub (sub le_rfl hx₁0 hx₁m iQ))
      intervalIntegrable_const, intervalIntegral.integral_sub (sub le_rfl hx₁0 hx₁m iY)
      (sub le_rfl hx₁0 hx₁m iQ), intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  -- piece 2
  have p2 : (∫ ω in x₁..γ, (Ylo ω + Yhi ω)) - (∫ ω in x₁..γ, Qm ω)
      ≤ ∫ ω in x₁..γ, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hx₁γ
      ((sub hx₁0 hx₁γ hγm iY).sub (sub hx₁0 hx₁γ hγm iQ))
      (sub hx₁0 hx₁γ hγm iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hx₁0 hω.1, le_trans hω.2 hγm⟩
        exact pt2 (hQ0 ω hωm) le_rfl (hlow ω hω) (hB ω hωm))
    rw [intervalIntegral.integral_sub (sub hx₁0 hx₁γ hγm iY) (sub hx₁0 hx₁γ hγm iQ)] at h
    exact h
  -- piece 3
  have c1 : Continuous fun ω : ℝ => max (ε - (2 * γ - ω) / 8) 0 := by fun_prop
  have c2 : Continuous fun ω : ℝ => max (Yh - (2 * γ - ω) / 8) 0 := by fun_prop
  have i3 : IntervalIntegrable (fun ω => Ylo ω + Yhi ω) volume γ m := sub hγ0 hγm le_rfl iY
  have iq3 : IntervalIntegrable Qm volume γ m := sub hγ0 hγm le_rfl iQ
  have iA : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω) volume γ m := i3.sub iq3
  have iB : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω - max (ε - (2 * γ - ω) / 8) 0)
      volume γ m := iA.sub (c1.intervalIntegrable _ _)
  have iC : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω - max (ε - (2 * γ - ω) / 8) 0
      - max (Yh - (2 * γ - ω) / 8) 0) volume γ m := iB.sub (c2.intervalIntegrable _ _)
  have iL : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω - max (ε - (2 * γ - ω) / 8) 0
      - max (Yh - (2 * γ - ω) / 8) 0 - (4 / 3) * ρ ω) volume γ m := iC.sub (iρ.const_mul _)
  have iL' : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω - max (ε - (2 * γ - ω) / 8) 0
      - max (Yh - (2 * γ - ω) / 8) 0 - (4 / 3) * ρ ω + min (Yhb ω) ((2 * γ - ω) / 12))
      volume γ m := iL.add iM
  have p3 : (∫ ω in γ..m, (Ylo ω + Yhi ω)) - (∫ ω in γ..m, Qm ω)
        - (∫ ω in γ..m, max (ε - (2 * γ - ω) / 8) 0) - (∫ ω in γ..m, max (Yh - (2 * γ - ω) / 8) 0)
        - (4 / 3) * (∫ ω in γ..m, ρ ω) + ∫ ω in γ..m, min (Yhb ω) ((2 * γ - ω) / 12)
      ≤ ∫ ω in γ..m, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hγm iL' (sub hγ0 hγm le_rfl iF)
      (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hγ0 hω.1, hω.2⟩
        exact pt3h (hQ0 ω hωm) le_rfl (hBh ω hω) (hP ω hω) (hρ0 ω hω) (hρD ω hω)
          (hYlo ω hω) (hYhi ω hω))
    rw [intervalIntegral.integral_add iL iM, intervalIntegral.integral_sub iC (iρ.const_mul _),
      intervalIntegral.integral_sub iB (c2.intervalIntegrable _ _),
      intervalIntegral.integral_sub iA (c1.intervalIntegrable _ _),
      intervalIntegral.integral_sub i3 iq3, intervalIntegral.integral_const_mul] at h
    linarith
  have r1 := ramp_int_shift (ε := ε) hγm hm2
  have r2 := ramp_int_shift (ε := Yh) hγm hm2
  rw [split3 iF, split3 iY, split3 iQ]
  linarith

end AxaySO
