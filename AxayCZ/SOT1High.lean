/-
  AxayCZ.SOT1High — `T1_bad_shift` with the high blue non-multiples of `J₊` kept.

  Those blue points (above ω* = ¾) were dropped from the kept blue `Y′`, since the target bound
  does not use them.  Kept, they give T₁ an extra `∫_γ^m min(Yhb, (2γ − ω)/12)`, which pays for
  high blue that would otherwise block the tail of T₂ near ω = 1.
-/
import AxayCZ.SORampShift

open MeasureTheory Set

noncomputable section

namespace AxaySO

/-- pointwise, upper part with three blue pieces: two ramps of slope `1/8`, a third of slope
  `1/12`, and `(4/3)ρ` -/
lemma pt_hi_split3 {Y₁ Y₂ Y₃ ρ D : ℝ} (hρ0 : 0 ≤ ρ) (hρD : ρ ≤ D) :
    max (Y₁ + Y₂ + Y₃ - (D - 2 * ρ)) 0
      ≤ max (Y₁ - D / 8) 0 + max (Y₂ - D / 8) 0 + max (Y₃ - D / 12) 0 + (4 / 3) * ρ := by
  have a1 : Y₁ - D / 8 ≤ max (Y₁ - D / 8) 0 := le_max_left _ _
  have a2 : Y₂ - D / 8 ≤ max (Y₂ - D / 8) 0 := le_max_left _ _
  have a3 : Y₃ - D / 12 ≤ max (Y₃ - D / 12) 0 := le_max_left _ _
  have b1 : 0 ≤ max (Y₁ - D / 8) 0 := le_max_right _ _
  have b2 : 0 ≤ max (Y₂ - D / 8) 0 := le_max_right _ _
  have b3 : 0 ≤ max (Y₃ - D / 12) 0 := le_max_right _ _
  apply max_le
  · linarith
  · linarith

lemma pt3h {P B Y₁ Y₂ Y₃ Qm Qmax ρ D ε Yh : ℝ} (hQ0 : 0 ≤ Qm) (hQ : Qm ≤ Qmax)
    (hB : Y₁ + Y₂ + Y₃ - Qm ≤ B) (hP : P = D - 2 * ρ) (hρ0 : 0 ≤ ρ) (hρD : ρ ≤ D)
    (h1 : Y₁ ≤ ε) (h2 : Y₂ ≤ Yh) :
    Y₁ + Y₂ - Qmax - max (ε - D / 8) 0 - max (Yh - D / 8) 0 - (4 / 3) * ρ + min Y₃ (D / 12)
      ≤ min (max P 0) B := by
  have hm := pt_min_ge (P := P) (Y := Y₁ + Y₂ + Y₃) hQ0 hB
  have hs := pt_hi_split3 (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) hρ0 hρD
  rw [← hP] at hs
  have r1 : max (Y₁ - D / 8) 0 ≤ max (ε - D / 8) 0 := max_le_max (by linarith) le_rfl
  have r2 : max (Y₂ - D / 8) 0 ≤ max (Yh - D / 8) 0 := max_le_max (by linarith) le_rfl
  have r3 : min Y₃ (D / 12) = Y₃ - max (Y₃ - D / 12) 0 := by
    rcases le_total Y₃ (D / 12) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  rw [r3]
  linarith

/-- **T₁ with the high blue kept.** As `T1_bad_shift`, but the blue non-multiples of `J₊`
  above `ω*` (`Yhb`, thrown away before) are kept in the lower bound of `B`.  They earn
  `∫ min(Yhb, (2γ − ω)/12)` on `[γ, m]`; the price is the coefficient `4/3` instead of `5/4` on
  `∫ρ`, which still fits the self-pair reserve (`∫ρ ≤ (3/4)·RedLin`). -/
theorem T1_bad_hb {P B Ylo Yhi Qm ρ : ℝ → ℝ} {γ m x₁ ε Yh Yx Qmax : ℝ}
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
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω)
    {Yhb : ℝ → ℝ} (hBh : ∀ ω ∈ Icc γ m, Ylo ω + Yhi ω + Yhb ω - Qm ω ≤ B ω)
    (iM : IntervalIntegrable (fun ω => min (Yhb ω) ((2 * γ - ω) / 12)) volume γ m) :
    (∫ ω in (0:ℝ)..m, (Ylo ω + Yhi ω)) - m * Qmax - x₁ * Yx - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2 - 8 * (max (Yh - (2 * γ - m) / 8) 0) ^ 2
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
      - max (Yh - (2 * γ - ω) / 8) 0 - (4 / 3) * ρ ω) volume γ m := iC.sub (iρ.const_mul _)
  have iL' : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qmax - max (ε - (2 * γ - ω) / 8) 0
      - max (Yh - (2 * γ - ω) / 8) 0 - (4 / 3) * ρ ω + min (Yhb ω) ((2 * γ - ω) / 12))
      volume γ m := iL.add iM
  have p3 : (∫ ω in γ..m, (Ylo ω + Yhi ω)) - (m - γ) * Qmax
        - (∫ ω in γ..m, max (ε - (2 * γ - ω) / 8) 0) - (∫ ω in γ..m, max (Yh - (2 * γ - ω) / 8) 0)
        - (4 / 3) * (∫ ω in γ..m, ρ ω) + ∫ ω in γ..m, min (Yhb ω) ((2 * γ - ω) / 12)
      ≤ ∫ ω in γ..m, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hγm iL' (sub hγ0 hγm le_rfl iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hγ0 hω.1, hω.2⟩
        exact pt3h (hQ0 ω hωm) (hQ ω hωm) (hBh ω hω) (hP ω hω) (hρ0 ω hω) (hρD ω hω)
          (hYlo ω hω) (hYhi ω hω))
    rw [intervalIntegral.integral_add iL iM, intervalIntegral.integral_sub iC (iρ.const_mul _),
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
