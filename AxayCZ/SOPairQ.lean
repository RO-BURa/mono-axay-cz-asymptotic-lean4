/-
  AxayCZ.SOPairQ — `T1_bad` with the loss from the `−` element's red kept as an integral.

  `SOPair.T1_bad` loses `m · sup Qm`. Here the loss is `∫₀^m Qm`. With
  `Qm = 2 Σ b₊ ∗ r₋` this is `2 Σ ∫₀^m r₋(ξ) β₊(m − ξ) dξ` (`pair_loss_tri`), a product of the
  `−` element's red and the `+` element's blue, instead of `m · 2 Σ Q₋(1)`.
-/
import AxayCZ.SOPair
import AxayCZ.SOFreeU

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

theorem T1_bad_int {P B Ylo Yhi Qm ρ : ℝ → ℝ} {γ m x₁ ε Yh Yx : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ)
    (hε : 0 ≤ ε) (hYh : 0 ≤ Yh)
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
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..m, (Ylo ω + Yhi ω)) - (∫ ω in (0:ℝ)..m, Qm ω) - x₁ * Yx - 8 * ε ^ 2
        - 8 * Yh ^ 2 - (5 / 4) * ∫ ω in γ..m, ρ ω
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
        linarith)
    rw [intervalIntegral.integral_sub ((sub le_rfl hx₁0 hx₁m iY).sub (sub le_rfl hx₁0 hx₁m iQ))
      intervalIntegrable_const, intervalIntegral.integral_sub (sub le_rfl hx₁0 hx₁m iY)
      (sub le_rfl hx₁0 hx₁m iQ), intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  -- piece 2
  have p2 : (∫ ω in x₁..γ, (Ylo ω + Yhi ω)) - (∫ ω in x₁..γ, Qm ω)
      ≤ ∫ ω in x₁..γ, min (max (P ω) 0) (B ω) := by
    have iA := (sub hx₁0 hx₁γ hγm iY).sub (sub hx₁0 hx₁γ hγm iQ)
    have h := intervalIntegral.integral_mono_on (μ := volume) hx₁γ iA
      (sub hx₁0 hx₁γ hγm iF) (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hx₁0 hω.1, le_trans hω.2 hγm⟩
        exact pt2 (hQ0 ω hωm) le_rfl (hlow ω hω) (hB ω hωm))
    rw [intervalIntegral.integral_sub (sub hx₁0 hx₁γ hγm iY) (sub hx₁0 hx₁γ hγm iQ)] at h
    linarith
  -- piece 3
  have c1 : Continuous fun ω : ℝ => max (ε - (m - ω) / 8) 0 := by fun_prop
  have c2 : Continuous fun ω : ℝ => max (Yh - (m - ω) / 8) 0 := by fun_prop
  have i3 : IntervalIntegrable (fun ω => Ylo ω + Yhi ω) volume γ m := sub hγ0 hγm le_rfl iY
  have iq3 : IntervalIntegrable Qm volume γ m := sub hγ0 hγm le_rfl iQ
  have iA : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω) volume γ m := i3.sub iq3
  have iB : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω - max (ε - (m - ω) / 8) 0)
      volume γ m := iA.sub (c1.intervalIntegrable _ _)
  have iC : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω - max (ε - (m - ω) / 8) 0
      - max (Yh - (m - ω) / 8) 0) volume γ m := iB.sub (c2.intervalIntegrable _ _)
  have iL : IntervalIntegrable (fun ω => Ylo ω + Yhi ω - Qm ω - max (ε - (m - ω) / 8) 0
      - max (Yh - (m - ω) / 8) 0 - (5 / 4) * ρ ω) volume γ m := iC.sub (iρ.const_mul _)
  have p3 : (∫ ω in γ..m, (Ylo ω + Yhi ω)) - (∫ ω in γ..m, Qm ω)
        - (∫ ω in γ..m, max (ε - (m - ω) / 8) 0) - (∫ ω in γ..m, max (Yh - (m - ω) / 8) 0)
        - (5 / 4) * ∫ ω in γ..m, ρ ω
      ≤ ∫ ω in γ..m, min (max (P ω) 0) (B ω) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hγm iL (sub hγ0 hγm le_rfl iF)
      (fun ω hω => by
        have hωm : ω ∈ Icc 0 m := ⟨le_trans hγ0 hω.1, hω.2⟩
        exact pt3 (hQ0 ω hωm) le_rfl (hB ω hωm) (hP ω hω) (hρ0 ω hω) (hρD ω hω)
          (by linarith [hω.1]) (hYlo ω hω) (hYhi ω hω))
    rw [intervalIntegral.integral_sub iC (iρ.const_mul _),
      intervalIntegral.integral_sub iB (c2.intervalIntegrable _ _),
      intervalIntegral.integral_sub iA (c1.intervalIntegrable _ _),
      intervalIntegral.integral_sub i3 iq3, intervalIntegral.integral_const_mul] at h
    linarith
  have r1 := ramp_int hε hγm
  have r2 := ramp_int hYh hγm
  rw [split3 iF, split3 iY, split3 iQ]
  linarith

variable {f g : ℝ → ℝ}

/-- the loss of `T1_bad_int` for one pair: `∫₀^m (b₊ ∗ r₋) = ∫₀^m r₋(ξ) β₊(m − ξ) dξ` -/
theorem pair_loss_tri (hf : Col f) (hg : Col g) {m : ℝ} (hm : 0 ≤ m) :
    ∫ ω in (0:ℝ)..m, RRx f g ω = ∫ ξ in (0:ℝ)..m, f ξ * Q g (m - ξ) :=
  int_RRx_tri hf hg hm

end AxaySO
