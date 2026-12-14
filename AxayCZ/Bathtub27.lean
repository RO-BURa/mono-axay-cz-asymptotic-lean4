/-
  AxayCZ.Bathtub27 — the almost-monotone bathtub (Lemma 27.1 of lower_bound_c_ge3).

  For 0 ≤ μ ≤ 1 on [0, W] with mass ∫₀^W μ = M, and a weight f that is "D-almost increasing about M"
  (f ≤ f(M) + D on [0, M], f ≥ f(M) − D on [M, W]), putting the whole mass on [0, M] is optimal up to
  2DM:  ∫₀^M f − 2·D·M ≤ ∫₀^W f·μ  (`almost_bathtub`).  D = 0 is the ordinary bathtub principle
  (`bathtub_mono`, for a monotone weight).  `almost_bathtub_split`: f = u + v with u monotone and
  v of oscillation at most D on [0, W] (Lemma 27.1 with D = e·ℓ).
  Prepared with an AI Assistant.
-/
import Mathlib

open MeasureTheory Set intervalIntegral

noncomputable section

namespace AxayBath

variable {f u v μ : ℝ → ℝ} {M W D : ℝ}

lemma lin_int {f μ : ℝ → ℝ} {a b k : ℝ} (_hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hμ : IntervalIntegrable μ volume a b) :
    ∫ x in a..b, (f x + k * μ x - k) = (∫ x in a..b, f x) + k * (∫ x in a..b, μ x) - k * (b - a) := by
  rw [intervalIntegral.integral_sub (hf.add (hμ.const_mul k)) intervalIntegrable_const,
    intervalIntegral.integral_add hf (hμ.const_mul k), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem almost_bathtub (hM : 0 ≤ M) (hMW : M ≤ W) (hD : 0 ≤ D)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hfi : IntervalIntegrable f volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (hfμ : IntervalIntegrable (fun x => f x * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M)
    (hlo : ∀ x ∈ Icc 0 M, f x ≤ f M + D) (hhi : ∀ x ∈ Icc M W, f M - D ≤ f x) :
    (∫ x in (0:ℝ)..M, f x) - 2 * D * M ≤ ∫ x in (0:ℝ)..W, f x * μ x := by
  have s1 : uIcc 0 M ⊆ uIcc 0 W := by
    rw [uIcc_of_le hM, uIcc_of_le (hM.trans hMW)]; exact Icc_subset_Icc le_rfl hMW
  have s2 : uIcc M W ⊆ uIcc 0 W := by
    rw [uIcc_of_le hMW, uIcc_of_le (hM.trans hMW)]; exact Icc_subset_Icc hM le_rfl
  have fA := hfi.mono_set s1
  have μA := hμi.mono_set s1
  have fμA := hfμ.mono_set s1
  have μB := hμi.mono_set s2
  have fμB := hfμ.mono_set s2
  set c0 := f M with hc0
  -- [0, M]
  have hA : ∫ x in (0:ℝ)..M, (f x + (c0 + D) * μ x - (c0 + D)) ≤ ∫ x in (0:ℝ)..M, f x * μ x := by
    apply intervalIntegral.integral_mono_on hM
      ((fA.add (μA.const_mul _)).sub intervalIntegrable_const) fμA
    intro x hx
    have hxW : x ∈ Icc 0 W := ⟨hx.1, hx.2.trans hMW⟩
    have h1 := hlo x hx
    have h2 := hμ1 x hxW
    nlinarith
  rw [lin_int hM fA μA] at hA
  -- [M, W]
  have hB : ∫ x in M..W, (c0 - D) * μ x ≤ ∫ x in M..W, f x * μ x := by
    apply intervalIntegral.integral_mono_on hMW (μB.const_mul _) fμB
    intro x hx
    have hxW : x ∈ Icc 0 W := ⟨hM.trans hx.1, hx.2⟩
    have h1 := hhi x hx
    have h2 := hμ0 x hxW
    nlinarith
  rw [intervalIntegral.integral_const_mul] at hB
  have eW := intervalIntegral.integral_add_adjacent_intervals fμA fμB
  have eμ := intervalIntegral.integral_add_adjacent_intervals μA μB
  have m1 : 0 ≤ ∫ x in (0:ℝ)..M, μ x :=
    intervalIntegral.integral_nonneg hM (fun x hx => hμ0 x ⟨hx.1, hx.2.trans hMW⟩)
  rw [hmass] at eμ
  have hn : ∫ x in M..W, μ x = M - ∫ x in (0:ℝ)..M, μ x := by linarith
  rw [hn] at hB
  nlinarith [mul_nonneg hD m1]

/-- the ordinary bathtub principle for a monotone weight -/
theorem bathtub_mono (hM : 0 ≤ M) (hMW : M ≤ W) (hu : MonotoneOn u (Icc 0 W))
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hui : IntervalIntegrable u volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (huμ : IntervalIntegrable (fun x => u x * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M) :
    (∫ x in (0:ℝ)..M, u x) ≤ ∫ x in (0:ℝ)..W, u x * μ x := by
  have hMm : M ∈ Icc 0 W := ⟨hM, hMW⟩
  have := almost_bathtub (D := 0) hM hMW le_rfl hμ0 hμ1 hui hμi huμ hmass
    (fun x hx => by rw [add_zero]; exact hu ⟨hx.1, hx.2.trans hMW⟩ hMm hx.2)
    (fun x hx => by rw [sub_zero]; exact hu hMm ⟨hM.trans hx.1, hx.2⟩ hx.1)
  linarith

/-- **Lemma 27.1**: a monotone part plus a part of oscillation at most D -/
theorem almost_bathtub_split (hM : 0 ≤ M) (hMW : M ≤ W) (hD : 0 ≤ D)
    (hu : MonotoneOn u (Icc 0 W)) (hv : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 W, v x - v y ≤ D)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hfi : IntervalIntegrable (fun x => u x + v x) volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (hfμ : IntervalIntegrable (fun x => (u x + v x) * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M) :
    (∫ x in (0:ℝ)..M, (u x + v x)) - 2 * D * M ≤ ∫ x in (0:ℝ)..W, (u x + v x) * μ x := by
  have hMm : M ∈ Icc 0 W := ⟨hM, hMW⟩
  exact almost_bathtub (f := fun x => u x + v x) hM hMW hD hμ0 hμ1 hfi hμi hfμ hmass
    (fun x hx => by
      have hxW : x ∈ Icc 0 W := ⟨hx.1, hx.2.trans hMW⟩
      have h1 := hu hxW hMm hx.2
      have h2 := hv x hxW M hMm
      show u x + v x ≤ u M + v M + D
      linarith)
    (fun x hx => by
      have hxW : x ∈ Icc 0 W := ⟨hM.trans hx.1, hx.2⟩
      have h1 := hu hMm hxW hx.1
      have h2 := hv M hMm x hxW
      show u M + v M - D ≤ u x + v x
      linarith)

end AxayBath
