/-
  AxayCZ.Bathtub27b — the almost-monotone bathtub with a quadratic gain (§21.4 step 1 and §27).

  If f ≤ f(M) + D − k(M − x) on [0, M] and f ≥ f(M) − D on [M, W], and η = M − ∫₀^M μ is the mass
  missing from [0, M], then  ∫₀^M f − 2Dη + kη²/2 ≤ ∫₀^W f·μ  (`almost_bathtub_gain`).
  Hence, for k > 0, the loss against the front-loaded colour is at most 2D²/k (`almost_bathtub_quad`):
  a defect D of monotonicity costs only quadratically when the kernel has slope at least k.
  Prepared with an AI Assistant.
-/
import AxayCZ.Bathtub27

open MeasureTheory Set intervalIntegral

noncomputable section

namespace AxayBath

/-- the inner bathtub: mass η (density in [0,1]) on [0, M] against the weight M − x -/
lemma tri_bound {ν : ℝ → ℝ} {M η : ℝ} (hη : 0 ≤ η) (hηM : η ≤ M)
    (hν0 : ∀ x ∈ Icc 0 M, 0 ≤ ν x) (hν1 : ∀ x ∈ Icc 0 M, ν x ≤ 1)
    (hνi : IntervalIntegrable ν volume 0 M) (hmass : ∫ x in (0:ℝ)..M, ν x = η) :
    η ^ 2 / 2 ≤ ∫ x in (0:ℝ)..M, (M - x) * ν x := by
  have hM : 0 ≤ M := hη.trans hηM
  have hK : 0 ≤ M - η := by linarith
  have sA : uIcc 0 (M - η) ⊆ uIcc 0 M := by
    rw [uIcc_of_le hK, uIcc_of_le hM]; exact Icc_subset_Icc le_rfl (by linarith)
  have sB : uIcc (M - η) M ⊆ uIcc 0 M := by
    rw [uIcc_of_le (by linarith : M - η ≤ M), uIcc_of_le hM]; exact Icc_subset_Icc hK le_rfl
  have cont : Continuous (fun x : ℝ => M - x) := by continuity
  have hwi : IntervalIntegrable (fun x => (M - x) * ν x) volume 0 M :=
    hνi.continuousOn_mul cont.continuousOn
  have νA := hνi.mono_set sA
  have νB := hνi.mono_set sB
  have wA := hwi.mono_set sA
  have wB := hwi.mono_set sB
  have iA : ∫ x in (0:ℝ)..(M - η), η * ν x ≤ ∫ x in (0:ℝ)..(M - η), (M - x) * ν x := by
    apply intervalIntegral.integral_mono_on hK (νA.const_mul _) wA
    intro x hx
    have := hν0 x ⟨hx.1, by linarith [hx.2]⟩
    have : η ≤ M - x := by linarith [hx.2]
    nlinarith
  have lin : IntervalIntegrable (fun x : ℝ => η * ν x + (M - x - η)) volume (M - η) M :=
    (νB.const_mul _).add (by
      apply Continuous.intervalIntegrable; continuity)
  have iB : ∫ x in (M - η)..M, (η * ν x + (M - x - η)) ≤ ∫ x in (M - η)..M, (M - x) * ν x := by
    apply intervalIntegral.integral_mono_on (by linarith) lin wB
    intro x hx
    have h1 := hν1 x ⟨by linarith [hx.1], hx.2⟩
    have : M - x - η ≤ 0 := by linarith [hx.1]
    nlinarith
  have e1 : ∫ x in (M - η)..M, (η * ν x + (M - x - η))
      = η * (∫ x in (M - η)..M, ν x) + (∫ x in (M - η)..M, (M - x - η)) := by
    rw [intervalIntegral.integral_add (νB.const_mul _) (by apply Continuous.intervalIntegrable; continuity),
      intervalIntegral.integral_const_mul]
  have e2 : ∫ x in (M - η)..M, (M - x - η) = -(η ^ 2 / 2) := by
    have : (fun x : ℝ => M - x - η) = fun x => (M - η) - x := by ext x; ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_const_mul] at iA
  rw [e1, e2] at iB
  have eW := intervalIntegral.integral_add_adjacent_intervals wA wB
  have eν := intervalIntegral.integral_add_adjacent_intervals νA νB
  rw [hmass] at eν
  nlinarith

variable {f μ : ℝ → ℝ} {M W D k : ℝ}

theorem almost_bathtub_gain (hM : 0 ≤ M) (hMW : M ≤ W) (_hD : 0 ≤ D) (hk : 0 ≤ k)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hfi : IntervalIntegrable f volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (hfμ : IntervalIntegrable (fun x => f x * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M)
    (hlo : ∀ x ∈ Icc 0 M, f x ≤ f M + D - k * (M - x)) (hhi : ∀ x ∈ Icc M W, f M - D ≤ f x) :
    (∫ x in (0:ℝ)..M, f x) - 2 * D * (M - ∫ x in (0:ℝ)..M, μ x)
      + k * (M - ∫ x in (0:ℝ)..M, μ x) ^ 2 / 2 ≤ ∫ x in (0:ℝ)..W, f x * μ x := by
  have s1 : uIcc 0 M ⊆ uIcc 0 W := by
    rw [uIcc_of_le hM, uIcc_of_le (hM.trans hMW)]; exact Icc_subset_Icc le_rfl hMW
  have s2 : uIcc M W ⊆ uIcc 0 W := by
    rw [uIcc_of_le hMW, uIcc_of_le (hM.trans hMW)]; exact Icc_subset_Icc hM le_rfl
  have fA := hfi.mono_set s1
  have μA := hμi.mono_set s1
  have fμA := hfμ.mono_set s1
  have μB := hμi.mono_set s2
  have fμB := hfμ.mono_set s2
  set m := ∫ x in (0:ℝ)..M, μ x with hm
  set c0 := f M with hc0
  have cont : Continuous (fun x : ℝ => M - x) := by continuity
  have νA : IntervalIntegrable (fun x => 1 - μ x) volume 0 M := intervalIntegrable_const.sub μA
  have wA : IntervalIntegrable (fun x => (M - x) * (1 - μ x)) volume 0 M :=
    νA.continuousOn_mul cont.continuousOn
  have gA : IntervalIntegrable (fun x => f x + (c0 + D) * μ x - (c0 + D)
      + k * ((M - x) * (1 - μ x))) volume 0 M :=
    ((fA.add (μA.const_mul _)).sub intervalIntegrable_const).add (wA.const_mul _)
  have hA : ∫ x in (0:ℝ)..M, (f x + (c0 + D) * μ x - (c0 + D) + k * ((M - x) * (1 - μ x)))
      ≤ ∫ x in (0:ℝ)..M, f x * μ x := by
    apply intervalIntegral.integral_mono_on hM gA fμA
    intro x hx
    have hxW : x ∈ Icc 0 W := ⟨hx.1, hx.2.trans hMW⟩
    have h1 := hlo x hx
    have h2 := hμ1 x hxW
    nlinarith
  rw [intervalIntegral.integral_add ((fA.add (μA.const_mul _)).sub intervalIntegrable_const)
    (wA.const_mul _), lin_int hM fA μA, intervalIntegral.integral_const_mul] at hA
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
  rw [hmass] at eμ
  have m0 : 0 ≤ m :=
    intervalIntegral.integral_nonneg hM (fun x hx => hμ0 x ⟨hx.1, hx.2.trans hMW⟩)
  have m1 : m ≤ M := by
    have := intervalIntegral.integral_mono_on hM μA (intervalIntegrable_const (c := (1:ℝ)))
      (fun x hx => hμ1 x ⟨hx.1, hx.2.trans hMW⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
    exact this
  have hνm : ∫ x in (0:ℝ)..M, (1 - μ x) = M - m := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const μA, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
  have tri := tri_bound (ν := fun x => 1 - μ x) (by linarith) (by linarith)
    (fun x hx => by have := hμ1 x ⟨hx.1, hx.2.trans hMW⟩; linarith)
    (fun x hx => by have := hμ0 x ⟨hx.1, hx.2.trans hMW⟩; linarith) νA hνm
  have hn : ∫ x in M..W, μ x = M - m := by linarith
  rw [hn] at hB
  nlinarith [mul_le_mul_of_nonneg_left tri hk]

/-- the loss against the front-loaded colour is at most 2D²/k -/
theorem almost_bathtub_quad (hM : 0 ≤ M) (hMW : M ≤ W) (hD : 0 ≤ D) (hk : 0 < k)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hfi : IntervalIntegrable f volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (hfμ : IntervalIntegrable (fun x => f x * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M)
    (hlo : ∀ x ∈ Icc 0 M, f x ≤ f M + D - k * (M - x)) (hhi : ∀ x ∈ Icc M W, f M - D ≤ f x) :
    (∫ x in (0:ℝ)..M, f x) - 2 * D ^ 2 / k ≤ ∫ x in (0:ℝ)..W, f x * μ x := by
  have h := almost_bathtub_gain hM hMW hD hk.le hμ0 hμ1 hfi hμi hfμ hmass hlo hhi
  set η := M - ∫ x in (0:ℝ)..M, μ x
  have key : 2 * D * η - k * η ^ 2 / 2 ≤ 2 * D ^ 2 / k := by
    rw [le_div_iff₀ hk]
    nlinarith [sq_nonneg (k * η - 2 * D)]
  linarith

/-- **§21.4 step 1 with (S2) weakened.**  The kernel is u + v: u has slope at least k on [0, W]
(the part (2mw/c²)(1 − cc) + B(2ρ − 1)₊), and v has oscillation at most D on [0, W]
(the part −B(2ρ − 1)₋, so D ≤ B·|{ρ < ½}|).  Then the loss against the front-loaded colour is ≤ 2D²/k. -/
theorem split_bathtub_quad {u v : ℝ → ℝ} (hM : 0 ≤ M) (hMW : M ≤ W) (hD : 0 ≤ D) (hk : 0 < k)
    (hu : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 W, x ≤ y → k * (y - x) ≤ u y - u x)
    (hv : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 W, v x - v y ≤ D)
    (hμ0 : ∀ x ∈ Icc 0 W, 0 ≤ μ x) (hμ1 : ∀ x ∈ Icc 0 W, μ x ≤ 1)
    (hfi : IntervalIntegrable (fun x => u x + v x) volume 0 W) (hμi : IntervalIntegrable μ volume 0 W)
    (hfμ : IntervalIntegrable (fun x => (u x + v x) * μ x) volume 0 W)
    (hmass : ∫ x in (0:ℝ)..W, μ x = M) :
    (∫ x in (0:ℝ)..M, (u x + v x)) - 2 * D ^ 2 / k ≤ ∫ x in (0:ℝ)..W, (u x + v x) * μ x := by
  have hMm : M ∈ Icc 0 W := ⟨hM, hMW⟩
  exact almost_bathtub_quad (f := fun x => u x + v x) hM hMW hD hk hμ0 hμ1 hfi hμi hfμ hmass
    (fun x hx => by
      have hxW : x ∈ Icc 0 W := ⟨hx.1, hx.2.trans hMW⟩
      have h1 := hu x hxW M hMm hx.2
      have h2 := hv x hxW M hMm
      show u x + v x ≤ u M + v M + D - k * (M - x)
      linarith)
    (fun x hx => by
      have hxW : x ∈ Icc 0 W := ⟨hM.trans hx.1, hx.2⟩
      have h1 := hu M hMm x hxW hx.1
      have h2 := hv M hMm x hxW
      have h3 : 0 ≤ k * (x - M) := mul_nonneg hk.le (by linarith [hx.1])
      show u M + v M - D ≤ u x + v x
      linarith)

end AxayBath
