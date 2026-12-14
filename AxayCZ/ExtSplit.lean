/-
  AxayCZ.ExtSplit — the outer red pairs below `2Lγ`.
  Prepared with an AI Assistant.

  `C2X3.ext2_lin` bounds `∫_{L'}^{2Y} RRe2` by the mean `(2/a)∫ μ̄(p)(2Y − p) − (2/a)(2Y − L')β̄`.
  `ext2_split` starts the outer pairs lower, at `L₁ ∈ [Y, L']`: the part `p ∈ [L₁, L']` keeps the
  class-wise products `(2/a)∫ (μ₀(p)Q(r₀)(2Y − p) + μ₁(p)Q(r₁)(2Y − p))/2`, the part `[L', 2Y]` is
  bounded as in `ext2_lin`.
-/
import AxayCZ.C2X3

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

theorem ext2_split (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 1 ≤ a)
    {Y L1 L' : ℝ} (hY0 : 0 ≤ Y) (hL1 : Y ≤ L1) (hL12 : L1 ≤ L') (hL2 : L' ≤ 2 * Y) :
    (2 / a) * (∫ p in L1..L', (μ0 p * Q (rd a μ0 q0) (2 * Y - p) + μ1 p * Q (rd a μ1 q1) (2 * Y - p)) / 2)
      + ((2 / a) * (∫ p in L'..(2 * Y), avg μ0 μ1 p * (2 * Y - p))
        - (2 / a) * (2 * Y - L') * ((2 * Y - L') - Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * Y - L')))
      ≤ ∫ ω in L1..(2 * Y), RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω := by
  have ha0 : 0 < a := by linarith
  set r0 := rd a μ0 q0 with hr0d
  set r1 := rd a μ1 q1 with hr1d
  have h0 : Col r0 := Col.rd ha hμ0 hq0
  have h1 : Col r1 := Col.rd ha hμ1 hq1
  set X := 2 * Y - L' with hX
  have hX0 : 0 ≤ X := by linarith
  have hL0 : 0 ≤ L1 := by linarith
  have hL1' : Y ≤ L' := le_trans hL1 hL12
  have hL12' : L1 ≤ 2 * Y := le_trans hL12 hL2
  have eQ : Q (rd a (avg μ0 μ1) (avg q0 q1)) X = (Q r0 X + Q r1 X) / 2 := by
    rw [← avg_rd, Q_avg h0 h1]
  have c0 := ext_tri_core hμ0 hq0 ha hY0 hL1 hL12'
  have c1 := ext_tri_core hμ1 hq1 ha hY0 hL1 hL12'
  rw [← hr0d] at c0
  rw [← hr1d] at c1
  have hsum : ∫ ω in L1..(2 * Y), RRe2 r0 r1 Y ω
      = ((∫ ω in L1..(2 * Y), RRe r0 Y ω) + ∫ ω in L1..(2 * Y), RRe r1 Y ω) / 2 := by
    unfold RRe2
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (ii_RRe_on h0 hY0 hL0 hL12' le_rfl)
        (ii_RRe_on h1 hY0 hL0 hL12' le_rfl)]
  have iQ : ∀ (m : ℝ → ℝ) (f : ℝ → ℝ), Col m → Col f → ∀ u v,
      IntervalIntegrable (fun p => m p * Q f (2 * Y - p)) volume u v := fun m f hm hf u v =>
    (ii_col hm _ _).mul_continuousOn
      ((continuous_Q hf).comp (by fun_prop : Continuous fun p : ℝ => 2 * Y - p)).continuousOn
  have iM : IntervalIntegrable (fun p => avg μ0 μ1 p * (2 * Y - p)) volume L' (2 * Y) :=
    (ii_col (Col.avg hμ0 hμ1) _ _).mul_continuousOn
      (by fun_prop : Continuous fun p : ℝ => 2 * Y - p).continuousOn
  -- split the class-wise products at `L'`
  have sp : ∀ (m f : ℝ → ℝ), Col m → Col f →
      ∫ p in L1..(2 * Y), m p * Q f (2 * Y - p)
        = (∫ p in L1..L', m p * Q f (2 * Y - p)) + ∫ p in L'..(2 * Y), m p * Q f (2 * Y - p) :=
    fun m f hm hf => (intervalIntegral.integral_add_adjacent_intervals (iQ m f hm hf _ _)
      (iQ m f hm hf _ _)).symm
  rw [sp μ0 r0 hμ0 h0] at c0
  rw [sp μ1 r1 hμ1 h1] at c1
  set βb := X - (Q r0 X + Q r1 X) / 2 with hβb
  have hpt : ∀ p ∈ Icc L' (2 * Y),
      avg μ0 μ1 p * (2 * Y - p) - βb ≤ (μ0 p * Q r0 (2 * Y - p) + μ1 p * Q r1 (2 * Y - p)) / 2 := by
    intro p hp
    have hxX : 2 * Y - p ≤ X := by rw [hX]; linarith [hp.1]
    have k : ∀ (m f : ℝ → ℝ), Col m → Col f →
        m p * (2 * Y - p) - (X - Q f X) ≤ m p * Q f (2 * Y - p) := by
      intro m f hm hf
      have hb := blue_mono hf hxX
      have hb0 : 0 ≤ X - Q f X := by linarith [Q_le hf hX0]
      have hm0 := hm.nonneg p
      have hm1 := hm.le_one p
      have e1 : m p * Q f (2 * Y - p) = m p * (2 * Y - p) - m p * ((2 * Y - p) - Q f (2 * Y - p)) := by
        ring
      have e2 : m p * ((2 * Y - p) - Q f (2 * Y - p)) ≤ m p * (X - Q f X) :=
        mul_le_mul_of_nonneg_left hb hm0
      have e3 : m p * (X - Q f X) ≤ X - Q f X := by nlinarith
      linarith
    have k0 := k μ0 r0 hμ0 h0
    have k1 := k μ1 r1 hμ1 h1
    have e : avg μ0 μ1 p * (2 * Y - p) = (μ0 p * (2 * Y - p) + μ1 p * (2 * Y - p)) / 2 := by
      unfold avg; ring
    rw [e, hβb]
    linarith
  have hint := intervalIntegral.integral_mono_on hL2 (iM.sub intervalIntegrable_const)
    (((iQ μ0 r0 hμ0 h0 _ _).add (iQ μ1 r1 hμ1 h1 _ _)).div_const 2) hpt
  rw [intervalIntegral.integral_sub iM intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add (iQ μ0 r0 hμ0 h0 _ _) (iQ μ1 r1 hμ1 h1 _ _)] at hint
  have hlo : ∫ p in L1..L', (μ0 p * Q r0 (2 * Y - p) + μ1 p * Q r1 (2 * Y - p)) / 2
      = ((∫ p in L1..L', μ0 p * Q r0 (2 * Y - p)) + ∫ p in L1..L', μ1 p * Q r1 (2 * Y - p)) / 2 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (iQ μ0 r0 hμ0 h0 _ _) (iQ μ1 r1 hμ1 h1 _ _)]
  rw [hsum, eQ, hlo]
  have hk : 0 ≤ 2 / a := by positivity
  have := mul_le_mul_of_nonneg_left hint hk
  have e2 : (2 / a) * ((∫ p in L'..(2 * Y), avg μ0 μ1 p * (2 * Y - p)) - (2 * Y - L') * βb)
      = (2 / a) * (∫ p in L'..(2 * Y), avg μ0 μ1 p * (2 * Y - p))
        - (2 / a) * (2 * Y - L') * (X - (Q r0 X + Q r1 X) / 2) := by rw [hβb]; ring
  rw [e2] at this
  have e3 : (2 / a) * (((∫ p in L'..(2 * Y), μ0 p * Q r0 (2 * Y - p))
      + ∫ p in L'..(2 * Y), μ1 p * Q r1 (2 * Y - p)) / 2)
      = ((2 / a) * (∫ p in L'..(2 * Y), μ0 p * Q r0 (2 * Y - p))
        + (2 / a) * ∫ p in L'..(2 * Y), μ1 p * Q r1 (2 * Y - p)) / 2 := by ring
  rw [e3] at this
  rw [mul_add] at c0 c1
  have e4 : (2 / a) * (((∫ p in L1..L', μ0 p * Q r0 (2 * Y - p))
      + ∫ p in L1..L', μ1 p * Q r1 (2 * Y - p)) / 2)
      = ((2 / a) * (∫ p in L1..L', μ0 p * Q r0 (2 * Y - p))
        + (2 / a) * ∫ p in L1..L', μ1 p * Q r1 (2 * Y - p)) / 2 := by ring
  rw [e4]
  linarith

end AxayC2
