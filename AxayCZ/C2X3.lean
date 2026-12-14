/-
  AxayCZ.C2X3 — the exact lower bound for c = 2, part 3: the half-red deficit for two classes.

  * `ext_tri_core`: for one class, `∫_{L'}^{2Y} RRe ≥ (2/a) ∫_{L'}^{2Y} μ(p) Q(2Y − p) dp`
    (`Y ≤ L' ≤ 2Y`; `Asym.ext_tri` with the half-length `Y` separated from the weight `1/a`).
  * `ext2_lin`: averaging the two classes, the class-wise products give a bound linear in the mean:
    `∫_{L'}^{2Y} RRe2 ≥ (2/a) ∫_{L'}^{2Y} μ̄(p)(2Y − p) dp − (2/a)(2Y − L') β̄(2Y − L')`.
  * `H5_two` (12.7′): for c = 2 (`L = a/2`, `Y = L/2`), a balanced point `c ∈ [2/5, 1/2)` and
    `RRe2 ≤ BBe2` on `[2Lc, L]`:
    `W₁ + Ext ≥ L(1 − 2c)²/(2(L + 1)) − 2(1 − 2c)(M₂ + g) − (1 − 2c) β̄(L(1 − 2c))`,
    and `L(1 − 2c)²/(2(L + 1)) = a(1 − 2c)²/(2(a + 2))`.
-/
import AxayCZ.C2X2

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q r : ℝ → ℝ} {a : ℝ}

/-- one class: the outer red pairs through the red tail, at half-length `Y` -/
theorem ext_tri_core (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {Y L' : ℝ} (hY0 : 0 ≤ Y)
    (hL1 : Y ≤ L') (hL2 : L' ≤ 2 * Y) :
    (2 / a) * ∫ p in L'..(2 * Y), μ p * Q (rd a μ q) (2 * Y - p)
      ≤ ∫ ω in L'..(2 * Y), RRe (rd a μ q) Y ω := by
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
  have hRRe_i : IntervalIntegrable (RRe r Y) volume L' (2 * Y) := by
    refine ii_of_bound_on (measurable_RRe hr Y) hL2 (C := 3 * Y) (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have b1 := abs_int_Hk_le hr Y ω hY0
    have r0 := RR_nonneg hr hω0
    have r1 := RR_le hr hω0
    have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
    rw [abs_le] at b1 ⊢
    rw [e1]
    constructor <;> linarith [hω.2]
  have hKi : IntervalIntegrable (fun ω => ∫ p in L'..(2 * Y), Kt r μ ω p) volume L' (2 * Y) := by
    have hm : Measurable (fun ω => ∫ p in L'..(2 * Y), Kt r μ ω p) :=
      measurable_int_const (F := fun ω p => Kt r μ ω p) (Kt_meas hr hμ) L' (2 * Y)
    refine ii_of_bound (C := 2 * Y - L') hm (fun ω => ?_) L' (2 * Y)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := L') (b := 2 * Y) (C := 1)
      (f := fun p => Kt r μ ω p) (fun p _ => by simpa [Real.norm_eq_abs] using Kt_abs hr hμ ω p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * Y - L')] at this
    simpa using this
  have hExt2 : (2 / a) * ∫ ω in L'..(2 * Y), ∫ p in L'..(2 * Y), Kt r μ ω p
      ≤ ∫ ω in L'..(2 * Y), RRe r Y ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hL2 (hKi.const_mul _) hRRe_i
    intro ω hω
    have h1 : Y ≤ ω := by linarith [hω.1]
    have h2 : ω ≤ 2 * Y := hω.2
    rw [RRe_eq hr hY0 h1 h2, Kt_int_p hr hμ hω.1 hω.2]
    have hsub : ∫ y in (0:ℝ)..(ω - L'), r y * μ (ω - y) = ∫ p in L'..ω, r (ω - p) * μ p := by
      have e := intervalIntegral.integral_comp_sub_left (fun p => r (ω - p) * μ p) ω
        (a := 0) (b := ω - L')
      simp only [sub_sub_cancel, sub_zero] at e
      exact e
    rw [← hsub]
    have hle : ∫ y in (0:ℝ)..(ω - L'), r y * r (ω - y) ≤ ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith [hω.1]) (by linarith)
        (Filter.Eventually.of_forall (fun y => mul_nonneg (hr.nonneg _) (hr.nonneg _)))
        (ii_conv hr ω 0 (ω - Y))
    have hpt : ∫ y in (0:ℝ)..(ω - L'), r y * μ (ω - y) / a
        ≤ ∫ y in (0:ℝ)..(ω - L'), r y * r (ω - y) := by
      apply intervalIntegral.integral_mono_on (by linarith [hω.1])
      · exact (ii_of_bound (C := 1) ((hr.meas).mul (hμ.meas.comp (measurable_const.sub measurable_id)))
            (fun y => abs_mul_le_one (hr.abs_le _) (hμ.abs_le _)) 0 (ω - L')).div_const a
      · exact ii_conv hr ω 0 (ω - L')
      intro y _
      have : μ (ω - y) / a ≤ r (ω - y) := by
        simp only [hrdef, rd]
        have := mul_nonneg hk1 (hq.nonneg (ω - y)); linarith
      have hy := hr.nonneg y
      calc r y * μ (ω - y) / a = r y * (μ (ω - y) / a) := by ring
        _ ≤ r y * r (ω - y) := mul_le_mul_of_nonneg_left this hy
    have e : ∫ y in (0:ℝ)..(ω - L'), r y * μ (ω - y) / a
        = (1 / a) * ∫ y in (0:ℝ)..(ω - L'), r y * μ (ω - y) := by
      rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
      intro y _; simp only; ring
    rw [e] at hpt
    have : 2 / a * ∫ y in (0:ℝ)..(ω - L'), r y * μ (ω - y)
        = 2 * ((1 / a) * ∫ y in (0:ℝ)..(ω - L'), r y * μ (ω - y)) := by ring
    linarith
  have hExt3 : ∫ ω in L'..(2 * Y), ∫ p in L'..(2 * Y), Kt r μ ω p
      = ∫ p in L'..(2 * Y), μ p * Q r (2 * Y - p) := by
    rw [Kt_swap hr hμ]
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le hL2] at hp
    exact Kt_int_ω hr hμ hp.1 hp.2
  rw [hExt3] at hExt2
  exact hExt2

/-- `∫_{2c}^1 min(ω − 2c, K(1 − ω)) dω = K(1 − 2c)²/(2(K + 1))` -/
lemma int_min_HK {K : ℝ} (hK : 0 < K) {c : ℝ} (hc : 2 * c ≤ 1) :
    ∫ ω in (2 * c)..1, min (ω - 2 * c) (K * (1 - ω)) = K * (1 - 2 * c) ^ 2 / (2 * (K + 1)) := by
  have h2a : 0 < K + 1 := by linarith
  set wc := (K + 2 * c) / (K + 1) with hwc
  have hw1 : 2 * c ≤ wc := by
    rw [hwc, le_div_iff₀ h2a]; nlinarith
  have hw2 : wc ≤ 1 := by
    rw [hwc, div_le_iff₀ h2a]; linarith
  have hcont : Continuous (fun ω : ℝ => min (ω - 2 * c) (K * (1 - ω))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (2 * c) wc)
    (hcont.intervalIntegrable wc 1)]
  have l1 : ∫ ω in (2 * c)..wc, min (ω - 2 * c) (K * (1 - ω))
      = ∫ ω in (2 * c)..wc, (1 * ω + (-(2 * c))) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [uIcc_of_le hw1] at hω
    simp only
    rw [min_eq_left]
    · ring
    have : ω * (K + 1) ≤ K + 2 * c := by
      have := hω.2; rw [hwc, le_div_iff₀ h2a] at this; linarith
    nlinarith
  have l2 : ∫ ω in wc..1, min (ω - 2 * c) (K * (1 - ω))
      = ∫ ω in wc..1, ((-K) * ω + K) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [uIcc_of_le hw2] at hω
    simp only
    rw [min_eq_right]
    · ring
    have : K + 2 * c ≤ ω * (K + 1) := by
      have := hω.1; rw [hwc, div_le_iff₀ h2a] at this; linarith
    nlinarith
  rw [l1, l2, int_affine, int_affine, hwc]
  field_simp
  ring

lemma ii_RRe_on (hr : Col r) {Y : ℝ} (hY0 : 0 ≤ Y) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 2 * Y) : IntervalIntegrable (RRe r Y) volume u v := by
  refine ii_of_bound_on (measurable_RRe hr Y) huv (C := 3 * Y) (fun ω hω => ?_)
  have hω0 : 0 ≤ ω := by linarith [hω.1]
  have b1 := abs_int_Hk_le hr Y ω hY0
  have r0 := RR_nonneg hr hω0
  have r1 := RR_le hr hω0
  have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
  rw [abs_le] at b1 ⊢
  rw [e1]
  constructor <;> linarith [hω.2]

end Asym

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a : ℝ}

/-- **two classes, the outer red pairs, linear in the mean** -/
theorem ext2_lin (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 1 ≤ a)
    {Y L' : ℝ} (hY0 : 0 ≤ Y) (hL1 : Y ≤ L') (hL2 : L' ≤ 2 * Y) :
    (2 / a) * (∫ p in L'..(2 * Y), avg μ0 μ1 p * (2 * Y - p))
        - (2 / a) * (2 * Y - L') * ((2 * Y - L') - Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * Y - L'))
      ≤ ∫ ω in L'..(2 * Y), RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω := by
  have ha0 : 0 < a := by linarith
  set r0 := rd a μ0 q0 with hr0d
  set r1 := rd a μ1 q1 with hr1d
  have h0 : Col r0 := Col.rd ha hμ0 hq0
  have h1 : Col r1 := Col.rd ha hμ1 hq1
  set X := 2 * Y - L' with hX
  have hX0 : 0 ≤ X := by linarith
  have hL0 : 0 ≤ L' := by linarith
  have eQ : Q (rd a (avg μ0 μ1) (avg q0 q1)) X = (Q r0 X + Q r1 X) / 2 := by
    rw [← avg_rd, Q_avg h0 h1]
  have c0 := ext_tri_core hμ0 hq0 ha hY0 hL1 hL2
  have c1 := ext_tri_core hμ1 hq1 ha hY0 hL1 hL2
  rw [← hr0d] at c0
  rw [← hr1d] at c1
  have hsum : ∫ ω in L'..(2 * Y), RRe2 r0 r1 Y ω
      = ((∫ ω in L'..(2 * Y), RRe r0 Y ω) + ∫ ω in L'..(2 * Y), RRe r1 Y ω) / 2 := by
    unfold RRe2
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (ii_RRe_on h0 hY0 hL0 hL2 le_rfl) (ii_RRe_on h1 hY0 hL0 hL2 le_rfl)]
  have iQ : ∀ (m : ℝ → ℝ) (f : ℝ → ℝ), Col m → Col f →
      IntervalIntegrable (fun p => m p * Q f (2 * Y - p)) volume L' (2 * Y) := fun m f hm hf =>
    (ii_col hm _ _).mul_continuousOn
      ((continuous_Q hf).comp (by fun_prop : Continuous fun p : ℝ => 2 * Y - p)).continuousOn
  have iM : IntervalIntegrable (fun p => avg μ0 μ1 p * (2 * Y - p)) volume L' (2 * Y) :=
    (ii_col (Col.avg hμ0 hμ1) _ _).mul_continuousOn
      (by fun_prop : Continuous fun p : ℝ => 2 * Y - p).continuousOn
  set βb := X - (Q r0 X + Q r1 X) / 2 with hβb
  have hpt : ∀ p ∈ Icc L' (2 * Y),
      avg μ0 μ1 p * (2 * Y - p) - βb ≤ (μ0 p * Q r0 (2 * Y - p) + μ1 p * Q r1 (2 * Y - p)) / 2 := by
    intro p hp
    have hx0 : 0 ≤ 2 * Y - p := by linarith [hp.2]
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
    (((iQ μ0 r0 hμ0 h0).add (iQ μ1 r1 hμ1 h1)).div_const 2) hpt
  rw [intervalIntegral.integral_sub iM intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add (iQ μ0 r0 hμ0 h0) (iQ μ1 r1 hμ1 h1)] at hint
  rw [hsum, eQ]
  have hk : 0 ≤ 2 / a := by positivity
  have := mul_le_mul_of_nonneg_left hint hk
  have e : (2 / a) * (((∫ p in L'..(2 * Y), μ0 p * Q r0 (2 * Y - p))
      + ∫ p in L'..(2 * Y), μ1 p * Q r1 (2 * Y - p)) / 2)
      = ((2 / a) * (∫ p in L'..(2 * Y), μ0 p * Q r0 (2 * Y - p))
        + (2 / a) * ∫ p in L'..(2 * Y), μ1 p * Q r1 (2 * Y - p)) / 2 := by ring
  rw [e] at this
  have e2 : (2 / a) * ((∫ p in L'..(2 * Y), avg μ0 μ1 p * (2 * Y - p)) - (2 * Y - L') * βb)
      = (2 / a) * (∫ p in L'..(2 * Y), avg μ0 μ1 p * (2 * Y - p))
        - (2 / a) * (2 * Y - L') * (X - (Q r0 X + Q r1 X) / 2) := by rw [hβb]; ring
  rw [e2] at this
  linarith

/-- **12.7′, the half-red deficit for c = 2 with the exact slopes**: `L = a/2`, `Y = L/2`, a
  balanced point `c ∈ [2/5, 1/2)` of the mean and `RRe2 ≤ BBe2` on `[2Lc, L]`; with
  `M₂ = (1/a)∫_{2c}^1 μ̄`, `g = (1 − 1/a)∫_{2c}^{Y} q̄`, `β̄₂ = β̄(L(1 − 2c))`:
  `W₁ + Ext ≥ L(1 − 2c)²/(2(L + 1)) − 2(1 − 2c)(M₂ + g) − (1 − 2c) β̄₂` -/
theorem H5_two (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 8 ≤ a) {c : ℝ}
    (hc1 : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hext : ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) :
    a / 2 * (1 - 2 * c) ^ 2 / (2 * (a / 2 + 1))
      - 2 * (1 - 2 * c) * ((1 / a) * (∫ s in (2 * c)..1, avg μ0 μ1 s)
          + (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s))
      - (1 - 2 * c) * (a / 2 * (1 - 2 * c)
          - Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 * (1 - 2 * c)))
      ≤ (∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (a / 2 * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + ∫ ω in (a / 2 / 2)..(2 * (a / 2 / 2)),
            min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω)
              (BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have h0 : Col (rd a μ0 q0) := Col.rd ha1 hμ0 hq0
  have h1 : Col (rd a μ1 q1) := Col.rd ha1 hμ1 hq1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  set μ := avg μ0 μ1 with hμd
  set q := avg q0 q1 with hqd
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set L := a / 2 with hLd
  have hL0 : 0 < L := by positivity
  have hL4 : 4 ≤ L := by rw [hLd]; linarith
  have h2La : 2 * L = a := by rw [hLd]; ring
  set Y := L / 2 with hYd
  have hY0 : 0 ≤ Y := by positivity
  have h2Y : 2 * Y = L := by rw [hYd]; ring
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have h2c1 : 2 * c ≤ 1 := by linarith
  set M2 := (1 / a) * ∫ s in (2 * c)..1, μ s with hM2
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hg
  set β₂ := L * (1 - 2 * c) - Q r (L * (1 - 2 * c)) with hβ₂
  have hM20 : 0 ≤ M2 := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg h2c1 (fun s _ => hμ.nonneg s))
  have hg0 : 0 ≤ g := mul_nonneg hk1
    (intervalIntegral.integral_nonneg (by rw [hYd]; linarith) (fun s _ => hq.nonneg s))
  set E := 2 * (M2 + g) with hE
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  -- the blue sums
  have hPm : ∀ ω, 2 * c ≤ ω → ω ≤ 1 → (ω - 2 * c) - E ≤ max (-Pf r ω) 0 := by
    intro ω h1' h2'
    have hQ : Q r ω = c + ∫ s in (2 * c)..ω, r s := by
      have h' := Q_sub hr (2 * c) ω; rw [hbal] at h'; linarith
    have hsplit := int_rd_split hμ hq (2 * c) ω (a := a)
    rw [← hrdef] at hsplit
    have hμle : (1 / a) * ∫ s in (2 * c)..ω, μ s ≤ M2 :=
      mul_le_mul_of_nonneg_left (int_sub_le hμ le_rfl h1' h2') (by positivity)
    have hqle : (1 - 1 / a) * ∫ s in (2 * c)..ω, q s ≤ g :=
      mul_le_mul_of_nonneg_left (int_sub_le hq le_rfl h1' (by rw [hYd]; linarith)) hk1
    refine le_trans ?_ (le_max_left _ _)
    unfold Pf; rw [hQ, hsplit, hE]
    linarith
  -- the outer pairs: `Ext ≥ ∫_{2Lc}^{L} RRe2`
  set L' := 2 * L * c with hL'
  have hL1' : Y ≤ L' := by rw [hYd, hL']; nlinarith
  have hL2' : L' ≤ 2 * Y := by rw [h2Y, hL']; nlinarith
  have hExt1 : ∫ ω in L'..(2 * Y), RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω
      ≤ ∫ ω in Y..(2 * Y), min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) := by
    have hi := ii_min_RRe2 h0 h1 hY0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le hL1', uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hL2'))
      (hi.mono_set (by rw [uIcc_of_le hL2', uIcc_of_le (by linarith)]; exact Icc_subset_Icc hL1' le_rfl))]
    have hnn : 0 ≤ ∫ ω in Y..L', min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) := by
      apply intervalIntegral.integral_nonneg hL1'
      intro ω hω
      show 0 ≤ min ((RRe (rd a μ0 q0) Y ω + RRe (rd a μ1 q1) Y ω) / 2)
        ((RRe (fun x => 1 - rd a μ0 q0 x) Y ω + RRe (fun x => 1 - rd a μ1 q1 x) Y ω) / 2)
      have := RRe_nonneg h0 hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h1 hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h0.compl hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h1.compl hY0 hω.1 (by linarith [hω.2])
      exact le_min (by linarith) (by linarith)
    have heq : ∫ ω in L'..(2 * Y), min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω)
        = ∫ ω in L'..(2 * Y), RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω := by
      apply intervalIntegral.integral_congr
      intro ω hω
      rw [uIcc_of_le hL2'] at hω
      exact min_eq_left (hext ω ⟨hω.1, hω.2⟩)
    rw [heq]; linarith
  have hExt2 := ext2_lin hμ0 hq0 hμ1 hq1 ha1 hY0 hL1' hL2'
  try rw [← hμd] at hExt2
  try rw [← hqd] at hExt2
  try rw [← hrdef] at hExt2
  rw [h2Y] at hExt2
  rw [h2Y] at hExt1
  -- change of variable `p = Lω`
  have hcv : ∫ ω in (2 * c)..1, μ (L * ω) * (L - L * ω)
      = (1 / L) * ∫ p in L'..L, μ p * (L - p) := by
    have e := intervalIntegral.integral_comp_mul_left (fun p => μ p * (L - p)) (ne_of_gt hL0)
      (a := 2 * c) (b := 1)
    simp only [smul_eq_mul, mul_one] at e
    rw [show L * (2 * c) = 2 * L * c by ring] at e
    rw [e, one_div]
  have hLL' : L - L' = L * (1 - 2 * c) := by rw [hL']; ring
  rw [hLL'] at hExt2
  have hExt3 : (∫ ω in (2 * c)..1, μ (L * ω) * (L - L * ω)) - (1 - 2 * c) * β₂
      ≤ ∫ ω in Y..L, min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) := by
    rw [hcv]
    have e1 : (2 / a) * ∫ p in L'..L, μ p * (L - p) = (1 / L) * ∫ p in L'..L, μ p * (L - p) := by
      rw [← h2La]; field_simp
    have e2 : (2 / a) * (L * (1 - 2 * c)) * (L * (1 - 2 * c) - Q r (L * (1 - 2 * c)))
        = (1 - 2 * c) * β₂ := by rw [hβ₂, ← h2La]; field_simp
    linarith
  -- integrability
  have hmμ : Measurable (fun ω => μ (L * ω)) := hμ.meas.comp (measurable_const_mul L)
  have iμ : ∀ u v, IntervalIntegrable (fun ω => μ (L * ω)) volume u v := fun u v =>
    ii_of_bound (C := 1) hmμ (fun _ => hμ.abs_le _) u v
  have iν : ∀ u v, IntervalIntegrable (fun ω => 1 - μ (L * ω)) volume u v := fun u v =>
    intervalIntegrable_const.sub (iμ u v)
  have iX : IntervalIntegrable (fun ω => (1 - μ (L * ω)) * ((ω - 2 * c) - E)) volume (2 * c) 1 :=
    (iν _ _).mul_continuousOn (by fun_prop : Continuous fun ω : ℝ => (ω - 2 * c) - E).continuousOn
  have iZ : IntervalIntegrable (fun ω => μ (L * ω) * (L - L * ω)) volume (2 * c) 1 :=
    (iμ _ _).mul_continuousOn (by fun_prop : Continuous fun ω : ℝ => L - L * ω).continuousOn
  have hW : ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * ((ω - 2 * c) - E)
      ≤ ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0 := by
    apply intervalIntegral.integral_mono_on h2c1 iX (ii_nu_neg hμ hr _ _)
    intro ω hω
    exact mul_le_mul_of_nonneg_left (hPm ω hω.1 hω.2) (by linarith [hμ.le_one (L * ω)])
  have hcm : Continuous (fun ω : ℝ => min (ω - 2 * c) (L * (1 - ω)) - E) := by fun_prop
  have hmix : ∫ ω in (2 * c)..1, (min (ω - 2 * c) (L * (1 - ω)) - E)
      ≤ (∫ ω in (2 * c)..1, (1 - μ (L * ω)) * ((ω - 2 * c) - E))
        + ∫ ω in (2 * c)..1, μ (L * ω) * (L - L * ω) := by
    rw [← intervalIntegral.integral_add iX iZ]
    apply intervalIntegral.integral_mono_on h2c1 (hcm.intervalIntegrable _ _) (iX.add iZ)
    intro ω _
    have hm0 := hμ.nonneg (L * ω)
    have hm1 := hμ.le_one (L * ω)
    set m := min (ω - 2 * c) (L * (1 - ω)) with hm
    have k1 : m ≤ ω - 2 * c := min_le_left _ _
    have k2 : m ≤ L * (1 - ω) := min_le_right _ _
    have kX : m - E ≤ (ω - 2 * c) - E := by linarith
    have kZ : m - E ≤ L - L * ω := by linarith
    have := mul_le_mul_of_nonneg_left kX (show 0 ≤ 1 - μ (L * ω) by linarith)
    have := mul_le_mul_of_nonneg_left kZ hm0
    nlinarith
  have hval : ∫ ω in (2 * c)..1, (min (ω - 2 * c) (L * (1 - ω)) - E)
      = L * (1 - 2 * c) ^ 2 / (2 * (L + 1)) - E * (1 - 2 * c) := by
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun ω : ℝ =>
        min (ω - 2 * c) (L * (1 - ω))).intervalIntegrable _ _) intervalIntegrable_const,
      int_min_HK hL0 h2c1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hEexp : E * (1 - 2 * c) = 2 * (1 - 2 * c) * (M2 + g) := by rw [hE]; ring
  rw [h2Y]
  linarith

end AxayC2
