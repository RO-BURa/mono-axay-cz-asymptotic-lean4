/-
  AxayCZ.C2X7 — the exact lower bound for c = 2: a crude half-red deficit for two classes
  (for case C, `1/2 − c` large), with each class's red pairs cut at `Q_j(δ)`.

  `Hc_two`: for `c ∈ [2/5, 1/2)`, `δ = 1/2 − c`, a balanced point of the mean and
  `RRe2 ≤ BBe2` on `[2Lc, L]` (`L = a/2`):
    `W₁ + Ext ≥ (1 − 1/a)²δ² − 2(1 − 1/a)δ (M₂ + g + B(δ))`.
-/
import AxayCZ.C2X6

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a : ℝ}

/-- the pointwise mix for one class -/
lemma mix_one {m A B D bd : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hD : 0 ≤ D) (hA : A ≤ 2 * D)
    (hbd : 0 ≤ bd) (hB : D - bd ≤ B) :
    A / 2 - bd ≤ (1 - m) * max A 0 + m * B := by
  have hP0 : 0 ≤ max A 0 := le_max_right _ _
  have hP : max A 0 ≤ 2 * D := max_le hA (by linarith)
  have hAP : A ≤ max A 0 := le_max_left _ _
  have k1 : m * (max A 0 / 2 - bd) ≤ m * B := mul_le_mul_of_nonneg_left (by linarith) hm0
  have k2 : 0 ≤ (1 - m) * (max A 0 / 2) := mul_nonneg (by linarith) (by linarith)
  have k3 : m * bd ≤ bd := by nlinarith
  nlinarith

/-- `Q(δ) ≥ (1 − 1/a)δ − B(δ)` -/
lemma Q_rd_ge {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 - 1 / a) * δ - (1 - 1 / a) * (∫ s in (0:ℝ)..δ, (1 - q s)) ≤ Q (rd a μ q) δ := by
  have ha0 : 0 < a := by linarith
  have e : Q (rd a μ q) δ = (1 / a) * (∫ s in (0:ℝ)..δ, μ s) + (1 - 1 / a) * ∫ s in (0:ℝ)..δ, q s := by
    unfold Q
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
    apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring
  have e2 : ∫ s in (0:ℝ)..δ, (1 - q s) = δ - ∫ s in (0:ℝ)..δ, q s := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hq _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hμ0 : 0 ≤ ∫ s in (0:ℝ)..δ, μ s := intervalIntegral.integral_nonneg hδ (fun s _ => hμ.nonneg s)
  rw [e, e2]
  have : 0 ≤ (1 / a) * ∫ s in (0:ℝ)..δ, μ s := mul_nonneg (by positivity) hμ0
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **the crude half-red deficit for two classes** -/
theorem Hc_two (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 8 ≤ a) {c : ℝ}
    (hc1 : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hext : ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) :
    (1 - 1 / a) ^ 2 * (1 / 2 - c) ^ 2
      - 2 * (1 - 1 / a) * (1 / 2 - c) * ((1 / a) * (∫ s in (2 * c)..1, avg μ0 μ1 s)
          + (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - avg q0 q1 s))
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
  set r0 := rd a μ0 q0 with hr0d
  set r1 := rd a μ1 q1 with hr1d
  set L := a / 2 with hLd
  have hL0 : 0 < L := by positivity
  have hL4 : 4 ≤ L := by rw [hLd]; linarith
  have h2La : 2 * L = a := by rw [hLd]; ring
  set Y := L / 2 with hYd
  have hY0 : 0 ≤ Y := by positivity
  have h2Y : 2 * Y = L := by rw [hYd]; ring
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have h2c1 : 2 * c ≤ 1 := by linarith
  set δ := 1 / 2 - c with hδd
  have hδ0 : 0 < δ := by linarith
  set M2 := (1 / a) * ∫ s in (2 * c)..1, μ s with hM2
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hg
  set Bd0 := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q0 s) with hBd0
  set Bd1 := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q1 s) with hBd1
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  have hBdavg : Bd = (Bd0 + Bd1) / 2 := by
    rw [hBd, hBd0, hBd1]
    have e : ∫ s in (0:ℝ)..δ, (1 - q s)
        = ((∫ s in (0:ℝ)..δ, (1 - q0 s)) + ∫ s in (0:ℝ)..δ, (1 - q1 s)) / 2 := by
      rw [← intervalIntegral.integral_add (ii_col hq0.compl _ _) (ii_col hq1.compl _ _),
        ← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr; intro s _; simp only [hqd, avg]; ring
    rw [e]; ring
  have hBd00 : 0 ≤ Bd0 := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq0.le_one s]))
  have hBd10 : 0 ≤ Bd1 := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq1.le_one s]))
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
  have hExt1 : ∫ ω in L'..(2 * Y), RRe2 r0 r1 Y ω
      ≤ ∫ ω in Y..(2 * Y), min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω) := by
    have hi := ii_min_RRe2 h0 h1 hY0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le hL1', uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hL2'))
      (hi.mono_set (by rw [uIcc_of_le hL2', uIcc_of_le (by linarith)]; exact Icc_subset_Icc hL1' le_rfl))]
    have hnn : 0 ≤ ∫ ω in Y..L', min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω) := by
      apply intervalIntegral.integral_nonneg hL1'
      intro ω hω
      show 0 ≤ min ((RRe r0 Y ω + RRe r1 Y ω) / 2)
        ((RRe (fun x => 1 - r0 x) Y ω + RRe (fun x => 1 - r1 x) Y ω) / 2)
      have := RRe_nonneg h0 hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h1 hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h0.compl hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h1.compl hY0 hω.1 (by linarith [hω.2])
      exact le_min (by linarith) (by linarith)
    have heq : ∫ ω in L'..(2 * Y), min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω)
        = ∫ ω in L'..(2 * Y), RRe2 r0 r1 Y ω := by
      apply intervalIntegral.integral_congr
      intro ω hω
      rw [uIcc_of_le hL2'] at hω
      exact min_eq_left (hext ω ⟨hω.1, hω.2⟩)
    rw [heq]; linarith
  -- per class
  have c0 := ext_tri_core hμ0 hq0 ha1 hY0 hL1' hL2'
  have c1 := ext_tri_core hμ1 hq1 ha1 hY0 hL1' hL2'
  rw [← hr0d] at c0
  rw [← hr1d] at c1
  have hsum : ∫ ω in L'..(2 * Y), RRe2 r0 r1 Y ω
      = ((∫ ω in L'..(2 * Y), RRe r0 Y ω) + ∫ ω in L'..(2 * Y), RRe r1 Y ω) / 2 := by
    unfold RRe2
    have hL0' : 0 ≤ L' := by linarith
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (ii_RRe_on h0 hY0 hL0' hL2' le_rfl) (ii_RRe_on h1 hY0 hL0' hL2' le_rfl)]
  rw [h2Y] at c0 c1 hsum hExt1
  -- change of variable `p = Lω`
  have hcv : ∀ (m f : ℝ → ℝ), ∫ p in L'..L, m p * Q f (L - p)
      = L * ∫ ω in (2 * c)..1, m (L * ω) * Q f (L - L * ω) := by
    intro m f
    have e := intervalIntegral.integral_comp_mul_left (fun p => m p * Q f (L - p)) (ne_of_gt hL0)
      (a := 2 * c) (b := 1)
    simp only [smul_eq_mul, mul_one] at e
    rw [show L * (2 * c) = 2 * L * c by ring] at e
    rw [e, ← hL', ← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul]
  rw [hcv] at c0 c1
  set J0 := ∫ ω in (2 * c)..1, μ0 (L * ω) * Q r0 (L - L * ω) with hJ0
  set J1 := ∫ ω in (2 * c)..1, μ1 (L * ω) * Q r1 (L - L * ω) with hJ1
  have hExt : (J0 + J1) / 2 ≤ ∫ ω in Y..L, min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω) := by
    have e : (2 / a) * (L * J0) = J0 := by rw [← h2La]; field_simp
    have e' : (2 / a) * (L * J1) = J1 := by rw [← h2La]; field_simp
    rw [e] at c0; rw [e'] at c1
    linarith
  -- integrability
  have iμj : ∀ m : ℝ → ℝ, Col m → ∀ u v, IntervalIntegrable (fun ω => m (L * ω)) volume u v :=
    fun m hm u v => ii_of_bound (C := 1) (hm.meas.comp (measurable_const_mul L)) (fun _ => hm.abs_le _) u v
  have iJ : ∀ (m f : ℝ → ℝ), Col m → Col f → ∀ u v,
      IntervalIntegrable (fun ω => m (L * ω) * Q f (L - L * ω)) volume u v := fun m f hm hf u v =>
    (iμj m hm u v).mul_continuousOn
      ((continuous_Q hf).comp (by fun_prop : Continuous fun ω : ℝ => L - L * ω)).continuousOn
  have iW : ∀ u v, IntervalIntegrable (fun ω => (1 - μ (L * ω)) * max (-Pf r ω) 0) volume u v :=
    fun u v => ii_nu_neg hμ hr u v
  set F : ℝ → ℝ := fun ω => (1 - μ (L * ω)) * max (-Pf r ω) 0
      + (μ0 (L * ω) * Q r0 (L - L * ω) + μ1 (L * ω) * Q r1 (L - L * ω)) / 2 with hF
  have iF : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    (iW u v).add (((iJ μ0 r0 hμ0 h0 u v).add (iJ μ1 r1 hμ1 h1 u v)).div_const 2)
  have hFint : ∫ ω in (2 * c)..1, F ω
      = (∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0) + (J0 + J1) / 2 := by
    simp only [hF]
    rw [intervalIntegral.integral_add (iW _ _) (((iJ μ0 r0 hμ0 h0 _ _).add (iJ μ1 r1 hμ1 h1 _ _)).div_const 2),
      intervalIntegral.integral_div, intervalIntegral.integral_add (iJ μ0 r0 hμ0 h0 _ _) (iJ μ1 r1 hμ1 h1 _ _)]
  -- the cut `1 − δ/L`
  set w := 1 - δ / L with hw
  have hδL : δ / L = 2 * δ / a := by rw [hLd]; field_simp
  have hw1 : w ≤ 1 := by have : 0 ≤ δ / L := by positivity
                         linarith
  have hw0 : 2 * c ≤ w := by
    rw [hw, hδL]
    have : 2 * δ / a ≤ δ := by rw [div_le_iff₀ ha0]; nlinarith
    linarith
  have hF0 : ∀ ω, 2 * c ≤ ω → ω ≤ 1 → 0 ≤ F ω := by
    intro ω h1' h2'
    simp only [hF]
    have a1 : 0 ≤ (1 - μ (L * ω)) * max (-Pf r ω) 0 :=
      mul_nonneg (by linarith [hμ.le_one (L * ω)]) (le_max_right _ _)
    have hx : 0 ≤ L - L * ω := by
      have := mul_le_mul_of_nonneg_left h2' hL0.le; linarith
    have a2 : 0 ≤ μ0 (L * ω) * Q r0 (L - L * ω) := mul_nonneg (hμ0.nonneg _) (Q_nonneg h0 hx)
    have a3 : 0 ≤ μ1 (L * ω) * Q r1 (L - L * ω) := mul_nonneg (hμ1.nonneg _) (Q_nonneg h1 hx)
    linarith
  have hcut : ∫ ω in (2 * c)..w, F ω ≤ ∫ ω in (2 * c)..1, F ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF (2 * c) w) (iF w 1)]
    have : 0 ≤ ∫ ω in w..1, F ω := intervalIntegral.integral_nonneg hw1
      (fun ω hω => hF0 ω (by linarith [hω.1]) hω.2)
    linarith
  -- the pointwise mix on `[2c, w]`
  set D := (1 - 1 / a) * δ with hDd
  have hD0 : 0 ≤ D := mul_nonneg hk1 hδ0.le
  have hQ0 := Q_rd_ge hμ0 hq0 ha1 hδ0.le
  have hQ1 := Q_rd_ge hμ1 hq1 ha1 hδ0.le
  rw [← hr0d] at hQ0; rw [← hr1d] at hQ1
  have hpt : ∀ ω ∈ Icc (2 * c) w, ((ω - 2 * c) - E) / 2 - Bd ≤ F ω := by
    intro ω hω
    have hA : (ω - 2 * c) - E ≤ 2 * D := by
      have : ω - 2 * c ≤ 2 * D := by
        have := hω.2; rw [hw, hδL] at this
        rw [hDd]
        have e : 2 * ((1 - 1 / a) * δ) = 1 - 2 * δ / a - 2 * c := by rw [hδd]; ring
        linarith
      linarith
    have hx : δ ≤ L - L * ω := by
      have := hω.2; rw [hw] at this
      have e : L * (1 - δ / L) = L - δ := by field_simp
      have := mul_le_mul_of_nonneg_left this hL0.le
      rw [e] at this; linarith
    have hB0 : D - Bd0 ≤ Q r0 (L - L * ω) := le_trans hQ0 (Q_mono h0 hx)
    have hB1 : D - Bd1 ≤ Q r1 (L - L * ω) := le_trans hQ1 (Q_mono h1 hx)
    have m0 := mix_one (hμ0.nonneg (L * ω)) (hμ0.le_one (L * ω)) hD0 hA hBd00 hB0
    have m1 := mix_one (hμ1.nonneg (L * ω)) (hμ1.le_one (L * ω)) hD0 hA hBd10 hB1
    have hmax : max ((ω - 2 * c) - E) 0 ≤ max (-Pf r ω) 0 :=
      max_le (hPm ω hω.1 (le_trans hω.2 hw1)) (le_max_right _ _)
    have hW : (1 - μ (L * ω)) * max ((ω - 2 * c) - E) 0 ≤ (1 - μ (L * ω)) * max (-Pf r ω) 0 :=
      mul_le_mul_of_nonneg_left hmax (by linarith [hμ.le_one (L * ω)])
    have eμ : μ (L * ω) = (μ0 (L * ω) + μ1 (L * ω)) / 2 := by simp only [hμd, avg]
    simp only [hF]
    rw [hBdavg]
    rw [eμ] at hW ⊢
    linarith
  have hlow := intervalIntegral.integral_mono_on hw0
    ((by fun_prop : Continuous fun ω : ℝ => ((ω - 2 * c) - E) / 2 - Bd).intervalIntegrable _ _)
    (iF _ _) hpt
  have hval : ∫ ω in (2 * c)..w, (((ω - 2 * c) - E) / 2 - Bd)
      = (1 - 1 / a) ^ 2 * δ ^ 2 - 2 * (1 - 1 / a) * δ * (M2 + g + Bd) := by
    have e : ∀ ω : ℝ, ((ω - 2 * c) - E) / 2 - Bd = (1 / 2) * ω + (-(c) - E / 2 - Bd) := by
      intro ω; ring
    simp_rw [e]
    rw [int_affine, hw, hδL, hE]
    have : c = 1 / 2 - δ := by rw [hδd]; ring
    rw [this]
    field_simp
    ring
  rw [h2Y]
  rw [hval] at hlow
  have e1 : (1 / a) * (∫ s in (2 * c)..1, μ s) + (1 - 1 / a) * (∫ s in (2 * c)..Y, q s)
      + (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) = M2 + g + Bd := rfl
  rw [e1]
  linarith

end AxayC2
