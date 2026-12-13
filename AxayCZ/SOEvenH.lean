/-
  AxayCZ.SOEvenH — the half-red deficit of the self chain for the two self classes of even c.

  `H_bound_gen` (c = 1 chain at length L) bounds W₁ + (a/L)·Ext from below, where Ext is the
  outer-pair term. For two classes the outer term is the mean Ext2 of the classes' outer pairs;
  its lower bound (2/a)Q_j(δ)M_j is a product per class, and the pointwise mixing step
  (1 − μ)(X − 2g) + 2Q(δ)μ ≥ X − 2g − 2Bd is done class by class, so only the mean of Bd_j enters.
-/
import AxayCZ.SOEven

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {μ q μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

/-- one class: the outer red pairs on `[s, L]` with one part in `[0, δ]` and the other a red
  multiple give `(2/a)·Q(δ)·∫_s^{L−δ} μ` -/
theorem ext_RRe_lower (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {L s δ : ℝ} (hδ0 : 0 < δ)
    (hL0 : 0 < L) (hYs : L / 2 + δ ≤ s) (hsL : s ≤ L - δ) :
    (2 / a) * (Q (rd a μ q) δ * ∫ p in s..(L - δ), μ p)
      ≤ ∫ ω in s..L, RRe (rd a μ q) (L / 2) ω := by
  have ha0 : 0 < a := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  set Y := L / 2 with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have h2Y : 2 * Y = L := by rw [hYdef]; ring
  set M5 := ∫ p in s..(L - δ), μ p with hM5
  have hExt2 : (2 / a) * ∫ ω in s..L, ∫ y in (0:ℝ)..δ, r y * μ (ω - y)
      ≤ ∫ ω in s..L, RRe r Y ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact ii_of_bound (C := 2 / a * δ) ((measurable_int_rmu hr hμ 0 δ).const_mul _)
        (fun ω => by
          have hb : |∫ y in (0:ℝ)..δ, r y * μ (ω - y)| ≤ δ := by
            have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (C := 1)
              (f := fun y => r y * μ (ω - y)) (fun y _ => by
                simpa [Real.norm_eq_abs] using abs_mul_le_one (hr.abs_le y) (hμ.abs_le (ω - y)))
            simpa [Real.norm_eq_abs, abs_of_nonneg hδ0.le] using this
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 / a)]
          exact mul_le_mul_of_nonneg_left hb (by positivity)) _ _
    · refine ii_of_bound_on (measurable_RRe hr Y) (by linarith) (C := 3 * Y) (fun ω hω => ?_)
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have b1 := abs_int_Hk_le hr Y ω hY0
      have r0 := RR_nonneg hr hω0
      have r1 := RR_le hr hω0
      have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
      rw [abs_le] at b1 ⊢
      rw [e1]
      constructor <;> linarith [hω.2]
    intro ω hω
    have h1 : Y ≤ ω := by linarith [hω.1]
    have h2 : ω ≤ 2 * Y := by rw [h2Y]; exact hω.2
    rw [RRe_eq hr hY0 h1 h2]
    have hle : ∫ y in (0:ℝ)..δ, r y * r (ω - y) ≤ ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) :=
      intervalIntegral.integral_mono_interval le_rfl hδ0.le (by linarith [hω.1])
        (Filter.Eventually.of_forall (fun y => mul_nonneg (hr.nonneg _) (hr.nonneg _)))
        (ii_conv hr ω 0 (ω - Y))
    have hpt : ∫ y in (0:ℝ)..δ, r y * μ (ω - y) / a ≤ ∫ y in (0:ℝ)..δ, r y * r (ω - y) := by
      apply intervalIntegral.integral_mono_on hδ0.le
      · exact (ii_of_bound (C := 1) ((hr.meas).mul (hμ.meas.comp (measurable_const.sub measurable_id)))
            (fun y => abs_mul_le_one (hr.abs_le _) (hμ.abs_le _)) 0 δ).div_const a
      · exact ii_conv hr ω 0 δ
      intro y _
      have : μ (ω - y) / a ≤ r (ω - y) := by
        simp only [hrdef, rd]
        have := mul_nonneg hk1 (hq.nonneg (ω - y)); linarith
      have hy := hr.nonneg y
      calc r y * μ (ω - y) / a = r y * (μ (ω - y) / a) := by ring
        _ ≤ r y * r (ω - y) := mul_le_mul_of_nonneg_left this hy
    have e : ∫ y in (0:ℝ)..δ, r y * μ (ω - y) / a = (1 / a) * ∫ y in (0:ℝ)..δ, r y * μ (ω - y) := by
      rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
      intro y _; simp only; ring
    rw [e] at hpt
    have : 2 / a * ∫ y in (0:ℝ)..δ, r y * μ (ω - y) = 2 * ((1 / a) * ∫ y in (0:ℝ)..δ, r y * μ (ω - y)) := by ring
    linarith
  have hExt3 : Q r δ * M5 ≤ ∫ ω in s..L, ∫ y in (0:ℝ)..δ, r y * μ (ω - y) := by
    rw [rmu_swap hr hμ]
    have hpt : ∀ y ∈ Icc (0:ℝ) δ, r y * M5 ≤ ∫ ω in s..L, r y * μ (ω - y) := by
      intro y hy
      rw [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (hr.nonneg y)
      rw [intervalIntegral.integral_comp_sub_right (fun x => μ x) y]
      exact int_sub_le hμ (by linarith [hy.1]) hsL (by linarith [hy.2])
    have hii : IntervalIntegrable (fun y => ∫ ω in s..L, r y * μ (ω - y)) volume 0 δ := by
      have hm : Measurable (fun y => ∫ ω in s..L, r y * μ (ω - y)) :=
        measurable_int_const (F := fun y ω => r y * μ (ω - y))
          ((hr.meas.comp measurable_fst).mul (hμ.meas.comp (measurable_snd.sub measurable_fst))) _ _
      exact ii_of_bound (C := L) hm (fun y => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := L)
          (C := 1) (f := fun ω => r y * μ (ω - y)) (fun ω _ => by
            simpa [Real.norm_eq_abs] using abs_mul_le_one (hr.abs_le y) (hμ.abs_le (ω - y)))
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ L - s)] at this
        have h0 : 0 ≤ s := by linarith
        calc |∫ ω in s..L, r y * μ (ω - y)| ≤ 1 * (L - s) := by
              simpa [Real.norm_eq_abs] using this
          _ ≤ L := by linarith) _ _
    have := intervalIntegral.integral_mono_on hδ0.le ((ii_col hr 0 δ).mul_const M5) hii hpt
    rw [intervalIntegral.integral_mul_const] at this
    unfold Q; exact this
  have : (2 / a) * (Q r δ * M5)
      ≤ (2 / a) * ∫ ω in s..L, ∫ y in (0:ℝ)..δ, r y * μ (ω - y) :=
    mul_le_mul_of_nonneg_left hExt3 (by positivity)
  linarith

/-- **`H_bound_gen` for the two self classes of even c** (class-wise outer pairs, mean colouring) -/
theorem H_bound_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 8 ≤ a) {L c : ℝ} (hL : 8 ≤ L)
    (hc1 : 1 / 3 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hext : ∀ ω ∈ Icc (2 * L * c) L, RRe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω) :
    (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2
      - 2 * ((1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - avg q0 q1 s))
        * (2 * (1 / 2 - c) - (1 / 2 - c) / L)
      ≤ (∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω)) * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + (a / L) * ∫ ω in (L / 2)..(2 * (L / 2)), min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω) := by
  set μ := avg μ0 μ1 with hμdef
  set q := avg q0 q1 with hqdef
  have hμ : Col μ := Col.avg hμ0 hμ1
  have hq : Col q := Col.avg hq0 hq1
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set δ := 1 / 2 - c with hδ
  set Y := L / 2 with hYdef
  have hL0 : 0 < L := by linarith
  have hδ0 : 0 < δ := by linarith
  have hδc : δ ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hg
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  have h2Y : 2 * Y = L := by rw [hYdef]; ring
  have hY0 : 0 ≤ Y := by positivity
  have h2c1 : 2 * c ≤ 1 := by linarith
  have h1Y : 1 ≤ Y := by rw [hYdef]; linarith
  have h2acY : Y + δ ≤ 2 * L * c := by rw [hYdef]; nlinarith
  have h2aca : 2 * L * c ≤ L - δ := by nlinarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg (by linarith)
    (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  -- red mass of r on [2c, ω]
  have hred : ∀ ω, 2 * c ≤ ω → ω ≤ Y → ∫ s in (2 * c)..ω, r s ≤ (ω - 2 * c) / a + g := by
    intro ω h1 h2
    have e : ∫ s in (2 * c)..ω, r s
        = (1 / a) * (∫ s in (2 * c)..ω, μ s) + (1 - 1 / a) * ∫ s in (2 * c)..ω, q s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    have hμle : ∫ s in (2 * c)..ω, μ s ≤ ω - 2 * c := by
      have := intervalIntegral.integral_mono_on h1 (ii_col hμ _ _) intervalIntegrable_const
        (fun s _ => hμ.le_one s)
      simpa using this
    have hqle : ∫ s in (2 * c)..ω, q s ≤ ∫ s in (2 * c)..Y, q s := int_sub_le hq le_rfl h1 h2
    rw [e]
    have : (1 / a) * (∫ s in (2 * c)..ω, μ s) ≤ (1 / a) * (ω - 2 * c) :=
      mul_le_mul_of_nonneg_left hμle (by positivity)
    have : (1 - 1 / a) * (∫ s in (2 * c)..ω, q s) ≤ g := mul_le_mul_of_nonneg_left hqle hk1
    have e2 : (ω - 2 * c) / a = (1 / a) * (ω - 2 * c) := by ring
    linarith
  -- the blue lower bound in the variable p = aω
  set X : ℝ → ℝ := fun p => (1 - 2 / a) * (p / L - 2 * c) with hX
  have hPm : ∀ ω, 2 * c ≤ ω → ω ≤ 1 → X (L * ω) - 2 * g ≤ max (-Pf r ω) 0 := by
    intro ω h1 h2
    have hQ : Q r ω = c + ∫ s in (2 * c)..ω, r s := by
      have h' := Q_sub hr (2 * c) ω; rw [hbal] at h'; linarith
    have hr' := hred ω h1 (by linarith)
    refine le_trans ?_ (le_max_left _ _)
    simp only [hX]
    rw [show L * ω / L = ω by field_simp]
    unfold Pf; rw [hQ]
    have e : 2 * ((ω - 2 * c) / a) = (2 / a) * (ω - 2 * c) := by ring
    nlinarith
  -- W₁ in the variable p, cut at a − δ
  have hW1 : (1 / L) * ∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)
      ≤ ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0 := by
    have hcut : ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * (X (L * ω) - 2 * g)
        ≤ ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0 := by
      have hδa : δ / L ≤ δ := by rw [div_le_iff₀ hL0]; nlinarith
      have hcut1 : 2 * c ≤ 1 - δ / L := by linarith
      have hi1 : IntervalIntegrable (fun ω => (1 - μ (L * ω)) * max (-Pf r ω) 0) volume
          (1 - δ / L) 1 := ii_nu_neg (a := L) hμ hr _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_nu_neg (a := L) hμ hr (2 * c) (1 - δ / L))
        hi1]
      have hδa0 : 0 ≤ δ / L := by positivity
      have hnn : 0 ≤ ∫ ω in (1 - δ / L)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0 :=
        intervalIntegral.integral_nonneg (by linarith) (fun ω _ =>
          mul_nonneg (by linarith [hμ.le_one (L * ω)]) (le_max_right _ _))
      have hmono : ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * (X (L * ω) - 2 * g)
          ≤ ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * max (-Pf r ω) 0 := by
        apply intervalIntegral.integral_mono_on hcut1
        · have hm : Measurable (fun ω => 1 - μ (L * ω)) :=
            measurable_const.sub (hμ.meas.comp (measurable_const_mul L))
          exact (ii_of_bound (C := 1) hm (fun _ => (hμ.compl).abs_le _) _ _).mul_continuousOn
            (by simp only [hX]; fun_prop)
        · exact ii_nu_neg (a := L) hμ hr _ _
        intro ω hω
        exact mul_le_mul_of_nonneg_left (hPm ω hω.1 (by linarith [hω.2, hδa0]))
          (by linarith [hμ.le_one (L * ω)])
      linarith
    have hv : ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * (X (L * ω) - 2 * g)
        = (1 / L) * ∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g) := by
      rw [intervalIntegral.integral_comp_mul_left (fun p => (1 - μ p) * (X p - 2 * g))
        (ne_of_gt hL0), smul_eq_mul, one_div]
      congr 2
      · ring
      · field_simp
    linarith
  -- the red part, class by class: Ext2 ≥ (1/a)(Q₀(δ)M₀ + Q₁(δ)M₁)
  set r0 := rd a μ0 q0 with hr0def
  set r1 := rd a μ1 q1 with hr1def
  have hr0 : Col r0 := Col.rd ha1 hμ0 hq0
  have hr1 : Col r1 := Col.rd ha1 hμ1 hq1
  set M0 := ∫ p in (2 * L * c)..(L - δ), μ0 p with hM0
  set M1 := ∫ p in (2 * L * c)..(L - δ), μ1 p with hM1
  have hE0 := ext_RRe_lower hμ0 hq0 ha1 hδ0 hL0 h2acY h2aca
  have hE1 := ext_RRe_lower hμ1 hq1 ha1 hδ0 hL0 h2acY h2aca
  rw [← hr0def] at hE0
  rw [← hr1def] at hE1
  have iR : ∀ (r : ℝ → ℝ), Col r → IntervalIntegrable (fun ω => RRe r Y ω) volume (2 * L * c) L := by
    intro r hr
    refine ii_of_bound_on (measurable_RRe hr Y) (by linarith) (C := 3 * Y) (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have b1 := abs_int_Hk_le hr Y ω hY0
    have r0' := RR_nonneg hr hω0
    have r1' := RR_le hr hω0
    have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
    rw [abs_le] at b1 ⊢
    rw [e1]
    constructor <;> linarith [hω.2]
  have hExt : (1 / a) * (Q r0 δ * M0 + Q r1 δ * M1)
      ≤ ∫ ω in Y..(2 * Y), min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω) := by
    have hExt1 : ∫ ω in (2 * L * c)..L, RRe2 r0 r1 Y ω
        ≤ ∫ ω in Y..(2 * Y), min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω) := by
      rw [h2Y]
      have hi := ii_min_RRe2 hr0 hr1 hY0
      rw [h2Y] at hi
      have hYac : Y ≤ 2 * L * c := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (by rw [uIcc_of_le hYac, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)))
        (hi.mono_set (by rw [uIcc_of_le (by linarith : 2 * L * c ≤ L), uIcc_of_le (by linarith)]; exact Icc_subset_Icc hYac le_rfl))]
      have hnn : 0 ≤ ∫ ω in Y..(2 * L * c), min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω) := by
        apply intervalIntegral.integral_nonneg hYac
        intro ω hω
        have := RRe_nonneg hr0 hY0 hω.1 (by linarith [hω.2])
        have := RRe_nonneg hr1 hY0 hω.1 (by linarith [hω.2])
        have := RRe_nonneg hr0.compl hY0 hω.1 (by linarith [hω.2])
        have := RRe_nonneg hr1.compl hY0 hω.1 (by linarith [hω.2])
        show 0 ≤ min ((RRe r0 Y ω + RRe r1 Y ω) / 2)
          ((RRe (fun x => 1 - r0 x) Y ω + RRe (fun x => 1 - r1 x) Y ω) / 2)
        exact le_min (by linarith) (by linarith)
      have heq : ∫ ω in (2 * L * c)..L, min (RRe2 r0 r1 Y ω) (BBe2 r0 r1 Y ω)
          = ∫ ω in (2 * L * c)..L, RRe2 r0 r1 Y ω := by
        apply intervalIntegral.integral_congr
        intro ω hω
        rw [uIcc_of_le (by linarith)] at hω
        exact min_eq_left (hext ω hω)
      rw [heq]; linarith
    have hsum : ∫ ω in (2 * L * c)..L, RRe2 r0 r1 Y ω
        = ((∫ ω in (2 * L * c)..L, RRe r0 Y ω) + ∫ ω in (2 * L * c)..L, RRe r1 Y ω) / 2 := by
      unfold RRe2
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (iR r0 hr0) (iR r1 hr1)]
    rw [hsum] at hExt1
    have e : (1 / a) * (Q r0 δ * M0 + Q r1 δ * M1)
        = ((2 / a) * (Q r0 δ * M0) + (2 / a) * (Q r1 δ * M1)) / 2 := by ring
    rw [e]; linarith
  -- Q_j(δ) ≥ (1 − 1/a)δ − Bd_j
  have hQd_cl : ∀ (μj qj : ℝ → ℝ), Col μj → Col qj →
      (1 - 1 / a) * δ - (1 - 1 / a) * (∫ s in (0:ℝ)..δ, (1 - qj s)) ≤ Q (rd a μj qj) δ := by
    intro μj qj hμj hqj
    have e : Q (rd a μj qj) δ = (1 / a) * (∫ s in (0:ℝ)..δ, μj s) + (1 - 1 / a) * ∫ s in (0:ℝ)..δ, qj s := by
      unfold Q
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((ii_col hμj _ _).const_mul _) ((ii_col hqj _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring
    have e2 : ∫ s in (0:ℝ)..δ, (1 - qj s) = δ - ∫ s in (0:ℝ)..δ, qj s := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hqj _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have hμ0' : 0 ≤ ∫ s in (0:ℝ)..δ, μj s := intervalIntegral.integral_nonneg hδ0.le (fun s _ => hμj.nonneg s)
    rw [e, e2]
    have : 0 ≤ (1 / a) * ∫ s in (0:ℝ)..δ, μj s := mul_nonneg (by positivity) hμ0'
    nlinarith
  set Bd0 := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q0 s) with hBd0def
  set Bd1 := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q1 s) with hBd1def
  have hQd0 := hQd_cl μ0 q0 hμ0 hq0
  have hQd1 := hQd_cl μ1 q1 hμ1 hq1
  rw [← hr0def, ← hBd0def] at hQd0
  rw [← hr1def, ← hBd1def] at hQd1
  have hBdav : Bd = (Bd0 + Bd1) / 2 := by
    rw [hBd, hBd0def, hBd1def, hqdef]
    have i0 : IntervalIntegrable (fun s => 1 - q0 s) volume 0 δ := intervalIntegrable_const.sub (ii_col hq0 _ _)
    have i1 : IntervalIntegrable (fun s => 1 - q1 s) volume 0 δ := intervalIntegrable_const.sub (ii_col hq1 _ _)
    have : ∫ s in (0:ℝ)..δ, (1 - avg q0 q1 s) = ((∫ s in (0:ℝ)..δ, (1 - q0 s)) + ∫ s in (0:ℝ)..δ, (1 - q1 s)) / 2 := by
      rw [← intervalIntegral.integral_add i0 i1, ← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr; intro s _; simp only [avg]; ring
    rw [this]; ring
  have hBd00 : 0 ≤ Bd0 := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq0.le_one s]))
  have hBd10 : 0 ≤ Bd1 := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq1.le_one s]))
  -- combine pointwise on [2Lc, L − δ]
  have hXle : ∀ p, p ≤ L - δ → X p ≤ 2 * ((1 - 1 / a) * δ) := by
    intro p hp
    simp only [hX]
    have k0 : p / L ≤ (L - δ) / L := div_le_div_of_nonneg_right hp hL0.le
    have e2 : (L - δ) / L = 1 - δ / L := by field_simp
    have hk2 : 0 ≤ 1 - 2 / a := by
      have : 2 / a ≤ 1 := by rw [div_le_iff₀ ha0]; linarith
      linarith
    have : (1 - 2 / a) * (p / L - 2 * c) ≤ (1 - 2 / a) * (2 * δ) := by
      apply mul_le_mul_of_nonneg_left _ hk2
      have : 0 ≤ δ / L := by positivity
      linarith
    have : (1 - 2 / a) * (2 * δ) ≤ 2 * ((1 - 1 / a) * δ) := by
      have e1 : (1 - 2 / a) * (2 * δ) = 2 * δ - 4 * (δ / a) := by ring
      have e2 : 2 * ((1 - 1 / a) * δ) = 2 * δ - 2 * (δ / a) := by ring
      have : 0 ≤ δ / a := by positivity
      linarith
    linarith
  have hiXg : IntervalIntegrable (fun p => (1 - μ p) * (X p - 2 * g)) volume (2 * L * c) (L - δ) :=
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hμ _ _)).mul_continuousOn
      (by simp only [hX]; fun_prop)
  have hmix : ∫ p in (2 * L * c)..(L - δ), (X p - 2 * g - 2 * Bd)
      ≤ (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + (Q r0 δ * M0 + Q r1 δ * M1) := by
    have hsplit : (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + (Q r0 δ * M0 + Q r1 δ * M1)
        = ∫ p in (2 * L * c)..(L - δ), ((1 - μ p) * (X p - 2 * g) + (Q r0 δ * μ0 p + Q r1 δ * μ1 p)) := by
      rw [intervalIntegral.integral_add hiXg (((ii_col hμ0 _ _).const_mul _).add ((ii_col hμ1 _ _).const_mul _)),
        intervalIntegral.integral_add ((ii_col hμ0 _ _).const_mul _) ((ii_col hμ1 _ _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit]
    apply intervalIntegral.integral_mono_on h2aca
    · simp only [hX]; exact (by fun_prop : Continuous fun p =>
        (1 - 2 / a) * (p / L - 2 * c) - 2 * g - 2 * Bd).intervalIntegrable _ _
    · exact hiXg.add (((ii_col hμ0 _ _).const_mul _).add ((ii_col hμ1 _ _).const_mul _))
    intro p hp
    have hm0 := hμ0.nonneg p
    have hm1 := hμ0.le_one p
    have hn0 := hμ1.nonneg p
    have hn1 := hμ1.le_one p
    have hXp := hXle p hp.2
    have hmu : μ p = (μ0 p + μ1 p) / 2 := rfl
    have k0 : X p - 2 * g ≤ 2 * Q r0 δ + 2 * Bd0 := by linarith
    have k1 : X p - 2 * g ≤ 2 * Q r1 δ + 2 * Bd1 := by linarith
    have p0 : 0 ≤ μ0 p * (2 * Q r0 δ + 2 * Bd0 - (X p - 2 * g)) := mul_nonneg hm0 (by linarith)
    have p1 : 0 ≤ μ1 p * (2 * Q r1 δ + 2 * Bd1 - (X p - 2 * g)) := mul_nonneg hn0 (by linarith)
    have p2 : μ0 p * Bd0 ≤ 1 * Bd0 := mul_le_mul_of_nonneg_right hm1 hBd00
    have p3 : μ1 p * Bd1 ≤ 1 * Bd1 := mul_le_mul_of_nonneg_right hn1 hBd10
    rw [hmu, hBdav]
    linear_combination (1 / 2 : ℝ) * p0 + (1 / 2 : ℝ) * p1 + p2 + p3
  have hXval : ∫ p in (2 * L * c)..(L - δ), (X p - 2 * g - 2 * Bd)
      = L * ((1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L)) := by
    have e : ∀ p, X p - 2 * g - 2 * Bd
        = ((1 - 2 / a) / L) * p + (-(1 - 2 / a) * (2 * c) - 2 * g - 2 * Bd) := by
      intro p; simp only [hX]; ring
    simp_rw [e]
    rw [int_affine]
    rw [hδ]; field_simp; ring
  -- assemble
  have hfin : L * ((1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L))
      ≤ (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + (Q r0 δ * M0 + Q r1 δ * M1) := by
    rw [← hXval]; exact hmix
  have : (1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L)
      ≤ (1 / L) * ((∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + (Q r0 δ * M0 + Q r1 δ * M1)) := by
    have h := mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ) ≤ 1 / L)
    have e : (1 / L) * (L * ((1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L)))
        = (1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L) := by
      field_simp
    linarith
  have e : (1 / L) * ((∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + (Q r0 δ * M0 + Q r1 δ * M1))
      = (1 / L) * (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g))
        + (a / L) * ((1 / a) * (Q r0 δ * M0 + Q r1 δ * M1)) := by
    field_simp
  rw [e] at this
  have hExtL := mul_le_mul_of_nonneg_left hExt (by positivity : (0:ℝ) ≤ a / L)
  linarith

end AxayC2

namespace AxayC2

open Asym

variable {r r0 r1 : ℝ → ℝ} {a : ℝ}

/-- per class: the linear lower bound of the red count used by the far-red lemma -/
lemma far_RR (hr : Col r) {c ω : ℝ} (hc0 : 0 ≤ c) (hω2c : 2 * c ≤ ω) :
    2 * ((Q r ω - Q r (ω - c)) - (c - Q r c)) ≤ RR r ω := by
  have hRR := RR_ge_two hr hc0 hω2c
  have hlin := conv_ge_lin hr (ω := ω) hc0
  linarith

/-- per class: the linear lower bound of the blue count on `[Y, 2Y]` -/
lemma far_BB (hr : Col r) {Y ω : ℝ} (hYω : Y ≤ ω) (hω2Y : ω ≤ 2 * Y) :
    (2 * Y - ω) - 2 * (Q r Y - Q r (ω - Y)) ≤ BB r ω := by
  have hBBh := RRh_le hr.compl hYω hω2Y
  have e : ∫ ξ in (ω - Y)..Y, (1 - r ξ - r (ω - ξ)) = (2 * Y - ω) - 2 * (Q r Y - Q r (ω - Y)) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (ii_col hr _ _))
      (ii_rev hr ω _ _), intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, ← Q_sub hr]
    have hrev : ∫ ξ in (ω - Y)..Y, r (ω - ξ) = Q r Y - Q r (ω - Y) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => r x), sub_sub_cancel, Q_sub hr]
    rw [hrev]; ring
  have hlin : (2 * Y - ω) - 2 * (Q r Y - Q r (ω - Y))
      ≤ ∫ ξ in (ω - Y)..Y, (1 - r ξ) * (1 - r (ω - ξ)) := by
    rw [← e]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_const.sub (ii_col hr _ _)).sub (ii_rev hr ω _ _)) (ii_conv hr.compl ω _ _)
    intro ξ _
    have h0 := hr.le_one ξ
    have h1 := hr.le_one (ω - ξ)
    have h2 := hr.nonneg ξ
    have h3 := hr.nonneg (ω - ξ)
    nlinarith [mul_nonneg h2 h3]
  unfold BB
  linarith

/-- per class: the outer red pairs are at most `2Q(ω − Y)`, the outer blue pairs at least the
  linear bound of `hext_of_far` -/
lemma RRe_le_Q (hr : Col r) {Y ω : ℝ} (hY0 : 0 ≤ Y) (hYω : Y ≤ ω) (hω2Y : ω ≤ 2 * Y) :
    RRe r Y ω ≤ 2 * Q r (ω - Y) := by
  rw [RRe_eq hr hY0 hYω hω2Y]
  have hup : ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) ≤ Q r (ω - Y) := by
    unfold Q
    apply intervalIntegral.integral_mono_on (by linarith) (ii_conv hr ω _ _) (ii_col hr _ _)
    intro y _
    have := hr.le_one (ω - y); have := hr.nonneg y
    nlinarith
  linarith

lemma BBe_ge_lin (hr : Col r) {Y ω : ℝ} (hY0 : 0 ≤ Y) (hYω : Y ≤ ω) (hω2Y : ω ≤ 2 * Y) :
    2 * ((ω - Y) - Q r (ω - Y) - (Q r ω - Q r Y)) ≤ BBe r Y ω := by
  have hBe : BBe r Y ω = 2 * ∫ y in (0:ℝ)..(ω - Y), (1 - r y) * (1 - r (ω - y)) :=
    RRe_eq hr.compl hY0 hYω hω2Y
  rw [hBe]
  have hlo : (ω - Y) - Q r (ω - Y) - (Q r ω - Q r Y)
      ≤ ∫ y in (0:ℝ)..(ω - Y), (1 - r y) * (1 - r (ω - y)) := by
    have e : ∫ y in (0:ℝ)..(ω - Y), (1 - r y - r (ω - y))
        = (ω - Y) - Q r (ω - Y) - (Q r ω - Q r Y) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (ii_col hr _ _))
        (ii_rev hr ω _ _), intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, int_r_rev hr, sub_sub_cancel]
      unfold Q; ring
    rw [← e]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_const.sub (ii_col hr _ _)).sub (ii_rev hr ω _ _)) (ii_conv hr.compl ω _ _)
    intro y _
    have h2 := hr.nonneg y
    have h3 := hr.nonneg (ω - y)
    nlinarith [mul_nonneg h2 h3]
  linarith

/-- **the outer-pair condition for the two self classes**, from the mean's far red mass -/
theorem hext_of_far_even (h0 : Col r0) (h1 : Col r1) (ha : 40 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c)
    (hc2 : c ≤ 1 / 2) (hG : Q (avg r0 r1) (a / 2) ≤ c + 1)
    (hfar : Q (avg r0 r1) a - Q (avg r0 r1) (a / 2) ≤ a / 8) :
    ∀ ω ∈ Icc (2 * a * c) a, RRe2 r0 r1 (a / 2) ω ≤ BBe2 r0 r1 (a / 2) ω := by
  intro ω hω
  have ha0 : 0 < a := by linarith
  set Y := a / 2 with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hYω : Y ≤ ω := by rw [hYdef]; nlinarith [hω.1]
  have hω2Y : ω ≤ 2 * Y := by rw [hYdef]; linarith [hω.2]
  have hd : 3 * a / 10 ≤ ω - Y := by rw [hYdef]; nlinarith [hω.1]
  set r := avg r0 r1 with hrdef
  have hr : Col r := Col.avg h0 h1
  have u0 := RRe_le_Q h0 hY0 hYω hω2Y
  have u1 := RRe_le_Q h1 hY0 hYω hω2Y
  have v0 := BBe_ge_lin h0 hY0 hYω hω2Y
  have v1 := BBe_ge_lin h1 hY0 hYω hω2Y
  have p1 := Q_avg h0 h1 (ω - Y)
  have p2 := Q_avg h0 h1 ω
  have p3 := Q_avg h0 h1 Y
  rw [← hrdef] at p1 p2 p3
  have hQ1 : Q r (ω - Y) ≤ Q r Y := Q_mono hr (by linarith)
  have hQ2 : Q r ω - Q r Y ≤ Q r a - Q r Y := by linarith [Q_mono hr hω.2]
  have hQ0 : 0 ≤ Q r (ω - Y) := Q_nonneg hr (by linarith)
  have hRe : RRe2 r0 r1 Y ω ≤ 2 * Q r (ω - Y) := by unfold RRe2; linarith
  have hBe : 2 * ((ω - Y) - Q r (ω - Y) - (Q r ω - Q r Y)) ≤ BBe2 r0 r1 Y ω := by
    unfold BBe2; linarith
  rw [hYdef] at hQ1 hQ2 hfar hG hRe hBe ⊢
  nlinarith

/-- **Lemma F for the two self classes**: little red mass of the mean on `(a/2, a]` -/
theorem far_red_small_even (h0 : Col r0) (h1 : Col r1) (ha : 200 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c)
    (hc2 : c ≤ 1 / 2) (hβ : c - Q (avg r0 r1) c ≤ c / 8) (hG : Q (avg r0 r1) (a / 2) ≤ c + 1)
    (hE : E2 a r0 r1 ≤ 1) :
    Q (avg r0 r1) a - Q (avg r0 r1) (a / 2) ≤ a / 8 := by
  set r := avg r0 r1 with hrdef
  have hr : Col r := Col.avg h0 h1
  have ha0 : 0 < a := by linarith
  set Y := a / 2 with hYdef
  set u := Y + 1 with hu
  set w := a - 6 with hw
  have hc0 : 0 < c := by linarith
  have huw : u ≤ w := by rw [hu, hw, hYdef]; linarith
  have hu0 : 0 ≤ u := by rw [hu, hYdef]; positivity
  have hβ0 : 0 ≤ c - Q r c := by linarith [Q_le hr hc0.le]
  set L : ℝ → ℝ := fun ω => 2 * ((Q r ω - Q r (ω - c)) - (c - Q r c)) with hL
  have hLc : Continuous L := continuous_const.mul
    (((continuous_Q hr).sub ((continuous_Q hr).comp (continuous_sub_right c))).sub continuous_const)
  -- pointwise: min(RR, BB) ≥ L on [u, w]
  have hpt : ∀ ω ∈ Icc u w, L ω ≤ min (RR2 r0 r1 ω) (BB2 r0 r1 ω) := by
    intro ω hω
    have hω2c : 2 * c ≤ ω := by rw [hu, hYdef] at hω; linarith [hω.1]
    have k0 := far_RR h0 hc0.le hω2c
    have k1 := far_RR h1 hc0.le hω2c
    have q1 := Q_avg h0 h1 ω
    have q2 := Q_avg h0 h1 (ω - c)
    have q3 := Q_avg h0 h1 c
    have hRRL : L ω ≤ RR2 r0 r1 ω := by
      simp only [hL]; unfold RR2; rw [← hrdef] at q1 q2 q3; rw [q1, q2, q3]; linarith
    have hYω : Y ≤ ω := by rw [hu] at hω; linarith [hω.1]
    have hω2Y : ω ≤ 2 * Y := by linarith [hω.2]
    have l0 := far_BB h0 hYω hω2Y
    have l1 := far_BB h1 hYω hω2Y
    have p1 := Q_avg h0 h1 Y
    have p2 := Q_avg h0 h1 (ω - Y)
    rw [← hrdef] at p1 p2
    have hQ1 : Q r (ω - Y) ≥ 0 := Q_nonneg hr (by linarith)
    have hBB3 : 3 ≤ BB2 r0 r1 ω := by
      have : 2 * Y - ω ≥ 6 := by linarith [hω.2]
      unfold BB2
      have hG' : Q r Y ≤ c + 1 := by rw [hYdef]; exact hG
      linarith
    have hL3 : L ω ≤ 3 := by
      simp only [hL]
      have := Q_lip hr (show ω - c ≤ ω by linarith)
      linarith
    exact le_min hRRL (by linarith)
  -- integrate
  have hmin_i : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) volume x y := by
    intro x y hx hxy
    refine ii_of_bound_on ((measurable_RR2 h0 h1).min (measurable_BB2 h0 h1)) hxy (C := y) (fun ω hω => ?_)
    have h0' : 0 ≤ min (RR2 r0 r1 ω) (BB2 r0 r1 ω) :=
      le_min (RR2_nonneg h0 h1 (hx.trans hω.1)) (BB2_nonneg h0 h1 (hx.trans hω.1))
    have h1' : min (RR2 r0 r1 ω) (BB2 r0 r1 ω) ≤ ω :=
      (min_le_left _ _).trans (RR2_le h0 h1 (hx.trans hω.1))
    rw [abs_of_nonneg h0']; linarith [hω.2]
  have hEsplit : (∫ ω in u..w, min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) ≤ E2 a r0 r1 := by
    unfold E2
    have hi := hmin_i
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u le_rfl hu0) (hi u a hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi u w hu0 huw) (hi w a (by linarith) (by linarith))]
    have n1 : 0 ≤ ∫ ω in (0:ℝ)..u, min (RR2 r0 r1 ω) (BB2 r0 r1 ω) :=
      intervalIntegral.integral_nonneg hu0 (fun ω hω => le_min (RR2_nonneg h0 h1 hω.1) (BB2_nonneg h0 h1 hω.1))
    have n2 : 0 ≤ ∫ ω in w..a, min (RR2 r0 r1 ω) (BB2 r0 r1 ω) :=
      intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
        le_min (RR2_nonneg h0 h1 (by linarith [hω.1])) (BB2_nonneg h0 h1 (by linarith [hω.1])))
    linarith
  have hLint : ∫ ω in u..w, L ω ≤ ∫ ω in u..w, min (RR2 r0 r1 ω) (BB2 r0 r1 ω) :=
    intervalIntegral.integral_mono_on huw (hLc.intervalIntegrable _ _) (hmin_i u w hu0 huw) hpt
  -- ∫ L = 2(∫_u^w Q − ∫_{u−c}^{w−c} Q) − 2(w − u)β ≥ 2c(Q(w − c) − Q(u)) − 2(w − u)β
  have hQc : Continuous (Q r) := continuous_Q hr
  have hLval : ∫ ω in u..w, L ω
      = 2 * ((∫ ω in u..w, Q r ω) - (∫ ω in (u - c)..(w - c), Q r ω)) - 2 * (w - u) * (c - Q r c) := by
    have iQ : IntervalIntegrable (fun ω => Q r ω) volume u w := hQc.intervalIntegrable _ _
    have iQs : IntervalIntegrable (fun ω => Q r (ω - c)) volume u w :=
      (hQc.comp (continuous_sub_right c)).intervalIntegrable _ _
    have e1 : ∫ ω in u..w, L ω = 2 * ((∫ ω in u..w, Q r ω) - (∫ ω in u..w, Q r (ω - c)))
        - 2 * (w - u) * (c - Q r c) := by
      simp only [hL]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (iQ.sub iQs)
        intervalIntegrable_const, intervalIntegral.integral_sub iQ iQs, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [e1, intervalIntegral.integral_comp_sub_right (fun x => Q r x) c]
  have htele : (∫ ω in u..w, Q r ω) - (∫ ω in (u - c)..(w - c), Q r ω)
      = (∫ ω in (w - c)..w, Q r ω) - ∫ ω in (u - c)..u, Q r ω := by
    have i := fun x y => hQc.intervalIntegrable (μ := volume) x y
    have e1 := intervalIntegral.integral_add_adjacent_intervals (i (u - c) u) (i u w)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (i (u - c) (w - c)) (i (w - c) w)
    linarith
  have hlo : c * Q r (w - c) ≤ ∫ ω in (w - c)..w, Q r ω := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => Q r (w - c)) volume (w - c) w)
      (hQc.intervalIntegrable (w - c) w) (fun ω hω => Q_mono hr hω.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hhi : ∫ ω in (u - c)..u, Q r ω ≤ c * Q r u := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (hQc.intervalIntegrable (u - c) u)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => Q r u) volume (u - c) u)
      (fun ω hω => Q_mono hr hω.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  -- Q(w − c) − Q(u) ≥ (Q a − Q Y) − 8
  have hQw : Q r a - Q r (w - c) ≤ 6 + c := by
    have := Q_lip hr (show w - c ≤ a by rw [hw]; linarith)
    rw [hw] at this ⊢; linarith
  have hQu : Q r u - Q r Y ≤ 1 := by
    have := Q_lip hr (show Y ≤ u by rw [hu]; linarith)
    rw [hu] at this ⊢; linarith
  have hwu : w - u ≤ a / 2 := by rw [hw, hu, hYdef]; linarith
  have hfinal : 2 * c * ((Q r a - Q r Y) - (7 + c)) - 2 * (a / 2) * (c / 8) ≤ 1 := by
    have h1 : 2 * (c * Q r (w - c) - c * Q r u) - 2 * (w - u) * (c - Q r c) ≤ 1 := by
      have := hLint.trans hEsplit
      rw [hLval, htele] at this
      have : 2 * (c * Q r (w - c) - c * Q r u)
          ≤ 2 * ((∫ ω in (w - c)..w, Q r ω) - ∫ ω in (u - c)..u, Q r ω) := by linarith
      linarith
    have h2 : 2 * (w - u) * (c - Q r c) ≤ 2 * (a / 2) * (c / 8) := by
      apply mul_le_mul (by linarith) hβ hβ0 (by positivity)
    have h3 : c * ((Q r a - Q r Y) - (7 + c)) ≤ c * Q r (w - c) - c * Q r u := by
      have : (Q r a - Q r Y) - (7 + c) ≤ Q r (w - c) - Q r u := by linarith
      nlinarith
    linarith
  -- conclude
  have hc5 : 0 < 2 * c := by linarith
  have : (Q r a - Q r Y) - (7 + c) ≤ (1 + a * c / 8) / (2 * c) := by
    rw [le_div_iff₀ hc5]; nlinarith
  have hdiv : (1 + a * c / 8) / (2 * c) = 1 / (2 * c) + a / 16 := by field_simp; ring
  have h12c : 1 / (2 * c) ≤ 5 / 4 := by rw [div_le_iff₀ hc5]; linarith
  rw [hdiv] at this
  rw [hYdef] at this ⊢
  have : a / 16 + 9 ≤ a / 8 := by linarith
  linarith


end AxayC2
