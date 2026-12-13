/-
  AxayCZ.C2Charge — charging at a red-first threshold for a x + a y = 2 z (Lemma 5.1′).

  If  a ≥ 16,  0 < B ≤ a/4,  40e ≤ B  and, in each parity class j,
      Blue_{rⱼ}[0,B] ≤ e,  Red_{rⱼ}[B,2B] ≤ e,
  then  J2 ≥ 2 (B − 5e)² / (a (a + 2)).
-/
import AxayCZ.C2Stab

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {μ0 q0 μ1 q1 ρ χ r r0 r1 : ℝ → ℝ} {a : ℝ}

lemma RR_ge_blue (hr : Col r) {τ ω : ℝ} (hω0 : 0 ≤ ω) (hωτ : ω ≤ τ) :
    ω - 2 * (τ - Q r τ) ≤ RR r ω := by
  have h1 := RR_ge hr hω0
  have h2 := blue_mono hr hωτ
  linarith

/-- coupled tiny sums -/
lemma cost2_ge_tiny (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) {τ ω : ℝ}
    (hτ1 : τ ≤ 1) (hω0 : 0 ≤ ω) (hωτ : ω ≤ τ) :
    χ (a / 2 * ω) * ω - 2 * (((τ - Q r0 τ) + (τ - Q r1 τ)) / 2) ≤ cost2 a χ ρ r0 r1 ω := by
  have hω1 : ω ≤ 1 := hωτ.trans hτ1
  unfold cost2; rw [if_pos hω1]
  have hm0 := hχ.nonneg (a / 2 * ω); have hm1 := hχ.le_one (a / 2 * ω)
  have hBB := BB2_nonneg h0 h1 hω0
  have hR0 := RR_ge_blue h0 hω0 hωτ
  have hR1 := RR_ge_blue h1 hω0 hωτ
  have hRR : ω - 2 * (((τ - Q r0 τ) + (τ - Q r1 τ)) / 2) ≤ RR2 r0 r1 ω := by
    unfold RR2; linarith
  have hb0 : 0 ≤ τ - Q r0 τ := by have := Q_le h0 (hω0.trans hωτ); linarith
  have hb1 : 0 ≤ τ - Q r1 τ := by have := Q_le h1 (hω0.trans hωτ); linarith
  have k1 : 0 ≤ (1 - χ (a / 2 * ω)) * BB2 r0 r1 ω := mul_nonneg (by linarith) hBB
  have k2 : χ (a / 2 * ω) * (ω - 2 * (((τ - Q r0 τ) + (τ - Q r1 τ)) / 2))
      ≤ χ (a / 2 * ω) * RR2 r0 r1 ω := mul_le_mul_of_nonneg_left hRR hm0
  have k3 : 0 ≤ (1 - χ (a / 2 * ω)) * (((τ - Q r0 τ) + (τ - Q r1 τ)) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma outer_aux (hr : Col r) {B e ω : ℝ} (hB : 0 ≤ B) (he1 : B - Q r B ≤ e) (hω1 : B ≤ ω)
    (hω2 : ω ≤ 2 * B - 4 * e) :
    2 * (∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ))) ≤ BB r ω ∧
    (∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ))) ≤ e ∧ 2 * e ≤ RR r ω := by
  have hωB : 0 ≤ ω - B := by linarith
  have he0 : 0 ≤ e := by have := Q_le hr hB; linarith
  have hω0 : 0 ≤ ω := hB.trans hω1
  have hout : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)) ≤ e := by
    have h1 : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ))
        ≤ ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) :=
      intervalIntegral.integral_mono_on hωB (ii_conv hr.compl ω 0 (ω - B))
        ((intervalIntegrable_const).sub (ii_col hr 0 (ω - B)))
        (fun ζ _ => by
          have := hr.nonneg ζ; have := hr.le_one ζ; have := hr.nonneg (ω - ζ)
          nlinarith)
    have h2 : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) = (ω - B) - Q r (ω - B) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 (ω - B))]
      simp [Q]
    have h3 := blue_mono hr (show ω - B ≤ B by linarith)
    linarith
  have hBBo : 2 * ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)) ≤ BB r ω :=
    RR_ge_two hr.compl hωB (by linarith)
  have hRR : 2 * e ≤ RR r ω := by
    have h1 := RR_ge hr hω0
    have h2 := Q_mono hr hω1
    linarith
  exact ⟨hBBo, hout, hRR⟩

/-- middle sums: outer blue pairs of each class -/
lemma cost2_ge_outer (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) {B e ω : ℝ}
    (hB : 0 ≤ B) (he0 : B - Q r0 B ≤ e) (he1 : B - Q r1 B ≤ e) (hω1 : B ≤ ω)
    (hω2 : ω ≤ 2 * B - 4 * e) :
    (∫ ζ in (0:ℝ)..(ω - B), (1 - r0 ζ) * (1 - r0 (ω - ζ)))
      + (∫ ζ in (0:ℝ)..(ω - B), (1 - r1 ζ) * (1 - r1 (ω - ζ))) ≤ cost2 a χ ρ r0 r1 ω := by
  obtain ⟨a0, b0, c0⟩ := outer_aux h0 hB he0 hω1 hω2
  obtain ⟨a1, b1, c1⟩ := outer_aux h1 hB he1 hω1 hω2
  refine le_trans (le_min ?_ ?_) (cost2_ge_min hχ hρ ω)
  · unfold RR2; linarith
  · unfold BB2; linarith

lemma kf_lower (hr : Col r) {B e ζ : ℝ} (he0 : 0 ≤ e) (he2 : Q r (2 * B) - Q r B ≤ e)
    (hζ : 0 ≤ ζ) : B - 5 * e - ζ ≤ ∫ u in B..(2 * B - 4 * e - ζ), (1 - r u) := by
  have e1 : ∫ u in B..(2 * B - 4 * e - ζ), (1 - r u)
      = (2 * B - 4 * e - ζ - B) - (Q r (2 * B - 4 * e - ζ) - Q r B) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr _ _),
      intervalIntegral.integral_const, ← Q_sub hr]
    simp
  have e2 := Q_mono hr (show 2 * B - 4 * e - ζ ≤ 2 * B by linarith)
  rw [e1]; linarith

lemma kf_nonneg (hr : Col r) {B C : ℝ} (h : B ≤ C) : 0 ≤ ∫ u in B..C, (1 - r u) :=
  intervalIntegral.integral_nonneg h (fun u _ => by linarith [hr.le_one u])

lemma kf_cont (hr : Col r) (B C : ℝ) : Continuous (fun ζ => ∫ u in B..(C - ζ), (1 - r u)) := by
  have hc := intervalIntegral.continuous_primitive
    (fun u v => (intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr u v)) B
  exact hc.comp (continuous_const.sub continuous_id)

lemma blue_eq (hr : Col r) (τ : ℝ) : τ - Q r τ = ∫ ζ in (0:ℝ)..τ, (1 - r ζ) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 τ),
    intervalIntegral.integral_const]
  simp [Q]

lemma win2_eq (hr : Col r) {B C Bp : ℝ} (hBp0 : 0 ≤ Bp) (hC : C = B + Bp) :
    ∫ ω in B..C, ∫ ζ in (0:ℝ)..Bp, Gk r B ω ζ
      = ∫ ζ in (0:ℝ)..Bp, (1 - r ζ) * ∫ u in B..(C - ζ), (1 - r u) := by
  rw [Gk_swap hr B C Bp]
  apply intervalIntegral.integral_congr
  intro ζ hζ
  rw [Set.uIcc_of_le hBp0] at hζ
  exact Gk_int_right hr hζ.1 (by linarith [hζ.2])

set_option maxHeartbeats 4000000 in
/-- **Lemma 5.1′** -/
theorem lemmaC2 (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 16 ≤ a) {B e : ℝ} (hB : 0 < B) (hBa : B ≤ a / 4)
    (he1₀ : B - Q (rd a μ0 q0) B ≤ e)
    (he2₀ : Q (rd a μ0 q0) (2 * B) - Q (rd a μ0 q0) B ≤ e)
    (he1₁ : B - Q (rd a μ1 q1) B ≤ e)
    (he2₁ : Q (rd a μ1 q1) (2 * B) - Q (rd a μ1 q1) B ≤ e)
    (he : 40 * e ≤ B) :
    2 * (B - 5 * e) ^ 2 / (a * (a + 2)) ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ha2 : (0:ℝ) < a + 2 := by linarith
  set r0 := rd a μ0 q0 with hr0def
  set r1 := rd a μ1 q1 with hr1def
  have hr0 : Col r0 := Col.rd ha1 hμ0 hq0
  have hr1 : Col r1 := Col.rd ha1 hμ1 hq1
  set χ := avg μ0 μ1 with hχdef
  have hχ : Col χ := Col.avg hμ0 hμ1
  have hχx : ∀ x, χ x = (μ0 x + μ1 x) / 2 := fun x => rfl
  have he0 : 0 ≤ e := by have := Q_le hr0 hB.le; linarith
  set Bp := B - 4 * e with hBp
  set Bpp := B - 5 * e with hBpp
  set τ := 2 * Bp / a with hτdef
  set zs := a * Bpp / (a + 2) with hzs
  have hBp0 : 0 < Bp := by linarith
  have hBpp0 : 0 < Bpp := by linarith
  have h7 : 7 * B ≤ 8 * Bpp := by linarith
  have hτ0 : 0 ≤ τ := by positivity
  have hτa : a / 2 * τ = Bp := by rw [hτdef]; field_simp
  have hτB : τ ≤ B / 8 := by
    rw [hτdef, div_le_iff₀ ha0]
    nlinarith [mul_le_mul_of_nonneg_left ha hB.le]
  have hτ1 : τ ≤ 1 := by rw [hτdef, div_le_one ha0]; linarith
  have hB2 : 2 * B - 4 * e ≤ a / 2 := by linarith
  have hzsBpp : zs ≤ Bpp := by
    rw [hzs, div_le_iff₀ ha2]; nlinarith
  have hτzs : τ ≤ zs := by
    rw [hτdef, hzs, div_le_div_iff₀ ha0 ha2]
    have k1 : 2 * Bp * (a + 2) ≤ 2 * B * (a + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) ha2.le
    have k2 : 2 * B * (a + 2) ≤ B * (7 / 8 * a ^ 2) := by
      have : 2 * (a + 2) ≤ 7 / 8 * a ^ 2 := by nlinarith
      nlinarith
    have k3 : B * (7 / 8 * a ^ 2) ≤ a * Bpp * a := by
      nlinarith [mul_nonneg (sq_nonneg a) (by linarith : (0:ℝ) ≤ 8 * Bpp - 7 * B)]
    linarith
  have hzs_def : ∀ x, x ≤ zs → 2 * x / a ≤ Bpp - x := by
    intro x hx
    rw [hzs, le_div_iff₀ ha2] at hx
    rw [div_le_iff₀ ha0]; nlinarith
  have hzs_def' : ∀ x, zs ≤ x → Bpp - x ≤ 2 * x / a := by
    intro x hx
    rw [hzs, div_le_iff₀ ha2] at hx
    rw [le_div_iff₀ ha0]; nlinarith
  -- the kernels of the two classes
  set Kf0 : ℝ → ℝ := fun ζ => ∫ u in B..(2 * B - 4 * e - ζ), (1 - r0 u) with hKf0
  set Kf1 : ℝ → ℝ := fun ζ => ∫ u in B..(2 * B - 4 * e - ζ), (1 - r1 u) with hKf1
  have hK0c : Continuous Kf0 := kf_cont hr0 B (2 * B - 4 * e)
  have hK1c : Continuous Kf1 := kf_cont hr1 B (2 * B - 4 * e)
  have hK0lo : ∀ x, 0 ≤ x → Bpp - x ≤ Kf0 x := fun x hx => kf_lower hr0 he0 he2₀ hx
  have hK1lo : ∀ x, 0 ≤ x → Bpp - x ≤ Kf1 x := fun x hx => kf_lower hr1 he0 he2₁ hx
  have hK0nn : ∀ x, x ≤ Bp → 0 ≤ Kf0 x := fun x hx => kf_nonneg hr0 (by linarith)
  have hK1nn : ∀ x, x ≤ Bp → 0 ≤ Kf1 x := fun x hx => kf_nonneg hr1 (by linarith)
  -- windows
  set g₁ : ℝ → ℝ := fun ω => χ (a / 2 * ω) * ω - 2 * (((τ - Q r0 τ) + (τ - Q r1 τ)) / 2)
    with hg₁
  set g₂ : ℝ → ℝ := fun ω => (∫ ζ in (0:ℝ)..Bp, Gk r0 B ω ζ) + ∫ ζ in (0:ℝ)..Bp, Gk r1 B ω ζ
    with hg₂
  have hchiω : IntervalIntegrable (fun ω => χ (a / 2 * ω) * ω) volume 0 τ :=
    ii_of_bound_on ((hχ.meas.comp (measurable_const_mul (a / 2))).mul measurable_id) hτ0
      (fun ω hω => by
        simp only [Pi.mul_apply, Function.comp_apply, id_eq]
        rw [abs_mul, abs_of_nonneg hω.1]
        calc |χ (a / 2 * ω)| * ω ≤ 1 * τ :=
              mul_le_mul (hχ.abs_le _) hω.2 hω.1 zero_le_one
          _ = τ := one_mul τ)
  have hg₁i : IntervalIntegrable g₁ volume 0 τ := hchiω.sub intervalIntegrable_const
  have hG0i : ∀ u v, IntervalIntegrable (fun ω => ∫ ζ in (0:ℝ)..Bp, Gk r0 B ω ζ) volume u v :=
    fun u v => ii_of_bound (measurable_int_Gk hr0 B Bp) (fun ω => abs_int_Gk_le hr0 B ω hBp0.le) _ _
  have hG1i : ∀ u v, IntervalIntegrable (fun ω => ∫ ζ in (0:ℝ)..Bp, Gk r1 B ω ζ) volume u v :=
    fun u v => ii_of_bound (measurable_int_Gk hr1 B Bp) (fun ω => abs_int_Gk_le hr1 B ω hBp0.le) _ _
  have hg₂i : IntervalIntegrable g₂ volume B (2 * B - 4 * e) := (hG0i _ _).add (hG1i _ _)
  have hJ := J2_ge_two hμ0 hq0 hμ1 hq1 hρ ha1 (u₁ := 0) (v₁ := τ) (u₂ := B) (v₂ := 2 * B - 4 * e)
    le_rfl hτ0 (by linarith) (by linarith) hB2 hg₁i hg₂i
    (fun ω hω => cost2_ge_tiny hχ hρ hr0 hr1 hτ1 hω.1 hω.2)
    (fun ω hω => by
      simp only [hg₂]
      rw [Gk_int_left hr0 hω.1 (by linarith [hω.2]), Gk_int_left hr1 hω.1 (by linarith [hω.2])]
      exact cost2_ge_outer hχ hρ hr0 hr1 hB.le he1₀ he1₁ hω.1 hω.2)
  -- (L1) the tiny window
  have hχi : ∀ u v, IntervalIntegrable (fun x => χ x * (2 * x / a)) volume u v := fun u v =>
    (ii_col hχ u v).mul_continuousOn ((continuous_const.mul continuous_id).div_const a).continuousOn
  have hs := intervalIntegral.smul_integral_comp_mul_left (fun x => χ x * (2 * x / a)) (a / 2)
    (a := 0) (b := τ)
  have ehs : ∀ x, χ (a / 2 * x) * (2 * (a / 2 * x) / a) = χ (a / 2 * x) * x := by
    intro x; congr 1; field_simp
  simp only [mul_zero, hτa, smul_eq_mul, ehs] at hs
  have hL1 : ∫ ω in (0:ℝ)..τ, g₁ ω
      = 2 / a * (∫ x in (0:ℝ)..Bp, χ x * (2 * x / a))
        - 2 * τ * (((τ - Q r0 τ) + (τ - Q r1 τ)) / 2) := by
    simp only [hg₁]
    rw [intervalIntegral.integral_sub hchiω intervalIntegrable_const,
      intervalIntegral.integral_const, ← hs, ← mul_assoc,
      show 2 / a * (a / 2) = 1 by field_simp, one_mul]
    simp only [smul_eq_mul, sub_zero]; ring
  -- (L2) the middle window
  have hK0i : ∀ u v, IntervalIntegrable (fun ζ => (1 - r0 ζ) * Kf0 ζ) volume u v := fun u v =>
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr0 u v)).mul_continuousOn
      hK0c.continuousOn
  have hK1i : ∀ u v, IntervalIntegrable (fun ζ => (1 - r1 ζ) * Kf1 ζ) volume u v := fun u v =>
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr1 u v)).mul_continuousOn
      hK1c.continuousOn
  have hL2 : ∫ ω in B..(2 * B - 4 * e), g₂ ω
      = (∫ ζ in (0:ℝ)..Bp, (1 - r0 ζ) * Kf0 ζ) + ∫ ζ in (0:ℝ)..Bp, (1 - r1 ζ) * Kf1 ζ := by
    simp only [hg₂]
    rw [intervalIntegral.integral_add (hG0i _ _) (hG1i _ _),
      win2_eq hr0 hBp0.le (by ring), win2_eq hr1 hBp0.le (by ring)]
  -- the combined integrand
  set F : ℝ → ℝ := fun x => 2 / a * (χ x * (2 * x / a)) + ((1 - r0 x) * Kf0 x + (1 - r1 x) * Kf1 x)
    with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    ((hχi u v).const_mul (2 / a)).add ((hK0i u v).add (hK1i u v))
  have hbli : ∀ u v, IntervalIntegrable (fun x => (1 - r0 x) + (1 - r1 x)) volume u v :=
    fun u v => ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr0 u v)).add
      ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr1 u v))
  set Fτ : ℝ → ℝ := fun x => F x - τ * ((1 - r0 x) + (1 - r1 x)) with hFτ
  have hFsplit : ∫ x in (0:ℝ)..Bp, F x
      = 2 / a * (∫ x in (0:ℝ)..Bp, χ x * (2 * x / a))
        + ((∫ ζ in (0:ℝ)..Bp, (1 - r0 ζ) * Kf0 ζ) + ∫ ζ in (0:ℝ)..Bp, (1 - r1 ζ) * Kf1 ζ) := by
    simp only [hF]
    rw [intervalIntegral.integral_add ((hχi _ _).const_mul _) ((hK0i _ _).add (hK1i _ _)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hK0i _ _) (hK1i _ _)]
  have hFadj : ∫ x in (0:ℝ)..Bp, F x = (∫ x in (0:ℝ)..τ, F x) + ∫ x in τ..Bp, F x :=
    (intervalIntegral.integral_add_adjacent_intervals (hFi 0 τ) (hFi τ Bp)).symm
  have hFτeq : ∫ x in (0:ℝ)..τ, Fτ x
      = (∫ x in (0:ℝ)..τ, F x) - τ * ((τ - Q r0 τ) + (τ - Q r1 τ)) := by
    simp only [hFτ]
    rw [intervalIntegral.integral_sub (hFi _ _) ((hbli _ _).const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr0 0 τ))
        ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr1 0 τ)),
      ← blue_eq hr0, ← blue_eq hr1]
  -- pointwise bound on [0, Bpp]
  have hpt : ∀ x ∈ Icc 0 Bpp,
      2 / a * (χ x * (2 * x / a) + (1 - χ x) * (Bpp - x)) ≤ F x := by
    intro x hx
    have hD : 0 ≤ Bpp - x := by linarith [hx.2]
    have h0r := one_sub_rd_ge ha1 hμ0 hq0 x
    have h1r := one_sub_rd_ge ha1 hμ1 hq1 x
    have k0 : (1 - μ0 x) / a * (Bpp - x) ≤ (1 - r0 x) * Kf0 x :=
      le_trans (mul_le_mul_of_nonneg_left (hK0lo x hx.1)
          (div_nonneg (by linarith [hμ0.le_one x]) ha0.le))
        (mul_le_mul_of_nonneg_right h0r (hK0nn x (by linarith [hx.2])))
    have k1 : (1 - μ1 x) / a * (Bpp - x) ≤ (1 - r1 x) * Kf1 x :=
      le_trans (mul_le_mul_of_nonneg_left (hK1lo x hx.1)
          (div_nonneg (by linarith [hμ1.le_one x]) ha0.le))
        (mul_le_mul_of_nonneg_right h1r (hK1nn x (by linarith [hx.2])))
    have e : 2 / a * (χ x * (2 * x / a) + (1 - χ x) * (Bpp - x))
        = 2 / a * (χ x * (2 * x / a)) + ((1 - μ0 x) / a * (Bpp - x) + (1 - μ1 x) / a * (Bpp - x)) := by
      rw [hχx]; ring
    show _ ≤ 2 / a * (χ x * (2 * x / a)) + ((1 - r0 x) * Kf0 x + (1 - r1 x) * Kf1 x)
    linarith
  -- (P1) on [0, τ]
  have hP1 : ∫ x in (0:ℝ)..τ, 4 / a ^ 2 * x ≤ ∫ x in (0:ℝ)..τ, Fτ x := by
    apply intervalIntegral.integral_mono_on hτ0
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (hFi _ _).sub ((hbli _ _).const_mul _)
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have h2x : 2 * x / a ≤ x / 8 := by rw [div_le_iff₀ ha0]; nlinarith
    have hDτ : 2 * x / a ≤ Bpp - x - τ := by linarith [hx.2]
    have hD0 : 0 ≤ Bpp - x - τ := le_trans (by positivity) hDτ
    have h0r := one_sub_rd_ge ha1 hμ0 hq0 x
    have h1r := one_sub_rd_ge ha1 hμ1 hq1 x
    have k0 : (1 - μ0 x) / a * (Bpp - x - τ) ≤ (1 - r0 x) * (Kf0 x - τ) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hK0lo x hx0])
          (div_nonneg (by linarith [hμ0.le_one x]) ha0.le))
        (mul_le_mul_of_nonneg_right h0r (by linarith [hK0lo x hx0]))
    have k1 : (1 - μ1 x) / a * (Bpp - x - τ) ≤ (1 - r1 x) * (Kf1 x - τ) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hK1lo x hx0])
          (div_nonneg (by linarith [hμ1.le_one x]) ha0.le))
        (mul_le_mul_of_nonneg_right h1r (by linarith [hK1lo x hx0]))
    have hmix : 2 * x / a ≤ χ x * (2 * x / a) + (1 - χ x) * (Bpp - x - τ) :=
      mix_ge (hχ.nonneg x) (hχ.le_one x) le_rfl hDτ
    have hm := mul_le_mul_of_nonneg_left hmix (show (0:ℝ) ≤ 2 / a by positivity)
    have e1 : 2 / a * (χ x * (2 * x / a) + (1 - χ x) * (Bpp - x - τ))
        = 2 / a * (χ x * (2 * x / a))
          + ((1 - μ0 x) / a * (Bpp - x - τ) + (1 - μ1 x) / a * (Bpp - x - τ)) := by
      rw [hχx]; ring
    have e2 : 4 / a ^ 2 * x = 2 / a * (2 * x / a) := by ring
    have e3 : (1 - r0 x) * (Kf0 x - τ) + (1 - r1 x) * (Kf1 x - τ)
        = ((1 - r0 x) * Kf0 x + (1 - r1 x) * Kf1 x) - τ * ((1 - r0 x) + (1 - r1 x)) := by ring
    show 4 / a ^ 2 * x ≤ (2 / a * (χ x * (2 * x / a)) + ((1 - r0 x) * Kf0 x + (1 - r1 x) * Kf1 x))
      - τ * ((1 - r0 x) + (1 - r1 x))
    linarith
  -- (P2) on [τ, zs]
  have hP2 : ∫ x in τ..zs, 4 / a ^ 2 * x ≤ ∫ x in τ..zs, F x := by
    apply intervalIntegral.integral_mono_on hτzs
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact hFi _ _
    intro x hx
    have hx0 : 0 ≤ x := hτ0.trans hx.1
    refine le_trans ?_ (hpt x ⟨hx0, hx.2.trans hzsBpp⟩)
    have hmix := mix_ge (hχ.nonneg x) (hχ.le_one x) le_rfl (hzs_def x hx.2)
    have e2 : 4 / a ^ 2 * x = 2 / a * (2 * x / a) := by ring
    rw [e2]; exact mul_le_mul_of_nonneg_left hmix (by positivity)
  -- (P3) on [zs, Bpp]
  have hP3 : ∫ x in zs..Bpp, 2 / a * (Bpp - x) ≤ ∫ x in zs..Bpp, F x := by
    apply intervalIntegral.integral_mono_on hzsBpp
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
    · exact hFi _ _
    intro x hx
    have hx0 : 0 ≤ x := (hτ0.trans hτzs).trans hx.1
    refine le_trans ?_ (hpt x ⟨hx0, hx.2⟩)
    have hmix := mix_ge (hχ.nonneg x) (hχ.le_one x) (hzs_def' x hx.1) le_rfl
    exact mul_le_mul_of_nonneg_left hmix (by positivity)
  -- (P4) on [Bpp, Bp]
  have hP4 : 0 ≤ ∫ x in Bpp..Bp, F x := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have := hχ.nonneg x
    have k0 : 0 ≤ (1 - r0 x) * Kf0 x :=
      mul_nonneg (by linarith [hr0.le_one x]) (hK0nn x hx.2)
    have k1 : 0 ≤ (1 - r1 x) * Kf1 x :=
      mul_nonneg (by linarith [hr1.le_one x]) (hK1nn x hx.2)
    have k2 : 0 ≤ 2 / a * (χ x * (2 * x / a)) := by positivity
    show 0 ≤ 2 / a * (χ x * (2 * x / a)) + ((1 - r0 x) * Kf0 x + (1 - r1 x) * Kf1 x)
    linarith
  have hadj1 : ∫ x in τ..Bp, F x = (∫ x in τ..zs, F x) + ∫ x in zs..Bp, F x :=
    (intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _)).symm
  have hadj2 : ∫ x in zs..Bp, F x = (∫ x in zs..Bpp, F x) + ∫ x in Bpp..Bp, F x :=
    (intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _)).symm
  -- explicit integrals
  have i1 : ∫ x in (0:ℝ)..τ, 4 / a ^ 2 * x = 4 / a ^ 2 * ((τ ^ 2 - 0 ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  have i2 : ∫ x in τ..zs, 4 / a ^ 2 * x = 4 / a ^ 2 * ((zs ^ 2 - τ ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  have i3 : ∫ x in zs..Bpp, 2 / a * (Bpp - x)
      = 2 / a * ((Bpp - zs) * Bpp - (Bpp ^ 2 - zs ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
  have hfin : 4 / a ^ 2 * ((τ ^ 2 - 0 ^ 2) / 2) + 4 / a ^ 2 * ((zs ^ 2 - τ ^ 2) / 2)
      + 2 / a * ((Bpp - zs) * Bpp - (Bpp ^ 2 - zs ^ 2) / 2) = 2 * Bpp ^ 2 / (a * (a + 2)) := by
    rw [hzs]; field_simp; ring
  have hgoal : 2 * (B - 5 * e) ^ 2 / (a * (a + 2)) = 2 * Bpp ^ 2 / (a * (a + 2)) := by rw [hBpp]
  rw [hgoal, ← hfin, ← i1, ← i2, ← i3]
  linarith [hJ, hL1, hL2, hFsplit, hFadj, hFτeq, hP1, hP2, hP3, hP4, hadj1, hadj2]

end AxayC2
