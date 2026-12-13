/-
  AxayCZ.EvenOrient — **orientation of the pairs, even `c = 2h`**, through the strengthened ledger.

  The cross term `exE` of a pair (`PairLedgerE2`) sees, on the tiny window, the red multiples of the
  two self classes times the red-red sums of the pair. When both pair colours are red on the window
  `[0, σ]` up to `b` (blue mass), this is at least `(1/c)(μ₀ + μ₁)(Λω)·2(ω − b)`, the same as the
  self classes' own red cost there. Lemma 5.1′ with the doubled red rate (`lemmaC2K_x`, `T = 2`)
  then makes the self classes plus this cross term pay about twice the self optimum, which a
  near-optimal colouring cannot afford unless `b` is of size `1/Λ`.
-/
import AxayCZ.PairLedgerE2
import AxayCZ.CKChargeX
import AxayCZ.PairTools
import AxayCZ.CKMain

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μ0 μ1 rj rk : ℝ → ℝ} {Λ c : ℝ}

/-- the cross term on the tiny window, when both pair colours are red there up to `b` -/
lemma exE_ge_win (hc0 : 0 < c) (h0 : Col μ0) (h1 : Col μ1) (hj : Col rj) (hk : Col rk)
    {σ ω : ℝ} (hσ1 : σ ≤ 1) (hω0 : 0 ≤ ω) (hωσ : ω ≤ σ) :
    4 / c * (AxayC2.avg μ0 μ1 (Λ * ω) * (ω - ((σ - Q rj σ) + (σ - Q rk σ))))
      ≤ exE Λ c μ0 μ1 rj rk ω := by
  unfold exE AxayC2.avg
  rw [if_pos (hωσ.trans hσ1)]
  have hR := RRx_ge hj hk hω0
  have b1 := blue_mono hj hωσ
  have b2 := blue_mono hk hωσ
  have hY := RRx_nonneg hj.compl hk.compl hω0
  have u1 := h0.nonneg (Λ * ω); have u2 := h1.nonneg (Λ * ω)
  have v1 := h0.le_one (Λ * ω); have v2 := h1.le_one (Λ * ω)
  have hX : ω - ((σ - Q rj σ) + (σ - Q rk σ)) ≤ RRx rj rk ω := by linarith
  have k1 : (μ0 (Λ * ω) + μ1 (Λ * ω)) * (ω - ((σ - Q rj σ) + (σ - Q rk σ)))
      ≤ (μ0 (Λ * ω) + μ1 (Λ * ω)) * RRx rj rk ω := mul_le_mul_of_nonneg_left hX (by linarith)
  have k2 : 0 ≤ (2 - μ0 (Λ * ω) - μ1 (Λ * ω)) * (2 * BBx rj rk ω) :=
    mul_nonneg (by linarith) (by unfold BBx; linarith)
  have e : 4 / c * ((μ0 (Λ * ω) + μ1 (Λ * ω)) / 2 * (ω - ((σ - Q rj σ) + (σ - Q rk σ))))
      = 1 / c * (2 * ((μ0 (Λ * ω) + μ1 (Λ * ω)) * (ω - ((σ - Q rj σ) + (σ - Q rk σ))))) := by
    field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

/-- the cross term, integrated: `(c/4) ∫ exE ≥ ∫_0^τ χ(Λω) ω − b τ` -/
lemma int_exE_ge (hc1 : 1 ≤ c) (h0 : Col μ0) (h1 : Col μ1) (hj : Col rj) (hk : Col rk)
    {σ τ : ℝ} (hσ1 : σ ≤ 1) (hτ0 : 0 ≤ τ) (hτσ : τ ≤ σ) (hτΛ : τ ≤ Λ)
    (hb : 0 ≤ (σ - Q rj σ) + (σ - Q rk σ)) :
    (∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) * ω)
        - ((σ - Q rj σ) + (σ - Q rk σ)) * τ
      ≤ c / 4 * ∫ ω in (0:ℝ)..Λ, exE Λ c μ0 μ1 rj rk ω := by
  set b := (σ - Q rj σ) + (σ - Q rk σ) with hbdef
  have hc0 : (0:ℝ) < c := by linarith
  have hχ : Col (AxayC2.avg μ0 μ1) := AxayC2.Col.avg h0 h1
  have mχ : Measurable (fun ω => AxayC2.avg μ0 μ1 (Λ * ω)) :=
    hχ.meas.comp (measurable_const_mul _)
  have iχω : IntervalIntegrable (fun ω => AxayC2.avg μ0 μ1 (Λ * ω) * ω) volume 0 τ :=
    ii_of_bound_on (mχ.mul measurable_id) hτ0 (C := τ) (fun ω hω => by
      simp only [Pi.mul_apply, id_eq]
      rw [abs_mul, abs_of_nonneg hω.1]
      calc |AxayC2.avg μ0 μ1 (Λ * ω)| * ω ≤ 1 * τ :=
            mul_le_mul (hχ.abs_le _) hω.2 hω.1 zero_le_one
        _ = τ := one_mul τ)
  have iχ : IntervalIntegrable (fun ω => AxayC2.avg μ0 μ1 (Λ * ω)) volume 0 τ :=
    ii_of_bound_on mχ hτ0 (C := 1) (fun ω _ => hχ.abs_le _)
  have hE0 : ∀ ω, 0 ≤ ω → 0 ≤ exE Λ c μ0 μ1 rj rk ω := fun ω hω =>
    exE_nonneg hc1 h0 h1 hj hk hω
  -- ∫_0^Λ ≥ ∫_0^τ
  have hsplit : ∫ ω in (0:ℝ)..Λ, exE Λ c μ0 μ1 rj rk ω
      = (∫ ω in (0:ℝ)..τ, exE Λ c μ0 μ1 rj rk ω) + ∫ ω in τ..Λ, exE Λ c μ0 μ1 rj rk ω :=
    (intervalIntegral.integral_add_adjacent_intervals (ii_exE hc1 h0 h1 hj hk le_rfl hτ0)
      (ii_exE hc1 h0 h1 hj hk hτ0 hτΛ)).symm
  have hrest : 0 ≤ ∫ ω in τ..Λ, exE Λ c μ0 μ1 rj rk ω :=
    intervalIntegral.integral_nonneg hτΛ (fun ω hω => hE0 ω (hτ0.trans hω.1))
  -- the window bound
  have hwin : ∫ ω in (0:ℝ)..τ, 4 / c * (AxayC2.avg μ0 μ1 (Λ * ω) * (ω - b))
      ≤ ∫ ω in (0:ℝ)..τ, exE Λ c μ0 μ1 rj rk ω := by
    apply intervalIntegral.integral_mono_on hτ0
    · exact ((iχω.sub (iχ.mul_const b)).const_mul (4 / c)).congr (by
        intro ω _; simp only; ring)
    · exact ii_exE hc1 h0 h1 hj hk le_rfl hτ0
    intro ω hω
    exact exE_ge_win hc0 h0 h1 hj hk hσ1 hω.1 (hω.2.trans hτσ)
  have eW : ∫ ω in (0:ℝ)..τ, 4 / c * (AxayC2.avg μ0 μ1 (Λ * ω) * (ω - b))
      = 4 / c * ((∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) * ω)
        - b * ∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω)) := by
    rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul b,
      ← intervalIntegral.integral_sub iχω (iχ.const_mul b)]
    congr 1
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  have hχτ : ∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) ≤ τ := by
    have := intervalIntegral.integral_mono_on hτ0 iχ (intervalIntegrable_const (c := (1:ℝ)))
      (fun ω _ => hχ.le_one (Λ * ω))
    simpa using this
  have hbχ : b * ∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) ≤ b * τ :=
    mul_le_mul_of_nonneg_left hχτ hb
  have key : 4 / c * ((∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) * ω) - b * τ)
      ≤ ∫ ω in (0:ℝ)..Λ, exE Λ c μ0 μ1 rj rk ω := by
    have : 4 / c * ((∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) * ω) - b * τ)
        ≤ 4 / c * ((∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) * ω)
          - b * ∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have e4 : c / 4 * (4 / c * ((∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) * ω) - b * τ))
      = (∫ ω in (0:ℝ)..τ, AxayC2.avg μ0 μ1 (Λ * ω) * ω) - b * τ := by
    field_simp
  rw [← e4]
  exact mul_le_mul_of_nonneg_left key (by positivity)

variable {q0 q1 ρ : ℝ → ℝ} {a : ℝ}

/-- **the self classes plus the cross term pay twice** (red-first self classes) -/
theorem self_ex_red (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (hj : Col rj) (hk : Col rk) (hc1 : 1 ≤ c)
    (ha : 1 ≤ a) (hΛ8 : 8 ≤ Λ) (hκ8 : 4 * a ≤ Λ ^ 2) {B e σ : ℝ} (hB : 0 < B) (hBa : B ≤ Λ / 2)
    (he1₀ : B - Q (rd a μ0 q0) B ≤ e)
    (he2₀ : Q (rd a μ0 q0) (2 * B) - Q (rd a μ0 q0) B ≤ e)
    (he1₁ : B - Q (rd a μ1 q1) B ≤ e)
    (he2₁ : Q (rd a μ1 q1) (2 * B) - Q (rd a μ1 q1) B ≤ e)
    (he : 40 * e ≤ B) (hσ : (B - 4 * e) / Λ ≤ σ) (hσ1 : σ ≤ 1) :
    2 * (B - 5 * e) ^ 2 / (2 * Λ ^ 2 + 2 * a)
        - ((σ - Q rj σ) + (σ - Q rk σ)) * ((B - 4 * e) / Λ)
      ≤ AxayCK.JK a Λ μ0 q0 μ1 q1 ρ + c / 4 * ∫ ω in (0:ℝ)..Λ, exE Λ c μ0 μ1 rj rk ω := by
  have hΛ0 : 0 < Λ := by linarith
  have he0 : 0 ≤ e := by
    have := Q_le (Col.rd ha hμ0 hq0) hB.le; linarith
  have hτ0 : 0 ≤ (B - 4 * e) / Λ := by apply div_nonneg _ hΛ0.le; linarith
  have hτΛ : (B - 4 * e) / Λ ≤ Λ := by
    rw [div_le_iff₀ hΛ0]; nlinarith
  have hσ0 : 0 ≤ σ := hτ0.trans hσ
  have hb : 0 ≤ (σ - Q rj σ) + (σ - Q rk σ) := by
    have := Q_le hj hσ0; have := Q_le hk hσ0; linarith
  have hX := int_exE_ge (Λ := Λ) hc1 hμ0 hμ1 hj hk hσ1 hτ0 hσ hτΛ hb
  have hC := AxayCK.lemmaC2K_x hμ0 hq0 hμ1 hq1 hρ ha hΛ8 hκ8 hB hBa he1₀ he2₀ he1₁ he2₁ he
    (T := 2) (Ex := c / 4 * ∫ ω in (0:ℝ)..Λ, exE Λ c μ0 μ1 rj rk ω)
    (D := ((σ - Q rj σ) + (σ - Q rk σ)) * ((B - 4 * e) / Λ)) (by norm_num) le_rfl
    (by linarith)
  linarith

/-- swapping every colour leaves the cross term unchanged -/
lemma exE_swap (μ0 μ1 rj rk : ℝ → ℝ) (Λ c ω : ℝ) :
    exE Λ c (fun y => 1 - μ0 y) (fun y => 1 - μ1 y) (fun y => 1 - rj y) (fun y => 1 - rk y) ω
      = exE Λ c μ0 μ1 rj rk ω := by
  unfold exE BBx
  have e1 : (fun x : ℝ => 1 - (1 - rj x)) = rj := by funext x; ring
  have e2 : (fun x : ℝ => 1 - (1 - rk x)) = rk := by funext x; ring
  simp only [e1, e2]
  split_ifs
  · ring
  · rfl

/-- **the self classes plus the cross term pay twice** (blue-first self classes) -/
theorem self_ex_blue (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (hj : Col rj) (hk : Col rk) (hc1 : 1 ≤ c)
    (ha : 1 ≤ a) (hΛ8 : 8 ≤ Λ) (hκ8 : 4 * a ≤ Λ ^ 2) {B e σ : ℝ} (hB : 0 < B) (hBa : B ≤ Λ / 2)
    (he1₀ : Q (rd a μ0 q0) B ≤ e)
    (he2₀ : B - (Q (rd a μ0 q0) (2 * B) - Q (rd a μ0 q0) B) ≤ e)
    (he1₁ : Q (rd a μ1 q1) B ≤ e)
    (he2₁ : B - (Q (rd a μ1 q1) (2 * B) - Q (rd a μ1 q1) B) ≤ e)
    (he : 40 * e ≤ B) (hσ : (B - 4 * e) / Λ ≤ σ) (hσ1 : σ ≤ 1) :
    2 * (B - 5 * e) ^ 2 / (2 * Λ ^ 2 + 2 * a) - (Q rj σ + Q rk σ) * ((B - 4 * e) / Λ)
      ≤ AxayCK.JK a Λ μ0 q0 μ1 q1 ρ + c / 4 * ∫ ω in (0:ℝ)..Λ, exE Λ c μ0 μ1 rj rk ω := by
  have ha0 : a ≠ 0 := by linarith
  have hsw : ∀ (μ q : ℝ → ℝ), rd a (fun y => 1 - μ y) (fun y => 1 - q y)
      = fun x => 1 - rd a μ q x := fun μ q => funext (rd_swap μ q ha0)
  have hQc : ∀ {r : ℝ → ℝ}, Col r → ∀ x, Q (fun y => 1 - r y) x = x - Q r x := by
    intro r hr x
    unfold Q
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 x)]
    simp
  have hr0 := Col.rd ha hμ0 hq0
  have hr1 := Col.rd ha hμ1 hq1
  have h := self_ex_red (ρ := fun y => 1 - ρ y) (Λ := Λ) (c := c) hμ0.compl hq0.compl hμ1.compl
    hq1.compl hρ.compl hj.compl hk.compl hc1 ha hΛ8 hκ8 hB hBa
    (e := e) (σ := σ)
    (by rw [hsw, hQc hr0]; linarith)
    (by rw [hsw, hQc hr0, hQc hr0]; linarith)
    (by rw [hsw, hQc hr1]; linarith)
    (by rw [hsw, hQc hr1, hQc hr1]; linarith)
    he hσ hσ1
  rw [AxayCK.J2_swapK ha0] at h
  simp only [exE_swap] at h
  rw [hQc hj, hQc hk] at h
  have e : (σ - (σ - Q rj σ)) + (σ - (σ - Q rk σ)) = Q rj σ + Q rk σ := by ring
  rw [e] at h
  exact h

end AxayCO
