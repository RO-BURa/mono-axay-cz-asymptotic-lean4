/-
  AxayCZ.ThetaBlueU — the outer pairs of the self classes below `2Lγ`.
  Prepared with an AI Assistant.

  `H5θL` used the outer red pairs `Ext = ∫_{L/2}^{L} min(RRe2, BBe2)` only on `[2Lγ, L]`, where
  `RRe2 ≤ BBe2` is assumed.  If `RRe2 ≤ BBe2` holds on `[Lu, L]` for some `u ∈ [1/2, 2γ]`
  (on the fixed families it holds on all of `[L/2, L]`), `ExtSplit.ext2_split` also charges the
  self colour on `[Lu, 2Lγ]`:
    `extU a L u γ μ₀ μ₁ r₀ r₁ = (2/a)∫_{Lu}^{2Lγ} (μ₀(p)Q(r₀)(L − p) + μ₁(p)Q(r₁)(L − p))/2 dp ≥ 0`.
  `H5θU` is `H5θL` with `extU` added on the left.
-/
import AxayCZ.ThetaBlueLin
import AxayCZ.ExtSplit

open MeasureTheory Set

noncomputable section

namespace AxayC2

open Asym

/-- the outer-pair charge of the self colour on `[Lu, 2Lγ]` -/
def extU (a L u γ : ℝ) (μ0 μ1 r0 r1 : ℝ → ℝ) : ℝ :=
  (2 / a) * ∫ p in (L * u)..(2 * L * γ), (μ0 p * Q r0 (L - p) + μ1 p * Q r1 (L - p)) / 2

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 1000000 in
/-- `H5θL` with the outer pairs started at `Lu ≤ 2Lγ` (`RRe2 ≤ BBe2` on `[Lu, L]`): the extra
  outer-pair charge `extU` of the self colour on `[Lu, 2Lγ]` -/
theorem H5θU (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 1 ≤ a)
    {L c θ : ℝ} (hL4 : 4 ≤ L) (hθ0 : 0 < θ)
    (hc1 : 2 / 5 ≤ c) (hc2 : c < 1 / 2) {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * c)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hext : ∀ ω ∈ Icc (L * u) (2 * (L / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω) :
    extU a L u c μ0 μ1 (rd a μ0 q0) (rd a μ1 q1) + blueLin L θ (2 * L ^ 2 / a) c (avg μ0 μ1)
      - θ * (2 * (1 - 2 * c) * ((1 / a) * (∫ s in (2 * c)..1, avg μ0 μ1 s)
          + (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s)))
      - 2 * L / a * (1 - 2 * c) * (L * (1 - 2 * c)
          - Q (rd a (avg μ0 μ1) (avg q0 q1)) (L * (1 - 2 * c)))
      ≤ θ * (∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + ∫ ω in (L / 2)..(2 * (L / 2)),
            min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω)
              (BBe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω) := by
  have ha1 : 1 ≤ a := ha
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have h0 : Col (rd a μ0 q0) := Col.rd ha1 hμ0 hq0
  have h1 : Col (rd a μ1 q1) := Col.rd ha1 hμ1 hq1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  set μ := avg μ0 μ1 with hμd
  set q := avg q0 q1 with hqd
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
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
  set L1 := L * u with hL1d
  have hYL1 : Y ≤ L1 := by rw [hYd, hL1d]; nlinarith
  have hL1L' : L1 ≤ L' := by rw [hL1d, hL']; nlinarith
  have hL12' : L1 ≤ 2 * Y := le_trans hL1L' hL2'
  have hExt1 : ∫ ω in L1..(2 * Y), RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω
      ≤ ∫ ω in Y..(2 * Y), min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) := by
    have hi := ii_min_RRe2 h0 h1 hY0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le hYL1, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hL12'))
      (hi.mono_set (by rw [uIcc_of_le hL12', uIcc_of_le (by linarith)]; exact Icc_subset_Icc hYL1 le_rfl))]
    have hnn : 0 ≤ ∫ ω in Y..L1, min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) := by
      apply intervalIntegral.integral_nonneg hYL1
      intro ω hω
      show 0 ≤ min ((RRe (rd a μ0 q0) Y ω + RRe (rd a μ1 q1) Y ω) / 2)
        ((RRe (fun x => 1 - rd a μ0 q0 x) Y ω + RRe (fun x => 1 - rd a μ1 q1 x) Y ω) / 2)
      have := RRe_nonneg h0 hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h1 hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h0.compl hY0 hω.1 (by linarith [hω.2])
      have := RRe_nonneg h1.compl hY0 hω.1 (by linarith [hω.2])
      exact le_min (by linarith) (by linarith)
    have heq : ∫ ω in L1..(2 * Y), min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω)
        = ∫ ω in L1..(2 * Y), RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω := by
      apply intervalIntegral.integral_congr
      intro ω hω
      rw [uIcc_of_le hL12'] at hω
      exact min_eq_left (hext ω ⟨hω.1, hω.2⟩)
    rw [heq]; linarith
  have hExt2 := ext2_split hμ0 hq0 hμ1 hq1 ha1 hY0 hYL1 hL1L' hL2'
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
  have hExt3 : extU a L u c μ0 μ1 (rd a μ0 q0) (rd a μ1 q1)
        + 2 * L / a * (∫ ω in (2 * c)..1, μ (L * ω) * (L - L * ω))
        - 2 * L / a * (1 - 2 * c) * β₂
      ≤ ∫ ω in Y..L, min (RRe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) Y ω) := by
    rw [hcv]
    simp only [extU]
    rw [← hL1d, ← hL']
    have e1 : (2 / a) * ∫ p in L'..L, μ p * (L - p)
        = 2 * L / a * ((1 / L) * ∫ p in L'..L, μ p * (L - p)) := by
      field_simp
    have e2 : (2 / a) * (L * (1 - 2 * c)) * (L * (1 - 2 * c) - Q r (L * (1 - 2 * c)))
        = 2 * L / a * (1 - 2 * c) * β₂ := by rw [hβ₂]; ring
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
  set K := 2 * L ^ 2 / a with hKd
  have hK0 : 0 < K := by positivity
  have iB : IntervalIntegrable (fun ω => θ * (1 - μ (L * ω)) * (ω - 2 * c) + K * μ (L * ω) * (1 - ω))
      volume (2 * c) 1 := by
    have i1 : IntervalIntegrable (fun ω => (1 - μ (L * ω)) * (ω - 2 * c)) volume (2 * c) 1 :=
      (iν _ _).mul_continuousOn (by fun_prop : Continuous fun ω : ℝ => ω - 2 * c).continuousOn
    have i2 : IntervalIntegrable (fun ω => μ (L * ω) * (1 - ω)) volume (2 * c) 1 :=
      (iμ _ _).mul_continuousOn (by fun_prop : Continuous fun ω : ℝ => 1 - ω).continuousOn
    have := (i1.const_mul θ).add (i2.const_mul K)
    convert this using 1
    funext ω; ring
  have iZ' : IntervalIntegrable (fun ω => 2 * L / a * (μ (L * ω) * (L - L * ω))) volume (2 * c) 1 :=
    iZ.const_mul _
  have iX' : IntervalIntegrable (fun ω => θ * ((1 - μ (L * ω)) * ((ω - 2 * c) - E))) volume (2 * c) 1 :=
    iX.const_mul _
  have hmix : ∫ ω in (2 * c)..1, ((θ * (1 - μ (L * ω)) * (ω - 2 * c) + K * μ (L * ω) * (1 - ω)) - θ * E)
      ≤ (∫ ω in (2 * c)..1, θ * ((1 - μ (L * ω)) * ((ω - 2 * c) - E)))
        + ∫ ω in (2 * c)..1, 2 * L / a * (μ (L * ω) * (L - L * ω)) := by
    rw [← intervalIntegral.integral_add iX' iZ']
    apply intervalIntegral.integral_mono_on h2c1 (iB.sub intervalIntegrable_const) (iX'.add iZ')
    intro ω _
    have hm0 := hμ.nonneg (L * ω)
    have hm1 := hμ.le_one (L * ω)
    have hKZ : K * (1 - ω) = 2 * L / a * (L - L * ω) := by rw [hKd]; field_simp
    have hθE : 0 ≤ θ * E := mul_nonneg hθ0.le hE0
    have : θ * E * μ (L * ω) ≥ 0 := mul_nonneg hθE hm0
    have e2 : K * μ (L * ω) * (1 - ω) = 2 * L / a * (μ (L * ω) * (L - L * ω)) := by
      rw [show K * μ (L * ω) * (1 - ω) = μ (L * ω) * (K * (1 - ω)) by ring, hKZ]; ring
    nlinarith
  have hval : ∫ ω in (2 * c)..1, ((θ * (1 - μ (L * ω)) * (ω - 2 * c) + K * μ (L * ω) * (1 - ω)) - θ * E)
      = blueLin L θ K c μ - θ * E * (1 - 2 * c) := by
    rw [intervalIntegral.integral_sub iB intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
    unfold blueLin; ring
  have hEexp : θ * E * (1 - 2 * c) = θ * (2 * (1 - 2 * c) * (M2 + g)) := by rw [hE]; ring
  have hW' := mul_le_mul_of_nonneg_left hW hθ0.le
  have hiθ : ∫ ω in (2 * c)..1, θ * ((1 - μ (L * ω)) * ((ω - 2 * c) - E))
      = θ * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * ((ω - 2 * c) - E) :=
    intervalIntegral.integral_const_mul _ _
  have hiZ : ∫ ω in (2 * c)..1, 2 * L / a * (μ (L * ω) * (L - L * ω))
      = 2 * L / a * ∫ ω in (2 * c)..1, μ (L * ω) * (L - L * ω) :=
    intervalIntegral.integral_const_mul _ _
  rw [h2Y]
  linarith

end AxayC2
