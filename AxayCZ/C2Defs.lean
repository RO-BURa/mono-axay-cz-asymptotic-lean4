/-
  AxayCZ.C2Defs — the continuum model for a x + a y = 2 z (a odd), two parity classes.

  Class j ∈ {0, 1}: μⱼ = colour of the multiples of a, qⱼ = mean colour of the rest,
  rⱼ = μⱼ/a + (1 − 1/a) qⱼ (`Asym.rd`).  Pairs live inside one class:
    RR2 = (RR r₀ + RR r₁)/2,  BB2 = (BB r₀ + BB r₁)/2.
  Coupled sums ω ≤ 1 are coloured by the class mean μ̄ at a ω / 2, free sums ω > 1 by ρ.
    J2 = ∫₀^{a/2} cost2.
-/
import Asym.LemmaS3

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {f g μ0 q0 μ1 q1 ρ χ r0 r1 : ℝ → ℝ} {a ω : ℝ}

/-- mean of two densities -/
def avg (f g : ℝ → ℝ) (x : ℝ) : ℝ := (f x + g x) / 2

lemma Col.avg (hf : Col f) (hg : Col g) : Col (avg f g) :=
  ⟨(hf.meas.add hg.meas).div_const 2,
    fun x => by unfold AxayC2.avg; have := hf.nonneg x; have := hg.nonneg x; linarith,
    fun x => by unfold AxayC2.avg; have := hf.le_one x; have := hg.le_one x; linarith⟩

lemma Q_avg (hf : Col f) (hg : Col g) (ω : ℝ) : Q (avg f g) ω = (Q f ω + Q g ω) / 2 := by
  unfold Q avg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (ii_col hf 0 ω) (ii_col hg 0 ω)]

def RR2 (r0 r1 : ℝ → ℝ) (ω : ℝ) : ℝ := (RR r0 ω + RR r1 ω) / 2
def BB2 (r0 r1 : ℝ → ℝ) (ω : ℝ) : ℝ := (BB r0 ω + BB r1 ω) / 2

/-- cost density of the sum `ω` (χ = colour of the coupled sums, read at `aω/2`) -/
def cost2 (a : ℝ) (χ ρ r0 r1 : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then χ (a / 2 * ω) * RR2 r0 r1 ω + (1 - χ (a / 2 * ω)) * BB2 r0 r1 ω
  else ρ ω * RR2 r0 r1 ω + (1 - ρ ω) * BB2 r0 r1 ω

/-- the normalised number of monochromatic solutions -/
def J2 (a : ℝ) (μ0 q0 μ1 q1 ρ : ℝ → ℝ) : ℝ :=
  ∫ ω in (0:ℝ)..(a / 2), cost2 a (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω

/-! ## Elementary facts -/

lemma measurable_RR2 (h0 : Col r0) (h1 : Col r1) : Measurable (RR2 r0 r1) :=
  ((measurable_RR h0).add (measurable_RR h1)).div_const 2

lemma measurable_BB2 (h0 : Col r0) (h1 : Col r1) : Measurable (BB2 r0 r1) :=
  ((measurable_BB h0).add (measurable_BB h1)).div_const 2

lemma RR2_nonneg (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) : 0 ≤ RR2 r0 r1 ω := by
  unfold RR2; have := RR_nonneg h0 hω; have := RR_nonneg h1 hω; linarith

lemma BB2_nonneg (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) : 0 ≤ BB2 r0 r1 ω := by
  unfold BB2; have := BB_nonneg h0 hω; have := BB_nonneg h1 hω; linarith

lemma RR2_le (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) : RR2 r0 r1 ω ≤ ω := by
  unfold RR2; have := RR_le h0 hω; have := RR_le h1 hω; linarith

lemma BB2_le (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) : BB2 r0 r1 ω ≤ ω := by
  unfold BB2; have := BB_le h0 hω; have := BB_le h1 hω; linarith

/-- **(I1)** for the mean: `RR2 − BB2 = 2 Q̄ − ω` -/
theorem RR2_sub_BB2 (h0 : Col r0) (h1 : Col r1) (ω : ℝ) :
    RR2 r0 r1 ω - BB2 r0 r1 ω = 2 * Q (avg r0 r1) ω - ω := by
  unfold RR2 BB2
  rw [Q_avg h0 h1]
  have := RR_sub_BB h0 ω; have := RR_sub_BB h1 ω
  linarith

lemma RR2_ge (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) :
    2 * Q (avg r0 r1) ω - ω ≤ RR2 r0 r1 ω := by
  have := RR2_sub_BB2 h0 h1 ω; have := BB2_nonneg h0 h1 hω; linarith

lemma BB2_ge (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) :
    ω - 2 * Q (avg r0 r1) ω ≤ BB2 r0 r1 ω := by
  have := RR2_sub_BB2 h0 h1 ω; have := RR2_nonneg h0 h1 hω; linarith

lemma measurable_cost2 (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) :
    Measurable (cost2 a χ ρ r0 r1) := by
  unfold cost2
  have hχa : Measurable (fun ω => χ (a / 2 * ω)) := hχ.meas.comp (measurable_const_mul _)
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact (hχa.mul (measurable_RR2 h0 h1)).add
      ((measurable_const.sub hχa).mul (measurable_BB2 h0 h1))
  · exact (hρ.meas.mul (measurable_RR2 h0 h1)).add
      ((measurable_const.sub hρ.meas).mul (measurable_BB2 h0 h1))

lemma cost2_ge_min (hχ : Col χ) (hρ : Col ρ) (ω : ℝ) :
    min (RR2 r0 r1 ω) (BB2 r0 r1 ω) ≤ cost2 a χ ρ r0 r1 ω := by
  unfold cost2
  split_ifs
  · exact mix_ge_min (hχ.nonneg _) (hχ.le_one _)
  · exact mix_ge_min (hρ.nonneg _) (hρ.le_one _)

lemma cost2_nonneg (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) :
    0 ≤ cost2 a χ ρ r0 r1 ω :=
  le_trans (le_min (RR2_nonneg h0 h1 hω) (BB2_nonneg h0 h1 hω)) (cost2_ge_min hχ hρ ω)

lemma cost2_le (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) :
    cost2 a χ ρ r0 r1 ω ≤ ω := by
  have hm : max (RR2 r0 r1 ω) (BB2 r0 r1 ω) ≤ ω := max_le (RR2_le h0 h1 hω) (BB2_le h0 h1 hω)
  refine le_trans ?_ hm
  unfold cost2
  split_ifs
  · exact mix_le_max (hχ.nonneg _) (hχ.le_one _)
  · exact mix_le_max (hρ.nonneg _) (hρ.le_one _)

lemma ii_cost2 (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : IntervalIntegrable (cost2 a χ ρ r0 r1) volume u v :=
  ii_of_bound_on (measurable_cost2 hχ hρ h0 h1) huv (fun x hx => by
    rw [abs_of_nonneg (cost2_nonneg hχ hρ h0 h1 (le_trans hu hx.1))]
    exact le_trans (cost2_le hχ hρ h0 h1 (le_trans hu hx.1)) hx.2)

lemma int_cost2_nonneg (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) : 0 ≤ ∫ ω in u..v, cost2 a χ ρ r0 r1 ω :=
  intervalIntegral.integral_nonneg huv (fun _ hω => cost2_nonneg hχ hρ h0 h1 (hu.trans hω.1))

/-! ## Lower bounds for J2 from windows -/

section windows

variable (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ) (ha : 1 ≤ a)
include hμ0 hq0 hμ1 hq1 hρ ha

/-- `J2 ≥ ∫ᵤᵛ g` whenever `g ≤ cost2` on `[u,v] ⊆ [0,a/2]` -/
theorem J2_ge {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hva : v ≤ a / 2) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume u v)
    (hc : ∀ ω ∈ Icc u v, g ω ≤ cost2 a (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω) :
    ∫ ω in u..v, g ω ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have h0 := Col.rd ha hμ0 hq0
  have h1 := Col.rd ha hμ1 hq1
  have hχ := Col.avg hμ0 hμ1
  unfold J2
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_cost2 hχ hρ h0 h1 le_rfl hu)
      (ii_cost2 hχ hρ h0 h1 hu (huv.trans hva)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii_cost2 hχ hρ h0 h1 hu huv)
      (ii_cost2 hχ hρ h0 h1 (hu.trans huv) hva)]
  have e1 := int_cost2_nonneg (a := a) hχ hρ h0 h1 le_rfl hu
  have e3 := int_cost2_nonneg (a := a) hχ hρ h0 h1 (hu.trans huv) hva
  have e2 := intervalIntegral.integral_mono_on huv hg (ii_cost2 hχ hρ h0 h1 hu huv) hc
  linarith

/-- two disjoint windows -/
theorem J2_ge_two {u₁ v₁ u₂ v₂ : ℝ} (h0' : 0 ≤ u₁) (h1' : u₁ ≤ v₁) (h2' : v₁ ≤ u₂)
    (h3' : u₂ ≤ v₂) (h4' : v₂ ≤ a / 2)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IntervalIntegrable g₁ volume u₁ v₁)
    (hg₂ : IntervalIntegrable g₂ volume u₂ v₂)
    (hc₁ : ∀ ω ∈ Icc u₁ v₁, g₁ ω ≤ cost2 a (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω)
    (hc₂ : ∀ ω ∈ Icc u₂ v₂, g₂ ω ≤ cost2 a (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω) :
    (∫ ω in u₁..v₁, g₁ ω) + (∫ ω in u₂..v₂, g₂ ω) ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have h0 := Col.rd ha hμ0 hq0
  have h1 := Col.rd ha hμ1 hq1
  have hχ := Col.avg hμ0 hμ1
  have hv₁ : 0 ≤ v₁ := h0'.trans h1'
  unfold J2
  have hi := fun u v (hu : 0 ≤ u) (huv : u ≤ v) => ii_cost2 (a := a) hχ hρ h0 h1 hu huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 v₁ le_rfl hv₁)
      (hi v₁ (a / 2) hv₁ (h2'.trans (h3'.trans h4'))),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 u₁ le_rfl h0') (hi u₁ v₁ h0' h1'),
    ← intervalIntegral.integral_add_adjacent_intervals (hi v₁ v₂ hv₁ (h2'.trans h3'))
      (hi v₂ (a / 2) (hv₁.trans (h2'.trans h3')) h4'),
    ← intervalIntegral.integral_add_adjacent_intervals (hi v₁ u₂ hv₁ h2')
      (hi u₂ v₂ (hv₁.trans h2') h3')]
  have := int_cost2_nonneg (a := a) hχ hρ h0 h1 le_rfl h0'
  have := int_cost2_nonneg (a := a) hχ hρ h0 h1 hv₁ h2'
  have := int_cost2_nonneg (a := a) hχ hρ h0 h1 (hv₁.trans (h2'.trans h3')) h4'
  have := intervalIntegral.integral_mono_on h1' hg₁ (hi u₁ v₁ h0' h1') hc₁
  have := intervalIntegral.integral_mono_on h3' hg₂ (hi u₂ v₂ (hv₁.trans h2') h3') hc₂
  linarith

lemma J2_nonneg : 0 ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha2 : 0 ≤ a / 2 := by linarith
  have := J2_ge hμ0 hq0 hμ1 hq1 hρ ha le_rfl le_rfl ha2 (g := fun _ => 0)
    intervalIntegrable_const (fun ω hω => by
      exact cost2_nonneg (Col.avg hμ0 hμ1) hρ (Col.rd ha hμ0 hq0) (Col.rd ha hμ1 hq1) hω.1)
  simpa using this

end windows

end AxayC2
