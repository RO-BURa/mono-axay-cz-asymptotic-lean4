/-
  AxayCZ.CKDefs — the two-class continuum model with a general coupling scale Λ
  (for a x + a y = 2 z, Λ = a/2; for a x + a y = c z restricted to self-paired classes, Λ = a/c).
    costK Λ χ ρ r0 r1 ω = χ(Λω)·RR2 + (1−χ(Λω))·BB2 for ω ≤ 1, ρ-mixture for ω > 1,
    JK a Λ = ∫₀^Λ costK with rⱼ = rd a μⱼ qⱼ.
-/
import AxayCZ.C2Main

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {f g μ0 q0 μ1 q1 ρ χ r0 r1 : ℝ → ℝ} {a Λ ω : ℝ}

def costK (Λ : ℝ) (χ ρ r0 r1 : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then χ (Λ * ω) * RR2 r0 r1 ω + (1 - χ (Λ * ω)) * BB2 r0 r1 ω
  else ρ ω * RR2 r0 r1 ω + (1 - ρ ω) * BB2 r0 r1 ω

def JK (a Λ : ℝ) (μ0 q0 μ1 q1 ρ : ℝ → ℝ) : ℝ :=
  ∫ ω in (0:ℝ)..Λ, costK Λ (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω

lemma measurable_cost2K (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) :
    Measurable (costK Λ χ ρ r0 r1) := by
  unfold costK
  have hχa : Measurable (fun ω => χ (Λ * ω)) := hχ.meas.comp (measurable_const_mul _)
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact (hχa.mul (measurable_RR2 h0 h1)).add
      ((measurable_const.sub hχa).mul (measurable_BB2 h0 h1))
  · exact (hρ.meas.mul (measurable_RR2 h0 h1)).add
      ((measurable_const.sub hρ.meas).mul (measurable_BB2 h0 h1))

lemma cost2_ge_minK (hχ : Col χ) (hρ : Col ρ) (ω : ℝ) :
    min (RR2 r0 r1 ω) (BB2 r0 r1 ω) ≤ costK Λ χ ρ r0 r1 ω := by
  unfold costK
  split_ifs
  · exact mix_ge_min (hχ.nonneg _) (hχ.le_one _)
  · exact mix_ge_min (hρ.nonneg _) (hρ.le_one _)

lemma cost2_nonnegK (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) :
    0 ≤ costK Λ χ ρ r0 r1 ω :=
  le_trans (le_min (RR2_nonneg h0 h1 hω) (BB2_nonneg h0 h1 hω)) (cost2_ge_minK hχ hρ ω)

lemma cost2_leK (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) (hω : 0 ≤ ω) :
    costK Λ χ ρ r0 r1 ω ≤ ω := by
  have hm : max (RR2 r0 r1 ω) (BB2 r0 r1 ω) ≤ ω := max_le (RR2_le h0 h1 hω) (BB2_le h0 h1 hω)
  refine le_trans ?_ hm
  unfold costK
  split_ifs
  · exact mix_le_max (hχ.nonneg _) (hχ.le_one _)
  · exact mix_le_max (hρ.nonneg _) (hρ.le_one _)

lemma ii_cost2K (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : IntervalIntegrable (costK Λ χ ρ r0 r1) volume u v :=
  ii_of_bound_on (measurable_cost2K hχ hρ h0 h1) huv (fun x hx => by
    rw [abs_of_nonneg (cost2_nonnegK hχ hρ h0 h1 (le_trans hu hx.1))]
    exact le_trans (cost2_leK hχ hρ h0 h1 (le_trans hu hx.1)) hx.2)

lemma int_cost2_nonnegK (hχ : Col χ) (hρ : Col ρ) (h0 : Col r0) (h1 : Col r1) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) : 0 ≤ ∫ ω in u..v, costK Λ χ ρ r0 r1 ω :=
  intervalIntegral.integral_nonneg huv (fun _ hω => cost2_nonnegK hχ hρ h0 h1 (hu.trans hω.1))

/-! ## Lower bounds for JK from windows -/

section windows

variable (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ) (ha : 1 ≤ a)
include hμ0 hq0 hμ1 hq1 hρ ha

/-- `JK ≥ ∫ᵤᵛ g` whenever `g ≤ costK` on `[u,v] ⊆ [0,a/2]` -/
theorem J2_geK {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hva : v ≤ Λ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume u v)
    (hc : ∀ ω ∈ Icc u v, g ω ≤ costK Λ (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω) :
    ∫ ω in u..v, g ω ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  have h0 := Col.rd ha hμ0 hq0
  have h1 := Col.rd ha hμ1 hq1
  have hχ := Col.avg hμ0 hμ1
  unfold JK
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_cost2K hχ hρ h0 h1 le_rfl hu)
      (ii_cost2K hχ hρ h0 h1 hu (huv.trans hva)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii_cost2K hχ hρ h0 h1 hu huv)
      (ii_cost2K hχ hρ h0 h1 (hu.trans huv) hva)]
  have e1 := int_cost2_nonnegK (Λ := Λ) hχ hρ h0 h1 le_rfl hu
  have e3 := int_cost2_nonnegK (Λ := Λ) hχ hρ h0 h1 (hu.trans huv) hva
  have e2 := intervalIntegral.integral_mono_on huv hg (ii_cost2K hχ hρ h0 h1 hu huv) hc
  linarith

/-- two disjoint windows -/
theorem J2_ge_twoK {u₁ v₁ u₂ v₂ : ℝ} (h0' : 0 ≤ u₁) (h1' : u₁ ≤ v₁) (h2' : v₁ ≤ u₂)
    (h3' : u₂ ≤ v₂) (h4' : v₂ ≤ Λ)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IntervalIntegrable g₁ volume u₁ v₁)
    (hg₂ : IntervalIntegrable g₂ volume u₂ v₂)
    (hc₁ : ∀ ω ∈ Icc u₁ v₁, g₁ ω ≤ costK Λ (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω)
    (hc₂ : ∀ ω ∈ Icc u₂ v₂, g₂ ω ≤ costK Λ (avg μ0 μ1) ρ (rd a μ0 q0) (rd a μ1 q1) ω) :
    (∫ ω in u₁..v₁, g₁ ω) + (∫ ω in u₂..v₂, g₂ ω) ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  have h0 := Col.rd ha hμ0 hq0
  have h1 := Col.rd ha hμ1 hq1
  have hχ := Col.avg hμ0 hμ1
  have hv₁ : 0 ≤ v₁ := h0'.trans h1'
  unfold JK
  have hi := fun u v (hu : 0 ≤ u) (huv : u ≤ v) => ii_cost2K (Λ := Λ) hχ hρ h0 h1 hu huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 v₁ le_rfl hv₁)
      (hi v₁ (Λ) hv₁ (h2'.trans (h3'.trans h4'))),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 u₁ le_rfl h0') (hi u₁ v₁ h0' h1'),
    ← intervalIntegral.integral_add_adjacent_intervals (hi v₁ v₂ hv₁ (h2'.trans h3'))
      (hi v₂ (Λ) (hv₁.trans (h2'.trans h3')) h4'),
    ← intervalIntegral.integral_add_adjacent_intervals (hi v₁ u₂ hv₁ h2')
      (hi u₂ v₂ (hv₁.trans h2') h3')]
  have := int_cost2_nonnegK (Λ := Λ) hχ hρ h0 h1 le_rfl h0'
  have := int_cost2_nonnegK (Λ := Λ) hχ hρ h0 h1 hv₁ h2'
  have := int_cost2_nonnegK (Λ := Λ) hχ hρ h0 h1 (hv₁.trans (h2'.trans h3')) h4'
  have := intervalIntegral.integral_mono_on h1' hg₁ (hi u₁ v₁ h0' h1') hc₁
  have := intervalIntegral.integral_mono_on h3' hg₂ (hi u₂ v₂ (hv₁.trans h2') h3') hc₂
  linarith

lemma J2_nonnegK (hΛ : 0 ≤ Λ) : 0 ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  have ha2 : 0 ≤ Λ := hΛ
  have := J2_geK hμ0 hq0 hμ1 hq1 hρ ha le_rfl le_rfl ha2 (g := fun _ => 0)
    intervalIntegrable_const (fun ω hω => by
      exact cost2_nonnegK (Col.avg hμ0 hμ1) hρ (Col.rd ha hμ0 hq0) (Col.rd ha hμ1 hq1) hω.1)
  simpa using this

end windows

end AxayCK
