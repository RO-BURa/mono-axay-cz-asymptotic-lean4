/-
  AxayCZ.EndMass — the "red mass versus blue sums" lemma for the cleaning argument of lower_bound_c_ge3 §35.

  On [p, e] let r, ρ take values in [0, 1] and G(ω) = ∫ₚ^ω r (the red mass of a class up to ω).
  If the red sums cost at most C, in the form ∫ₚ^e ρ·G ≤ C, then
      ∫ₚ^e ρ ≤ (e − p − G(e)) + √(2C)                                  (`end_mass`),
  i.e. the red mass G(e) is paid by the blue sums ∫(1 − ρ) up to √(2C).
  `head_bound` is the inner bathtub: mass d of a density in [0, 1] on [s, e] against the weight ω − s
  costs at least d²/2.
  Prepared with an AI Assistant.
-/
import AxayCZ.Bathtub27b

open MeasureTheory Set intervalIntegral

noncomputable section

namespace AxayBath

lemma head_bound {ν : ℝ → ℝ} {s e : ℝ} (hse : s ≤ e)
    (hν0 : ∀ x ∈ Icc s e, 0 ≤ ν x) (hν1 : ∀ x ∈ Icc s e, ν x ≤ 1)
    (hνi : IntervalIntegrable ν volume s e) :
    (∫ x in s..e, ν x) ^ 2 / 2 ≤ ∫ x in s..e, (x - s) * ν x := by
  set d := ∫ x in s..e, ν x with hd
  have hd0 : 0 ≤ d := intervalIntegral.integral_nonneg hse hν0
  have hde : d ≤ e - s := by
    have := intervalIntegral.integral_mono_on hse hνi (intervalIntegrable_const (c := (1:ℝ))) hν1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this
  have hK : s + d ≤ e := by linarith
  have sA : uIcc s (s + d) ⊆ uIcc s e := by
    rw [uIcc_of_le (by linarith), uIcc_of_le hse]; exact Icc_subset_Icc le_rfl hK
  have sB : uIcc (s + d) e ⊆ uIcc s e := by
    rw [uIcc_of_le hK, uIcc_of_le hse]; exact Icc_subset_Icc (by linarith) le_rfl
  have cont : Continuous (fun x : ℝ => x - s) := by continuity
  have hwi : IntervalIntegrable (fun x => (x - s) * ν x) volume s e :=
    hνi.continuousOn_mul cont.continuousOn
  have νA := hνi.mono_set sA
  have νB := hνi.mono_set sB
  have wA := hwi.mono_set sA
  have wB := hwi.mono_set sB
  have lin : IntervalIntegrable (fun x : ℝ => d * ν x + (x - s - d)) volume s (s + d) :=
    (νA.const_mul _).add (by apply Continuous.intervalIntegrable; continuity)
  have iA : ∫ x in s..(s + d), (d * ν x + (x - s - d)) ≤ ∫ x in s..(s + d), (x - s) * ν x := by
    apply intervalIntegral.integral_mono_on (by linarith) lin wA
    intro x hx
    have h1 := hν1 x ⟨hx.1, hx.2.trans hK⟩
    have : x - s - d ≤ 0 := by linarith [hx.2]
    nlinarith
  have iB : ∫ x in (s + d)..e, d * ν x ≤ ∫ x in (s + d)..e, (x - s) * ν x := by
    apply intervalIntegral.integral_mono_on hK (νB.const_mul _) wB
    intro x hx
    have := hν0 x ⟨by linarith [hx.1], hx.2⟩
    have : d ≤ x - s := by linarith [hx.1]
    nlinarith
  have e1 : ∫ x in s..(s + d), (d * ν x + (x - s - d))
      = d * (∫ x in s..(s + d), ν x) + (∫ x in s..(s + d), (x - s - d)) := by
    rw [intervalIntegral.integral_add (νA.const_mul _)
      (by apply Continuous.intervalIntegrable; continuity), intervalIntegral.integral_const_mul]
  have e2 : ∫ x in s..(s + d), (x - s - d) = -(d ^ 2 / 2) := by
    have : (fun x : ℝ => x - s - d) = fun x => x - (s + d) := by ext x; ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e1, e2] at iA
  rw [intervalIntegral.integral_const_mul] at iB
  have eW := intervalIntegral.integral_add_adjacent_intervals wA wB
  have eν := intervalIntegral.integral_add_adjacent_intervals νA νB
  nlinarith

theorem end_mass {r ρ : ℝ → ℝ} {p e C : ℝ} (hpe : p ≤ e)
    (hr0 : ∀ x ∈ Icc p e, 0 ≤ r x) (hr1 : ∀ x ∈ Icc p e, r x ≤ 1)
    (hρ0 : ∀ x ∈ Icc p e, 0 ≤ ρ x) (hρ1 : ∀ x ∈ Icc p e, ρ x ≤ 1)
    (hri : IntervalIntegrable r volume p e) (hρi : IntervalIntegrable ρ volume p e)
    (hC : ∫ ω in p..e, ρ ω * (∫ x in p..ω, r x) ≤ C) :
    ∫ ω in p..e, ρ ω ≤ (e - p - ∫ x in p..e, r x) + Real.sqrt (2 * C) := by
  set g := ∫ x in p..e, r x with hg
  have hg0 : 0 ≤ g := intervalIntegral.integral_nonneg hpe hr0
  have hge : g ≤ e - p := by
    have := intervalIntegral.integral_mono_on hpe hri (intervalIntegrable_const (c := (1:ℝ))) hr1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this
  set s := e - g with hs
  have hps : p ≤ s := by linarith
  have hse : s ≤ e := by linarith
  have sub : ∀ {u v : ℝ}, p ≤ u → u ≤ v → v ≤ e → IntervalIntegrable r volume u v := by
    intro u v hu huv hv
    exact hri.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hpe]; exact Icc_subset_Icc hu hv)
  -- G is continuous on [p, e]
  have hGc : ContinuousOn (fun ω => ∫ x in p..ω, r x) (uIcc p e) :=
    (intervalIntegral.continuousOn_primitive_interval (μ := volume) ((intervalIntegrable_iff_integrableOn_Icc_of_le hpe).mp hri |>.mono_set (by rw [uIcc_of_le hpe])))
  have hPi : IntervalIntegrable (fun ω => ρ ω * (∫ x in p..ω, r x)) volume p e :=
    hρi.mul_continuousOn hGc
  have sA : uIcc p s ⊆ uIcc p e := by
    rw [uIcc_of_le hps, uIcc_of_le hpe]; exact Icc_subset_Icc le_rfl hse
  have sB : uIcc s e ⊆ uIcc p e := by
    rw [uIcc_of_le hse, uIcc_of_le hpe]; exact Icc_subset_Icc hps le_rfl
  have PA := hPi.mono_set sA
  have PB := hPi.mono_set sB
  have ρA := hρi.mono_set sA
  have ρB := hρi.mono_set sB
  -- the cost of the red sums dominates (ω − s)·ρ on [s, e] and is nonnegative on [p, s]
  have cA : 0 ≤ ∫ ω in p..s, ρ ω * (∫ x in p..ω, r x) := by
    apply intervalIntegral.integral_nonneg hps
    intro ω hω
    have h1 := hρ0 ω ⟨hω.1, hω.2.trans hse⟩
    have h2 : 0 ≤ ∫ x in p..ω, r x :=
      intervalIntegral.integral_nonneg hω.1 (fun x hx => hr0 x ⟨hx.1, hx.2.trans (hω.2.trans hse)⟩)
    exact mul_nonneg h1 h2
  have cont : Continuous (fun x : ℝ => x - s) := by continuity
  have wB : IntervalIntegrable (fun ω => (ω - s) * ρ ω) volume s e :=
    ρB.continuousOn_mul cont.continuousOn
  have cB : ∫ ω in s..e, (ω - s) * ρ ω ≤ ∫ ω in s..e, ρ ω * (∫ x in p..ω, r x) := by
    apply intervalIntegral.integral_mono_on hse wB PB
    intro ω hω
    have hpω : p ≤ ω := hps.trans hω.1
    have e3 := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hpω hω.2)
      (sub hpω hω.2 le_rfl)
    have h4 : ∫ x in ω..e, r x ≤ e - ω := by
      have := intervalIntegral.integral_mono_on hω.2 (sub hpω hω.2 le_rfl)
        (intervalIntegrable_const (c := (1:ℝ))) (fun x hx => hr1 x ⟨hpω.trans hx.1, hx.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      exact this
    have hG : ω - s ≤ ∫ x in p..ω, r x := by rw [hs]; linarith
    have h1 := hρ0 ω ⟨hpω, hω.2⟩
    nlinarith
  have hb := head_bound hse (fun x hx => hρ0 x ⟨hps.trans hx.1, hx.2⟩)
    (fun x hx => hρ1 x ⟨hps.trans hx.1, hx.2⟩) ρB
  have eP := intervalIntegral.integral_add_adjacent_intervals PA PB
  set d := ∫ ω in s..e, ρ ω with hd
  have hd0 : 0 ≤ d := intervalIntegral.integral_nonneg hse (fun x hx => hρ0 x ⟨hps.trans hx.1, hx.2⟩)
  have hdC : d ^ 2 ≤ 2 * C := by linarith
  have hdsq : d ≤ Real.sqrt (2 * C) := by
    rw [show d = Real.sqrt (d ^ 2) by rw [Real.sqrt_sq hd0]]
    exact Real.sqrt_le_sqrt hdC
  have hA : ∫ ω in p..s, ρ ω ≤ s - p := by
    have := intervalIntegral.integral_mono_on hps ρA (intervalIntegrable_const (c := (1:ℝ)))
      (fun x hx => hρ1 x ⟨hx.1, hx.2.trans hse⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this
  have eρ := intervalIntegral.integral_add_adjacent_intervals ρA ρB
  rw [← eρ]
  rw [hs] at hA
  linarith

end AxayBath
