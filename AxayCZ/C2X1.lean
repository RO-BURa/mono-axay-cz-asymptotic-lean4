/-
  AxayCZ.C2X1 — the exact lower bound for c = 2, part 1: the tools (B1) and (B2) for two classes.

  With `r̄ = (r₀ + r₁)/2` the mean density and `P̄ = 2Q̄ − ω = RR2 − BB2`:
  (B1) `cost2 = min(RR2, BB2) + χ̄·P̄₊ + (1 − χ̄)·P̄₋` on `ω ≤ 1`, hence
       `J2 ≥ E2_λ + ∫₀^u μ̄(λω) P̄₊ + ∫_v^1 (1 − μ̄(λω)) P̄₋`,  `λ = a/2`;
  (B2) the half-square bound for the mean is `AxayC2.E2_ge_half_ext` (AxayCZ.SOEven):
       `E2_{2Y} ≥ Q̄(Y)² − ∫₀^Y P̄₊ − ∫₀^Y (K − P̄)₊ + ∫_Y^{2Y} min(RRe2, BBe2)`.
  The mean density is itself a density of the c = 1 form: `r̄ = rd a μ̄ q̄` (`avg_rd`).
-/
import AxayCZ.SOEven
import Asym.Bal1

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {μ0 q0 μ1 q1 ρ χ r0 r1 : ℝ → ℝ} {a : ℝ}

/-- the mean of two class densities is the density of the mean data -/
lemma avg_rd (a : ℝ) (μ0 q0 μ1 q1 : ℝ → ℝ) :
    avg (rd a μ0 q0) (rd a μ1 q1) = rd a (avg μ0 μ1) (avg q0 q1) := by
  funext x; unfold avg rd; ring

/-! ## (B1) -/

lemma cost2_split_le1 (h0 : Col r0) (h1 : Col r1) {ω : ℝ} (hω : ω ≤ 1) :
    cost2 a χ ρ r0 r1 ω = min (RR2 r0 r1 ω) (BB2 r0 r1 ω)
      + χ (a / 2 * ω) * max (Pf (avg r0 r1) ω) 0
      + (1 - χ (a / 2 * ω)) * max (-Pf (avg r0 r1) ω) 0 := by
  have hP : Pf (avg r0 r1) ω = RR2 r0 r1 ω - BB2 r0 r1 ω := by
    have h := RR2_sub_BB2 h0 h1 ω; unfold Pf; linarith
  unfold cost2; rw [if_pos hω, hP]
  rcases le_total (RR2 r0 r1 ω) (BB2 r0 r1 ω) with hle | hle
  · rw [min_eq_left hle, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right hle, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma measurable_min2 (h0 : Col r0) (h1 : Col r1) :
    Measurable (fun ω => min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) :=
  (measurable_RR2 h0 h1).min (measurable_BB2 h0 h1)

lemma ii_min2 (h0 : Col r0) (h1 : Col r1) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun ω => min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) volume u v := by
  refine ii_of_bound_on (measurable_min2 h0 h1) huv (C := v) (fun ω hω => ?_)
  have h0' : 0 ≤ min (RR2 r0 r1 ω) (BB2 r0 r1 ω) :=
    le_min (RR2_nonneg h0 h1 (hu.trans hω.1)) (BB2_nonneg h0 h1 (hu.trans hω.1))
  have h1' : min (RR2 r0 r1 ω) (BB2 r0 r1 ω) ≤ ω :=
    (min_le_left _ _).trans (RR2_le h0 h1 (hu.trans hω.1))
  rw [abs_of_nonneg h0']; linarith [hω.2]

/-- **(B1) for two classes** -/
theorem J2_ge_split (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 2 ≤ a) {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    E2 (a / 2) (rd a μ0 q0) (rd a μ1 q1)
      + (∫ ω in (0:ℝ)..u, avg μ0 μ1 (a / 2 * ω) * max (Pf (avg (rd a μ0 q0) (rd a μ1 q1)) ω) 0)
      + (∫ ω in v..1, (1 - avg μ0 μ1 (a / 2 * ω)) * max (-Pf (avg (rd a μ0 q0) (rd a μ1 q1)) ω) 0)
      ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  set r0 := rd a μ0 q0 with hr0d
  set r1 := rd a μ1 q1 with hr1d
  have h0 : Col r0 := Col.rd ha1 hμ0 hq0
  have h1 : Col r1 := Col.rd ha1 hμ1 hq1
  have hr : Col (avg r0 r1) := Col.avg h0 h1
  have hχ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  set χ := avg μ0 μ1 with hχd
  set L := a / 2 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have iic : ∀ x y : ℝ, 0 ≤ x → x ≤ y → IntervalIntegrable (cost2 a χ ρ r0 r1) volume x y :=
    fun x y hx hxy => ii_cost2 hχ hρ h0 h1 hx hxy
  have iim : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) volume x y :=
    fun x y hx hxy => ii_min2 h0 h1 hx hxy
  have hv0 : 0 ≤ v := hu0.trans huv
  have hJ : J2 a μ0 q0 μ1 q1 ρ = (∫ ω in (0:ℝ)..u, cost2 a χ ρ r0 r1 ω)
      + (∫ ω in u..v, cost2 a χ ρ r0 r1 ω)
      + (∫ ω in v..1, cost2 a χ ρ r0 r1 ω) + ∫ ω in (1:ℝ)..L, cost2 a χ ρ r0 r1 ω := by
    unfold J2
    rw [← hL, ← intervalIntegral.integral_add_adjacent_intervals (iic 0 u le_rfl hu0)
        (iic u L hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iic u v hu0 huv)
        (iic v L hv0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iic v 1 hv0 hv1)
        (iic 1 L (by norm_num) hL1)]
    ring
  have hE : E2 L r0 r1 = (∫ ω in (0:ℝ)..u, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in u..v, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in v..1, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + ∫ ω in (1:ℝ)..L, min (RR2 r0 r1 ω) (BB2 r0 r1 ω) := by
    unfold E2
    rw [← intervalIntegral.integral_add_adjacent_intervals (iim 0 u le_rfl hu0)
        (iim u L hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iim u v hu0 huv)
        (iim v L hv0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iim v 1 hv0 hv1)
        (iim 1 L (by norm_num) hL1)]
    ring
  have hpos := ii_mu_pos (a := L) hχ hr 0 u
  have hneg := ii_nu_neg (a := L) hχ hr v 1
  have h1' : (∫ ω in (0:ℝ)..u, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in (0:ℝ)..u, χ (L * ω) * max (Pf (avg r0 r1) ω) 0)
      ≤ ∫ ω in (0:ℝ)..u, cost2 a χ ρ r0 r1 ω := by
    rw [← intervalIntegral.integral_add (iim 0 u le_rfl hu0) hpos]
    apply intervalIntegral.integral_mono_on hu0 ((iim 0 u le_rfl hu0).add hpos)
      (iic 0 u le_rfl hu0)
    intro ω hω
    rw [cost2_split_le1 h0 h1 (by linarith [hω.2])]
    have : 0 ≤ (1 - χ (a / 2 * ω)) * max (-Pf (avg r0 r1) ω) 0 :=
      mul_nonneg (by linarith [hχ.le_one (a / 2 * ω)]) (le_max_right _ _)
    simp only [hL] at *
    linarith
  have h2' : (∫ ω in u..v, min (RR2 r0 r1 ω) (BB2 r0 r1 ω)) ≤ ∫ ω in u..v, cost2 a χ ρ r0 r1 ω :=
    intervalIntegral.integral_mono_on huv (iim u v hu0 huv) (iic u v hu0 huv)
      (fun ω _ => cost2_ge_min hχ hρ ω)
  have h3' : (∫ ω in v..1, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      + (∫ ω in v..1, (1 - χ (L * ω)) * max (-Pf (avg r0 r1) ω) 0)
      ≤ ∫ ω in v..1, cost2 a χ ρ r0 r1 ω := by
    rw [← intervalIntegral.integral_add (iim v 1 hv0 hv1) hneg]
    apply intervalIntegral.integral_mono_on hv1 ((iim v 1 hv0 hv1).add hneg) (iic v 1 hv0 hv1)
    intro ω hω
    rw [cost2_split_le1 h0 h1 hω.2]
    have : 0 ≤ χ (a / 2 * ω) * max (Pf (avg r0 r1) ω) 0 := mul_nonneg (hχ.nonneg _) (le_max_right _ _)
    simp only [hL] at *
    linarith
  have h4' : (∫ ω in (1:ℝ)..L, min (RR2 r0 r1 ω) (BB2 r0 r1 ω))
      ≤ ∫ ω in (1:ℝ)..L, cost2 a χ ρ r0 r1 ω :=
    intervalIntegral.integral_mono_on hL1 (iim 1 L (by norm_num) hL1) (iic 1 L (by norm_num) hL1)
      (fun ω _ => cost2_ge_min hχ hρ ω)
  rw [hJ, hE]
  linarith

end AxayC2
