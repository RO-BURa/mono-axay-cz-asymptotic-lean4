/-
  AxayCZ.WindowMass — far red mass is paid by blue sums (windowed form), for lower_bound_c_ge3 §36.

  G is a cumulative red mass: continuous, nondecreasing on [u − b, v], with window increments
  G(ω) − G(ω − b) ≤ b.  If the red sums on [u, v] cost at most C in the form
  ∫ᵤ^v ρ(ω)·(G(ω) − G(ω − b)) dω ≤ C   (a partner class red on [0, b] makes RR(ω) at least this window),
  then the red mass on [u, v − b] is paid by the blue sums:
      G(v − b) − G(u) ≤ ∫ᵤ^v (1 − ρ) + C/b                              (`window_mass`).
  Prepared with an AI Assistant.
-/
import Mathlib

open MeasureTheory Set intervalIntegral

noncomputable section

namespace AxayBath

theorem window_mass {G ρ : ℝ → ℝ} {u v b C : ℝ} (hb : 0 < b) (huv : u + b ≤ v)
    (hGc : Continuous G) (hGm : MonotoneOn G (Icc (u - b) v))
    (hGw : ∀ ω ∈ Icc u v, G ω - G (ω - b) ≤ b)
    (hρ1 : ∀ x ∈ Icc u v, ρ x ≤ 1)
    (hρi : IntervalIntegrable ρ volume u v)
    (hC : ∫ ω in u..v, ρ ω * (G ω - G (ω - b)) ≤ C) :
    G (v - b) - G u ≤ (∫ ω in u..v, (1 - ρ ω)) + C / b := by
  have huv' : u ≤ v := by linarith
  have hXc : Continuous (fun ω => G ω - G (ω - b)) := hGc.sub (hGc.comp (continuous_sub_right b))
  have hXi : IntervalIntegrable (fun ω => G ω - G (ω - b)) volume u v := hXc.intervalIntegrable _ _
  have hPi : IntervalIntegrable (fun ω => ρ ω * (G ω - G (ω - b))) volume u v :=
    hρi.mul_continuousOn hXc.continuousOn
  have h1i : IntervalIntegrable (fun ω => 1 - ρ ω) volume u v := intervalIntegrable_const.sub hρi
  -- pointwise: X ≤ b(1 − ρ) + ρX
  have hpt : ∫ ω in u..v, (G ω - G (ω - b))
      ≤ ∫ ω in u..v, (b * (1 - ρ ω) + ρ ω * (G ω - G (ω - b))) := by
    apply intervalIntegral.integral_mono_on huv' hXi ((h1i.const_mul b).add hPi)
    intro ω hω
    have h1 := hGw ω hω
    have h2 := hρ1 ω hω
    nlinarith
  rw [intervalIntegral.integral_add (h1i.const_mul b) hPi, intervalIntegral.integral_const_mul] at hpt
  -- ∫ X = ∫_{v-b}^{v} G − ∫_{u-b}^{u} G ≥ b (G(v − b) − G u)
  have hshift : ∫ ω in u..v, G (ω - b) = ∫ ω in (u - b)..(v - b), G ω :=
    intervalIntegral.integral_comp_sub_right G b
  have iG : ∀ p q : ℝ, IntervalIntegrable G volume p q := fun p q => hGc.intervalIntegrable p q
  have split1 := intervalIntegral.integral_add_adjacent_intervals (iG u (v - b)) (iG (v - b) v)
  have split2 := intervalIntegral.integral_add_adjacent_intervals (iG (u - b) u) (iG u (v - b))
  have lowB : b * G (v - b) ≤ ∫ ω in (v - b)..v, G ω := by
    have := intervalIntegral.integral_mono_on (by linarith : v - b ≤ v)
      (intervalIntegrable_const (c := G (v - b))) (iG (v - b) v)
      (fun x hx => hGm ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have upA : ∫ ω in (u - b)..u, G ω ≤ b * G u := by
    have := intervalIntegral.integral_mono_on (by linarith : u - b ≤ u)
      (iG (u - b) u) (intervalIntegrable_const (c := G u))
      (fun x hx => hGm ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hX : ∫ ω in u..v, (G ω - G (ω - b))
      = (∫ ω in u..v, G ω) - ∫ ω in (u - b)..(v - b), G ω := by
    rw [intervalIntegral.integral_sub (iG u v) (by
      have := (iG (u - b) (v - b)).comp_sub_right b
      simpa using this), hshift]
  have key : b * (G (v - b) - G u) ≤ b * ((∫ ω in u..v, (1 - ρ ω)) + C / b) := by
    have : b * (C / b) = C := by field_simp
    nlinarith
  exact le_of_mul_le_mul_left key hb

end AxayBath
