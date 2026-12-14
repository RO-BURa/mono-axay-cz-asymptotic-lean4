/-
  AxayCZ.PairH1Far — (H1) with the self red mass supplied by the far-red lemma.

  For each self class, `Asym.far_red_small` (scale Λ ≥ 200, balance point γ ∈ [2/5, 1/2],
  γ − Q(γ) ≤ γ/8, Q(Λ/2) ≤ γ + 1, E_Λ ≤ 1) gives Q(Λ) ≤ γ + 1 + Λ/8.  Feeding M = γ + 1 + Λ/8 into
  `AxayPair.H1_integral`: a failure of (H1) at x0 ≤ Λ costs at least h·S/2 on [x0 − h, x0].
  Prepared with an AI Assistant.
-/
import AxayCZ.PairH1
import Asym.Bal6

open MeasureTheory Set Asym

noncomputable section

namespace AxayPair

variable {ι : Type*}

/-- the self red mass up to `x0 ≤ Λ` from the far-red lemma -/
lemma self_mass_far {r : ℝ → ℝ} (hr : Col r) {Λ γ x0 : ℝ} (hΛ : 200 ≤ Λ)
    (hγ1 : 2 / 5 ≤ γ) (hγ2 : γ ≤ 1 / 2) (hβ : γ - Q r γ ≤ γ / 8)
    (hG : Q r (Λ / 2) ≤ γ + 1) (hE : E Λ r ≤ 1) (hx0 : x0 ≤ Λ) :
    Q r x0 ≤ γ + 1 + Λ / 8 := by
  have hfar := far_red_small hr (a := Λ) hΛ hγ1 hγ2 hβ hG hE
  have := Q_mono hr hx0
  linarith

/-- **(H1) failure is expensive**, with the self red mass from `far_red_small` -/
theorem H1_integral_far (I T : Finset ι) (hTI : T ⊆ I) (r : ι → ℝ → ℝ) (σ : ι → ι)
    (hr : ∀ i, Col (r i)) (hself : ∀ i ∈ T, σ i = i) {Λ γ x0 h : ℝ} (hΛ : 200 ≤ Λ)
    (hγ1 : 2 / 5 ≤ γ) (hγ2 : γ ≤ 1 / 2) (hβ : ∀ i ∈ T, γ - Q (r i) γ ≤ γ / 8)
    (hG : ∀ i ∈ T, Q (r i) (Λ / 2) ≤ γ + 1) (hE : ∀ i ∈ T, E Λ (r i) ≤ 1) (hx0 : x0 ≤ Λ)
    (hred : 0 ≤ ∑ i ∈ I, Px (r i) (r (σ i)) x0) (hh : 0 ≤ h) (hx : h ≤ x0)
    (hS : (I.card : ℝ) * h ≤ (T.card : ℝ) * (x0 - h - 2 * (γ + 1 + Λ / 8)) / 2) :
    h * ((T.card : ℝ) * (x0 - h - 2 * (γ + 1 + Λ / 8)) / 2)
      ≤ ∫ ω in (x0 - h)..x0, min (RRt I r σ ω) (BBt I r σ ω) :=
  H1_integral I T hTI r σ hr hself
    (fun i hi => self_mass_far (hr i) hΛ hγ1 hγ2 (hβ i hi) (hG i hi) (hE i hi) hx0)
    hred hh hx hS

end AxayPair
