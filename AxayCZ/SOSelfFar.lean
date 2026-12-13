/-
  AxayCZ.SOSelfFar — the outer-pair condition of `self_G_lt` from small far red mass.

  The c = 1 lemmas `far_red_small` and `hext_of_far` of Asym depend only on the length of the
  interval, so they apply with the sum length `L` of the self class.
-/
import AxayCZ.SOSelf
import Asym.Bal6

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- `self_G_lt` with the outer-pair condition replaced by the c = 1 structure conditions at
  length `L`: a bounded half-length mass and `E_L ≤ 1`. -/
theorem self_G_lt_far (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 200 ≤ L)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    (hG : Q (rd a μ q) (L / 2) ≤ c + 1) (hE : E L (rd a μ q) ≤ 1) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
      ≤ E L (rd a μ q) + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L))
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hfar := far_red_small (a := L) hr hL hc hc2.le hβ hG hE
  have hext := hext_of_far (a := L) hr (by linarith) hc hc2.le hG hfar
  exact self_G_lt hμ hq ha (by linarith) hLa hc hc2 hδ hbal hY hβ hg hext

end Asym
