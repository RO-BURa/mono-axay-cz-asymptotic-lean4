/-
  Even c, self side: the γ < ½ form and the two link forms for the two self classes `0, c/2`,
  all for the mean colouring `(μ̄, q̄)`, paid by the averaged self functional `E2`.
-/
import AxayCZ.SOEvenH

open MeasureTheory Set Asym

namespace AxayC2

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

/-- **even c, self side, γ < ½ form**, under the mean's far-red hypotheses -/
theorem self_G_lt_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c : ℝ} (hL : 200 ≤ L) (hLa : L ≤ a)
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8)
    (hG : Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) ≤ c + 1)
    (hE : E2 L (rd a μ0 q0) (rd a μ1 q1) ≤ 1) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a (avg μ0 μ1) (avg q0 q1) c + BlueOne a L (avg μ0 μ1) (avg q0 q1)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1) + (1 / (a * L)) * (∫ x in (0:ℝ)..c, avg μ0 μ1 x * x)
        - 2 * (c / L) * (c / L - Q (rd a (avg μ0 μ1) (avg q0 q1)) (c / L))
        + (L / a) * ∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have hr0 := Col.rd ha1 hμ0 hq0
  have hr1 := Col.rd ha1 hμ1 hq1
  have hβ' := hβ
  have hG' := hG
  rw [rd_avg] at hβ' hG'
  have hfar := far_red_small_even (a := L) hr0 hr1 hL hc hc2.le hβ' hG' hE
  have hext := hext_of_far_even (a := L) hr0 hr1 (by linarith) hc hc2.le hG' hfar
  have hX := half_even hμ0 hq0 hμ1 hq1 ha1 (L := L) (by linarith)
  have hH := H_bound_even hμ0 hq0 hμ1 hq1 (by linarith) (L := L) (by linarith) (by linarith)
    hc2 hbal hext
  exact self_G_lt_gen (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha (by linarith) hLa hc hc2 hδ hbal hY
    hβ hg hX hH

theorem self_G_lt_link_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c : ℝ} (hL : 200 ≤ L) (hLa : L ≤ a)
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8)
    (hG : Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) ≤ c + 1)
    (hE : E2 L (rd a μ0 q0) (rd a μ1 q1) ≤ 1) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a (avg μ0 μ1) (avg q0 q1) c + BlueOne a L (avg μ0 μ1) (avg q0 q1)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1)
        + (L / a) * (∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
            * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + (L / a) * ∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
  have h1 := self_G_lt_even hμ0 hq0 hμ1 hq1 ha hL hLa hc hc2 hδ hbal hY hβ hg hG hE
  have h2 := self_W0 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) (by linarith) (by linarith) hLa
    (by linarith : (0:ℝ) ≤ c)
  linarith

theorem self_G_ge_link_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L) (hLa : L ≤ a) (hc : 2 / 5 ≤ c)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8) :
    c ^ 2 / (a * (2 * L + 1)) + RedLin a (avg μ0 μ1) (avg q0 q1) c
        + BlueOne a L (avg μ0 μ1) (avg q0 q1)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1)
        + (L / a) * ∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
            * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
  have h1 := self_G_ge_even hμ0 hq0 hμ1 hq1 ha hL hc hbal hY hβ hg
  have h2 := self_W0 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) (by linarith) (by linarith) hLa
    (by linarith : (0:ℝ) ≤ c)
  linarith

end AxayC2
