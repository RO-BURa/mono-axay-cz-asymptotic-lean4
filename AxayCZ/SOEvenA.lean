/-
  Even c, self side: the second-order self bound for the mean colouring of the two self
  classes `0, c/2`, paid by the averaged self functional `E2` (the c = 1 chain run on the mean).
-/
import AxayCZ.SOEvenW

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

/-- `SelfGx` for the two self classes of even c: the bounds hold for the mean colouring
  `(avg μ0 μ1, avg q0 q1)` and are paid by `E2` of the two classes -/
def SelfGe (a Λ : ℝ) (μ0 q0 μ1 q1 : ℝ → ℝ) : Prop :=
  ∃ γ, Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * γ) = γ ∧ 6 / 13 ≤ γ ∧
      (γ < 1 / 2 →
        γ ^ 2 / (a * (2 * Λ + 1))
            + (Λ / a) * ((1 - 2 / a) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / Λ) ^ 2 / 2)
            + RedLin a (avg μ0 μ1) (avg q0 q1) γ + BlueOne a Λ (avg μ0 μ1) (avg q0 q1)
          ≤ E2 Λ (rd a μ0 q0) (rd a μ1 q1)
            + (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ), avg μ0 μ1 (Λ * ω)
                * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
            + (Λ / a) * ∫ ω in (2 * γ)..1, (1 - avg μ0 μ1 (Λ * ω))
                * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0) ∧
      (1 / 2 ≤ γ →
        γ ^ 2 / (a * (2 * Λ + 1)) + RedLin a (avg μ0 μ1) (avg q0 q1) γ
            + BlueOne a Λ (avg μ0 μ1) (avg q0 q1)
          ≤ E2 Λ (rd a μ0 q0) (rd a μ1 q1)
            + (Λ / a) * ∫ ω in (0:ℝ)..(γ / Λ), avg μ0 μ1 (Λ * ω)
                * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)

theorem self_second_order_red_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 1048576 ≤ a) {Λ θ b e : ℝ}
    (hΛ : 4096 ≤ Λ) (hΛa : 2 * Λ ≤ a) (hΛ2 : 1024 * a ≤ Λ ^ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hRF : RedFirst (avg q0 q1) (Λ / 2) b e) (he : e ≤ 1 / 32768)
    (hJ : AxayCK.JSelf2 a Λ θ μ0 q0 μ1 q1 < θ / (16 * a))
    (hE : E2 Λ (rd a μ0 q0) (rd a μ1 q1) ≤ 1) :
    SelfGe a Λ μ0 q0 μ1 q1 := by
  have ha0 : 0 < a := by linarith
  have hΛa' : Λ ≤ a := by linarith
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  obtain ⟨hb1, hb2⟩ := AxayCK.self_window_even hμ0 hq0 hμ1 hq1 ha hΛ hΛa hΛ2 hθ0 hθ1 hRF he hJ
  have he0 : 0 ≤ e := by
    obtain ⟨hb0, hbY, hAB⟩ := hRF
    have := Q_le hq hb0; have := Q_mono hq hbY; linarith
  obtain ⟨γ, hbal, hγ1, hγ2⟩ := self_balance_w hμ hq (by linarith) hΛa' hRF he0 (by linarith)
    (by linarith) hb2.le
  have hia : 1 / a ≤ 1 / 1048576 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hγlo : 6 / 13 ≤ γ := by
    have h1 : (1 - 1 / a) * (15 / 32 - 1 / 16384) ≤ (1 - 1 / a) * (b - e) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (6:ℝ) / 13 ≤ (1 - 1 / a) * (15 / 32 - 1 / 16384) := by nlinarith
    linarith
  have hγhi : γ ≤ Λ / 10 := by
    have h12 : 0 < 1 - 2 / a := by
      have : 2 / a = 2 * (1 / a) := by ring
      linarith
    have : (b + e) / (1 - 2 / a) ≤ Λ / 10 := by
      rw [div_le_iff₀ h12]
      have : 2 / a = 2 * (1 / a) := by ring
      nlinarith
    linarith
  obtain ⟨hY, hβ, hg, hG⟩ := self_struct_w hμ hq (by linarith) hΛa' hRF (by linarith) hbal
    (by linarith) hγhi
  refine ⟨γ, hbal, hγlo, fun hlt => ?_, fun hge => ?_⟩
  · exact self_G_lt_link_even hμ0 hq0 hμ1 hq1 (by linarith) (by linarith) hΛa' (by linarith) hlt
      (by linarith) hbal hY hβ hg hG hE
  · exact self_G_ge_link_even hμ0 hq0 hμ1 hq1 (by linarith) (by linarith) hΛa' (by linarith)
      hbal hY hβ hg

/-- **Even c, self side.** For the two self classes `0, c/2`: a small self cost `JSelf2` and a
  small averaged `E2` give the second-order self bound for the mean colouring, or for the
  colour-swapped mean colouring. -/
theorem self_second_order_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 1048576 ≤ a) {Λ θ : ℝ}
    (hΛ : 4096 ≤ Λ) (hΛa : 2 * Λ ≤ a) (hΛ2 : 1024 * a ≤ Λ ^ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hJ : AxayCK.JSelf2 a Λ θ μ0 q0 μ1 q1 < θ / (16 * a))
    (hE : E2 Λ (rd a μ0 q0) (rd a μ1 q1) ≤ 9 / 274877906944) :
    SelfGe a Λ μ0 q0 μ1 q1
      ∨ SelfGe a Λ (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y) (fun y => 1 - q1 y) := by
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set ε := 1 / (32768 * Λ) with hε
  have hε0 : 0 < ε := by positivity
  have heps : ε * Λ = 1 / 32768 := by rw [hε]; field_simp
  have hES : E2 Λ (rd a μ0 q0) (rd a μ1 q1) ≤ (9 / 16) * (ε ^ 2 / 16 * Λ ^ 2) := by
    have : (9 / 16) * (ε ^ 2 / 16 * Λ ^ 2) = 9 / 274877906944 := by
      have : ε ^ 2 * Λ ^ 2 = (1 / 32768) ^ 2 := by rw [← heps]; ring
      nlinarith
    linarith
  have hE1 : E2 Λ (rd a μ0 q0) (rd a μ1 q1) ≤ 1 := by linarith
  obtain ⟨b, hRF | hBF⟩ := self_lemmaS_even (by linarith) hμ0 hq0 hμ1 hq1 hΛ0 hε0 hES
  · left
    rw [heps] at hRF
    exact self_second_order_red_even hμ0 hq0 hμ1 hq1 ha hΛ hΛa hΛ2 hθ0 hθ1 hRF le_rfl hJ hE1
  · right
    rw [heps] at hBF
    have hRF := hBF.swap (Col.avg hq0 hq1)
    rw [← avg_compl] at hRF
    have e0 : rd a (fun y => 1 - μ0 y) (fun y => 1 - q0 y) = fun x => 1 - rd a μ0 q0 x :=
      funext (rd_swap μ0 q0 ha0.ne')
    have e1 : rd a (fun y => 1 - μ1 y) (fun y => 1 - q1 y) = fun x => 1 - rd a μ1 q1 x :=
      funext (rd_swap μ1 q1 ha0.ne')
    have hE' : E2 Λ (rd a (fun y => 1 - μ0 y) (fun y => 1 - q0 y))
        (rd a (fun y => 1 - μ1 y) (fun y => 1 - q1 y)) ≤ 1 := by
      rw [e0, e1, E2_swap]; exact hE1
    have hJ' : AxayCK.JSelf2 a Λ θ (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y)
        (fun y => 1 - q1 y) < θ / (16 * a) := by
      rw [AxayCK.JSelf2_swap ha0.ne']; exact hJ
    exact self_second_order_red_even hμ0.swap hq0.swap hμ1.swap hq1.swap ha hΛ hΛa hΛ2 hθ0 hθ1
      hRF le_rfl hJ' hE'

end AxayC2
