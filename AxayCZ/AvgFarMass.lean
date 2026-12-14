/-
  AxayCZ.AvgFarMass — the red mass of a mean of two red-first classes is paid by the blue
  z-colour of the free sums.

  For `r₀, r₁` whose mean `(r₀ + r₁)/2 = rd a μ q` has a red-first `q` on `[0, Y]`:
  * `avg_far_mass` : `Q (avg r₀ r₁) (Λ − x) ≤ Y/a + b + e + 1/100 + 50·L + ∫₁^Λ (1 − ν)`
    whenever `∫₁^Λ ν·(RR r₀ + RR r₁) ≤ L`.
  Front from `front_red`, far sums from `far_simple` for each class with the front `[0, 1/100]`,
  the last `1/100` is the top edge.
  Prepared with an AI Assistant.
-/
import AxayCZ.FarSimple
import AxayCZ.FrontRed
import AxayCZ.C2Defs

open MeasureTheory Set Asym AxayC2

noncomputable section

namespace AxayBath

variable {r₀ r₁ ν μ q : ℝ → ℝ}

theorem avg_far_mass (h0 : Col r₀) (h1 : Col r₁) (hν : Col ν) {a : ℝ} (ha1 : 1 ≤ a)
    (hμ : Col μ) (hq : Col q) (hrd : avg r₀ r₁ = rd a μ q) {Y b e L Λ x : ℝ}
    (hRF : RedFirst q Y b e) (hb : 1 / 100 ≤ b) (he : b / a + e ≤ 1 / 2000)
    (hY : 1 ≤ Y) (hΛ1 : 1 ≤ Λ)
    (hL : ∫ ω in (1:ℝ)..Λ, ν ω * (RR r₀ ω + RR r₁ ω) ≤ L) (hx : 0 ≤ x) :
    Q (avg r₀ r₁) (Λ - x) ≤ Y / a + b + e + 1 / 100 + 50 * L + ∫ ω in (1:ℝ)..Λ, (1 - ν ω) := by
  have hra : Col (avg r₀ r₁) := Col.avg h0 h1
  set S := ∫ ω in (1:ℝ)..Λ, (1 - ν ω) with hS
  have iA : ∀ r, Col r → IntervalIntegrable (fun ω => ν ω * RR r ω) volume 1 Λ := by
    intro r hr
    apply ii_of_bound_on (hν.meas.mul (measurable_RR hr)) hΛ1 (C := Λ)
    intro ω hω
    have k0 := RR_nonneg hr (show (0:ℝ) ≤ ω by linarith [hω.1])
    have k1 := RR_le hr (show (0:ℝ) ≤ ω by linarith [hω.1])
    show |ν ω * RR r ω| ≤ Λ
    rw [abs_of_nonneg (mul_nonneg (hν.nonneg ω) k0)]
    nlinarith [hν.le_one ω, hν.nonneg ω, hω.2]
  have hsplit : ∫ ω in (1:ℝ)..Λ, ν ω * (RR r₀ ω + RR r₁ ω)
      = (∫ ω in (1:ℝ)..Λ, ν ω * RR r₀ ω) + ∫ ω in (1:ℝ)..Λ, ν ω * RR r₁ ω := by
    rw [← intervalIntegral.integral_add (iA r₀ h0) (iA r₁ h1)]
    congr 1; funext ω; ring
  rw [hsplit] at hL
  have hA0 : 0 ≤ ∫ ω in (1:ℝ)..Λ, ν ω * RR r₀ ω :=
    intervalIntegral.integral_nonneg hΛ1 (fun ω hω =>
      mul_nonneg (hν.nonneg ω) (RR_nonneg h0 (by linarith [hω.1])))
  have hA1 : 0 ≤ ∫ ω in (1:ℝ)..Λ, ν ω * RR r₁ ω :=
    intervalIntegral.integral_nonneg hΛ1 (fun ω hω =>
      mul_nonneg (hν.nonneg ω) (RR_nonneg h1 (by linarith [hω.1])))
  -- the front pairing mass of each class
  have hdef : (1 / 100 - 0) - (Q (avg r₀ r₁) (1 / 100) - Q (avg r₀ r₁) 0) ≤ b / a + e := by
    rw [hrd]; exact rd_def_sub ha1 hμ hq hRF le_rfl (by norm_num) hb
  have hQ0 : ∀ f, Q f 0 = 0 := fun f => by simp [Q]
  rw [hQ0, Q_avg h0 h1] at hdef
  have u0 := Q_le h0 (show (0:ℝ) ≤ 1 / 100 by norm_num)
  have u1 := Q_le h1 (show (0:ℝ) ≤ 1 / 100 by norm_num)
  have hβ0 : 1 / 200 ≤ Q r₀ (1 / 100) := by linarith
  have hβ1 : 1 / 200 ≤ Q r₁ (1 / 100) := by linarith
  -- far sums of each class
  have far : ∀ r, Col r → 1 / 200 ≤ Q r (1 / 100) →
      (Q r (Λ - 1 / 100) - Q r 1) - S ≤ 100 * ∫ ω in (1:ℝ)..Λ, ν ω * RR r ω := by
    intro r hr hβ
    have hfar := far_simple hr hν (β := 1 / 100) (u := 1) (v := Λ) (by norm_num) (by norm_num) hΛ1
    have hA : 0 ≤ ∫ ω in (1:ℝ)..Λ, ν ω * RR r ω :=
      intervalIntegral.integral_nonneg hΛ1 (fun ω hω =>
        mul_nonneg (hν.nonneg ω) (RR_nonneg hr (by linarith [hω.1])))
    by_contra hcon
    push_neg at hcon
    have hpos : 0 < (Q r (Λ - 1 / 100) - Q r 1) - S := by linarith
    have : 2 * (1 / 200) * ((Q r (Λ - 1 / 100) - Q r 1) - S)
        ≤ 2 * Q r (1 / 100) * ((Q r (Λ - 1 / 100) - Q r 1) - S) := by
      apply mul_le_mul_of_nonneg_right _ hpos.le; linarith
    linarith
  have f0 := far r₀ h0 hβ0
  have f1 := far r₁ h1 hβ1
  -- the front
  have hfront : Q (avg r₀ r₁) Y ≤ Y / a + b + e := by rw [hrd]; exact front_red ha1 hμ hq hRF
  have hQ1 : Q (avg r₀ r₁) 1 ≤ Q (avg r₀ r₁) Y := Q_mono hra hY
  have htop : Q (avg r₀ r₁) Λ - Q (avg r₀ r₁) (Λ - 1 / 100) ≤ 1 / 100 := by
    have := Q_lip hra (show Λ - 1 / 100 ≤ Λ by linarith); linarith
  have hmono : Q (avg r₀ r₁) (Λ - x) ≤ Q (avg r₀ r₁) Λ := Q_mono hra (by linarith)
  simp only [Q_avg h0 h1] at htop hQ1 hfront hmono ⊢
  linarith

end AxayBath
