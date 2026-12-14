/-
  AxayCZ.C2X2 — the exact lower bound for c = 2, part 2: the case-A core at length L.

  The core of Proposition G‴ (`Asym.bal_core5`) with the geometric scale `L` separated from the
  weight `1/a` (for c = 2: `L = a/2`, weight `1/a`), the self functional abstracted to any `X`
  above the half-square expression (with any outer slack `Out`), and the bound (B1) abstracted
  to `X + W₀ + W₁ ≤ J`.
  * `phi5L_excess`: the multiples' trade-off with the forced red mass,
      `Φ₀ + N(c)²/(a(a − 1)) ≥ c²/(2L² + a − 1) + ψ(T₁) N(T₁)`,
      `Φ₀ = ∫₀^c (μ x/L² + (2/a)(1 − μ)(c − x))`; for `L = a/2` the constant is `2c²/(a² + 2a − 2)`.
  * `bal_core5L`: for `a/2 ≤ L ≤ a`, `a ≥ 24`,
      `J ≥ c²/(2L² + a − 1) + W₁ + Out + (c/3)B(c/2) + c·g + (c/(2a))N(c/2) + (2c/L − 2β(top/L))M₂`.
-/
import AxayCZ.C2X1
import Asym.Bal13

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- `∫₀^c min(x/L², (2/a)(c − x) + 2w/a) = (2L² + a − 1) w² + (a − 1) w²/a`,
  `w = c/(2L² + a − 1)` -/
lemma int_min_phi5L (ha : 1 < a) {L : ℝ} (hL : 0 < L) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in (0:ℝ)..c, min (x / L ^ 2) (2 / a * (c - x) + 2 * (c / (2 * L ^ 2 + a - 1)) / a)
      = c ^ 2 / (2 * L ^ 2 + a - 1) + (a - 1) * (c / (2 * L ^ 2 + a - 1)) ^ 2 / a := by
  have ha0 : 0 < a := by linarith
  have hD : 0 < 2 * L ^ 2 + a - 1 := by nlinarith [sq_nonneg L]
  set w := c / (2 * L ^ 2 + a - 1) with hw
  have hw0 : 0 ≤ w := by positivity
  have hcw : c = (2 * L ^ 2 + a - 1) * w := by rw [hw, mul_div_cancel₀ c hD.ne']
  set s := 2 * L ^ 2 * w with hs
  have hs0 : 0 ≤ s := by positivity
  have hsc : s ≤ c := by
    rw [hcw, hs]
    have : 0 ≤ (a - 1) * w := mul_nonneg (by linarith) hw0
    nlinarith
  have hkey : ∀ x, 2 / a * (c - x) + 2 * w / a - x / L ^ 2
      = (2 * L ^ 2 + a) * (s - x) / (a * L ^ 2) := by
    intro x
    rw [hcw, hs]; field_simp; ring
  have hcont : Continuous (fun x : ℝ => min (x / L ^ 2) (2 / a * (c - x) + 2 * w / a)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
    (hcont.intervalIntegrable s c)]
  have l1 : ∫ x in (0:ℝ)..s, min (x / L ^ 2) (2 / a * (c - x) + 2 * w / a)
      = ∫ x in (0:ℝ)..s, x / L ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs0] at hx
    simp only
    apply min_eq_left
    have := hkey x
    have : 0 ≤ (2 * L ^ 2 + a) * (s - x) / (a * L ^ 2) := by
      apply div_nonneg _ (by positivity); exact mul_nonneg (by positivity) (by linarith [hx.2])
    linarith
  have l2 : ∫ x in s..c, min (x / L ^ 2) (2 / a * (c - x) + 2 * w / a)
      = ∫ x in s..c, (2 / a * (c - x) + 2 * w / a) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hsc] at hx
    simp only
    apply min_eq_right
    have := hkey x
    have : (2 * L ^ 2 + a) * (s - x) / (a * L ^ 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.1])
    linarith
  rw [l1, l2]
  have i1 : ∫ x in (0:ℝ)..s, x / L ^ 2 = s ^ 2 / (2 * L ^ 2) := by
    rw [intervalIntegral.integral_div, integral_id]; ring
  have i2 : ∫ x in s..c, (2 / a * (c - x) + 2 * w / a) = (c - s) ^ 2 / a + 2 * w / a * (c - s) := by
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => 2 / a * (c - x)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x) c, integral_id]
    rw [show c - c = (0:ℝ) by ring]
    ring
  rw [i1, i2, hcw, hs]
  field_simp
  ring

/-- **the multiples' trade-off at length L**: for `0 ≤ T₁ ≤ c`,
  `Φ₀ + N(c)²/(a(a − 1)) ≥ c²/(2L² + a − 1) + ((2/a)(c − T₁) − T₁/L²) ∫₀^{T₁} (1 − μ)` -/
theorem phi5L_excess (hμ : Col μ) (ha : 1 < a) {L : ℝ} (hL : 0 < L) {c T₁ : ℝ} (hc : 0 ≤ c)
    (hT0 : 0 ≤ T₁) (hTc : T₁ ≤ c) :
    c ^ 2 / (2 * L ^ 2 + a - 1)
        + (2 / a * (c - T₁) - T₁ / L ^ 2) * ∫ x in (0:ℝ)..T₁, (1 - μ x)
      ≤ (∫ x in (0:ℝ)..c, (μ x * x / L ^ 2 + 2 / a * (1 - μ x) * (c - x)))
        + (∫ x in (0:ℝ)..c, (1 - μ x)) ^ 2 / (a * (a - 1)) := by
  have ha0 : 0 < a := by linarith
  have ha10 : 0 < a - 1 := by linarith
  have hD : 0 < 2 * L ^ 2 + a - 1 := by nlinarith [sq_nonneg L]
  set w := c / (2 * L ^ 2 + a - 1) with hw
  set lam := 2 * w / a with hlam
  have hw0 : 0 ≤ w := by positivity
  have hlam0 : 0 ≤ lam := by positivity
  have hν : ∀ u v, IntervalIntegrable (fun x => 1 - μ x) volume u v := fun u v =>
    intervalIntegrable_const.sub (ii_col hμ u v)
  set Nc := ∫ x in (0:ℝ)..c, (1 - μ x) with hNc
  have hsq : lam * Nc - (a - 1) * w ^ 2 / a ≤ Nc ^ 2 / (a * (a - 1)) := by
    have e : Nc ^ 2 / (a * (a - 1)) - (lam * Nc - (a - 1) * w ^ 2 / a)
        = (Nc - (a - 1) * w) ^ 2 / (a * (a - 1)) := by
      rw [hlam]; field_simp; ring
    have : 0 ≤ (Nc - (a - 1) * w) ^ 2 / (a * (a - 1)) := by positivity
    linarith
  set F : ℝ → ℝ := fun x => μ x * x / L ^ 2 + 2 / a * (1 - μ x) * (c - x) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    ((ii_col hμ u v).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / L ^ 2).continuousOn
      |>.congr (by intro x _; simp only; ring)).add
      (((hν u v).const_mul (2 / a)).mul_continuousOn (by fun_prop))
  set Fl : ℝ → ℝ := fun x => F x + lam * (1 - μ x) with hFl
  have hFli : ∀ u v, IntervalIntegrable Fl volume u v := fun u v =>
    (hFi u v).add ((hν u v).const_mul lam)
  have hint : ∫ x in (0:ℝ)..c, Fl x = (∫ x in (0:ℝ)..c, F x) + lam * Nc := by
    simp only [hFl]
    rw [intervalIntegral.integral_add (hFi _ _) ((hν _ _).const_mul lam),
      intervalIntegral.integral_const_mul]
  have hmc : Continuous (fun x : ℝ => min (x / L ^ 2) (2 / a * (c - x) + lam)) := by fun_prop
  set gT := 2 / a * (c - T₁) - T₁ / L ^ 2 with hgT
  have hlo : (∫ x in (0:ℝ)..T₁, min (x / L ^ 2) (2 / a * (c - x) + lam))
      + gT * ∫ x in (0:ℝ)..T₁, (1 - μ x) ≤ ∫ x in (0:ℝ)..T₁, Fl x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hmc.intervalIntegrable _ _) ((hν _ _).const_mul _)]
    apply intervalIntegral.integral_mono_on hT0
      ((hmc.intervalIntegrable _ _).add ((hν _ _).const_mul _)) (hFli _ _)
    intro x hx
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have hgx : gT ≤ 2 / a * (c - x) + lam - x / L ^ 2 := by
      have e : 2 / a * (c - x) - x / L ^ 2 - gT = (T₁ - x) * (2 / a + 1 / L ^ 2) := by
        rw [hgT]; ring
      have : 0 ≤ (T₁ - x) * (2 / a + 1 / L ^ 2) :=
        mul_nonneg (by linarith [hx.2]) (by positivity)
      linarith
    have hmin : min (x / L ^ 2) (2 / a * (c - x) + lam) ≤ x / L ^ 2 := min_le_left _ _
    have hFl' : Fl x = x / L ^ 2 + (1 - μ x) * (2 / a * (c - x) + lam - x / L ^ 2) := by
      simp only [hFl, hF]; ring
    rw [hFl']
    have : (1 - μ x) * gT ≤ (1 - μ x) * (2 / a * (c - x) + lam - x / L ^ 2) :=
      mul_le_mul_of_nonneg_left hgx (by linarith)
    linarith
  have hhi : ∫ x in T₁..c, min (x / L ^ 2) (2 / a * (c - x) + lam) ≤ ∫ x in T₁..c, Fl x := by
    apply intervalIntegral.integral_mono_on hTc (hmc.intervalIntegrable _ _) (hFli _ _)
    intro x _
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have e : Fl x = μ x * (x / L ^ 2) + (1 - μ x) * (2 / a * (c - x) + lam) := by
      simp only [hFl, hF]; ring
    rw [e]
    have k1 : μ x * min (x / L ^ 2) (2 / a * (c - x) + lam) ≤ μ x * (x / L ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hm0
    have k2 : (1 - μ x) * min (x / L ^ 2) (2 / a * (c - x) + lam)
        ≤ (1 - μ x) * (2 / a * (c - x) + lam) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    linarith
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals (hFli 0 T₁) (hFli T₁ c)
  have hsplitm := intervalIntegral.integral_add_adjacent_intervals
    (hmc.intervalIntegrable (μ := volume) 0 T₁) (hmc.intervalIntegrable (μ := volume) T₁ c)
  have hmin := int_min_phi5L ha hL hc
  rw [← hw] at hmin
  have hlam' : 2 * w / a = lam := rfl
  rw [hlam'] at hmin
  rw [hmin] at hsplitm
  linarith

lemma coefM {a L c β β' : ℝ} (ha : 24 ≤ a) (hL1 : a / 2 ≤ L) (hL2 : L ≤ a) (hβ0 : 0 ≤ β)
    (hβ5 : β ≤ c / (5 * a)) (hb : β' ≤ β) :
    2 * (a / (a - 1)) * β * (1 / a) ≤ (c / L - 2 * β') * (1 / L) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have h5 : 5 * a * β ≤ c := by
    have := mul_le_mul_of_nonneg_right hβ5 (by positivity : (0:ℝ) ≤ 5 * a)
    rwa [div_mul_cancel₀ c (by positivity : (5 * a : ℝ) ≠ 0), mul_comm] at this
  have hk : 2 * (a / (a - 1)) * β * (1 / a) ≤ 3 * β / a := by
    have e : 2 * (a / (a - 1)) * β * (1 / a) = 2 * β / (a - 1) := by
      have : a - 1 ≠ 0 := by linarith
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) ha0]
    nlinarith only [mul_le_mul_of_nonneg_left ha hβ0, hβ0]
  have hA : 3 * β / a ≤ (c / L - 2 * β) * (1 / L) := by
    have e : (c / L - 2 * β) * (1 / L) = (c - 2 * β * L) / L ^ 2 := by field_simp
    rw [e, div_le_div_iff₀ ha0 (by positivity)]
    have hfac : 0 ≤ β * ((5 * a + 3 * L) * (a - L)) :=
      mul_nonneg hβ0 (mul_nonneg (by linarith) (by linarith))
    have h6 := mul_le_mul_of_nonneg_right h5 ha0.le
    nlinarith only [hfac, h6]
  have hB : (c / L - 2 * β) * (1 / L) ≤ (c / L - 2 * β') * (1 / L) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

lemma coef5L {a L c T : ℝ} (ha : 24 ≤ a) (hL1 : a / 2 ≤ L) (hc0 : 0 ≤ c) (hT0 : 0 ≤ T)
    (hTa : T ≤ 2 * c / (5 * a)) :
    2 * (c / L) * (1 / a) + 2 * T * (1 / a) + c / (2 * a) ≤ 2 / a * (c - c / 2) - c / 2 / L ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hLi : 1 / L ≤ 2 / a := by rw [div_le_div_iff₀ hL0 ha0]; linarith
  have h1 : 2 * T * (1 / a) ≤ 2 * (2 * c / (5 * a)) * (1 / a) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e1 : 2 * (c / L) * (1 / a) = 2 * c / a * (1 / L) := by ring
  have m1 : 2 * c / a * (1 / L) ≤ 2 * c / a * (2 / a) := mul_le_mul_of_nonneg_left hLi (by positivity)
  have e2 : c / 2 / L ^ 2 = c / 2 * (1 / L) ^ 2 := by ring
  have hsq : (1 / L) ^ 2 ≤ (2 / a) ^ 2 := pow_le_pow_left₀ (by positivity) hLi 2
  have m2 : c / 2 * (1 / L) ^ 2 ≤ c / 2 * (2 / a) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have e : 2 / a * (c - c / 2) - c / 2 * (2 / a) ^ 2
      - (2 * c / a * (2 / a) + 2 * (2 * c / (5 * a)) * (1 / a) + c / (2 * a))
      = c * (5 * a - 68) / (10 * a ^ 2) := by field_simp; ring
  have : 0 ≤ c * (5 * a - 68) / (10 * a ^ 2) := by
    apply div_nonneg _ (by positivity); exact mul_nonneg hc0 (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **core of Proposition G‴ at length L** (case A), with the self functional and (B1) abstracted -/
theorem bal_core5L (hμ : Col μ) (hq : Col q) (ha : 24 ≤ a) {L c top : ℝ}
    (hL1 : a / 2 ≤ L) (hL2 : L ≤ a)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ5 : c - Q (rd a μ q) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    (htop1 : 2 * c ≤ top) {X Out W1 J : ℝ}
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X)
    (hJ : X + (∫ ω in (0:ℝ)..(top / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0) + W1 ≤ J) :
    c ^ 2 / (2 * L ^ 2 + a - 1) + W1 + Out
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
        + c / (2 * a) * (∫ s in (0:ℝ)..(c / 2), (1 - μ s))
        + (2 * c / L - 2 * (top / L - Q (rd a μ q) (top / L))) * ((1 / L) * ∫ x in (2 * c)..top, μ x)
      ≤ J := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hL12 : 12 ≤ L := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set Y := L / 2 with hYdef
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  set G := Q r Y - c with hGdef
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hgdef
  set β := c - Q r c with hβdef
  set T := 2 * β with hT
  have hβ0 : 0 ≤ β := by have := Q_le hr hc0.le; linarith
  have hc5a : c / (5 * a) ≤ c / 120 := div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith)
  have hβ : β ≤ c / 8 := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTc4 : T ≤ c / 4 := by linarith
  have h2cY : 2 * c ≤ Y := by
    have := Q_nonneg hr (show (0:ℝ) ≤ Y by rw [hYdef]; positivity)
    rw [hGdef] at hY; linarith
  have hG0 : 0 ≤ G := by have := Q_mono hr h2cY; linarith
  have hgG : g ≤ G := by
    have e := int_rd_split hμ hq (2 * c) Y (a := a)
    have h1 : Q r Y - Q r (2 * c) = ∫ s in (2 * c)..Y, r s := Q_sub hr _ _
    have hμ0 : 0 ≤ ∫ s in (2 * c)..Y, μ s := intervalIntegral.integral_nonneg h2cY (fun s _ => hμ.nonneg s)
    have : 0 ≤ (1 / a) * ∫ s in (2 * c)..Y, μ s := mul_nonneg (by positivity) hμ0
    rw [hGdef, hgdef]; rw [← hrdef] at e; linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg h2cY (fun s _ => hq.nonneg s))
  have hK : ∀ t ∈ Icc (0:ℝ) (2 * c), Pf r Y ≤ Pf r t := by
    intro t ht
    have := Q_nonneg hr ht.1
    unfold Pf
    have : 2 * Q r Y - Y ≤ -(2 * c) := by rw [hGdef] at hY; linarith
    linarith [ht.2]
  have hid := bal_identity hr hc0.le h2cY hbal hK
  have hfar := far_red_bound hμ hq (by linarith) h2cY hbal
  have hTc : T ≤ c := by linarith
  have hE2 := E2_bound hr hT0 hTc (le_of_eq rfl)
  have hE3 := E3_bound hr hT0 hTc hbal (le_of_eq rfl)
  have hPm : ∫ t in (0:ℝ)..(2 * c), max (-Pf r t) 0
      = (∫ t in (0:ℝ)..c, max (-Pf r t) 0) + ∫ t in c..(2 * c), max (-Pf r t) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable 0 c)
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable c (2 * c))).symm
  have hca1 : c / L ≤ 2 * c / L := div_le_div_of_nonneg_right (by linarith) hL0.le
  have hca2 : 2 * c / L ≤ top / L := div_le_div_of_nonneg_right htop1 hL0.le
  have hW0split : ∫ ω in (0:ℝ)..(top / L), μ (L * ω) * max (Pf r ω) 0
      = (∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf r ω) 0)
        + (∫ ω in (c / L)..(2 * c / L), μ (L * ω) * max (Pf r ω) 0)
        + ∫ ω in (2 * c / L)..(top / L), μ (L * ω) * max (Pf r ω) 0 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii_mu_pos hμ hr _ _) (ii_mu_pos hμ hr _ _),
      intervalIntegral.integral_add_adjacent_intervals (ii_mu_pos hμ hr _ _) (ii_mu_pos hμ hr _ _)]
  have hW0 := W0_bound (a := L) hμ hr (by linarith) hc0.le
  have hW0b := W0_seg (a := L) hμ hr hL0 hca1
  rw [show L * (c / L) = c by field_simp, show L * (2 * c / L) = 2 * c by field_simp] at hW0b
  have hW0c := W0_seg (a := L) hμ hr hL0 hca2
  rw [show L * (2 * c / L) = 2 * c by field_simp, show L * (top / L) = top by field_simp] at hW0c
  have hLin := Lin_split hμ hq c (a := a)
  rw [← hrdef] at hLin
  set N : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, (1 - μ s) with hN
  set Bq : ℝ → ℝ := fun x => (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) with hBq
  have hexc := phi5L_excess hμ (by linarith : (1:ℝ) < a) hL0 hc0.le (T₁ := c / 2) (by positivity)
    (by linarith)
  have hΦ : (1 / L) * (∫ x in (0:ℝ)..c, μ x * (x / L)) + 2 / a * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
      = ∫ x in (0:ℝ)..c, (μ x * x / L ^ 2 + 2 / a * (1 - μ x) * (c - x)) := by
    have i1 : IntervalIntegrable (fun x => μ x * x / L ^ 2) volume 0 c :=
      ((ii_col hμ 0 c).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / L ^ 2).continuousOn
        |>.congr (by intro x _; simp only; ring))
    have i2 : IntervalIntegrable (fun x => 2 / a * (1 - μ x) * (c - x)) volume 0 c :=
      (((intervalIntegrable_const.sub (ii_col hμ 0 c)).const_mul (2 / a)).mul_continuousOn
        (by fun_prop : Continuous fun x : ℝ => c - x).continuousOn)
    rw [intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · apply intervalIntegral.integral_congr; intro x _; simp only; field_simp
    · apply intervalIntegral.integral_congr; intro s _; simp only; ring
  have hbcA : c / L - Q r (c / L) = (1 / a) * N (c / L) + Bq (c / L) := blue_split hμ hq _
  have hbT : T - Q r T = (1 / a) * N T + Bq T := blue_split hμ hq _
  have hNmono : ∀ x y, 0 ≤ x → x ≤ y → N x ≤ N y := by
    intro x y hx hxy
    simp only [hN]
    exact int_sub_le (μ := fun s => 1 - μ s) hμ.compl (le_refl 0) hx hxy
  have hBmono : ∀ x y, 0 ≤ x → x ≤ y → Bq x ≤ Bq y := by
    intro x y hx hxy
    simp only [hBq]
    exact mul_le_mul_of_nonneg_left (int_sub_le (μ := fun s => 1 - q s) hq.compl (le_refl 0) hx hxy) hk1
  have hN0 : ∀ x, 0 ≤ x → 0 ≤ N x := fun x hx =>
    intervalIntegral.integral_nonneg hx (fun s _ => by linarith [hμ.le_one s])
  have hB0 : ∀ x, 0 ≤ x → 0 ≤ Bq x := fun x hx =>
    mul_nonneg hk1 (intervalIntegral.integral_nonneg hx (fun s _ => by linarith [hq.le_one s]))
  have hcL : c / L ≤ c / 2 := div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith)
  have hLi : 1 / L ≤ 2 / a := by rw [div_le_div_iff₀ hL0 ha0]; linarith
  -- (i) blue multiples near 0
  have hTa : T ≤ 2 * c / (5 * a) := by
    have : 2 * (c / (5 * a)) = 2 * c / (5 * a) := by ring
    linarith
  have hcoef5 : 2 * (c / L) * (1 / a) + 2 * T * (1 / a) + c / (2 * a)
      ≤ 2 / a * (c - c / 2) - c / 2 / L ^ 2 := coef5L ha hL1 hc0.le hT0 hTa
  have habs1 : 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * T * ((1 / a) * N T) + c / (2 * a) * N (c / 2)
      ≤ (2 / a * (c - c / 2) - c / 2 / L ^ 2) * N (c / 2) := by
    have n1 := hNmono (c / L) (c / 2) (by positivity) hcL
    have n2 := hNmono T (c / 2) hT0 (by linarith)
    have hNT : 0 ≤ N (c / 2) := hN0 _ (by positivity)
    have m1 : 2 * (c / L) * (1 / a) * N (c / L) ≤ 2 * (c / L) * (1 / a) * N (c / 2) :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N (c / 2) :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef5 hNT
    have e1 : 2 * (c / L) * ((1 / a) * N (c / L)) = 2 * (c / L) * (1 / a) * N (c / L) := by ring
    have e2 : 2 * T * ((1 / a) * N T) = 2 * T * (1 / a) * N T := by ring
    have e3 : (2 * (c / L) * (1 / a) + 2 * T * (1 / a) + c / (2 * a)) * N (c / 2)
        = 2 * (c / L) * (1 / a) * N (c / 2) + 2 * T * (1 / a) * N (c / 2)
          + c / (2 * a) * N (c / 2) := by ring
    linarith
  -- (ii) blue non-multiples near 0
  have hwlo := weight_lo hq hc0.le
  have habs2 : 2 * (c / L) * Bq (c / L) + 2 * T * Bq T + (c / 3) * Bq (c / 2)
      ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
    have b1 := hBmono (c / L) (c / 2) (by positivity) hcL
    have b2 := hBmono T (c / 2) hT0 (by linarith)
    have b0 := hB0 (c / L) (by positivity)
    have b0' := hB0 T hT0
    have hBc : 0 ≤ Bq (c / 2) := hB0 _ (by positivity)
    have hL : c * Bq (c / 2) ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
      simp only [hBq]
      have := mul_le_mul_of_nonneg_left hwlo hk1
      have e : 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)
          = 2 * ((1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)) := by ring
      have e2 : c * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
          = 2 * ((1 - 1 / a) * ((c / 2) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))) := by ring
      rw [e, e2]; linarith
    have hca := two_c_div_le (a := L) hL12 hc0.le
    have m1 : 2 * (c / L) * Bq (c / L) ≤ 2 * (c / L) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have m2 : 2 * (c / L) * Bq (c / 2) ≤ (c / 6) * Bq (c / 2) := mul_le_mul_of_nonneg_right hca hBc
    have m3 : 2 * T * Bq T ≤ 2 * T * Bq (c / 2) := mul_le_mul_of_nonneg_left b2 (by positivity)
    have m4 : 2 * T * Bq (c / 2) ≤ (c / 2) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hBc
    linarith
  -- (iii) red mass above c
  have hred := red_above5 hμ hq (by linarith) hc0 hbal hβ
  rw [← hrdef] at hred
  rw [← hβdef] at hred
  rw [← hT] at hred
  have hLhi : 2 * ∫ s in c..(2 * c), r s * (s - c)
      = 2 / a * (∫ s in c..(2 * c), μ s * (s - c)) + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
    have hπ : ∀ f : ℝ → ℝ, Col f → ∀ u v, IntervalIntegrable (fun s => f s * (s - c)) volume u v :=
      fun f hf u v => (ii_col hf u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
    have e2 : ∫ s in c..(2 * c), r s * (s - c)
        = (1 / a) * (∫ s in c..(2 * c), μ s * (s - c))
          + (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hπ μ hμ _ _).const_mul _) ((hπ q hq _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    rw [e2]; ring
  have hbc : c - Q r c = (1 / a) * N c + Bq c := blue_split hμ hq _
  have hβN : N c ^ 2 / (a * (a - 1)) ≤ a / (a - 1) * β ^ 2 := by
    have h0 : 0 ≤ (1 / a) * N c := mul_nonneg (by positivity) (hN0 c hc0.le)
    have h1 : (1 / a) * N c ≤ β := by have := hB0 c hc0.le; rw [hβdef]; linarith
    have h2 := pow_le_pow_left₀ h0 h1 2
    have hk : 0 ≤ a / (a - 1) := div_nonneg ha0.le (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hk
    have e : a / (a - 1) * ((1 / a) * N c) ^ 2 = N c ^ 2 / (a * (a - 1)) := by
      have : a - 1 ≠ 0 := by linarith
      field_simp
    linarith
  -- the red multiples above c: `2kβ M_μ ≤ (c/L − 2β(2c/L)) M_μ'`
  have hMμ : 2 * (a / (a - 1)) * β * ((1 / a) * ∫ s in c..(2 * c), μ s)
      ≤ (c / L - 2 * (2 * c / L - Q r (2 * c / L))) * ((1 / L) * ∫ s in c..(2 * c), μ s) := by
    have hM0 : 0 ≤ ∫ s in c..(2 * c), μ s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s)
    have h2cL : 2 * c / L ≤ c := by
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ L) hc0.le
      linarith
    have hb2 : 2 * c / L - Q r (2 * c / L) ≤ β := by
      have := blue_mono hr h2cL
      rw [hβdef]; exact this
    have hc' := coefM ha hL1 hL2 hβ0 hβ5 hb2
    have := mul_le_mul_of_nonneg_right hc' hM0
    have e1 : 2 * (a / (a - 1)) * β * ((1 / a) * ∫ s in c..(2 * c), μ s)
        = 2 * (a / (a - 1)) * β * (1 / a) * ∫ s in c..(2 * c), μ s := by ring
    have e2 : (c / L - 2 * (2 * c / L - Q r (2 * c / L))) * ((1 / L) * ∫ s in c..(2 * c), μ s)
        = (c / L - 2 * (2 * c / L - Q r (2 * c / L))) * (1 / L) * ∫ s in c..(2 * c), μ s := by ring
    rw [e1, e2]; exact this
  -- (iv) far red
  have habs4 := far_coef (by linarith : (12:ℝ) ≤ a) hc0.le hg0 hg hgG
  -- assemble
  have hE1 : 2 * (c / L) * (c / L - Q r (c / L))
      = 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * (c / L) * Bq (c / L) := by rw [hbcA]; ring
  have hE2' : 2 * T * (T - Q r T) = 2 * T * ((1 / a) * N T) + 2 * T * Bq T := by rw [hbT]; ring
  have hW0' := hW0
  rw [hE1] at hW0'
  have hE2'' := hE2; rw [hE2'] at hE2''
  have hΦx := hexc; rw [← hΦ] at hΦx
  rw [← hGdef] at hid
  rw [← hgdef] at hfar
  simp only [hN, hBq] at habs1 habs2 hW0' hE2'' hβN
  linarith only [hX, hJ, hid, hfar, hE2'', hE3, hPm, hW0', hW0split, hW0b, hW0c, hLin,
    hΦx, habs1, habs2, hred, hLhi, hβN, hMμ, habs4]

end Asym

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a : ℝ}

/-- **core of Proposition G‴ for c = 2** (case A): the two self classes of an odd `a`, length
  `L = a/2`, weight `1/a`, constant `c²/(2(a/2)² + a − 1) = 2c²/(a² + 2a − 2)`; the outer pairs
  of both classes on `[a/4, a/2]` are kept. -/
theorem bal_core5_two (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c v top : ℝ}
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ5 : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8)
    (htop1 : 2 * c ≤ top) (htop2 : top / (a / 2) ≤ v) (hv1 : v ≤ 1) :
    c ^ 2 / (2 * (a / 2) ^ 2 + a - 1)
        + (∫ ω in v..1, (1 - avg μ0 μ1 (a / 2 * ω)) * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + (∫ ω in (a / 2 / 2)..(2 * (a / 2 / 2)),
            min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω))
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - avg q0 q1 s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s)
        + c / (2 * a) * (∫ s in (0:ℝ)..(c / 2), (1 - avg μ0 μ1 s))
        + (2 * c / (a / 2) - 2 * (top / (a / 2) - Q (rd a (avg μ0 μ1) (avg q0 q1)) (top / (a / 2))))
            * ((1 / (a / 2)) * ∫ x in (2 * c)..top, avg μ0 μ1 x)
      ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have htop0 : 0 ≤ top / (a / 2) := div_nonneg (by linarith) (by linarith)
  have hX := E2_ge_half_ext (Col.rd ha1 hμ0 hq0) (Col.rd ha1 hμ1 hq1) (Y := a / 2 / 2) (by positivity)
  rw [avg_rd, show 2 * (a / 2 / 2) = a / 2 by ring] at hX
  have hJ := J2_ge_split (a := a) hμ0 hq0 hμ1 hq1 hρ (by linarith) htop0 htop2 hv1
  rw [avg_rd] at hJ
  have h := bal_core5L (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha (L := a / 2) (by linarith) (by linarith)
    hc hbal hY hβ5 hg htop1 hX hJ
  rw [show 2 * (a / 2 / 2) = a / 2 by ring]
  linarith

end AxayC2
