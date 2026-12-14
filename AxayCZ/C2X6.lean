/-
  AxayCZ.C2X6 — the exact lower bound for c = 2, case B core at length L.

  The core of Proposition B (`Asym.bal_coreB`) with the geometric scale `L` separated from the
  weight `1/a`:
  * `phi0L_excess`: `Φ₀ ≥ c²/(2L² + a) + ((2/a)(c − T₁) − T₁/L²) ∫₀^{T₁} (1 − μ)`;
  * `bal_coreBL`: `J ≥ c²/(2L² + a) + β² + W₁ + Out + (c/3)B(c/2) + c·g`.
-/
import AxayCZ.C2X5

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- `∫₀^c min(x/L², (2/a)(c − x)) = c²/(2L² + a)` -/
lemma int_min_phi0L (ha : 0 < a) {L : ℝ} (hL : 0 < L) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in (0:ℝ)..c, min (x / L ^ 2) (2 / a * (c - x)) = c ^ 2 / (2 * L ^ 2 + a) := by
  have hD : 0 < 2 * L ^ 2 + a := by positivity
  set w := c / (2 * L ^ 2 + a) with hw
  have hw0 : 0 ≤ w := by positivity
  have hcw : c = (2 * L ^ 2 + a) * w := by rw [hw, mul_div_cancel₀ c hD.ne']
  set s := 2 * L ^ 2 * w with hs
  have hs0 : 0 ≤ s := by positivity
  have hsc : s ≤ c := by
    rw [hcw, hs]
    have : 0 ≤ a * w := mul_nonneg ha.le hw0
    nlinarith
  have hkey : ∀ x, 2 / a * (c - x) - x / L ^ 2 = (2 * L ^ 2 + a) * (s - x) / (a * L ^ 2) := by
    intro x
    rw [hcw, hs]; field_simp; ring
  have hcont : Continuous (fun x : ℝ => min (x / L ^ 2) (2 / a * (c - x))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
    (hcont.intervalIntegrable s c)]
  have l1 : ∫ x in (0:ℝ)..s, min (x / L ^ 2) (2 / a * (c - x)) = ∫ x in (0:ℝ)..s, x / L ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs0] at hx
    simp only
    apply min_eq_left
    have := hkey x
    have : 0 ≤ (2 * L ^ 2 + a) * (s - x) / (a * L ^ 2) := by
      apply div_nonneg _ (by positivity); exact mul_nonneg (by positivity) (by linarith [hx.2])
    linarith
  have l2 : ∫ x in s..c, min (x / L ^ 2) (2 / a * (c - x)) = ∫ x in s..c, 2 / a * (c - x) := by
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
  have i2 : ∫ x in s..c, 2 / a * (c - x) = (c - s) ^ 2 / a := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x) c, integral_id]
    rw [show c - c = (0:ℝ) by ring]
    ring
  rw [i1, i2, hcw, hs]
  field_simp
  ring

/-- **the excess of Φ₀ at length L**: for `0 ≤ T₁ ≤ c`,
  `Φ₀ ≥ c²/(2L² + a) + ((2/a)(c − T₁) − T₁/L²) ∫₀^{T₁} (1 − μ)` -/
theorem phi0L_excess (hμ : Col μ) (ha : 0 < a) {L : ℝ} (hL : 0 < L) {c T₁ : ℝ} (hc : 0 ≤ c)
    (hT0 : 0 ≤ T₁) (hTc : T₁ ≤ c) :
    c ^ 2 / (2 * L ^ 2 + a) + (2 / a * (c - T₁) - T₁ / L ^ 2) * ∫ x in (0:ℝ)..T₁, (1 - μ x)
      ≤ ∫ x in (0:ℝ)..c, (μ x * x / L ^ 2 + 2 / a * (1 - μ x) * (c - x)) := by
  have hν : ∀ u v, IntervalIntegrable (fun x => 1 - μ x) volume u v := fun u v =>
    intervalIntegrable_const.sub (ii_col hμ u v)
  set F : ℝ → ℝ := fun x => μ x * x / L ^ 2 + 2 / a * (1 - μ x) * (c - x) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    ((ii_col hμ u v).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / L ^ 2).continuousOn
      |>.congr (by intro x _; simp only; ring)).add
      (((hν u v).const_mul (2 / a)).mul_continuousOn (by fun_prop))
  have hmc : Continuous (fun x : ℝ => min (x / L ^ 2) (2 / a * (c - x))) := by fun_prop
  set gT := 2 / a * (c - T₁) - T₁ / L ^ 2 with hgT
  have hlo : (∫ x in (0:ℝ)..T₁, min (x / L ^ 2) (2 / a * (c - x)))
      + gT * ∫ x in (0:ℝ)..T₁, (1 - μ x) ≤ ∫ x in (0:ℝ)..T₁, F x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hmc.intervalIntegrable _ _) ((hν _ _).const_mul _)]
    apply intervalIntegral.integral_mono_on hT0
      ((hmc.intervalIntegrable _ _).add ((hν _ _).const_mul _)) (hFi _ _)
    intro x hx
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have hgx : gT ≤ 2 / a * (c - x) - x / L ^ 2 := by
      have e : 2 / a * (c - x) - x / L ^ 2 - gT = (T₁ - x) * (2 / a + 1 / L ^ 2) := by
        rw [hgT]; ring
      have : 0 ≤ (T₁ - x) * (2 / a + 1 / L ^ 2) :=
        mul_nonneg (by linarith [hx.2]) (by positivity)
      linarith
    have hmin : min (x / L ^ 2) (2 / a * (c - x)) ≤ x / L ^ 2 := min_le_left _ _
    have hF' : F x = x / L ^ 2 + (1 - μ x) * (2 / a * (c - x) - x / L ^ 2) := by
      simp only [hF]; ring
    rw [hF']
    have : (1 - μ x) * gT ≤ (1 - μ x) * (2 / a * (c - x) - x / L ^ 2) :=
      mul_le_mul_of_nonneg_left hgx (by linarith)
    linarith
  have hhi : ∫ x in T₁..c, min (x / L ^ 2) (2 / a * (c - x)) ≤ ∫ x in T₁..c, F x := by
    apply intervalIntegral.integral_mono_on hTc (hmc.intervalIntegrable _ _) (hFi _ _)
    intro x _
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have e : F x = μ x * (x / L ^ 2) + (1 - μ x) * (2 / a * (c - x)) := by simp only [hF]; ring
    rw [e]
    have k1 : μ x * min (x / L ^ 2) (2 / a * (c - x)) ≤ μ x * (x / L ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hm0
    have k2 : (1 - μ x) * min (x / L ^ 2) (2 / a * (c - x)) ≤ (1 - μ x) * (2 / a * (c - x)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    linarith
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals (hFi 0 T₁) (hFi T₁ c)
  have hsplitm := intervalIntegral.integral_add_adjacent_intervals
    (hmc.intervalIntegrable (μ := volume) 0 T₁) (hmc.intervalIntegrable (μ := volume) T₁ c)
  rw [int_min_phi0L ha hL hc] at hsplitm
  linarith

lemma coefBL {a L c T T₁ : ℝ} (hL : 12 ≤ L) (ha0 : 0 < a) (haL : a ≤ 2 * L) (hc : 0 < c)
    (hT : 0 ≤ T) (hTT₁ : T ≤ T₁) (hT₁ : T₁ ≤ c / 4) :
    2 * (c / L) * (1 / a) + 2 * T * (1 / a) ≤ 2 / a * (c - T₁) - T₁ / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  set u := 1 / a with hu
  set v := 1 / L with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 12 := by rw [hv, div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hvu : v ≤ 2 * u := by
    rw [hv, hu, div_le_iff₀ hL0]
    have : 2 * (1 / a) * L = 2 * L / a := by ring
    rw [this, le_div_iff₀ ha0]; linarith
  have e1 : c / L = c * v := by rw [hv]; ring
  have e2 : 2 / a = 2 * u := by rw [hu]; ring
  have e3 : T₁ / L ^ 2 = T₁ * v ^ 2 := by rw [hv]; field_simp
  rw [e1, e2, e3]
  have hT₁0 : 0 ≤ T₁ := le_trans hT hTT₁
  -- `T₁ v² ≤ (c/4) v · 2u · (1/12)`
  have k1 : T₁ * v ^ 2 ≤ c / 4 * v * (2 * u) := by
    have := mul_le_mul hT₁ (show v ^ 2 ≤ v * (2 * u) by nlinarith) (by positivity) (by positivity)
    nlinarith
  have k2 : c / 4 * v * (2 * u) ≤ c / 4 * (1 / 12) * (2 * u) := by
    have := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ c / 4 * (2 * u) by positivity)
    nlinarith
  have k3 : 2 * (c * v) * u ≤ 2 * (c * (1 / 12)) * u := by
    have := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ 2 * c * u by positivity)
    nlinarith
  have k4 : 2 * T * u ≤ 2 * T₁ * u := by nlinarith
  have k5 : 4 * T₁ * u ≤ c * u := by nlinarith
  nlinarith

/-- **core of Proposition B at length L** -/
theorem bal_coreBL (hμ : Col μ) (hq : Col q) (ha : 24 ≤ a) {L c : ℝ}
    (hL1 : a / 2 ≤ L) (hL2 : L ≤ a)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    {X Out W1 J : ℝ}
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X)
    (hJ : X + (∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0) + W1 ≤ J) :
    c ^ 2 / (2 * L ^ 2 + a) + (c - Q (rd a μ q) c) ^ 2 + W1 + Out
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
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
  have hW0 := W0_bound (a := L) hμ hr (by linarith) hc0.le
  have hLin := Lin_split hμ hq c (a := a)
  rw [← hrdef] at hLin
  set N : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, (1 - μ s) with hN
  set Bq : ℝ → ℝ := fun x => (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) with hBq
  set T₁ := max T (c / L) with hT₁
  have hcL12 : c / L ≤ c / 12 := div_le_div12 hL12 hc0.le
  have hT₁0 : 0 ≤ T₁ := le_trans hT0 (le_max_left _ _)
  have hT₁c : T₁ ≤ c / 4 := max_le hTc4 (by linarith)
  have hexc := phi0L_excess hμ ha0 hL0 hc0.le hT₁0 (by linarith)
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
  have habs1 : 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * T * ((1 / a) * N T)
      ≤ (2 / a * (c - T₁) - T₁ / L ^ 2) * N T₁ := by
    have n1 := hNmono (c / L) T₁ (by positivity) (le_max_right _ _)
    have n2 := hNmono T T₁ hT0 (le_max_left _ _)
    have hcoef := coefBL hL12 ha0 (by linarith) hc0 hT0 (le_max_left T (c / L)) hT₁c
    have hNT : 0 ≤ N T₁ := hN0 T₁ hT₁0
    have m1 : 2 * (c / L) * (1 / a) * N (c / L) ≤ 2 * (c / L) * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef hNT
    have e1 : 2 * (c / L) * ((1 / a) * N (c / L)) = 2 * (c / L) * (1 / a) * N (c / L) := by ring
    have e2 : 2 * T * ((1 / a) * N T) = 2 * T * (1 / a) * N T := by ring
    have e3 : (2 * (c / L) * (1 / a) + 2 * T * (1 / a)) * N T₁
        = 2 * (c / L) * (1 / a) * N T₁ + 2 * T * (1 / a) * N T₁ := by ring
    linarith
  have hwlo := weight_lo hq hc0.le
  have habs2 : 2 * (c / L) * Bq (c / L) + 2 * T * Bq T + (c / 3) * Bq (c / 2)
      ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
    have b1 := hBmono (c / L) (c / 2) (by positivity) (by linarith)
    have b2 := hBmono T (c / 2) hT0 (by linarith)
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
  have hred := red_above hr hc0 hbal hβ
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
  have habs4 := far_coef (by linarith : (12:ℝ) ≤ a) hc0.le hg0 hg hgG
  have hE1 : 2 * (c / L) * (c / L - Q r (c / L))
      = 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * (c / L) * Bq (c / L) := by rw [hbcA]; ring
  have hE2' : 2 * T * (T - Q r T) = 2 * T * ((1 / a) * N T) + 2 * T * Bq T := by rw [hbT]; ring
  have hW0' := hW0
  rw [hE1] at hW0'
  have hE2'' := hE2; rw [hE2'] at hE2''
  have hΦx := hexc; rw [← hΦ] at hΦx
  rw [← hGdef] at hid
  rw [← hgdef] at hfar
  simp only [hN, hBq] at habs1 habs2 hW0' hE2''
  linarith only [hX, hJ, hid, hfar, hE2'', hE3, hPm, hW0', hLin, hΦx, habs1, habs2,
    hred, hLhi, habs4]

end Asym

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 ρ : ℝ → ℝ} {a : ℝ}

/-- **core of Proposition B for c = 2** (two self classes, length `a/2`) -/
theorem bal_coreB_two (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c v : ℝ}
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8)
    (hv0 : c / (a / 2) ≤ v) (hv1 : v ≤ 1) :
    c ^ 2 / (2 * (a / 2) ^ 2 + a) + (c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c) ^ 2
        + (∫ ω in v..1, (1 - avg μ0 μ1 (a / 2 * ω)) * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + (∫ ω in (a / 2 / 2)..(2 * (a / 2 / 2)),
            min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω))
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - avg q0 q1 s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s)
      ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hu0 : 0 ≤ c / (a / 2) := div_nonneg hc0.le (by linarith)
  have hX := E2_ge_half_ext (Col.rd ha1 hμ0 hq0) (Col.rd ha1 hμ1 hq1) (Y := a / 2 / 2) (by positivity)
  rw [avg_rd, show 2 * (a / 2 / 2) = a / 2 by ring] at hX
  have hJ := J2_ge_split (a := a) hμ0 hq0 hμ1 hq1 hρ (by linarith) hu0 hv0 hv1
  rw [avg_rd] at hJ
  have h := bal_coreBL (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha (L := a / 2) (by linarith) (by linarith)
    hc hbal hY hβ hg hX hJ
  rw [show 2 * (a / 2 / 2) = a / 2 by ring]
  linarith

/-- **Proposition B for c = 2, `c ≥ 1/2`**: `J ≥ 2c²/(a(a + 2)) + β²` -/
theorem prop_GB_two_ge (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c : ℝ} (hc : 1 / 2 ≤ c) (hca : c ≤ a / 2)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8) :
    c ^ 2 / (2 * (a / 2) ^ 2 + a) + (c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c) ^ 2
      ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have hY0 : 0 ≤ a / 2 / 2 := by positivity
  have h2c : 2 * c ≤ a / 2 / 2 := by have := Q_nonneg hr hY0; linarith
  have hcore := bal_coreB_two hμ0 hq0 hμ1 hq1 hρ ha (c := c) (v := 1) (by linarith) hbal hY hβ hg
    (by rw [div_le_one (by positivity)]; exact hca) le_rfl
  have hext := int_min_RRe2_nonneg (Col.rd ha1 hμ0 hq0) (Col.rd ha1 hμ1 hq1) hY0
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - avg q0 q1 s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  have hb2 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  simp only [intervalIntegral.integral_same, add_zero] at hcore
  linarith

/-- **Proposition B for c = 2, `c < 1/2`, `1/2 − c ≤ c/(2a)`**:
  `J ≥ 2c²/(a(a + 2)) + β² + (a/2)(1 − 2c)²/(a + 2) − 2(1 − 2c)²/a − (1 − 2c)β` -/
theorem prop_GB_two_lt (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 24 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / (2 * a))
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (a / 2 / 2) - c) ≤ a / 2 / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω) :
    c ^ 2 / (2 * (a / 2) ^ 2 + a) + (c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c) ^ 2
        + a / 2 * (1 - 2 * c) ^ 2 / (2 * (a / 2 + 1))
        - 2 * (1 - 2 * c) ^ 2 / a - (1 - 2 * c) * (c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c)
      ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hμ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  have hr : Col (rd a (avg μ0 μ1) (avg q0 q1)) := Col.rd ha1 hμ hq
  have hv0 : c / (a / 2) ≤ 2 * c := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcore := bal_coreB_two hμ0 hq0 hμ1 hq1 hρ ha (c := c) (v := 2 * c) hc hbal hY hβ hg hv0
    (by linarith)
  have hH := H5_two hμ0 hq0 hμ1 hq1 (by linarith) hc hc2 hbal hext
  set μ := avg μ0 μ1 with hμd
  set q := avg q0 q1 with hqd
  set r := rd a μ q with hrdef
  set M := ∫ s in (2 * c)..1, μ s with hM
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(a / 2 / 2), q s with hgdef
  set β := c - Q r c with hβdef
  set β₂ := a / 2 * (1 - 2 * c) - Q r (a / 2 * (1 - 2 * c)) with hβ₂
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  have hM1 : M ≤ 1 - 2 * c := by
    have := intervalIntegral.integral_mono_on (by linarith : 2 * c ≤ 1) (ii_col hμ _ _)
      intervalIntegrable_const (fun s _ => hμ.le_one s)
    simpa [hM] using this
  have h2c : 2 * c ≤ a / 2 / 2 := by
    have := Q_nonneg hr (show (0:ℝ) ≤ a / 2 / 2 by positivity); linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hBc0 : 0 ≤ Bc := mul_nonneg hk1
    (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s]))
  have hw0 : 0 ≤ 1 - 2 * c := by linarith
  have hw : 1 - 2 * c ≤ c / a := by
    have : c / (2 * a) * 2 = c / a := by field_simp
    linarith
  have hca : c / a ≤ c / 24 := div_le_div_of_nonneg_left hc0.le (by norm_num) ha
  -- the multiples in `[2c, 1]`
  have k1 : 2 * (1 - 2 * c) * ((1 / a) * M) ≤ 2 * (1 - 2 * c) ^ 2 / a := by
    have : (1 / a) * M ≤ (1 / a) * (1 - 2 * c) := mul_le_mul_of_nonneg_left hM1 (by positivity)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * (1 - 2 * c) by linarith)
    have e : 2 * (1 - 2 * c) * ((1 / a) * (1 - 2 * c)) = 2 * (1 - 2 * c) ^ 2 / a := by ring
    linarith
  -- far red non-multiples
  have k2 : 2 * (1 - 2 * c) * g ≤ c * g := mul_le_mul_of_nonneg_right (by linarith) hg0
  -- the blue mass below `(a/2)(1 − 2c) ≤ c`
  have k3 : (1 - 2 * c) * β₂ ≤ (1 - 2 * c) * β := by
    apply mul_le_mul_of_nonneg_left _ hw0
    have hle : a / 2 * (1 - 2 * c) ≤ c := by
      have : a / 2 * (1 - 2 * c) ≤ a / 2 * (c / a) := mul_le_mul_of_nonneg_left hw (by positivity)
      have e : a / 2 * (c / a) = c / 2 := by field_simp
      linarith
    exact blue_mono hr hle
  have e : 2 * (1 - 2 * c) * ((1 / a) * M + g)
      = 2 * (1 - 2 * c) * ((1 / a) * M) + 2 * (1 - 2 * c) * g := by ring
  have hb1 : 0 ≤ (c / 3) * Bc := mul_nonneg (by linarith) hBc0
  linarith

end AxayC2
