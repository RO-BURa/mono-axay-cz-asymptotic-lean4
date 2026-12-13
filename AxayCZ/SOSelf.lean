/-
  AxayCZ.SOSelf — the c = 1 balance core of Asym (Bal5, bal_core) at a general length L.

  For the self class of ax + ay = cz the sum length is λ = a/c instead of a, while the
  colour weight is still 1/a. The chain of Asym is re-run with half length Y = L/2; the
  near-zero trade-off uses α = 1/(aL), κ = 2/a (scaled phi0_excess).
-/
import Asym.Bal5

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

lemma coef_le_gen {a L c T T₁ : ℝ} (ha : 12 ≤ a) (hL : 12 ≤ L) (hc : 0 < c) (hT : 0 ≤ T)
    (hTT₁ : T ≤ T₁) (hT₁ : T₁ ≤ c / 4) :
    2 * (c / L) * (1 / a) + 2 * T * (1 / a) ≤ 2 / a * (c - T₁) - T₁ / (a * L) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  set u := 1 / L with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 12 := by rw [hu, div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hT₁0 : 0 ≤ T₁ := hT.trans hTT₁
  have key : 2 * (c * u) + 2 * T ≤ 2 * (c - T₁) - T₁ * u := by
    nlinarith [mul_nonneg hu0.le hT₁0, mul_nonneg hu0.le hc.le]
  have e1 : 2 * (c / L) * (1 / a) + 2 * T * (1 / a) = (2 * (c * u) + 2 * T) / a := by
    rw [hu]; field_simp
  have e2 : 2 / a * (c - T₁) - T₁ / (a * L) = (2 * (c - T₁) - T₁ * u) / a := by
    rw [hu]; field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key ha0.le

theorem self_core (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 12 ≤ L)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) :
    (1 / (a * L)) * (2 / a) * c ^ 2 / (2 * (1 / (a * L) + 2 / a))
        + (∫ ω in (L / 2)..(2 * (L / 2)), min (RRe (rd a μ q) (L / 2) ω) (BBe (rd a μ q) (L / 2) ω))
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ E L (rd a μ q) + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L)) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set Y := L / 2 with hYdef
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hak : 1 / a ≤ 1 / 12 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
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
  have hhalf := E_ge_half_ext hr (Y := Y) (by rw [hYdef]; positivity)
  have h2Y : 2 * Y = L := by rw [hYdef]; ring
  rw [h2Y] at hhalf
  have hK : ∀ t ∈ Icc (0:ℝ) (2 * c), Pf r Y ≤ Pf r t := by
    intro t ht
    have := Q_nonneg hr ht.1
    unfold Pf
    have : 2 * Q r Y - Y ≤ -(2 * c) := by rw [hGdef] at hY; linarith
    linarith [ht.2]
  have hid := bal_identity hr hc0.le h2cY hbal hK
  have hfar := far_red_bound hμ hq (by linarith) h2cY hbal
  -- the P₋ errors
  have hTc : T ≤ c := by linarith
  have hE2 := E2_bound hr hT0 hTc (le_of_eq rfl)
  have hE3 := E3_bound hr hT0 hTc hbal (le_of_eq rfl)
  have hPm : ∫ t in (0:ℝ)..(2 * c), max (-Pf r t) 0
      = (∫ t in (0:ℝ)..c, max (-Pf r t) 0) + ∫ t in c..(2 * c), max (-Pf r t) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable 0 c)
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable c (2 * c))).symm
  -- the linear cost
  have hLin := Lin_split hμ hq c (a := a)
  rw [← hrdef] at hLin
  -- Φ₀ and its excess
  set N : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, (1 - μ s) with hN
  set Bq : ℝ → ℝ := fun x => (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) with hBq
  set T₁ := max T (c / L) with hT₁
  have hT₁0 : 0 ≤ T₁ := le_trans hT0 (le_max_left _ _)
  have hT₁c : T₁ ≤ c / 4 := max_le hTc4 (by have := div_le_div12 hL hc0.le; linarith)
  have hts : T₁ ≤ 2 * L * c / (2 * L + 1) := by
    refine hT₁c.trans ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hc0, hL]
  have hexc0 := phi0_excess hμ hL0 hc0.le hT₁0 hts
  have hLa : 0 ≤ L / a := by positivity
  have hexc := mul_le_mul_of_nonneg_left hexc0 hLa
  have hk1' : L / a * (c ^ 2 / (L * (2 * L + 1))
      + (2 / L * (c - T₁) - T₁ / L ^ 2) * ∫ x in (0:ℝ)..T₁, (1 - μ x))
      = (1 / (a * L)) * (2 / a) * c ^ 2 / (2 * (1 / (a * L) + 2 / a))
        + (2 / a * (c - T₁) - T₁ / (a * L)) * ∫ x in (0:ℝ)..T₁, (1 - μ x) := by
    field_simp; ring
  rw [hk1'] at hexc
  have hΦ : (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x) + 2 / a * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
      = L / a * ∫ x in (0:ℝ)..c, (μ x * x / L ^ 2 + 2 / L * (1 - μ x) * (c - x)) := by
    have i1 : IntervalIntegrable (fun x => μ x * x / L ^ 2) volume 0 c :=
      ((ii_col hμ 0 c).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / L ^ 2).continuousOn
        |>.congr (by intro x _; simp only; ring))
    have i2 : IntervalIntegrable (fun x => 2 / L * (1 - μ x) * (c - x)) volume 0 c :=
      (((intervalIntegrable_const.sub (ii_col hμ 0 c)).const_mul (2 / L)).mul_continuousOn
        (by fun_prop : Continuous fun x : ℝ => c - x).continuousOn)
    rw [intervalIntegral.integral_add i1 i2, mul_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · apply intervalIntegral.integral_congr; intro x _; simp only; field_simp
    · apply intervalIntegral.integral_congr; intro x _; simp only; field_simp
  -- blue masses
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
  -- (i) blue multiples near 0: paid by the excess of Φ₀
  have habs1 : 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * T * ((1 / a) * N T)
      ≤ (2 / a * (c - T₁) - T₁ / (a * L)) * N T₁ := by
    have n1 := hNmono (c / L) T₁ (by positivity) (le_max_right _ _)
    have n2 := hNmono T T₁ hT0 (le_max_left _ _)
    have n0 := hN0 (c / L) (by positivity)
    have n0' := hN0 T hT0
    have hcoef := coef_le_gen ha hL hc0 hT0 (le_max_left T (c / L)) hT₁c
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
  -- (ii) blue non-multiples near 0: paid by L_β
  have hwlo := weight_lo hq hc0.le
  have habs2 : 2 * (c / L) * Bq (c / L) + 2 * T * Bq T + (c / 3) * Bq (c / 2)
      ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
    have b1 := hBmono (c / L) (c / 2) (by positivity) (by have := div_le_div12 hL hc0.le; linarith)
    have b2 := hBmono T (c / 2) hT0 (by linarith)
    have b0 := hB0 (c / L) (by positivity)
    have b0' := hB0 T hT0
    have hBc : 0 ≤ Bq (c / 2) := hB0 _ (by positivity)
    have hLw : c * Bq (c / 2) ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
      simp only [hBq]
      have := mul_le_mul_of_nonneg_left hwlo hk1
      have e : 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)
          = 2 * ((1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)) := by ring
      have e2 : c * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
          = 2 * ((1 - 1 / a) * ((c / 2) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))) := by ring
      rw [e, e2]; linarith
    have hca := two_c_div_le hL hc0.le
    have m1 : 2 * (c / L) * Bq (c / L) ≤ 2 * (c / L) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have m2 : 2 * (c / L) * Bq (c / 2) ≤ (c / 6) * Bq (c / 2) := mul_le_mul_of_nonneg_right hca hBc
    have m3 : 2 * T * Bq T ≤ 2 * T * Bq (c / 2) := mul_le_mul_of_nonneg_left b2 (by positivity)
    have m4 : 2 * T * Bq (c / 2) ≤ (c / 2) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hBc
    linarith
  -- (iii) red near 2c: paid by L_μ + L_γ
  have hred2c : c - Q r (2 * c - T)
      = (1 / a) * (∫ s in (2 * c - T)..(2 * c), μ s) + (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s := by
    have h1 : Q r (2 * c) - Q r (2 * c - T) = ∫ s in (2 * c - T)..(2 * c), r s := Q_sub hr _ _
    rw [hrdef, int_rd_split hμ hq] at h1; rw [← hrdef] at h1
    rw [hbal] at h1; linarith
  have habs3 : 2 * T * (c - Q r (2 * c - T))
      ≤ 2 / a * (∫ s in c..(2 * c), μ s * (s - c)) + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
    rw [hred2c]
    have w1 := weight_hi hμ hT0 hTc
    have w2 := weight_hi hq hT0 hTc
    have m1 : 0 ≤ ∫ s in (2 * c - T)..(2 * c), μ s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s)
    have m2 : 0 ≤ ∫ s in (2 * c - T)..(2 * c), q s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s)
    have hTT : T ≤ c - T := by linarith
    have k1 : 2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s)
        ≤ 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s) := by
      have h := mul_le_mul_of_nonneg_right hTT
        (show 0 ≤ 2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s by positivity)
      have e1 : 2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s)
          = T * (2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s) := by ring
      have e2 : 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s)
          = (c - T) * (2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s) := by ring
      linarith
    have k2 : 2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s)
        ≤ 2 * (1 - 1 / a) * ((c - T) * ∫ s in (2 * c - T)..(2 * c), q s) := by
      have h := mul_le_mul_of_nonneg_right hTT
        (show 0 ≤ 2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s by positivity)
      have e1 : 2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s)
          = T * (2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s) := by ring
      have e2 : 2 * (1 - 1 / a) * ((c - T) * ∫ s in (2 * c - T)..(2 * c), q s)
          = (c - T) * (2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s) := by ring
      linarith
    have k3 : 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s) ≤ 2 / a * ∫ s in c..(2 * c), μ s * (s - c) :=
      mul_le_mul_of_nonneg_left w1 (by positivity)
    have k4 : 2 * (1 - 1 / a) * ((c - T) * ∫ s in (2 * c - T)..(2 * c), q s)
        ≤ 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) :=
      mul_le_mul_of_nonneg_left w2 (by positivity)
    have e : 2 * T * ((1 / a) * (∫ s in (2 * c - T)..(2 * c), μ s)
        + (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s)
        = 2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s)
          + 2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s) := by ring
    linarith
  -- (iv) far red: 2cG + G² − 4g²/(1 − 2/a) ≥ c g
  have habs4 := far_coef ha hc0.le hg0 hg hgG
  -- assemble
  have hE1 : 2 * (c / L) * (c / L - Q r (c / L))
      = 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * (c / L) * Bq (c / L) := by rw [hbcA]; ring
  have hE2' : 2 * T * (T - Q r T) = 2 * T * ((1 / a) * N T) + 2 * T * Bq T := by rw [hbT]; ring
  have hE2'' := hE2; rw [hE2'] at hE2''
  have hΦx := hexc; rw [← hΦ] at hΦx
  rw [← hGdef] at hid
  rw [← hgdef] at hfar
  rw [← hrdef] at hfar
  rw [hE1, h2Y]
  simp only [hN, hBq] at habs1 habs2 hE2'' ⊢
  linarith only [hhalf, hid, hfar, hE2'', hE3, hPm, hLin, hΦx, habs1, habs2,
    habs3, habs4]


theorem H_bound_gen (hμ : Col μ) (hq : Col q) (ha : 8 ≤ a) {L c : ℝ} (hL : 8 ≤ L)
    (hc1 : 1 / 3 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hext : ∀ ω ∈ Icc (2 * L * c) L, RRe (rd a μ q) (L / 2) ω ≤ BBe (rd a μ q) (L / 2) ω) :
    (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2
      - 2 * ((1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s))
        * (2 * (1 / 2 - c) - (1 / 2 - c) / L)
      ≤ (∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0)
        + (a / L) * ∫ ω in (L / 2)..(2 * (L / 2)), min (RRe (rd a μ q) (L / 2) ω) (BBe (rd a μ q) (L / 2) ω) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set δ := 1 / 2 - c with hδ
  set Y := L / 2 with hYdef
  have hL0 : 0 < L := by linarith
  have hδ0 : 0 < δ := by linarith
  have hδc : δ ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hg
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  have h2Y : 2 * Y = L := by rw [hYdef]; ring
  have hY0 : 0 ≤ Y := by positivity
  have h2c1 : 2 * c ≤ 1 := by linarith
  have h1Y : 1 ≤ Y := by rw [hYdef]; linarith
  have h2acY : Y + δ ≤ 2 * L * c := by rw [hYdef]; nlinarith
  have h2aca : 2 * L * c ≤ L - δ := by nlinarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg (by linarith)
    (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  -- red mass of r on [2c, ω]
  have hred : ∀ ω, 2 * c ≤ ω → ω ≤ Y → ∫ s in (2 * c)..ω, r s ≤ (ω - 2 * c) / a + g := by
    intro ω h1 h2
    have e : ∫ s in (2 * c)..ω, r s
        = (1 / a) * (∫ s in (2 * c)..ω, μ s) + (1 - 1 / a) * ∫ s in (2 * c)..ω, q s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    have hμle : ∫ s in (2 * c)..ω, μ s ≤ ω - 2 * c := by
      have := intervalIntegral.integral_mono_on h1 (ii_col hμ _ _) intervalIntegrable_const
        (fun s _ => hμ.le_one s)
      simpa using this
    have hqle : ∫ s in (2 * c)..ω, q s ≤ ∫ s in (2 * c)..Y, q s := int_sub_le hq le_rfl h1 h2
    rw [e]
    have : (1 / a) * (∫ s in (2 * c)..ω, μ s) ≤ (1 / a) * (ω - 2 * c) :=
      mul_le_mul_of_nonneg_left hμle (by positivity)
    have : (1 - 1 / a) * (∫ s in (2 * c)..ω, q s) ≤ g := mul_le_mul_of_nonneg_left hqle hk1
    have e2 : (ω - 2 * c) / a = (1 / a) * (ω - 2 * c) := by ring
    linarith
  -- the blue lower bound in the variable p = aω
  set X : ℝ → ℝ := fun p => (1 - 2 / a) * (p / L - 2 * c) with hX
  have hPm : ∀ ω, 2 * c ≤ ω → ω ≤ 1 → X (L * ω) - 2 * g ≤ max (-Pf r ω) 0 := by
    intro ω h1 h2
    have hQ : Q r ω = c + ∫ s in (2 * c)..ω, r s := by
      have h' := Q_sub hr (2 * c) ω; rw [hbal] at h'; linarith
    have hr' := hred ω h1 (by linarith)
    refine le_trans ?_ (le_max_left _ _)
    simp only [hX]
    rw [show L * ω / L = ω by field_simp]
    unfold Pf; rw [hQ]
    have e : 2 * ((ω - 2 * c) / a) = (2 / a) * (ω - 2 * c) := by ring
    nlinarith
  -- W₁ in the variable p, cut at a − δ
  have hW1 : (1 / L) * ∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)
      ≤ ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0 := by
    have hcut : ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * (X (L * ω) - 2 * g)
        ≤ ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0 := by
      have hδa : δ / L ≤ δ := by rw [div_le_iff₀ hL0]; nlinarith
      have hcut1 : 2 * c ≤ 1 - δ / L := by linarith
      have hi1 : IntervalIntegrable (fun ω => (1 - μ (L * ω)) * max (-Pf r ω) 0) volume
          (1 - δ / L) 1 := ii_nu_neg (a := L) hμ hr _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_nu_neg (a := L) hμ hr (2 * c) (1 - δ / L))
        hi1]
      have hδa0 : 0 ≤ δ / L := by positivity
      have hnn : 0 ≤ ∫ ω in (1 - δ / L)..1, (1 - μ (L * ω)) * max (-Pf r ω) 0 :=
        intervalIntegral.integral_nonneg (by linarith) (fun ω _ =>
          mul_nonneg (by linarith [hμ.le_one (L * ω)]) (le_max_right _ _))
      have hmono : ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * (X (L * ω) - 2 * g)
          ≤ ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * max (-Pf r ω) 0 := by
        apply intervalIntegral.integral_mono_on hcut1
        · have hm : Measurable (fun ω => 1 - μ (L * ω)) :=
            measurable_const.sub (hμ.meas.comp (measurable_const_mul L))
          exact (ii_of_bound (C := 1) hm (fun _ => (hμ.compl).abs_le _) _ _).mul_continuousOn
            (by simp only [hX]; fun_prop)
        · exact ii_nu_neg (a := L) hμ hr _ _
        intro ω hω
        exact mul_le_mul_of_nonneg_left (hPm ω hω.1 (by linarith [hω.2, hδa0]))
          (by linarith [hμ.le_one (L * ω)])
      linarith
    have hv : ∫ ω in (2 * c)..(1 - δ / L), (1 - μ (L * ω)) * (X (L * ω) - 2 * g)
        = (1 / L) * ∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g) := by
      rw [intervalIntegral.integral_comp_mul_left (fun p => (1 - μ p) * (X p - 2 * g))
        (ne_of_gt hL0), smul_eq_mul, one_div]
      congr 2
      · ring
      · field_simp
    linarith
  -- the red part: Ext ≥ (2/a) Q(δ) M5
  set M5 := ∫ p in (2 * L * c)..(L - δ), μ p with hM5
  have hExt : (2 / a) * (Q r δ * M5)
      ≤ ∫ ω in Y..(2 * Y), min (RRe r Y ω) (BBe r Y ω) := by
    have hExt1 : ∫ ω in (2 * L * c)..L, RRe r Y ω
        ≤ ∫ ω in Y..(2 * Y), min (RRe r Y ω) (BBe r Y ω) := by
      rw [h2Y]
      have hi := ii_min_RRe hr hY0
      rw [h2Y] at hi
      have hYac : Y ≤ 2 * L * c := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (by rw [uIcc_of_le hYac, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)))
        (hi.mono_set (by rw [uIcc_of_le (by linarith : 2 * L * c ≤ L), uIcc_of_le (by linarith)]; exact Icc_subset_Icc hYac le_rfl))]
      have hnn : 0 ≤ ∫ ω in Y..(2 * L * c), min (RRe r Y ω) (BBe r Y ω) := by
        apply intervalIntegral.integral_nonneg hYac
        intro ω hω
        exact le_min (RRe_nonneg hr hY0 hω.1 (by linarith [hω.2]))
          (RRe_nonneg hr.compl hY0 hω.1 (by linarith [hω.2]))
      have heq : ∫ ω in (2 * L * c)..L, min (RRe r Y ω) (BBe r Y ω)
          = ∫ ω in (2 * L * c)..L, RRe r Y ω := by
        apply intervalIntegral.integral_congr
        intro ω hω
        rw [uIcc_of_le (by linarith)] at hω
        exact min_eq_left (hext ω hω)
      rw [heq]; linarith
    have hExt2 : (2 / a) * ∫ ω in (2 * L * c)..L, ∫ y in (0:ℝ)..δ, r y * μ (ω - y)
        ≤ ∫ ω in (2 * L * c)..L, RRe r Y ω := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact ii_of_bound (C := 2 / a * δ) ((measurable_int_rmu hr hμ 0 δ).const_mul _)
          (fun ω => by
            have hb : |∫ y in (0:ℝ)..δ, r y * μ (ω - y)| ≤ δ := by
              have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (C := 1)
                (f := fun y => r y * μ (ω - y)) (fun y _ => by
                  simpa [Real.norm_eq_abs] using abs_mul_le_one (hr.abs_le y) (hμ.abs_le (ω - y)))
              simpa [Real.norm_eq_abs, abs_of_nonneg hδ0.le] using this
            rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 / a)]
            exact mul_le_mul_of_nonneg_left hb (by positivity)) _ _
      · refine ii_of_bound_on (measurable_RRe hr Y) (by linarith) (C := 3 * Y) (fun ω hω => ?_)
        have hω0 : 0 ≤ ω := by linarith [hω.1]
        have b1 := abs_int_Hk_le hr Y ω hY0
        have r0 := RR_nonneg hr hω0
        have r1 := RR_le hr hω0
        have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
        rw [abs_le] at b1 ⊢
        rw [e1]
        constructor <;> linarith [hω.2]
      intro ω hω
      have h1 : Y ≤ ω := by linarith [hω.1]
      have h2 : ω ≤ 2 * Y := by rw [h2Y]; exact hω.2
      rw [RRe_eq hr hY0 h1 h2]
      have hle : ∫ y in (0:ℝ)..δ, r y * r (ω - y) ≤ ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) :=
        intervalIntegral.integral_mono_interval le_rfl hδ0.le (by linarith [hω.1])
          (Filter.Eventually.of_forall (fun y => mul_nonneg (hr.nonneg _) (hr.nonneg _)))
          (ii_conv hr ω 0 (ω - Y))
      have hpt : ∫ y in (0:ℝ)..δ, r y * μ (ω - y) / a ≤ ∫ y in (0:ℝ)..δ, r y * r (ω - y) := by
        apply intervalIntegral.integral_mono_on hδ0.le
        · exact (ii_of_bound (C := 1) ((hr.meas).mul (hμ.meas.comp (measurable_const.sub measurable_id)))
              (fun y => abs_mul_le_one (hr.abs_le _) (hμ.abs_le _)) 0 δ).div_const a
        · exact ii_conv hr ω 0 δ
        intro y _
        have : μ (ω - y) / a ≤ r (ω - y) := by
          simp only [hrdef, rd]
          have := mul_nonneg hk1 (hq.nonneg (ω - y)); linarith
        have hy := hr.nonneg y
        calc r y * μ (ω - y) / a = r y * (μ (ω - y) / a) := by ring
          _ ≤ r y * r (ω - y) := mul_le_mul_of_nonneg_left this hy
      have e : ∫ y in (0:ℝ)..δ, r y * μ (ω - y) / a = (1 / a) * ∫ y in (0:ℝ)..δ, r y * μ (ω - y) := by
        rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
        intro y _; simp only; ring
      rw [e] at hpt
      have : 2 / a * ∫ y in (0:ℝ)..δ, r y * μ (ω - y) = 2 * ((1 / a) * ∫ y in (0:ℝ)..δ, r y * μ (ω - y)) := by ring
      linarith
    have hExt3 : Q r δ * M5 ≤ ∫ ω in (2 * L * c)..L, ∫ y in (0:ℝ)..δ, r y * μ (ω - y) := by
      rw [rmu_swap hr hμ]
      have hpt : ∀ y ∈ Icc (0:ℝ) δ, r y * M5 ≤ ∫ ω in (2 * L * c)..L, r y * μ (ω - y) := by
        intro y hy
        rw [intervalIntegral.integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (hr.nonneg y)
        rw [intervalIntegral.integral_comp_sub_right (fun x => μ x) y]
        exact int_sub_le hμ (by linarith [hy.1]) h2aca (by linarith [hy.2])
      have hii : IntervalIntegrable (fun y => ∫ ω in (2 * L * c)..L, r y * μ (ω - y)) volume 0 δ := by
        have hm : Measurable (fun y => ∫ ω in (2 * L * c)..L, r y * μ (ω - y)) :=
          measurable_int_const (F := fun y ω => r y * μ (ω - y))
            ((hr.meas.comp measurable_fst).mul (hμ.meas.comp (measurable_snd.sub measurable_fst))) _ _
        exact ii_of_bound (C := L) hm (fun y => by
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2 * L * c) (b := L)
            (C := 1) (f := fun ω => r y * μ (ω - y)) (fun ω _ => by
              simpa [Real.norm_eq_abs] using abs_mul_le_one (hr.abs_le y) (hμ.abs_le (ω - y)))
          rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith : (0:ℝ) ≤ L - 2 * L * c)] at this
          have h0 : 0 ≤ 2 * L * c := by positivity
          calc |∫ ω in (2 * L * c)..L, r y * μ (ω - y)| ≤ 1 * (L - 2 * L * c) := by
                simpa [Real.norm_eq_abs] using this
            _ ≤ L := by linarith) _ _
      have := intervalIntegral.integral_mono_on hδ0.le ((ii_col hr 0 δ).mul_const M5) hii hpt
      rw [intervalIntegral.integral_mul_const] at this
      unfold Q; exact this
    have : (2 / a) * (Q r δ * M5)
        ≤ (2 / a) * ∫ ω in (2 * L * c)..L, ∫ y in (0:ℝ)..δ, r y * μ (ω - y) :=
      mul_le_mul_of_nonneg_left hExt3 (by positivity)
    linarith
  -- Q(δ) ≥ (1 − 1/a)δ − Bd
  have hQd : (1 - 1 / a) * δ - Bd ≤ Q r δ := by
    have e : Q r δ = (1 / a) * (∫ s in (0:ℝ)..δ, μ s) + (1 - 1 / a) * ∫ s in (0:ℝ)..δ, q s := by
      unfold Q
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    have e2 : ∫ s in (0:ℝ)..δ, (1 - q s) = δ - ∫ s in (0:ℝ)..δ, q s := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hq _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have hμ0 : 0 ≤ ∫ s in (0:ℝ)..δ, μ s := intervalIntegral.integral_nonneg hδ0.le (fun s _ => hμ.nonneg s)
    rw [e, hBd, e2]
    have : 0 ≤ (1 / a) * ∫ s in (0:ℝ)..δ, μ s := mul_nonneg (by positivity) hμ0
    nlinarith
  -- combine pointwise on [2Lc, L − δ]
  have hXle : ∀ p, p ≤ L - δ → X p ≤ 2 * ((1 - 1 / a) * δ) := by
    intro p hp
    simp only [hX]
    have k0 : p / L ≤ (L - δ) / L := div_le_div_of_nonneg_right hp hL0.le
    have e2 : (L - δ) / L = 1 - δ / L := by field_simp
    have hk2 : 0 ≤ 1 - 2 / a := by
      have : 2 / a ≤ 1 := by rw [div_le_iff₀ ha0]; linarith
      linarith
    have : (1 - 2 / a) * (p / L - 2 * c) ≤ (1 - 2 / a) * (2 * δ) := by
      apply mul_le_mul_of_nonneg_left _ hk2
      have : 0 ≤ δ / L := by positivity
      linarith
    have : (1 - 2 / a) * (2 * δ) ≤ 2 * ((1 - 1 / a) * δ) := by
      have e1 : (1 - 2 / a) * (2 * δ) = 2 * δ - 4 * (δ / a) := by ring
      have e2 : 2 * ((1 - 1 / a) * δ) = 2 * δ - 2 * (δ / a) := by ring
      have : 0 ≤ δ / a := by positivity
      linarith
    linarith
  have hiXg : IntervalIntegrable (fun p => (1 - μ p) * (X p - 2 * g)) volume (2 * L * c) (L - δ) :=
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hμ _ _)).mul_continuousOn
      (by simp only [hX]; fun_prop)
  have hmix : ∫ p in (2 * L * c)..(L - δ), (X p - 2 * g - 2 * Bd)
      ≤ (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5 := by
    have hsplit : (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5
        = ∫ p in (2 * L * c)..(L - δ), ((1 - μ p) * (X p - 2 * g) + 2 * Q r δ * μ p) := by
      rw [intervalIntegral.integral_add hiXg ((ii_col hμ _ _).const_mul _),
        intervalIntegral.integral_const_mul]
    rw [hsplit]
    apply intervalIntegral.integral_mono_on h2aca
    · simp only [hX]; exact (by fun_prop : Continuous fun p =>
        (1 - 2 / a) * (p / L - 2 * c) - 2 * g - 2 * Bd).intervalIntegrable _ _
    · exact hiXg.add ((ii_col hμ _ _).const_mul _)
    intro p hp
    have hm0 := hμ.nonneg p
    have hm1 := hμ.le_one p
    have hXp := hXle p hp.2
    have h2 : X p - 2 * g ≤ 2 * Q r δ + 2 * Bd := by linarith
    nlinarith
  have hXval : ∫ p in (2 * L * c)..(L - δ), (X p - 2 * g - 2 * Bd)
      = L * ((1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L)) := by
    have e : ∀ p, X p - 2 * g - 2 * Bd
        = ((1 - 2 / a) / L) * p + (-(1 - 2 / a) * (2 * c) - 2 * g - 2 * Bd) := by
      intro p; simp only [hX]; ring
    simp_rw [e]
    rw [int_affine]
    rw [hδ]; field_simp; ring
  -- assemble
  have hfin : L * ((1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L))
      ≤ (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5 := by
    rw [← hXval]; exact hmix
  have : (1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L)
      ≤ (1 / L) * ((∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5) := by
    have h := mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ) ≤ 1 / L)
    have e : (1 / L) * (L * ((1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L)))
        = (1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / L) := by
      field_simp
    linarith
  have e : (1 / L) * ((∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5)
      = (1 / L) * (∫ p in (2 * L * c)..(L - δ), (1 - μ p) * (X p - 2 * g))
        + (a / L) * ((2 / a) * (Q r δ * M5)) := by
    field_simp
  rw [e] at this
  have hQM : 0 ≤ (2 / a) * (Q r δ * M5) := by
    have := Q_nonneg hr hδ0.le
    have hM : 0 ≤ M5 := intervalIntegral.integral_nonneg h2aca (fun s _ => hμ.nonneg s)
    positivity
  have hExtL := mul_le_mul_of_nonneg_left hExt (by positivity : (0:ℝ) ≤ a / L)
  linarith

/-- the trade-off constant of `self_core` in closed form -/
lemma self_const {a L c : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (1 / (a * L)) * (2 / a) * c ^ 2 / (2 * (1 / (a * L) + 2 / a)) = c ^ 2 / (a * (2 * L + 1)) := by
  field_simp; ring

/-- **Self-class Proposition G′, `c < 1/2`, at length `L`**: the c = 1 bound
  `c²/(a(2a+1)) + (1 − 2/a)(2δ − δ/a)²/2` with the sum length `L` in place of `a`; the
  half-red deficit carries the weight `L/a` (= 1/c for the self class of ax + ay = cz). -/
theorem self_G_lt (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 12 ≤ L) (hLa : L ≤ a)
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * L * c) L, RRe (rd a μ q) (L / 2) ω ≤ BBe (rd a μ q) (L / 2) ω) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
      ≤ E L (rd a μ q) + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L))
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := self_core hμ hq ha hL hc hbal hY hβ hg
  rw [self_const ha0 hL0] at hcore
  have hH := H_bound_gen hμ hq (by linarith) (by linarith) (by linarith) hc2 hbal hext
  have hLa0 : 0 ≤ L / a := by positivity
  have hLa1 : L / a ≤ 1 := by rw [div_le_one ha0]; exact hLa
  have hH' := mul_le_mul_of_nonneg_left hH hLa0
  set δ := 1 / 2 - c with hδdef
  set Ext := ∫ ω in (L / 2)..(2 * (L / 2)), min (RRe (rd a μ q) (L / 2) ω) (BBe (rd a μ q) (L / 2) ω)
    with hExt
  set W1 := ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 with hW1
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s with hgdef
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  set w := 2 * δ - δ / L with hw
  set D := (1 - 2 / a) * w ^ 2 / 2 with hD
  have hδ0 : 0 < δ := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hg0 : 0 ≤ g := by
    have h2c : 2 * c ≤ L / 2 := by
      have := Q_nonneg hr (show (0:ℝ) ≤ L / 2 by positivity); linarith
    exact mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  have hBdc : Bd ≤ Bc := mul_le_mul_of_nonneg_left
    (int_sub_le (μ := fun s => 1 - q s) hq.compl le_rfl hδ0.le (by linarith)) hk1
  have hw0 : 0 ≤ w := by
    have : δ / L ≤ δ := by rw [div_le_iff₀ hL0]; nlinarith
    linarith
  have hw2 : w ≤ 2 * δ := by have : 0 ≤ δ / L := by positivity
                             linarith
  have hBc0 : 0 ≤ Bc := le_trans hBd0 hBdc
  have k1 : 2 * g * w ≤ c * g := by
    have h := mul_le_mul_of_nonneg_right (show 2 * w ≤ c by linarith) hg0
    linarith only [h]
  have k2 : 2 * Bd * w ≤ (c / 3) * Bc := by
    have h1 := mul_le_mul hBdc hw2 hw0 hBc0
    have h2 := mul_le_mul_of_nonneg_right (show 4 * δ ≤ c / 3 by linarith) hBc0
    linarith only [h1, h2]
  have hErr0 : 0 ≤ 2 * (g + Bd) * w := mul_nonneg (by linarith) hw0
  have hErr : (L / a) * (2 * (g + Bd) * w) ≤ 2 * (g + Bd) * w := by
    have := mul_le_mul_of_nonneg_right hLa1 hErr0; linarith only [this]
  have e1 : L / a * (D - 2 * (g + Bd) * w) = L / a * D - L / a * (2 * (g + Bd) * w) := by ring
  have e2 : L / a * (W1 + a / L * Ext) = L / a * W1 + Ext := by field_simp
  rw [e1, e2] at hH'
  have e3 : 2 * (g + Bd) * w = 2 * g * w + 2 * Bd * w := by ring
  linarith only [hH', hcore, hErr, e3, k1, k2]

/-- **Self-class Proposition G′, `c ≥ 1/2` side, at length `L`**: the c = 1 bound `c²/(a(2a+1))`
  with the sum length `L` in place of `a` (no deficit term). -/
theorem self_G_ge (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 12 ≤ L)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) :
    c ^ 2 / (a * (2 * L + 1))
      ≤ E L (rd a μ q) + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hcore := self_core hμ hq ha hL hc hbal hY hβ hg
  rw [self_const ha0 hL0] at hcore
  have hY0 : 0 ≤ L / 2 := by positivity
  have hext : 0 ≤ ∫ ω in (L / 2)..(2 * (L / 2)),
      min (RRe (rd a μ q) (L / 2) ω) (BBe (rd a μ q) (L / 2) ω) :=
    intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
      le_min (RRe_nonneg hr hY0 hω.1 hω.2) (RRe_nonneg hr.compl hY0 hω.1 hω.2))
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  have hb2 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s) := by
    have h2c : 2 * c ≤ L / 2 := by
      have := Q_nonneg hr hY0; linarith
    exact mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  linarith only [hcore, hext, hb1, hb2]

end Asym
