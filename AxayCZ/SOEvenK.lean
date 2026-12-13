/-
  AxayCZ.SOEvenK — the self chain with window weight `k/(aL)`.

  For even c the tied colour of T₃ gives the self classes the weight `(μ₀ + μ_h)/c = 2μ̄/c`,
  twice the odd weight `1/c`. The self core `self_core_gen` uses the window weight `1/(aL)`
  only through the excess of Φ₀ at length `L`; running that excess at length `L/k` gives the
  window weight `k/(aL)` and the trade-off `kc²/(a(2L + k))` (for `k = 2`: `c²/(a(L + 1))`).
-/
import AxayCZ.SOSelfG

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

lemma coef_le_xK {a L c T T₁ k : ℝ} (ha : 12 ≤ a) (hL : 60 ≤ L) (hc : 2 / 5 ≤ c) (hT : 0 ≤ T)
    (hTc : T ≤ c / 4) (hk0 : 0 < k) (hk2 : k ≤ 2) (hT₁ : T₁ = max T ((c + 1) / L)) :
    2 * k * (c / L) * (1 / a) + 2 * T * (1 / a) + 2 * (1 / L) * (1 / a)
      ≤ 2 / a * (c - T₁) - k * T₁ / (a * L) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  set u := 1 / L with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 60 := by rw [hu, div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hcu : (c + 1) / L = (c + 1) * u := by rw [hu]; ring
  rw [hcu] at hT₁
  have h2k : 0 ≤ 2 - k := by linarith
  have key : 2 * k * c * u + 2 * u + 2 * T ≤ 2 * (c - T₁) - k * T₁ * u := by
    rcases le_total T ((c + 1) * u) with h | h
    · have e : T₁ = (c + 1) * u := by rw [hT₁]; exact max_eq_right h
      rw [e]
      nlinarith [mul_nonneg h2k (mul_nonneg (by linarith : (0:ℝ) ≤ c) hu0.le),
        mul_nonneg h2k (mul_nonneg (by linarith : (0:ℝ) ≤ c + 1) (mul_nonneg hu0.le hu0.le)),
        mul_nonneg hu0.le hu0.le, mul_nonneg hu0.le (by linarith : (0:ℝ) ≤ c + 1),
        mul_nonneg (mul_nonneg hu0.le hu0.le) (by linarith : (0:ℝ) ≤ c + 1),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 60 - u) (by linarith : (0:ℝ) ≤ c + 1),
        mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 60 - u) hu0.le) (by linarith : (0:ℝ) ≤ c + 1)]
    · have e : T₁ = T := by rw [hT₁]; exact max_eq_left h
      rw [e]
      nlinarith [mul_nonneg h2k (mul_nonneg (by linarith : (0:ℝ) ≤ c) hu0.le),
        mul_nonneg h2k (mul_nonneg hT hu0.le), mul_nonneg hu0.le hT,
        mul_nonneg hu0.le (by linarith : (0:ℝ) ≤ c + 1),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 60 - u) (by linarith : (0:ℝ) ≤ c + 1),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 60 - u) hT]
  have e1 : 2 * k * (c / L) * (1 / a) + 2 * T * (1 / a) + 2 * (1 / L) * (1 / a)
      = (2 * k * c * u + 2 * u + 2 * T) / a := by rw [hu]; field_simp; ring
  have e2 : 2 / a * (c - T₁) - k * T₁ / (a * L) = (2 * (c - T₁) - k * T₁ * u) / a := by
    rw [hu]; field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key ha0.le

/-- `self_core_gen` with window weight `k/(aL)`, `0 < k ≤ 2`, and `k` times the blue-near-0
  slack at `c/L` -/
theorem self_core_genK (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c k : ℝ} (hL : 60 ≤ L)
    (hk0 : 0 < k) (hk2 : k ≤ 2)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) {X Out : ℝ}
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X) :
    (k / (a * L)) * (2 / a) * c ^ 2 / (2 * (k / (a * L) + 2 / a))
        + Out
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
        + (2 / 3) * (2 / a * (∫ s in c..(2 * c), μ s * (s - c))
            + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c))
      ≤ X + (k / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * k * (c / L) * (c / L - Q (rd a μ q) (c / L))
        - 2 * (1 / L) * (1 / L - Q (rd a μ q) (1 / L)) := by
  have hL12 : 12 ≤ L := by linarith
  have hL48 : 48 ≤ L := by linarith
  have hkne : k ≠ 0 := hk0.ne'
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
  have hhalf := hX
  have h2Y : 2 * Y = L := by rw [hYdef]; ring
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
  set T₁ := max T ((c + 1) / L) with hT₁
  have hT₁0 : 0 ≤ T₁ := le_trans hT0 (le_max_left _ _)
  have hT₁c : T₁ ≤ c / 4 := max_le hTc4 (by
    have : (c + 1) / L ≤ (c + 1) / 48 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL48
    linarith)
  set L' := L / k with hL'
  have hL'30 : 30 ≤ L' := by rw [hL', le_div_iff₀ hk0]; nlinarith only [hk2, hL, hk0]
  have hL'0 : 0 < L' := by linarith
  have hts : T₁ ≤ 2 * L' * c / (2 * L' + 1) := by
    refine hT₁c.trans ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hc0, hL'30]
  have hexc0 := phi0_excess hμ hL'0 hc0.le hT₁0 hts
  have hLa : 0 ≤ L' / a := by positivity
  have hexc := mul_le_mul_of_nonneg_left hexc0 hLa
  have hk1' : L' / a * (c ^ 2 / (L' * (2 * L' + 1))
      + (2 / L' * (c - T₁) - T₁ / L' ^ 2) * ∫ x in (0:ℝ)..T₁, (1 - μ x))
      = (k / (a * L)) * (2 / a) * c ^ 2 / (2 * (k / (a * L) + 2 / a))
        + (2 / a * (c - T₁) - k * T₁ / (a * L)) * ∫ x in (0:ℝ)..T₁, (1 - μ x) := by
    rw [hL']; field_simp; ring
  rw [hk1'] at hexc
  have hΦ : (k / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x) + 2 / a * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
      = L' / a * ∫ x in (0:ℝ)..c, (μ x * x / L' ^ 2 + 2 / L' * (1 - μ x) * (c - x)) := by
    have i1 : IntervalIntegrable (fun x => μ x * x / L' ^ 2) volume 0 c :=
      ((ii_col hμ 0 c).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / L' ^ 2).continuousOn
        |>.congr (by intro x _; simp only; ring))
    have i2 : IntervalIntegrable (fun x => 2 / L' * (1 - μ x) * (c - x)) volume 0 c :=
      (((intervalIntegrable_const.sub (ii_col hμ 0 c)).const_mul (2 / L')).mul_continuousOn
        (by fun_prop : Continuous fun x : ℝ => c - x).continuousOn)
    rw [intervalIntegral.integral_add i1 i2, mul_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · apply intervalIntegral.integral_congr; intro x _; simp only; rw [hL']; field_simp
    · apply intervalIntegral.integral_congr; intro x _; simp only; rw [hL']; field_simp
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
  have habs1 : 2 * k * (c / L) * ((1 / a) * N (c / L)) + 2 * T * ((1 / a) * N T)
      + 2 * (1 / L) * ((1 / a) * N (1 / L))
      ≤ (2 / a * (c - T₁) - k * T₁ / (a * L)) * N T₁ := by
    have hu1 : c / L ≤ (c + 1) / L := div_le_div_of_nonneg_right (by linarith) hL0.le
    have hu2 : 1 / L ≤ (c + 1) / L := div_le_div_of_nonneg_right (by linarith) hL0.le
    have n1 := hNmono (c / L) T₁ (by positivity) (hu1.trans (le_max_right _ _))
    have n1' := hNmono (1 / L) T₁ (by positivity) (hu2.trans (le_max_right _ _))
    have n2 := hNmono T T₁ hT0 (le_max_left _ _)
    have hNT : 0 ≤ N T₁ := hN0 T₁ hT₁0
    have hcoef := coef_le_xK ha hL hc hT0 hTc4 hk0 hk2 hT₁
    have m1 : 2 * k * (c / L) * (1 / a) * N (c / L) ≤ 2 * k * (c / L) * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m1' : 2 * (1 / L) * (1 / a) * N (1 / L) ≤ 2 * (1 / L) * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n1' (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef hNT
    have e3 : (2 * k * (c / L) * (1 / a) + 2 * T * (1 / a) + 2 * (1 / L) * (1 / a)) * N T₁
        = 2 * k * (c / L) * (1 / a) * N T₁ + 2 * T * (1 / a) * N T₁ + 2 * (1 / L) * (1 / a) * N T₁ := by ring
    have e4 : 2 * k * (c / L) * ((1 / a) * N (c / L)) + 2 * T * ((1 / a) * N T)
      + 2 * (1 / L) * ((1 / a) * N (1 / L))
        = 2 * k * (c / L) * (1 / a) * N (c / L) + 2 * T * (1 / a) * N T + 2 * (1 / L) * (1 / a) * N (1 / L) := by ring
    rw [e4]; linarith
  -- (ii) blue non-multiples near 0: paid by L_β
  have hwlo := weight_lo hq hc0.le
  have habs2 : 2 * k * (c / L) * Bq (c / L) + 2 * T * Bq T + 2 * (1 / L) * Bq (1 / L) + (c / 3) * Bq (c / 2)
      ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
    have b1 := hBmono (c / L) (c / 2) (by positivity) (by have := div_le_div12 hL12 hc0.le; linarith)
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
    have hu : 1 / L ≤ c / 2 := by
      have : 1 / L ≤ 1 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL48
      linarith
    have b1' := hBmono (1 / L) (c / 2) (by positivity) hu
    have hca : 2 * k * (c / L) + 2 * (1 / L) ≤ c / 6 := by
      have hcL : 0 ≤ c / L := by positivity
      have hk' : 2 * k * (c / L) ≤ 4 * (c / L) :=
        mul_le_mul_of_nonneg_right (by linarith : 2 * k ≤ 4) hcL
      have e : 4 * (c / L) + 2 * (1 / L) = (4 * c + 2) / L := by ring
      have : (4 * c + 2) / L ≤ (4 * c + 2) / 60 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hL
      linarith
    have m1 : 2 * k * (c / L) * Bq (c / L) ≤ 2 * k * (c / L) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have m1' : 2 * (1 / L) * Bq (1 / L) ≤ 2 * (1 / L) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1' (by positivity)
    have m2 : (2 * k * (c / L) + 2 * (1 / L)) * Bq (c / 2) ≤ (c / 6) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_right hca hBc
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
  have habs3 : 3 * (2 * T * (c - Q r (2 * c - T)))
      ≤ 2 / a * (∫ s in c..(2 * c), μ s * (s - c)) + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
    rw [hred2c]
    have w1 := weight_hi hμ hT0 hTc
    have w2 := weight_hi hq hT0 hTc
    have m1 : 0 ≤ ∫ s in (2 * c - T)..(2 * c), μ s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s)
    have m2 : 0 ≤ ∫ s in (2 * c - T)..(2 * c), q s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s)
    have hTT : 3 * T ≤ c - T := by linarith
    have k1 : 3 * (2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s))
        ≤ 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s) := by
      have h := mul_le_mul_of_nonneg_right hTT
        (show 0 ≤ 2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s by positivity)
      have e1 : 3 * (2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s))
          = (3 * T) * (2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s) := by ring
      have e2 : 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s)
          = (c - T) * (2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s) := by ring
      linarith
    have k2 : 3 * (2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s))
        ≤ 2 * (1 - 1 / a) * ((c - T) * ∫ s in (2 * c - T)..(2 * c), q s) := by
      have h := mul_le_mul_of_nonneg_right hTT
        (show 0 ≤ 2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s by positivity)
      have e1 : 3 * (2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s))
          = (3 * T) * (2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s) := by ring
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
  have hE1 : 2 * k * (c / L) * (c / L - Q r (c / L))
      = 2 * k * (c / L) * ((1 / a) * N (c / L)) + 2 * k * (c / L) * Bq (c / L) := by rw [hbcA]; ring
  have hE2' : 2 * T * (T - Q r T) = 2 * T * ((1 / a) * N T) + 2 * T * Bq T := by rw [hbT]; ring
  have hE2'' := hE2; rw [hE2'] at hE2''
  have hΦx := hexc; rw [← hΦ] at hΦx
  rw [← hGdef] at hid
  rw [← hgdef] at hfar
  rw [← hrdef] at hfar
  have hE4 : 2 * (1 / L) * (1 / L - Q r (1 / L))
      = 2 * (1 / L) * ((1 / a) * N (1 / L)) + 2 * (1 / L) * Bq (1 / L) := by
    rw [blue_split hμ hq (1 / L)]; ring
  rw [hE1, hE4]
  simp only [hN, hBq] at habs1 habs2 hE2'' ⊢
  linarith only [hhalf, hid, hfar, hE2'', hE3, hPm, hLin, hΦx, habs1, habs2,
    habs3, habs4]





lemma self_constK {a L c k : ℝ} (ha : 0 < a) (hL : 0 < L) (hk : 0 < k) :
    (k / (a * L)) * (2 / a) * c ^ 2 / (2 * (k / (a * L) + 2 / a)) = k * c ^ 2 / (a * (2 * L + k)) := by
  field_simp; ring

/-- `self_G_ge_gen_g` with window weight `k/(aL)` -/
theorem self_G_ge_genK_g (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c k : ℝ} (hL : 60 ≤ L)
    (hk0 : 0 < k) (hk2 : k ≤ 2)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) {X Out : ℝ} (hOut : 0 ≤ Out)
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X) :
    k * c ^ 2 / (a * (2 * L + k)) + RedLin a μ q c + BlueOne a L μ q
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ X + (k / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * k * (c / L) * (c / L - Q (rd a μ q) (c / L)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hcore := self_core_genK hμ hq ha hL hk0 hk2 hc hbal hY hβ hg hX
  rw [self_constK ha0 hL0 hk0] at hcore
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  unfold RedLin BlueOne
  linarith only [hcore, hOut, hb1]

/-- `self_G_lt_gen_g` with window weight `k/(aL)` -/
theorem self_G_lt_genK_g (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c k : ℝ} (hL : 60 ≤ L)
    (hk0 : 0 < k) (hk2 : k ≤ 2)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    {X Out : ℝ}
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X)
    (hH : (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2
      - 2 * ((1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s))
        * (2 * (1 / 2 - c) - (1 / 2 - c) / L)
      ≤ (∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0) + (a / L) * Out) :
    k * c ^ 2 / (a * (2 * L + k)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a μ q c + BlueOne a L μ q
        + (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ X + (k / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * k * (c / L) * (c / L - Q (rd a μ q) (c / L))
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := self_core_genK hμ hq ha hL hk0 hk2 hc hbal hY hβ hg hX
  rw [self_constK ha0 hL0 hk0] at hcore
  have hLa0 : 0 ≤ L / a := by positivity
  have hLa1 : L / a ≤ 1 := by rw [div_le_one ha0]; exact hLa
  have hH' := mul_le_mul_of_nonneg_left hH hLa0
  set δ := 1 / 2 - c with hδdef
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
  have k1 : 2 * g * w ≤ (c / 2) * g := by
    have h := mul_le_mul_of_nonneg_right (show 2 * w ≤ c / 2 by linarith) hg0
    linarith only [h]
  have k2 : 2 * Bd * w ≤ (c / 3) * Bc := by
    have h1 := mul_le_mul hBdc hw2 hw0 hBc0
    have h2 := mul_le_mul_of_nonneg_right (show 4 * δ ≤ c / 3 by linarith) hBc0
    linarith only [h1, h2]
  have hErr0 : 0 ≤ 2 * (g + Bd) * w := mul_nonneg (by linarith) hw0
  have hErr : (L / a) * (2 * (g + Bd) * w) ≤ 2 * (g + Bd) * w := by
    have := mul_le_mul_of_nonneg_right hLa1 hErr0; linarith only [this]
  have e1 : L / a * (D - 2 * (g + Bd) * w) = L / a * D - L / a * (2 * (g + Bd) * w) := by ring
  have e2 : L / a * (W1 + a / L * Out) = L / a * W1 + Out := by field_simp
  rw [e1, e2] at hH'
  have e3 : 2 * (g + Bd) * w = 2 * g * w + 2 * Bd * w := by ring
  unfold RedLin BlueOne
  linarith only [hH', hcore, hErr, e3, k1, k2]

/-- scaling a `1/A`-weighted inequality by `k` -/
lemma scaleK {k A I B W : ℝ} (hk : 0 ≤ k) (h : (1 / A) * I - B ≤ W) :
    (k / A) * I - k * B ≤ k * W := by
  have := mul_le_mul_of_nonneg_left h hk
  have e : k * ((1 / A) * I - B) = (k / A) * I - k * B := by ring
  linarith

end Asym

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

/-- **even c, γ ≥ ½, link form, window weight `k/(aL)`** -/
theorem self_G_ge_link_evenK_g (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c k : ℝ} (hL : 60 ≤ L) (hk0 : 0 < k) (hk2 : k ≤ 2)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8) :
    k * c ^ 2 / (a * (2 * L + k)) + RedLin a (avg μ0 μ1) (avg q0 q1) c
        + BlueOne a L (avg μ0 μ1) (avg q0 q1)
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1)
        + k * (L / a) * ∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
            * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hX := half_even hμ0 hq0 hμ1 hq1 ha1 hL0
  have hOut := int_min_RRe2_nonneg (Col.rd ha1 hμ0 hq0) (Col.rd ha1 hμ1 hq1)
    (Y := L / 2) (by positivity)
  have h1 := self_G_ge_genK_g (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha hL hk0 hk2 hc hbal hY hβ hg hOut hX
  have h2 := self_W0 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) (by linarith) (by linarith) hLa
    (by linarith : (0:ℝ) ≤ c)
  have h3 := scaleK hk0.le h2
  linarith only [h1, h3]

/-- **even c, γ < ½, link form, window weight `k/(aL)`** -/
theorem self_G_lt_link_evenK_g (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c k : ℝ} (hL : 200 ≤ L) (hk0 : 0 < k) (hk2 : k ≤ 2)
    (hLa : L ≤ a)
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8)
    (hG : Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) ≤ c + 1)
    (hE : E2 L (rd a μ0 q0) (rd a μ1 q1) ≤ 1) :
    k * c ^ 2 / (a * (2 * L + k)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a (avg μ0 μ1) (avg q0 q1) c + BlueOne a L (avg μ0 μ1) (avg q0 q1)
        + (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1)
        + k * (L / a) * (∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
            * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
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
  have h1 := self_G_lt_genK_g (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha (by linarith) hk0 hk2 hLa hc hc2 hδ
    hbal hY hβ hg hX hH
  have h2 := self_W0 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) (by linarith) (by linarith) hLa
    (by linarith : (0:ℝ) ≤ c)
  have h3 := scaleK hk0.le h2
  linarith only [h1, h3]

end AxayC2
