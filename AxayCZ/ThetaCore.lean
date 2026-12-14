/-
  AxayCZ.ThetaCore — the core of Proposition 12.8″ (section 23 of the c ≥ 3 notes).
  Prepared with an AI Assistant.

  `C2X2.bal_core5L` (c = 2) with the z-colour weight `θ` put on the z-role term:
  `J ≥ θc²/(2L² + θ(a − 1)) + W₁ + Out + (c/3)B(c/2) + c·g + (c/(2a))N(c/2) + θ(2c/L − 2β)M₂`
  for any geometric length `L ≥ 12` and `0 < θ ≤ 1`.  The z-role weight `θ/L²` is the c = 2 weight
  at the length `L/√θ` (`phi5L_excess` there); every other z-role term carries a factor `θ`.  The
  two coefficient inequalities of the c = 2 proof (`coef5L`, `coefM`), which used `a/2 ≤ L ≤ a`,
  are hypotheses here; for `L = a/c`, `θ = s/c` they hold when `a ≥ a₀(c)` and
  `β ≤ scγ/(2a(1 + s))` roughly (section 54).
-/
import AxayCZ.C2X2

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 2000000 in
/-- **the θ-core of Proposition 12.8″** (case A): geometric length `L`, z-colour weight `θ`;
  the two coefficient conditions are kept as hypotheses (`hcoef5`, `hcoefM`). -/
theorem bal_core5Lθ (hμ : Col μ) (hq : Col q) (ha : 24 ≤ a) {L c top θ : ℝ}
    (hL12 : 12 ≤ L) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ8 : c - Q (rd a μ q) c ≤ c / 8)
    (hcoef5 : θ * (2 * (c / L) * (1 / a)) + 2 * (2 * (c - Q (rd a μ q) c)) * (1 / a) + c / (2 * a)
      ≤ 2 / a * (c - c / 2) - θ * (c / 2 / L ^ 2))
    (hcoefM : 2 * (a / (a - 1)) * (c - Q (rd a μ q) c) * (1 / a)
      ≤ θ * ((c / L - 2 * (c - Q (rd a μ q) c)) * (1 / L)))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    (htop1 : 2 * c ≤ top) {X Out W1 J : ℝ}
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X)
    (hJ : X + θ * (∫ ω in (0:ℝ)..(top / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0) + W1 ≤ J) :
    θ * c ^ 2 / (2 * L ^ 2 + θ * (a - 1)) + W1 + Out
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
        + c / (2 * a) * (∫ s in (0:ℝ)..(c / 2), (1 - μ s))
        + θ * ((2 * c / L - 2 * (top / L - Q (rd a μ q) (top / L))) * ((1 / L) * ∫ x in (2 * c)..top, μ x))
      ≤ J := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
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
  have hβ : β ≤ c / 8 := hβ8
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
  set Lz := L / Real.sqrt θ with hLzdef
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
  have hLz0 : 0 < Lz := div_pos hL0 hsθ
  have hLz2 : Lz ^ 2 = L ^ 2 / θ := by rw [hLzdef, div_pow, Real.sq_sqrt hθ0.le]
  have hexc := phi5L_excess hμ (by linarith : (1:ℝ) < a) hLz0 hc0.le (T₁ := c / 2) (by positivity)
    (by linarith)
  rw [hLz2] at hexc
  have hΦ : θ * ((1 / L) * (∫ x in (0:ℝ)..c, μ x * (x / L)))
        + 2 / a * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
      = ∫ x in (0:ℝ)..c, (μ x * x / (L ^ 2 / θ) + 2 / a * (1 - μ x) * (c - x)) := by
    have i1 : IntervalIntegrable (fun x => μ x * x / (L ^ 2 / θ)) volume 0 c :=
      ((ii_col hμ 0 c).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / (L ^ 2 / θ)).continuousOn
        |>.congr (by intro x _; simp only; ring))
    have i2 : IntervalIntegrable (fun x => 2 / a * (1 - μ x) * (c - x)) volume 0 c :=
      (((intervalIntegrable_const.sub (ii_col hμ 0 c)).const_mul (2 / a)).mul_continuousOn
        (by fun_prop : Continuous fun x : ℝ => c - x).continuousOn)
    rw [intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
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
  -- (i) blue multiples near 0
  have habs1 : θ * (2 * (c / L) * ((1 / a) * N (c / L))) + 2 * T * ((1 / a) * N T)
        + c / (2 * a) * N (c / 2)
      ≤ (2 / a * (c - c / 2) - θ * (c / 2 / L ^ 2)) * N (c / 2) := by
    have n1 := hNmono (c / L) (c / 2) (by positivity) hcL
    have n2 := hNmono T (c / 2) hT0 (by linarith)
    have hNT : 0 ≤ N (c / 2) := hN0 _ (by positivity)
    have m1 : θ * (2 * (c / L) * (1 / a)) * N (c / L) ≤ θ * (2 * (c / L) * (1 / a)) * N (c / 2) :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N (c / 2) :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef5 hNT
    have e1 : θ * (2 * (c / L) * ((1 / a) * N (c / L))) = θ * (2 * (c / L) * (1 / a)) * N (c / L) := by
      ring
    have e2 : 2 * T * ((1 / a) * N T) = 2 * T * (1 / a) * N T := by ring
    have e3 : (θ * (2 * (c / L) * (1 / a)) + 2 * T * (1 / a) + c / (2 * a)) * N (c / 2)
        = θ * (2 * (c / L) * (1 / a)) * N (c / 2) + 2 * T * (1 / a) * N (c / 2)
          + c / (2 * a) * N (c / 2) := by ring
    linarith
  -- (ii) blue non-multiples near 0
  have hwlo := weight_lo hq hc0.le
  have habs2 : θ * (2 * (c / L) * Bq (c / L)) + 2 * T * Bq T + (c / 3) * Bq (c / 2)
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
    have m0 : θ * (2 * (c / L) * Bq (c / L)) ≤ 2 * (c / L) * Bq (c / L) := by
      have : 0 ≤ 2 * (c / L) * Bq (c / L) := by positivity
      nlinarith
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
      ≤ θ * ((c / L - 2 * (2 * c / L - Q r (2 * c / L))) * ((1 / L) * ∫ s in c..(2 * c), μ s)) := by
    have hM0 : 0 ≤ ∫ s in c..(2 * c), μ s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s)
    have h2cL : 2 * c / L ≤ c := by
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ L) hc0.le
      linarith
    have hb2 : 2 * c / L - Q r (2 * c / L) ≤ β := by
      have := blue_mono hr h2cL
      rw [hβdef]; exact this
    have hc' : 2 * (a / (a - 1)) * β * (1 / a)
        ≤ θ * ((c / L - 2 * (2 * c / L - Q r (2 * c / L))) * (1 / L)) := by
      have h1 : θ * ((c / L - 2 * β) * (1 / L))
          ≤ θ * ((c / L - 2 * (2 * c / L - Q r (2 * c / L))) * (1 / L)) := by
        apply mul_le_mul_of_nonneg_left _ hθ0.le
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right hc' hM0
    have e1 : 2 * (a / (a - 1)) * β * ((1 / a) * ∫ s in c..(2 * c), μ s)
        = 2 * (a / (a - 1)) * β * (1 / a) * ∫ s in c..(2 * c), μ s := by ring
    have e2 : θ * ((c / L - 2 * (2 * c / L - Q r (2 * c / L))) * ((1 / L) * ∫ s in c..(2 * c), μ s))
        = θ * ((c / L - 2 * (2 * c / L - Q r (2 * c / L))) * (1 / L)) * ∫ s in c..(2 * c), μ s := by
      ring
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
  have tW0 := mul_le_mul_of_nonneg_left hW0' hθ0.le
  have tW0b := mul_le_mul_of_nonneg_left hW0b hθ0.le
  have tW0c := mul_le_mul_of_nonneg_left hW0c hθ0.le
  have tsplit := congrArg (fun z => θ * z) hW0split
  have hconst : θ * c ^ 2 / (2 * L ^ 2 + θ * (a - 1)) = c ^ 2 / (2 * (L ^ 2 / θ) + a - 1) := by
    have e : 2 * (L ^ 2 / θ) + a - 1 = (2 * L ^ 2 + θ * (a - 1)) / θ := by
      field_simp; ring
    rw [e, div_div_eq_mul_div]; ring
  have hc2 : c / 2 / (L ^ 2 / θ) = θ * (c / 2 / L ^ 2) := by field_simp
  rw [hc2] at hΦx
  rw [← hconst] at hΦx
  linarith only [hX, hJ, hid, hfar, hE2'', hE3, hPm, tW0, tsplit, tW0b, tW0c, hLin,
    hΦx, habs1, habs2, hred, hLhi, hβN, hMμ, habs4]

end Asym
