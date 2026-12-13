/-
  AxayCZ.SOEven — the two self-paired classes of even c, reduced to their mean.

  For even c the self-paired residue classes are 0 and h = c/2.  Their monochromatic counts add:
  R_S = r₀∗r₀ + r_h∗r_h, B_S = b₀∗b₀ + b_h∗b_h, and R_S − B_S = 2(2Q̄ − ω) only sees the mean
  r̄ = (r₀ + r_h)/2.  The half-square bound of the c = 1 chain therefore holds for the mean, with
  the outer pairs of both classes kept (`E2_ge_half_ext`).  The c = 1 self chain at length L uses
  the self functional only through that bound, so it runs with `E2` in place of `E`
  (`self_core_gen`, `self_core_even`).
-/
import AxayCZ.SOSelfX
import AxayCZ.C2Stab

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {q0 q1 μ0 μ1 : ℝ → ℝ} {a : ℝ}

/-- outer pairs of the two classes, averaged -/
def RRe2 (q0 q1 : ℝ → ℝ) (Y ω : ℝ) : ℝ := (RRe q0 Y ω + RRe q1 Y ω) / 2
def BBe2 (q0 q1 : ℝ → ℝ) (Y ω : ℝ) : ℝ := (BBe q0 Y ω + BBe q1 Y ω) / 2

lemma ii_min_RRe2 (h0 : Col q0) (h1 : Col q1) {Y : ℝ} (hY : 0 ≤ Y) :
    IntervalIntegrable (fun ω => min (RRe2 q0 q1 Y ω) (BBe2 q0 q1 Y ω)) volume Y (2 * Y) := by
  have m0 := measurable_RRe h0 Y
  have m1 := measurable_RRe h1 Y
  have n0 := measurable_RRe h0.compl Y
  have n1 := measurable_RRe h1.compl Y
  refine ii_of_bound_on ((m0.add m1).div_const 2 |>.min ((n0.add n1).div_const 2))
    (by linarith) (C := 3 * Y) (fun ω hω => ?_)
  have hω0 : 0 ≤ ω := by linarith [hω.1]
  have b0 := abs_int_Hk_le h0 Y ω hY
  have b1 := abs_int_Hk_le h1 Y ω hY
  have c0 := abs_int_Hk_le h0.compl Y ω hY
  have c1 := abs_int_Hk_le h1.compl Y ω hY
  have r0 := RR_nonneg h0 hω0
  have r0' := RR_le h0 hω0
  have r1 := RR_nonneg h1 hω0
  have r1' := RR_le h1 hω0
  have s0 := BB_nonneg h0 hω0
  have s0' := BB_le h0 hω0
  have s1 := BB_nonneg h1 hω0
  have s1' := BB_le h1 hω0
  have e0 : RRe q0 Y ω = RR q0 ω - ∫ ξ in (0:ℝ)..Y, Hk q0 Y ω ξ := rfl
  have e1 : RRe q1 Y ω = RR q1 ω - ∫ ξ in (0:ℝ)..Y, Hk q1 Y ω ξ := rfl
  have f0 : RRe (fun x => 1 - q0 x) Y ω = BB q0 ω - ∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q0 x) Y ω ξ := rfl
  have f1 : RRe (fun x => 1 - q1 x) Y ω = BB q1 ω - ∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q1 x) Y ω ξ := rfl
  rw [abs_le] at b0 b1 c0 c1 ⊢
  simp only [Pi.add_apply]
  constructor
  · exact le_min (by rw [e0, e1]; linarith [hω.2]) (by rw [f0, f1]; linarith [hω.2])
  · exact (min_le_left _ _).trans (by rw [e0, e1]; linarith [hω.2])

lemma int_min_RRe2_nonneg (h0 : Col q0) (h1 : Col q1) {Y : ℝ} (hY : 0 ≤ Y) :
    0 ≤ ∫ ω in Y..(2 * Y), min (RRe2 q0 q1 Y ω) (BBe2 q0 q1 Y ω) :=
  intervalIntegral.integral_nonneg (by linarith) (fun ω hω => by
    show 0 ≤ min ((RRe q0 Y ω + RRe q1 Y ω) / 2)
      ((RRe (fun x => 1 - q0 x) Y ω + RRe (fun x => 1 - q1 x) Y ω) / 2)
    have := RRe_nonneg h0 hY hω.1 hω.2
    have := RRe_nonneg h1 hY hω.1 hω.2
    have := RRe_nonneg h0.compl hY hω.1 hω.2
    have := RRe_nonneg h1.compl hY hω.1 hω.2
    exact le_min (by linarith) (by linarith))

/-- **the half-square bound for the mean, with the outer pairs of both classes** -/
theorem E2_ge_half_ext (h0 : Col q0) (h1 : Col q1) {Y : ℝ} (hY : 0 ≤ Y) :
    Q (avg q0 q1) Y ^ 2 - (∫ t in (0:ℝ)..Y, max (Pf (avg q0 q1) t) 0)
      - (∫ t in (0:ℝ)..Y, max (Pf (avg q0 q1) Y - Pf (avg q0 q1) t) 0)
      + (∫ ω in Y..(2 * Y), min (RRe2 q0 q1 Y ω) (BBe2 q0 q1 Y ω)) ≤ E2 (2 * Y) q0 q1 := by
  set qb := avg q0 q1 with hqb
  have hb : Col qb := Col.avg h0 h1
  have hsq0 := Hk_square h0 hY
  have hsq1 := Hk_square h1 hY
  set K0 : ℝ → ℝ := fun ω => ∫ ξ in (0:ℝ)..Y, Hk q0 Y ω ξ with hK0
  set K1 : ℝ → ℝ := fun ω => ∫ ξ in (0:ℝ)..Y, Hk q1 Y ω ξ with hK1
  have hK0m : Measurable K0 := measurable_int_const (F := fun ω ξ => Hk q0 Y ω ξ) (Hk_meas h0 Y) 0 Y
  have hK1m : Measurable K1 := measurable_int_const (F := fun ω ξ => Hk q1 Y ω ξ) (Hk_meas h1 Y) 0 Y
  have hK0i : ∀ u v, IntervalIntegrable K0 volume u v :=
    fun u v => ii_of_bound hK0m (fun ω => abs_int_Hk_le h0 Y ω hY) u v
  have hK1i : ∀ u v, IntervalIntegrable K1 volume u v :=
    fun u v => ii_of_bound hK1m (fun ω => abs_int_Hk_le h1 Y ω hY) u v
  set RRk : ℝ → ℝ := fun ω => (K0 ω + K1 ω) / 2 with hRRk
  have hRRk_i : ∀ u v, IntervalIntegrable RRk volume u v :=
    fun u v => ((hK0i u v).add (hK1i u v)).div_const 2
  have hsq : ∫ ω in (0:ℝ)..(2 * Y), RRk ω = (Q q0 Y ^ 2 + Q q1 Y ^ 2) / 2 := by
    simp only [hRRk]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hK0i _ _) (hK1i _ _)]
    simp only [hK0, hK1]
    rw [hsq0, hsq1]
  have hQb : Q qb Y = (Q q0 Y + Q q1 Y) / 2 := Q_avg h0 h1 Y
  have hconv : Q qb Y ^ 2 ≤ (Q q0 Y ^ 2 + Q q1 Y ^ 2) / 2 := by
    rw [hQb]; nlinarith [sq_nonneg (Q q0 Y - Q q1 Y)]
  have hPc := continuous_Pf hb
  have hA_c : Continuous (fun t => max (Pf qb t) 0) := hPc.max continuous_const
  have hB_c : Continuous (fun ω => max (Pf qb Y - Pf qb (ω - Y)) 0) :=
    (continuous_const.sub (hPc.comp (continuous_sub_right Y))).max continuous_const
  have hmin_m : Measurable (fun ω => min (RR2 q0 q1 ω) (BB2 q0 q1 ω)) :=
    (measurable_RR2 h0 h1).min (measurable_BB2 h0 h1)
  have hmin_i : ∀ u v, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun ω => min (RR2 q0 q1 ω) (BB2 q0 q1 ω)) volume u v := by
    intro u v hu huv
    refine ii_of_bound_on hmin_m huv (C := v) (fun ω hω => ?_)
    have h0' : 0 ≤ min (RR2 q0 q1 ω) (BB2 q0 q1 ω) :=
      le_min (RR2_nonneg h0 h1 (hu.trans hω.1)) (BB2_nonneg h0 h1 (hu.trans hω.1))
    have h1' : min (RR2 q0 q1 ω) (BB2 q0 q1 ω) ≤ ω :=
      (min_le_left _ _).trans (RR2_le h0 h1 (hu.trans hω.1))
    rw [abs_of_nonneg h0']; linarith [hω.2]
  have hY2 : Y ≤ 2 * Y := by linarith
  have hext_i := ii_min_RRe2 h0 h1 hY
  have hE : E2 (2 * Y) q0 q1 = (∫ ω in (0:ℝ)..Y, min (RR2 q0 q1 ω) (BB2 q0 q1 ω))
      + ∫ ω in Y..(2 * Y), min (RR2 q0 q1 ω) (BB2 q0 q1 ω) := by
    unfold E2
    rw [intervalIntegral.integral_add_adjacent_intervals (hmin_i 0 Y le_rfl hY)
      (hmin_i Y (2 * Y) hY hY2)]
  have hlow : ∫ ω in (0:ℝ)..Y, min (RR2 q0 q1 ω) (BB2 q0 q1 ω)
      = ∫ ω in (0:ℝ)..Y, (RRk ω - max (Pf qb ω) 0) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le hY] at hω
    simp only [hRRk, hK0, hK1]
    rw [Hk_int_lo h0 hω.1 hω.2, Hk_int_lo h1 hω.1 hω.2]
    have := RR2_sub_BB2 h0 h1 ω
    have e : (RR q0 ω + RR q1 ω) / 2 = RR2 q0 q1 ω := rfl
    rw [e]
    unfold Pf
    rcases le_total (RR2 q0 q1 ω) (BB2 q0 q1 ω) with h | h
    · rw [min_eq_left h, max_eq_right (show 2 * Q qb ω - ω ≤ 0 by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (show 0 ≤ 2 * Q qb ω - ω by linarith)]; linarith
  have hupp : ∫ ω in Y..(2 * Y), (RRk ω - max (Pf qb Y - Pf qb (ω - Y)) 0
        + min (RRe2 q0 q1 Y ω) (BBe2 q0 q1 Y ω))
      ≤ ∫ ω in Y..(2 * Y), min (RR2 q0 q1 ω) (BB2 q0 q1 ω) := by
    refine intervalIntegral.integral_mono_on hY2
      (((hRRk_i _ _).sub (hB_c.intervalIntegrable _ _)).add hext_i)
      (hmin_i Y (2 * Y) hY hY2) (fun ω hω => ?_)
    have e0 : RRe q0 Y ω = RR q0 ω - K0 ω := rfl
    have e1 : RRe q1 Y ω = RR q1 ω - K1 ω := rfl
    have f0 : BBe q0 Y ω = BB q0 ω - ∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q0 x) Y ω ξ := rfl
    have f1 : BBe q1 Y ω = BB q1 ω - ∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q1 x) Y ω ξ := rfl
    have k0 : K0 ω = ∫ ξ in (ω - Y)..Y, q0 ξ * q0 (ω - ξ) := Hk_int_hi h0 hω.1 hω.2
    have k1 : K1 ω = ∫ ξ in (ω - Y)..Y, q1 ξ * q1 (ω - ξ) := Hk_int_hi h1 hω.1 hω.2
    have l0 : (∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q0 x) Y ω ξ)
        = ∫ ξ in (ω - Y)..Y, (1 - q0 ξ) * (1 - q0 (ω - ξ)) := Hk_int_hi h0.compl hω.1 hω.2
    have l1 : (∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q1 x) Y ω ξ)
        = ∫ ξ in (ω - Y)..Y, (1 - q1 ξ) * (1 - q1 (ω - ξ)) := Hk_int_hi h1.compl hω.1 hω.2
    have hxy0 := RRh_sub_BBh h0 Y ω
    have hxy1 := RRh_sub_BBh h1 Y ω
    have hQ1 := Q_avg h0 h1 Y
    have hQ2 := Q_avg h0 h1 (ω - Y)
    have hPP : Pf qb Y - Pf qb (ω - Y) = 2 * (Q qb Y - Q qb (ω - Y)) - (2 * Y - ω) := by
      unfold Pf; ring
    set A := (K0 ω + K1 ω) / 2 with hA
    set B := ((∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q0 x) Y ω ξ)
      + ∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q1 x) Y ω ξ) / 2 with hB
    have hAB : A - B = Pf qb Y - Pf qb (ω - Y) := by
      rw [hA, hB, hPP, k0, k1, l0, l1]; linarith
    have hR : RR2 q0 q1 ω = A + RRe2 q0 q1 Y ω := by
      unfold RR2 RRe2; rw [hA, e0, e1]; ring
    have hBB : BB2 q0 q1 ω = B + BBe2 q0 q1 Y ω := by
      unfold BB2 BBe2; rw [hB, f0, f1]; ring
    have hm1 := le_max_right (Pf qb Y - Pf qb (ω - Y)) 0
    have hm2 := le_max_left (Pf qb Y - Pf qb (ω - Y)) 0
    show A - max (Pf qb Y - Pf qb (ω - Y)) 0 + min (RRe2 q0 q1 Y ω) (BBe2 q0 q1 Y ω)
      ≤ min (RR2 q0 q1 ω) (BB2 q0 q1 ω)
    rw [hR, hBB]
    rcases le_total (RRe2 q0 q1 Y ω) (BBe2 q0 q1 Y ω) with h | h
    · rw [min_eq_left h]; exact le_min (by linarith) (by linarith)
    · rw [min_eq_right h]; exact le_min (by linarith) (by linarith)
  have hshift : ∫ ω in Y..(2 * Y), max (Pf qb Y - Pf qb (ω - Y)) 0
      = ∫ t in (0:ℝ)..Y, max (Pf qb Y - Pf qb t) 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => max (Pf qb Y - Pf qb t) 0) Y, sub_self,
      show (2:ℝ) * Y - Y = Y by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hRRk_i 0 Y) (hRRk_i Y (2 * Y))
  rw [intervalIntegral.integral_sub (hRRk_i _ _) (hA_c.intervalIntegrable _ _)] at hlow
  rw [intervalIntegral.integral_add ((hRRk_i _ _).sub (hB_c.intervalIntegrable _ _)) hext_i,
    intervalIntegral.integral_sub (hRRk_i _ _) (hB_c.intervalIntegrable _ _), hshift] at hupp
  rw [hE]
  linarith

end AxayC2

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- `self_core_x` with the self functional abstracted: any `X` above the half-square expression
  (with any outer slack `Out`) works in place of `E L r`. -/
theorem self_core_gen (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) {X Out : ℝ}
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X) :
    (1 / (a * L)) * (2 / a) * c ^ 2 / (2 * (1 / (a * L) + 2 / a))
        + Out
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
        + (2 / 3) * (2 / a * (∫ s in c..(2 * c), μ s * (s - c))
            + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c))
      ≤ X + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L))
        - 2 * (1 / L) * (1 / L - Q (rd a μ q) (1 / L)) := by
  have hL12 : 12 ≤ L := by linarith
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
    have : (c + 1) / L ≤ (c + 1) / 48 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL
    linarith)
  have hts : T₁ ≤ 2 * L * c / (2 * L + 1) := by
    refine hT₁c.trans ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hc0, hL12]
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
      + 2 * (1 / L) * ((1 / a) * N (1 / L))
      ≤ (2 / a * (c - T₁) - T₁ / (a * L)) * N T₁ := by
    have hu1 : c / L ≤ (c + 1) / L := div_le_div_of_nonneg_right (by linarith) hL0.le
    have hu2 : 1 / L ≤ (c + 1) / L := div_le_div_of_nonneg_right (by linarith) hL0.le
    have n1 := hNmono (c / L) T₁ (by positivity) (hu1.trans (le_max_right _ _))
    have n1' := hNmono (1 / L) T₁ (by positivity) (hu2.trans (le_max_right _ _))
    have n2 := hNmono T T₁ hT0 (le_max_left _ _)
    have hNT : 0 ≤ N T₁ := hN0 T₁ hT₁0
    have hcoef := coef_le_x ha hL hc hT0 hTc4 hT₁
    have m1 : 2 * (c / L) * (1 / a) * N (c / L) ≤ 2 * (c / L) * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m1' : 2 * (1 / L) * (1 / a) * N (1 / L) ≤ 2 * (1 / L) * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n1' (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef hNT
    have e3 : (2 * (c / L) * (1 / a) + 2 * T * (1 / a) + 2 * (1 / L) * (1 / a)) * N T₁
        = 2 * (c / L) * (1 / a) * N T₁ + 2 * T * (1 / a) * N T₁ + 2 * (1 / L) * (1 / a) * N T₁ := by ring
    have e4 : 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * T * ((1 / a) * N T)
      + 2 * (1 / L) * ((1 / a) * N (1 / L))
        = 2 * (c / L) * (1 / a) * N (c / L) + 2 * T * (1 / a) * N T + 2 * (1 / L) * (1 / a) * N (1 / L) := by ring
    rw [e4]; linarith
  -- (ii) blue non-multiples near 0: paid by L_β
  have hwlo := weight_lo hq hc0.le
  have habs2 : 2 * (c / L) * Bq (c / L) + 2 * T * Bq T + 2 * (1 / L) * Bq (1 / L) + (c / 3) * Bq (c / 2)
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
      have : 1 / L ≤ 1 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
      linarith
    have b1' := hBmono (1 / L) (c / 2) (by positivity) hu
    have hca : 2 * (c / L) + 2 * (1 / L) ≤ c / 6 := by
      have e : 2 * (c / L) + 2 * (1 / L) = 2 * (c + 1) / L := by ring
      have : 2 * (c + 1) / L ≤ 2 * (c + 1) / 48 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hL
      rw [e]; linarith
    have m1 : 2 * (c / L) * Bq (c / L) ≤ 2 * (c / L) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have m1' : 2 * (1 / L) * Bq (1 / L) ≤ 2 * (1 / L) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1' (by positivity)
    have m2 : (2 * (c / L) + 2 * (1 / L)) * Bq (c / 2) ≤ (c / 6) * Bq (c / 2) :=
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
  have hE1 : 2 * (c / L) * (c / L - Q r (c / L))
      = 2 * (c / L) * ((1 / a) * N (c / L)) + 2 * (c / L) * Bq (c / L) := by rw [hbcA]; ring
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




end Asym

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- `self_G_ge_x` with the self functional abstracted -/
theorem self_G_ge_gen (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) {X Out : ℝ} (hOut : 0 ≤ Out)
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X) :
    c ^ 2 / (a * (2 * L + 1)) + RedLin a μ q c + BlueOne a L μ q
      ≤ X + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hcore := self_core_gen hμ hq ha hL hc hbal hY hβ hg hX
  rw [self_const ha0 hL0] at hcore
  have hY0 : 0 ≤ L / 2 := by positivity
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  have hb2 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s) := by
    have h2c : 2 * c ≤ L / 2 := by
      have := Q_nonneg hr hY0; linarith
    exact mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  unfold RedLin BlueOne
  linarith only [hcore, hOut, hb1, hb2]

end Asym

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

lemma rd_avg (a : ℝ) (μ0 q0 μ1 q1 : ℝ → ℝ) :
    rd a (avg μ0 μ1) (avg q0 q1) = avg (rd a μ0 q0) (rd a μ1 q1) := by
  funext x; unfold rd avg; ring

/-- the half-square bound for the two self classes of even c, in the form the c = 1 chain uses:
  X = E2_L(r₀, r_h), the mean is `rd a μ̄ q̄`, and the outer pairs of both classes are kept -/
theorem half_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (ha : 1 ≤ a)
    {L : ℝ} (hL : 0 ≤ L) :
    Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) ^ 2
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2)
          - Pf (rd a (avg μ0 μ1) (avg q0 q1)) t) 0)
      + (∫ ω in (L / 2)..(2 * (L / 2)),
          min (RRe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω) (BBe2 (rd a μ0 q0) (rd a μ1 q1) (L / 2) ω))
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1) := by
  rw [rd_avg]
  have h := E2_ge_half_ext (Col.rd ha hμ0 hq0) (Col.rd ha hμ1 hq1) (Y := L / 2) (by positivity)
  rwa [show 2 * (L / 2) = L by ring] at h ⊢

/-- **even c, self side, γ ≥ ½ form.** The c = 1 bound `γ²/(a(2L+1))` (with the two slacks of
  `self_core_x`) for the mean colouring `(μ̄, q̄)` of the two self classes, paid by the averaged
  self functional `E2_L(r₀, r_h) = ½∫₀^L min(R_S, B_S)` and the linear red-multiple term. -/
theorem self_G_ge_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L) (hc : 2 / 5 ≤ c)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8) :
    c ^ 2 / (a * (2 * L + 1)) + RedLin a (avg μ0 μ1) (avg q0 q1) c
        + BlueOne a L (avg μ0 μ1) (avg q0 q1)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1) + (1 / (a * L)) * (∫ x in (0:ℝ)..c, avg μ0 μ1 x * x)
        - 2 * (c / L) * (c / L - Q (rd a (avg μ0 μ1) (avg q0 q1)) (c / L)) := by
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hX := half_even hμ0 hq0 hμ1 hq1 ha1 hL0
  have hOut := int_min_RRe2_nonneg (Col.rd ha1 hμ0 hq0) (Col.rd ha1 hμ1 hq1)
    (Y := L / 2) (by positivity)
  exact self_G_ge_gen (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha hL hc hbal hY hβ hg hOut hX

end AxayC2

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- `self_G_lt_x` with the self functional and the outer-pair bound abstracted -/
theorem self_G_lt_gen (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L) (hLa : L ≤ a)
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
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
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a μ q c + BlueOne a L μ q
      ≤ X + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L))
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := self_core_gen hμ hq ha hL hc hbal hY hβ hg hX
  rw [self_const ha0 hL0] at hcore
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
  have e2 : L / a * (W1 + a / L * Out) = L / a * W1 + Out := by field_simp
  rw [e1, e2] at hH'
  have e3 : 2 * (g + Bd) * w = 2 * g * w + 2 * Bd * w := by ring
  unfold RedLin BlueOne
  linarith only [hH', hcore, hErr, e3, k1, k2]

end Asym
