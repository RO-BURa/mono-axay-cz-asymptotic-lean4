/-
  AxayCZ.C2Stab — stability for the parity-class mean (proof_c2_leading.md §4).

  E2_X(q₀, q₁) = ∫₀^X min(RR2, BB2).  The half-square bound of [P] Lemma 4.1 holds for the
  mean q̄ = (q₀ + q₁)/2 because RR2 − BB2 = 2Q̄ − ω is linear and the square mass
  (Q₀(Y)² + Q₁(Y)²)/2 ≥ Q̄(Y)².  The rest of Lemma S is a statement about the path P = 2Q̄ − t.
-/
import AxayCZ.C2Defs

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {q0 q1 μ0 μ1 ρ : ℝ → ℝ} {a : ℝ}

/-- the stability functional for two classes -/
def E2 (X : ℝ) (q0 q1 : ℝ → ℝ) : ℝ := ∫ ω in (0:ℝ)..X, min (RR2 q0 q1 ω) (BB2 q0 q1 ω)

lemma avg_compl (f g : ℝ → ℝ) : avg (fun y => 1 - f y) (fun y => 1 - g y) = fun y => 1 - avg f g y := by
  funext y; unfold avg; ring

lemma E2_swap (X : ℝ) (q0 q1 : ℝ → ℝ) :
    E2 X (fun y => 1 - q0 y) (fun y => 1 - q1 y) = E2 X q0 q1 := by
  unfold E2 RR2 BB2
  apply intervalIntegral.integral_congr; intro ω _
  simp only; rw [RR_compl, RR_compl, BB_compl, BB_compl, min_comm]

/-- **the half-square bound for the mean** -/
theorem E2_ge_half (h0 : Col q0) (h1 : Col q1) {Y : ℝ} (hY : 0 ≤ Y) :
    Q (avg q0 q1) Y ^ 2 - (∫ t in (0:ℝ)..Y, max (Pf (avg q0 q1) t) 0)
      - (∫ t in (0:ℝ)..Y, max (Pf (avg q0 q1) Y - Pf (avg q0 q1) t) 0) ≤ E2 (2 * Y) q0 q1 := by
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
  have hE : E2 (2 * Y) q0 q1 = (∫ ω in (0:ℝ)..Y, min (RR2 q0 q1 ω) (BB2 q0 q1 ω))
      + ∫ ω in Y..(2 * Y), min (RR2 q0 q1 ω) (BB2 q0 q1 ω) := by
    unfold E2
    rw [intervalIntegral.integral_add_adjacent_intervals (hmin_i 0 Y le_rfl hY)
      (hmin_i Y (2 * Y) hY hY2)]
  -- lower half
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
  -- upper half
  have hupp : ∫ ω in Y..(2 * Y), (RRk ω - max (Pf qb Y - Pf qb (ω - Y)) 0)
      ≤ ∫ ω in Y..(2 * Y), min (RR2 q0 q1 ω) (BB2 q0 q1 ω) := by
    refine intervalIntegral.integral_mono_on hY2 ((hRRk_i _ _).sub (hB_c.intervalIntegrable _ _))
      (hmin_i Y (2 * Y) hY hY2) (fun ω hω => ?_)
    simp only [hRRk, hK0, hK1]
    rw [Hk_int_hi h0 hω.1 hω.2, Hk_int_hi h1 hω.1 hω.2]
    have hx0 := RRh_le h0 hω.1 hω.2
    have hx1 := RRh_le h1 hω.1 hω.2
    have hy0 : ∫ ξ in (ω - Y)..Y, (1 - q0 ξ) * (1 - q0 (ω - ξ)) ≤ BB q0 ω :=
      RRh_le h0.compl hω.1 hω.2
    have hy1 : ∫ ξ in (ω - Y)..Y, (1 - q1 ξ) * (1 - q1 (ω - ξ)) ≤ BB q1 ω :=
      RRh_le h1.compl hω.1 hω.2
    have hxy0 := RRh_sub_BBh h0 Y ω
    have hxy1 := RRh_sub_BBh h1 Y ω
    have hQ1 := Q_avg h0 h1 Y
    have hQ2 := Q_avg h0 h1 (ω - Y)
    have hPP : Pf qb Y - Pf qb (ω - Y) = 2 * (Q qb Y - Q qb (ω - Y)) - (2 * Y - ω) := by
      unfold Pf; ring
    have hm1 := le_max_right (Pf qb Y - Pf qb (ω - Y)) 0
    have hm2 := le_max_left (Pf qb Y - Pf qb (ω - Y)) 0
    unfold RR2 BB2
    exact le_min (by linarith) (by linarith)
  have hshift : ∫ ω in Y..(2 * Y), max (Pf qb Y - Pf qb (ω - Y)) 0
      = ∫ t in (0:ℝ)..Y, max (Pf qb Y - Pf qb t) 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => max (Pf qb Y - Pf qb t) 0) Y, sub_self,
      show (2:ℝ) * Y - Y = Y by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hRRk_i 0 Y) (hRRk_i Y (2 * Y))
  rw [intervalIntegral.integral_sub (hRRk_i _ _) (hA_c.intervalIntegrable _ _)] at hlow
  rw [intervalIntegral.integral_sub (hRRk_i _ _) (hB_c.intervalIntegrable _ _), hshift] at hupp
  rw [hE]
  linarith

section core
variable {q : ℝ → ℝ}

/-- Lemma S, quantitative form, from the half-square expression (copied from
    `Asym.lemmaS_nonneg` with the hypothesis `E_{2Y}(q) ≤ r²` replaced by its consequence):
    the half-square expression `≤ r²` gives a red-first or a blue-first threshold on `[0,Y]` within `4r`. -/
theorem lemmaS_core (hq : Col q) {Y r : ℝ} (hY : 0 < Y) (hK : 0 ≤ Pf q Y) (hr : 0 ≤ r)
    (hH : Q q Y ^ 2 - (∫ t in (0:ℝ)..Y, max (Pf q t) 0)
      - (∫ t in (0:ℝ)..Y, max (Pf q Y - Pf q t) 0) ≤ r ^ 2) :
    ∃ c, RedFirst q Y c (4 * r) ∨ BlueFirst q Y c (4 * r) := by
  have hPc := continuous_Pf hq
  have hlip := Pf_Lip1 hq
  have hP0 := Pf_zero q
  have hMR0 : 0 ≤ Q q Y := Q_nonneg hq hY.le
  have hMRY : Q q Y ≤ Y := Q_le hq hY.le
  have hKdef : Pf q Y = 2 * Q q Y - Y := rfl
  have hLM : Y = Pf q Y + 2 * (Y - Q q Y) := by rw [hKdef]; ring
  -- extremes of P on [0, Y]
  obtain ⟨th, hth, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hY.le) hPc.continuousOn
  obtain ⟨td, htd, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hY.le) hPc.continuousOn
  have hmax' := isMaxOn_iff.1 hmax
  have hmin' := isMinOn_iff.1 hmin
  have hh0 : 0 ≤ Pf q th - Pf q Y := by
    have := hmax' Y (right_mem_Icc.2 hY.le); linarith
  have hd0 : 0 ≤ -Pf q td := by
    have := hmin' 0 (left_mem_Icc.2 hY.le); linarith
  -- the two one-sided excursion bounds
  have hlow := one_sided hPc hlip (L := Y) (K := Pf q Y) (M := Y - Q q Y)
    (h := Pf q th - Pf q Y) (d := -Pf q td) (th := th) (td := td)
    hP0 rfl hK hLM hh0 hth.1 hth.2 (by ring) (fun t ht => by linarith [hmin' t ht])
    htd.1 htd.2 (by ring)
  have hupp := one_sided_up hPc hlip (L := Y) (K := Pf q Y) (M := Y - Q q Y)
    (h := Pf q th - Pf q Y) (d := -Pf q td) (th := th) (td := td)
    hP0 rfl hK hLM hd0 (fun t ht => by linarith [hmax' t ht]) hth.1 hth.2 (by ring)
    htd.1 htd.2 (by ring)
  -- the half-square bound, rewritten as `E ≥ M² − Φ`
  have hsplit : (∫ t in (0:ℝ)..Y, max (Pf q t) 0) + (∫ t in (0:ℝ)..Y, max (Pf q Y - Pf q t) 0)
      = Pf q Y * Y + ((∫ t in (0:ℝ)..Y, max (Pf q t - Pf q Y) 0)
        + ∫ t in (0:ℝ)..Y, max (-Pf q t) 0) := by
    have c1 : Continuous (fun t => max (Pf q t) 0) := hPc.max continuous_const
    have c2 : Continuous (fun t => max (Pf q Y - Pf q t) 0) :=
      (continuous_const.sub hPc).max continuous_const
    have c3 : Continuous (fun t => max (Pf q t - Pf q Y) 0) :=
      (hPc.sub continuous_const).max continuous_const
    have c4 : Continuous (fun t => max (-Pf q t) 0) := hPc.neg.max continuous_const
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _)]
    simp_rw [max_split hK]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((c3.intervalIntegrable _ _).add (c4.intervalIntegrable _ _)),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- name the quantities
  set M := Y - Q q Y with hM
  set h := Pf q th - Pf q Y with hhdef
  set d := -Pf q td with hddef
  have hKY : Q q Y ^ 2 - Pf q Y * Y = M ^ 2 := by rw [hM, hKdef]; ring
  have hfin : (M - h - d) ^ 2 + 2 * h * d ≤ r ^ 2 := by linarith
  -- errors of the two thresholds
  have hDR : Q q Y - Pf q (Q q Y) ≤ 2 * M - 2 * h := by
    have hA : Pf q Y + h ≤ th := by
      have := (hlip 0 th hth.1).1; rw [hP0] at this; linarith
    have hB : th + h ≤ Y := by have := (hlip th Y hth.2).2; linarith
    rcases le_total th (Q q Y) with h1 | h1
    · have := (hlip th (Q q Y) h1).2; linarith
    · have := (hlip (Q q Y) th h1).1; linarith
  have hDB : M + Pf q M ≤ 2 * M - 2 * d := by
    have hA : d ≤ td := by have := (hlip 0 td htd.1).2; rw [hP0] at this; linarith
    have hB : td + d ≤ 2 * M := by have := (hlip td Y htd.2).1; linarith
    rcases le_total td M with h1 | h1
    · have := (hlip td M h1).1; linarith
    · have := (hlip M td h1).2; linarith
  rcases le_or_gt (2 * M - 2 * h) (4 * r) with hA | hA
  · refine ⟨Q q Y, Or.inl ⟨hMR0, hMRY, ?_⟩⟩
    have : Pf q (Q q Y) = 2 * Q q (Q q Y) - Q q Y := rfl
    linarith
  rcases le_or_gt (2 * M - 2 * d) (4 * r) with hB | hB
  · refine ⟨M, Or.inr ⟨by linarith, by linarith, ?_⟩⟩
    have : Pf q M = 2 * Q q M - M := rfl
    linarith
  -- both errors > 4r is impossible
  exfalso
  rcases le_or_gt (h + d) (M - r) with hs | hs
  · have h1 : r ^ 2 ≤ (M - h - d) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hs) hr, sq_nonneg (M - r - h - d)]
    have h2 : h * d ≤ 0 := by nlinarith
    have h3 : h * d = 0 := le_antisymm h2 (mul_nonneg hh0 hd0)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4] at hfin
      nlinarith [mul_pos (show (0:ℝ) < M - d - r by linarith) (show (0:ℝ) < M - d + r by linarith)]
    · rw [h4] at hfin
      nlinarith [mul_pos (show (0:ℝ) < M - h - r by linarith) (show (0:ℝ) < M - h + r by linarith)]
  · have h5 : r < h := by linarith
    have h6 : r < d := by linarith
    nlinarith [mul_pos (sub_pos.2 h5) (sub_pos.2 h6), mul_nonneg hr (show (0:ℝ) ≤ h + d - 2 * r by linarith),
      sq_nonneg (M - h - d)]


end core

/-- **Lemma S for the mean of two classes**, with `η = ε²/16`. -/
theorem lemmaS2_explicit {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) (h0 : Col q0) (h1 : Col q1)
    (hE : E2 X q0 q1 ≤ ε ^ 2 / 16 * X ^ 2) :
    ∃ c, RedFirst (avg q0 q1) (X / 2) c (ε * X) ∨ BlueFirst (avg q0 q1) (X / 2) c (ε * X) := by
  have hY : 0 < X / 2 := by positivity
  have hX2 : 2 * (X / 2) = X := by ring
  have hr : 0 ≤ ε * X / 4 := by positivity
  have hEr : E2 (2 * (X / 2)) q0 q1 ≤ (ε * X / 4) ^ 2 := by
    rw [hX2]
    calc E2 X q0 q1 ≤ ε ^ 2 / 16 * X ^ 2 := hE
      _ = (ε * X / 4) ^ 2 := by ring
  have h4 : 4 * (ε * X / 4) = ε * X := by ring
  have hb := Col.avg h0 h1
  rcases le_total 0 (Pf (avg q0 q1) (X / 2)) with hK | hK
  · obtain ⟨c, hc⟩ := lemmaS_core hb hY hK hr
      (le_trans (E2_ge_half h0 h1 hY.le) hEr)
    rw [h4] at hc
    exact ⟨c, hc⟩
  · have hb' : Col (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) := Col.avg h0.swap h1.swap
    have hcomp := avg_compl q0 q1
    have hK' : 0 ≤ Pf (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (X / 2) := by
      rw [hcomp]
      unfold Pf at hK ⊢; rw [Q_compl _ hb]; linarith
    have hE' : E2 (2 * (X / 2)) (fun y => 1 - q0 y) (fun y => 1 - q1 y) ≤ (ε * X / 4) ^ 2 := by
      rw [E2_swap]; exact hEr
    obtain ⟨c, hc⟩ := lemmaS_core hb' hY hK' hr
      (le_trans (E2_ge_half h0.swap h1.swap hY.le) hE')
    rw [h4, hcomp] at hc
    rcases hc with hc | hc
    · exact ⟨c, Or.inr (RedFirst.unswap hb hc)⟩
    · exact ⟨c, Or.inl (BlueFirst.unswap hb hc)⟩

end AxayC2
