/-
  AxayCZ.PairCoarseE — **the even pair amplification and the oriented pair, ported.**
  The pieces of `PairAmp`, `PairAmp2`, `PairCoarse` (`pair_amp`, `pair_amp_mid`,
  `pair_amp_free`, `pair_blue_clear`, `pair_free_red`, `pair_oriented`) for the even pair
  ledger `LPe`, which has the two self classes `rc` (class c) and `rh` (class c/2); the
  structure is used for `rc` only, `rh` only adds nonnegative cost.
-/
import AxayCZ.PairCoarse
import AxayCZ.PairCoreE

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {Λ c : ℝ} {μj μk ν rc rh rj rk : ℝ → ℝ}

/-- **pair amplification**: middle blue pairs on `[t, s]` and free red pairs on `[S, S + L]` -/
theorem pair_amp_e (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hrh : Col rh)
    (hj : Col rj) (hk : Col rk) {B e t s S L : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hsS : s ≤ S) (h2B : 2 * B ≤ S) (hL : 0 ≤ L)
    (hSL : S + L ≤ Λ) (h3B : S + L ≤ 3 * B) :
    2 * (∫ ω in t..s, min (RR rc ω) (2 * BBx rj rk ω))
      + 2 * (∫ ω in S..(S + L), min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω))
      ≤ c * LPe Λ c μj μk ν rc rh rj rk := by
  have hbj := hj.compl
  have hbk := hk.compl
  have mB : Measurable (fun ω => 2 * BBx rj rk ω) :=
    (measurable_RRx hbj hbk).const_mul 2
  have mR : Measurable (fun ω => 2 * RRx rj rk ω) := (measurable_RRx hj hk).const_mul 2
  have mL : Measurable (fun ω : ℝ => ω - 2 * B - 2 * e) :=
    (measurable_id.sub_const _).sub_const _
  have mM : Measurable (fun ω => min (RR rc ω) (2 * BBx rj rk ω)) :=
    Measurable.min (measurable_RR hc) mB
  have mF : Measurable (fun ω => min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω)) :=
    Measurable.min mL mR
  have iM : IntervalIntegrable (fun ω => min (RR rc ω) (2 * BBx rj rk ω)) volume t s := by
    refine ii_of_bound_on mM hts (C := s) (fun ω hω => ?_)
    have ω0 : 0 ≤ ω := ht0.trans hω.1
    have r0 := RR_nonneg hc ω0
    have r1 := RR_le hc ω0
    have b0 : 0 ≤ BBx rj rk ω := RRx_nonneg hbj hbk ω0
    rw [abs_le]
    constructor
    · exact le_min (by linarith [hω.1, hω.2]) (by linarith [hω.1, hω.2])
    · exact le_trans (min_le_left _ _) (by linarith [hω.2])
  have iF : IntervalIntegrable (fun ω => min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω)) volume
      S (S + L) := by
    refine ii_of_bound_on mF (by linarith) (C := 2 * (S + L) + 2 * B + 2 * e) (fun ω hω => ?_)
    have ω0 : 0 ≤ ω := by linarith [hω.1]
    have f0 := RRx_nonneg hj hk ω0
    have f1 := RRx_le hj hk ω0
    rw [abs_le]
    constructor
    · exact le_min (by linarith [hω.1]) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith [hω.2])
  have hM : ∀ ω ∈ Icc t s, min (RR rc ω) (2 * BBx rj rk ω)
      ≤ min (RR rc ω + RR rh ω + 2 * RRx rj rk ω) (BB rc ω + BB rh ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := ht0.trans hω.1
    have f0 := RRx_nonneg hj hk ω0
    have b0 : 0 ≤ BB rc ω := RR_nonneg hc.compl ω0
    have g0 : 0 ≤ RR rh ω := RR_nonneg hrh ω0
    have g1 : 0 ≤ BB rh ω := RR_nonneg hrh.compl ω0
    exact le_min (le_trans (min_le_left _ _) (by linarith))
      (le_trans (min_le_right _ _) (by linarith))
  have hF : ∀ ω ∈ Icc S (S + L), min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω)
      ≤ min (RR rc ω + RR rh ω + 2 * RRx rj rk ω) (BB rc ω + BB rh ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := by linarith [hω.1]
    have r0 := RR_nonneg hc ω0
    have b0 : 0 ≤ BBx rj rk ω := RRx_nonneg hbj hbk ω0
    have g0 : 0 ≤ RR rh ω := RR_nonneg hrh ω0
    have g1 : 0 ≤ BB rh ω := RR_nonneg hrh.compl ω0
    have hbf := BB_free hc hS2 hB (show 2 * B ≤ ω by linarith [hω.1]) (by linarith [hω.2])
    exact le_min (le_trans (min_le_right _ _) (by linarith))
      (le_trans (min_le_left _ _) (by linarith))
  have h := master_e (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hrh hj hk
    (σ := 0) (t := t) (s := s) (S := S) (L := L) le_rfl ht0 hts hsS hL hSL (by norm_num) iM iF hM hF
  simp only [intervalIntegral.integral_same, zero_add] at h
  linarith

/-- **pointwise form, middle**: a dip `P(ω₀) ≤ −h` costs `2h · min(m₀, h)` in `c · LPe` -/
theorem pair_amp_mid_e (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hrh : Col rh)
    (hj : Col rj) (hk : Col rk) {B e t s ω₀ h m₀ : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (ht0 : 0 ≤ t) (hlo : t ≤ ω₀ - h / 2) (hhi : ω₀ + h / 2 ≤ s) (hs : s ≤ 2 * B)
    (hsΛ : 2 * B ≤ Λ) (h0 : 0 ≤ h) (hP : h ≤ -Pp rj rk ω₀)
    (hm : m₀ ≤ min (ω₀ - h / 2) (2 * B - (ω₀ + h / 2)) - 2 * e) :
    2 * (h * min m₀ h) ≤ c * LPe Λ c μj μk ν rc rh rj rk := by
  have hA := pair_amp_e (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hrh hj hk
    (t := t) (s := s) (S := 2 * B) (L := 0) hB he hS2 ht0 (by linarith) hs le_rfl le_rfl
    (by linarith) (by linarith)
  simp only [add_zero, intervalIntegral.integral_same, mul_zero] at hA
  have hbj := hj.compl; have hbk := hk.compl
  have mB : Measurable (fun ω => 2 * BBx rj rk ω) := (measurable_RRx hbj hbk).const_mul 2
  have iM : IntervalIntegrable (fun ω => min (RR rc ω) (2 * BBx rj rk ω)) volume t s := by
    refine ii_of_bound_on (Measurable.min (measurable_RR hc) mB) (by linarith) (C := s)
      (fun ω hω => ?_)
    have ω0 : 0 ≤ ω := ht0.trans hω.1
    have r0 := RR_nonneg hc ω0; have r1 := RR_le hc ω0
    have b0 : 0 ≤ BBx rj rk ω := RRx_nonneg hbj hbk ω0
    rw [abs_le]; constructor
    · exact le_min (by linarith [hω.1, hω.2]) (by linarith [hω.1, hω.2])
    · exact le_trans (min_le_left _ _) (by linarith [hω.2])
  have hI := int_sub_ge (f := fun ω => min (RR rc ω) (2 * BBx rj rk ω)) (A := min m₀ h)
    hlo (by linarith) hhi iM
    (fun ω hω => by
      have ω0 : 0 ≤ ω := ht0.trans hω.1
      have b0 : 0 ≤ BBx rj rk ω := RRx_nonneg hbj hbk ω0
      exact le_min (RR_nonneg hc ω0) (by linarith))
    (fun ω hω => by
      have ω0 : 0 ≤ ω := by linarith [hω.1]
      have hR := RR_midP hc hS1 ω0 (show ω ≤ 2 * B by linarith [hω.2])
      have hmin : min (ω₀ - h / 2) (2 * B - (ω₀ + h / 2)) ≤ min ω (2 * B - ω) :=
        min_le_min (by linarith [hω.1]) (by linarith [hω.2])
      have hL := Pp_lip hj hk (x := min ω ω₀) (y := max ω ω₀) (min_le_max)
      have hb := BBx_ge_negPp hj hk ω0
      have hPω : h / 2 ≤ -Pp rj rk ω := by
        rcases le_total ω ω₀ with hh | hh
        · rw [min_eq_left hh, max_eq_right hh, abs_le] at hL; linarith [hL.1, hω.1]
        · rw [min_eq_right hh, max_eq_left hh, abs_le] at hL; linarith [hL.2, hω.2]
      exact le_min (le_trans (min_le_left _ _) (by linarith))
        (le_trans (min_le_right _ _) (by linarith)))
  have e1 : ω₀ + h / 2 - (ω₀ - h / 2) = h := by ring
  rw [e1] at hI
  linarith

/-- **pointwise form, free sums**: a rise `P(u₀) ≤ P(1) − h` costs `2h · min(m₁, h)` -/
theorem pair_amp_free_e (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hrh : Col rh)
    (hj : Col rj) (hk : Col rk) {B e u₀ h m₁ : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS2 : Q rc (2 * B) - Q rc B ≤ e) (h0 : 0 ≤ h)
    (hlo : 2 * B + 2 * e ≤ 1 + u₀ - h / 2) (hlo1 : 0 ≤ u₀ - h / 2)
    (hhi : 1 + u₀ + h / 2 ≤ 3 * B) (hhi2 : u₀ + h / 2 ≤ 1) (hΛ : 3 * B ≤ Λ)
    (hP : h ≤ Pp rj rk 1 - Pp rj rk u₀) (hm : m₁ ≤ 1 + u₀ - h / 2 - 2 * B - 2 * e) :
    2 * (h * min m₁ h) ≤ c * LPe Λ c μj μk ν rc rh rj rk := by
  set S := 1 + u₀ - h / 2 with hS
  have hA := pair_amp_e (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hrh hj hk
    (t := 0) (s := 0) (S := S) (L := h) hB he hS2 le_rfl le_rfl (by linarith) (by linarith) h0
    (by linarith) (by linarith)
  simp only [intervalIntegral.integral_same, mul_zero, zero_add] at hA
  have mR : Measurable (fun ω => 2 * RRx rj rk ω) := (measurable_RRx hj hk).const_mul 2
  have mL : Measurable (fun ω : ℝ => ω - 2 * B - 2 * e) :=
    (measurable_id.sub_const _).sub_const _
  have iF : IntervalIntegrable (fun ω => min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω)) volume
      S (S + h) := by
    refine ii_of_bound_on (Measurable.min mL mR) (by linarith) (C := 2 * (S + h))
      (fun ω hω => ?_)
    have ω0 : 0 ≤ ω := by linarith [hω.1]
    have f0 := RRx_nonneg hj hk ω0; have f1 := RRx_le hj hk ω0
    rw [abs_le]; constructor
    · exact le_min (by linarith [hω.1]) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith [hω.2])
  have hI := int_sub_ge (f := fun ω => min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω))
    (A := min m₁ h) (t := S) (s := S + h) (u := S) (v := S + h) le_rfl (by linarith) le_rfl iF
    (fun ω hω => by
      have ω0 : 0 ≤ ω := by linarith [hω.1]
      exact le_min (by linarith [hω.1]) (by have := RRx_nonneg hj hk ω0; linarith))
    (fun ω hω => by
      have hR := RRx_ge_Pp hj hk (ω := ω) (by linarith [hω.1]) (by linarith [hω.2])
      have hL := Pp_lip hj hk (x := min (ω - 1) u₀) (y := max (ω - 1) u₀) (min_le_max)
      have hPω : h / 2 ≤ Pp rj rk 1 - Pp rj rk (ω - 1) := by
        rcases le_total (ω - 1) u₀ with hh | hh
        · rw [min_eq_left hh, max_eq_right hh, abs_le] at hL; linarith [hL.2, hω.1]
        · rw [min_eq_right hh, max_eq_left hh, abs_le] at hL; linarith [hL.1, hω.2]
      exact le_min (le_trans (min_le_left _ _) (by linarith [hω.1]))
        (le_trans (min_le_right _ _) (by linarith)))
  have e1 : S + h - S = h := by ring
  rw [e1] at hI
  linarith

/-- **blue clearing**: class `k` blue `β = Q (1 − rk) σ` on `[0, σ]` makes every blue of class `j`
on `[u, v − σ]` cost `4 β · blue_j` in `c · LPe` -/
theorem pair_blue_clear_e (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hrh : Col rh)
    (hj : Col rj) (hk : Col rk) {B e σ u v : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e) (hσ : 0 ≤ σ) (hσu : σ ≤ u)
    (huv : u + σ ≤ v) (hv : v ≤ 2 * B) (hΛ : 2 * B ≤ Λ)
    (hm : ∀ ω ∈ Icc u v, 2 * σ ≤ min ω (2 * B - ω) - 2 * e) :
    4 * (Q (fun x => 1 - rk x) σ
      * (Q (fun x => 1 - rj x) (v - σ) - Q (fun x => 1 - rj x) u))
      ≤ c * LPe Λ c μj μk ν rc rh rj rk := by
  have hu0 : 0 ≤ u := hσ.trans hσu
  have hA := pair_amp_e (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hrh hj hk
    (t := u) (s := v) (S := 2 * B) (L := 0) hB he hS2 hu0 (by linarith) hv le_rfl le_rfl
    (by linarith) (by linarith)
  simp only [add_zero, intervalIntegral.integral_same, mul_zero] at hA
  have hbj := hj.compl; have hbk := hk.compl
  have mB : Measurable (fun ω => 2 * BBx rj rk ω) := (measurable_RRx hbj hbk).const_mul 2
  have iM : IntervalIntegrable (fun ω => min (RR rc ω) (2 * BBx rj rk ω)) volume u v := by
    refine ii_of_bound_on (Measurable.min (measurable_RR hc) mB) (by linarith) (C := v)
      (fun ω hω => ?_)
    have ω0 : 0 ≤ ω := hu0.trans hω.1
    have r0 := RR_nonneg hc ω0; have r1 := RR_le hc ω0
    have b0 : 0 ≤ BBx rj rk ω := RRx_nonneg hbj hbk ω0
    rw [abs_le]; constructor
    · exact le_min (by linarith [hω.1, hω.2]) (by linarith [hω.1, hω.2])
    · exact le_trans (min_le_left _ _) (by linarith [hω.2])
  have iW : IntervalIntegrable (fun ω => 2 * Wn (fun x => 1 - rk x) (fun x => 1 - rj x) σ ω)
      volume u v :=
    (ii_of_bound_on (Wn_meas hbk hbj hσ) (by linarith) (C := σ) (fun ω _ => by
      have h := Wn_bounds hbk hbj (ω := ω) hσ
      rw [abs_of_nonneg h.1]; exact h.2)).const_mul 2
  have hpt : ∀ ω ∈ Icc u v, 2 * Wn (fun x => 1 - rk x) (fun x => 1 - rj x) σ ω
      ≤ min (RR rc ω) (2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := hu0.trans hω.1
    have hW := Wn_bounds hbk hbj (ω := ω) hσ
    have hR := RR_midP hc hS1 ω0 (show ω ≤ 2 * B by linarith [hω.2])
    have hx := RRx_ge_Wn hbk hbj hσ (show σ ≤ ω by linarith [hω.1])
    have hBB : BBx rj rk ω = RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω := rfl
    have := hm ω hω
    exact le_min (by linarith) (by rw [hBB]; linarith)
  have k1 := intervalIntegral.integral_mono_on (by linarith) iW iM hpt
  rw [intervalIntegral.integral_const_mul] at k1
  have k2 := int_Wn_ge hbk hbj (σ := σ) (u := u) (v := v) hσ huv
  linarith

/-- the free sums just above `2B` force `Pp 1 − Pp u₀ ≤ 1/Λ` -/
lemma pair_free_red_e (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hrh : Col rh)
    (hj : Col rj) (hk : Col rk) {Λ B e u₀ Pm : ℝ} (hΛ0 : 0 < Λ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (hlo : 2 * B + 2 * e + 1 / Λ ≤ 1 + u₀ - 1 / (2 * Λ)) (hlo1 : 1 / (2 * Λ) ≤ u₀)
    (hhi : 1 + u₀ + 1 / (2 * Λ) ≤ 3 * B) (hhi2 : u₀ + 1 / (2 * Λ) ≤ 1) (hΛ : 3 * B ≤ Λ)
    (hLP : Λ ^ 2 * (c * LPe Λ c μj μk ν rc rh rj rk) ≤ Pm) (hPm : Pm < 2) :
    Pp rj rk 1 - Pp rj rk u₀ ≤ 1 / Λ := by
  by_contra hcon
  push Not at hcon
  have e2 : 1 / (2 * Λ) = (1 / Λ) / 2 := by field_simp
  have ip : 0 < 1 / Λ := by positivity
  have hA := pair_amp_free_e (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hrh hj hk
    (u₀ := u₀) (h := 1 / Λ) (m₁ := 1 / Λ) hB he hS2 (by positivity) (by rw [← e2]; linarith)
    (by rw [← e2]; linarith) (by rw [← e2]; linarith) (by rw [← e2]; linarith) hΛ hcon.le
    (by rw [← e2]; linarith)
  rw [min_self] at hA
  have k : Λ ^ 2 * (2 * (1 / Λ * (1 / Λ))) = 2 := by field_simp
  have := mul_le_mul_of_nonneg_left hA (sq_nonneg Λ)
  linarith

/-- an oriented pair: `rk` has blue `≥ 1/(96Λ)` on `[0, σ]` -/
theorem pair_oriented_e (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hrh : Col rh)
    (hj : Col rj) (hk : Col rk) {Λ B e σ d Pm : ℝ} (hΛ0 : 0 < Λ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hσ : 0 ≤ σ) (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (hLP : Λ ^ 2 * (c * LPe Λ c μj μk ν rc rh rj rk) ≤ Pm) (hPm : Pm ≤ 3 / 2)
    (hβ : 1 / (96 * Λ) ≤ σ - Q rk σ) (hd1 : 2 * B - 1 ≤ d) (hd2 : 1 - 2 * B ≤ d)
    (hw1 : 3 / 4 + σ ≤ 2 * B - 2 * σ - 2 * e) (hw2 : 2 * σ + 2 * e ≤ 3 / 4)
    (hw3 : 2 * e + 2 * σ + 2 / Λ + d ≤ 3 * B - 1) (hw4 : 2 * e + 2 * σ + 2 / Λ + d ≤ 1)
    (hΛB : 3 * B ≤ Λ) :
    3 / 4 - Q rj (3 / 4) ≤ 2 * σ + 2 * e + 24 * Pm / Λ
      ∧ Q rk 1 ≤ 2 * d + 4 * e + 5 * σ + (5 / 2 + 24 * Pm) / Λ := by
  set u := 2 * σ + 2 * e with hu
  set v := 2 * B - 2 * σ - 2 * e with hv
  have hu0 : 0 ≤ u := by positivity
  have hbc := pair_blue_clear_e (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hrh hj hk
    (σ := σ) (u := u) (v := v) hB he hS1 hS2 hσ (by linarith) (by linarith) (by linarith)
    (by linarith)
    (fun ω hω => by
      have := le_min (show 2 * σ + 2 * e ≤ ω by linarith [hω.1])
        (show 2 * σ + 2 * e ≤ 2 * B - ω by linarith [hω.2])
      linarith)
  rw [Asym.Q_compl _ hk, Asym.Q_compl _ hj, Asym.Q_compl _ hj] at hbc
  set X := (v - σ - Q rj (v - σ)) - (u - Q rj u) with hX
  have hX0 : 0 ≤ X := by have := blue_mono hj (show u ≤ v - σ by linarith); linarith
  have hXb : X ≤ 24 * Pm / Λ := by
    have h1 : 4 * (1 / (96 * Λ)) * X ≤ c * LPe Λ c μj μk ν rc rh rj rk := by
      have := mul_le_mul_of_nonneg_right hβ hX0
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Λ)
    have e1 : Λ ^ 2 * (4 * (1 / (96 * Λ)) * X) = Λ * X / 24 := by field_simp; ring
    rw [le_div_iff₀ hΛ0]; nlinarith
  have hQ0 : ∀ x, 0 ≤ x → 0 ≤ Q rj x := fun x hx => by
    have := Q_mono hj hx; simpa [Q] using this
  refine ⟨?_, ?_⟩
  · have := blue_mono hj (show 3 / 4 ≤ v - σ by linarith)
    have := hQ0 u hu0
    linarith
  · set u₀ := 2 * e + 2 * σ + 3 / (2 * Λ) + d with hu0d
    have hd0 : 0 ≤ d := by linarith
    have ei : 3 / (2 * Λ) = 1 / Λ + 1 / (2 * Λ) := by field_simp; ring
    have ei2 : 2 / Λ = 1 / Λ + 1 / Λ := by ring
    have ip : 0 < 1 / (2 * Λ) := by positivity
    have ip1 : 0 < 1 / Λ := by positivity
    have ih : 1 / (2 * Λ) + 1 / (2 * Λ) = 1 / Λ := by field_simp; ring
    have hfr := pair_free_red_e (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hrh hj hk
      (u₀ := u₀) (Pm := Pm) hΛ0 hB he hS2 (by rw [hu0d, ei]; linarith) (by rw [hu0d, ei]; linarith)
      (by rw [hu0d, ei]; linarith) (by rw [hu0d, ei]; linarith) hΛB hLP (by linarith)
    unfold Pp at hfr
    have hku := Q_le hk (show 0 ≤ u₀ by rw [hu0d]; positivity)
    have hbl : (1 - Q rj 1) - (u₀ - Q rj u₀) ≤ X + d + 3 * σ + 2 * e := by
      have b1 := blue_mono hj (show u ≤ u₀ by rw [hu0d]; linarith)
      rcases le_or_gt 1 (v - σ) with h1 | h1
      · have := blue_mono hj h1; linarith
      · have := Q_mono hj h1.le
        linarith
    have : 24 * Pm / Λ + 3 / (2 * Λ) + 1 / Λ = (5 / 2 + 24 * Pm) / Λ := by field_simp; ring
    linarith

end AxayCO
