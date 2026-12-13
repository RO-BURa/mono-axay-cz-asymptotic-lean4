/-
  AxayCZ.PairAmp — **the two amplified pieces of a pair's ledger.**
  A pair `{j, c − j}` pays, in `c · LP`, twice the middle blue-pair overlap
  `∫ min(RR rc, 2 BBx rj rk)` and twice the free red-pair overlap
  `∫ min(ω − 2B − 2e, 2 RRx rj rk)` (the class-c colour blue on `[B, 2B]` up to `e`).
  In the normalised pair cost `Λ² · c · LP` both come with the factor `Λ²`,
  so a near-optimal pair can carry only `O(1/Λ²)` of either.
-/
import AxayCZ.PairP3

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {Λ c : ℝ} {μj μk ν rc rj rk : ℝ → ℝ}

/-- **pair amplification**: middle blue pairs on `[t, s]` and free red pairs on `[S, S + L]` -/
theorem pair_amp (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {B e t s S L : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hsS : s ≤ S) (h2B : 2 * B ≤ S) (hL : 0 ≤ L)
    (hSL : S + L ≤ Λ) (h3B : S + L ≤ 3 * B) :
    2 * (∫ ω in t..s, min (RR rc ω) (2 * BBx rj rk ω))
      + 2 * (∫ ω in S..(S + L), min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω))
      ≤ c * LP Λ c μj μk ν rc rj rk := by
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
      ≤ min (RR rc ω + 2 * RRx rj rk ω) (BB rc ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := ht0.trans hω.1
    have f0 := RRx_nonneg hj hk ω0
    have b0 : 0 ≤ BB rc ω := RR_nonneg hc.compl ω0
    exact le_min (le_trans (min_le_left _ _) (by linarith))
      (le_trans (min_le_right _ _) (by linarith))
  have hF : ∀ ω ∈ Icc S (S + L), min (ω - 2 * B - 2 * e) (2 * RRx rj rk ω)
      ≤ min (RR rc ω + 2 * RRx rj rk ω) (BB rc ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := by linarith [hω.1]
    have r0 := RR_nonneg hc ω0
    have b0 : 0 ≤ BBx rj rk ω := RRx_nonneg hbj hbk ω0
    have hbf := BB_free hc hS2 hB (show 2 * B ≤ ω by linarith [hω.1]) (by linarith [hω.2])
    exact le_min (le_trans (min_le_right _ _) (by linarith))
      (le_trans (min_le_left _ _) (by linarith))
  have h := master (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hj hk
    (σ := 0) (t := t) (s := s) (S := S) (L := L) le_rfl ht0 hts hsS hL hSL (by norm_num) iM iF hM hF
  simp only [intervalIntegral.integral_same, zero_add] at h
  linarith

/-- the pair's excess red function `P = Q rj + Q rk − ω` -/
def Pp (rj rk : ℝ → ℝ) (ω : ℝ) : ℝ := Q rj ω + Q rk ω - ω

lemma Pp_lip (hj : Col rj) (hk : Col rk) {x y : ℝ} (hxy : x ≤ y) :
    |Pp rj rk y - Pp rj rk x| ≤ y - x := by
  have a1 := Q_mono hj hxy; have a2 := Q_lip hj hxy
  have b1 := Q_mono hk hxy; have b2 := Q_lip hk hxy
  unfold Pp; rw [abs_le]; constructor <;> linarith

/-- blue pairs: `BBx ≥ −P` -/
lemma BBx_ge_negPp (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) :
    -Pp rj rk ω ≤ BBx rj rk ω := by
  have hw := RRx_window hj.compl hk.compl (ω := ω) (α := 0) (β := ω) le_rfl hω le_rfl
  rw [Q_compl rj hj, Q_compl rj hj, Q_compl rk hk, Q_compl rk hk] at hw
  have hQ0 : ∀ r : ℝ → ℝ, Q r 0 = 0 := fun r => by unfold Q; simp
  simp only [sub_self, sub_zero, hQ0] at hw
  have : BBx rj rk ω = RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω := rfl
  unfold Pp; rw [this]; linarith

/-- free red pairs: `RRx(ω) ≥ P(1) − P(ω − 1)` for `ω ∈ [1, 2]` -/
lemma RRx_ge_Pp (hj : Col rj) (hk : Col rk) {ω : ℝ} (h1 : 1 ≤ ω) (h2 : ω ≤ 2) :
    Pp rj rk 1 - Pp rj rk (ω - 1) ≤ RRx rj rk ω := by
  have hw := RRx_window hj hk (ω := ω) (α := ω - 1) (β := 1) (by linarith) (by linarith)
    (by linarith)
  have e1 : ω - (ω - 1) = 1 := by ring
  rw [e1] at hw
  unfold Pp; linarith

/-- the class-c red pairs in the middle: `RR rc ≥ min(ω, 2B − ω) − 2e` -/
lemma RR_midP (hc : Col rc) {B e ω : ℝ} (hS1 : B - Q rc B ≤ e) (hω0 : 0 ≤ ω) (hω : ω ≤ 2 * B) :
    min ω (2 * B - ω) - 2 * e ≤ RR rc ω := by
  rcases le_total ω B with h | h
  · have := AxayCK.RR_ge_blueK hc hω0 h
    have := min_le_left ω (2 * B - ω)
    linarith
  · have hw := RRx_window hc hc (ω := ω) (α := ω - B) (β := B) (by linarith) (by linarith)
      (by linarith)
    have e1 : ω - (ω - B) = B := by ring
    rw [e1] at hw
    have hq := Q_le hc (show 0 ≤ ω - B by linarith)
    have hRR : RR rc ω = RRx rc rc ω := rfl
    have := min_le_right ω (2 * B - ω)
    rw [hRR]; linarith

/-- a nonnegative integrand bounded below on a sub-interval -/
lemma int_sub_ge {f : ℝ → ℝ} {t s u v A : ℝ} (htu : t ≤ u) (huv : u ≤ v) (hvs : v ≤ s)
    (hf : IntervalIntegrable f volume t s) (h0 : ∀ ω ∈ Icc t s, 0 ≤ f ω)
    (hA : ∀ ω ∈ Icc u v, A ≤ f ω) : (v - u) * A ≤ ∫ ω in t..s, f ω := by
  have hsub : IntervalIntegrable f volume u v :=
    hf.mono_set (by rw [uIcc_of_le (htu.trans (huv.trans hvs)), uIcc_of_le huv]
                    exact Icc_subset_Icc htu hvs)
  have k1 : ∫ ω in u..v, A ≤ ∫ ω in u..v, f ω :=
    intervalIntegral.integral_mono_on huv intervalIntegrable_const hsub hA
  have k2 : ∫ ω in u..v, f ω ≤ ∫ ω in t..s, f ω := by
    apply intervalIntegral.integral_mono_interval htu huv hvs _ hf
    exact ae_restrict_of_forall_mem measurableSet_Ioc
      (fun ω hω => by simpa using h0 ω (Ioc_subset_Icc_self hω))
  rw [intervalIntegral.integral_const, smul_eq_mul] at k1
  linarith

/-- **pointwise form, middle**: a dip `P(ω₀) ≤ −h` costs `2h · min(m₀, h)` in `c · LP` -/
theorem pair_amp_mid (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {B e t s ω₀ h m₀ : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (ht0 : 0 ≤ t) (hlo : t ≤ ω₀ - h / 2) (hhi : ω₀ + h / 2 ≤ s) (hs : s ≤ 2 * B)
    (hsΛ : 2 * B ≤ Λ) (h0 : 0 ≤ h) (hP : h ≤ -Pp rj rk ω₀)
    (hm : m₀ ≤ min (ω₀ - h / 2) (2 * B - (ω₀ + h / 2)) - 2 * e) :
    2 * (h * min m₀ h) ≤ c * LP Λ c μj μk ν rc rj rk := by
  have hA := pair_amp (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hj hk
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
theorem pair_amp_free (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {B e u₀ h m₁ : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS2 : Q rc (2 * B) - Q rc B ≤ e) (h0 : 0 ≤ h)
    (hlo : 2 * B + 2 * e ≤ 1 + u₀ - h / 2) (hlo1 : 0 ≤ u₀ - h / 2)
    (hhi : 1 + u₀ + h / 2 ≤ 3 * B) (hhi2 : u₀ + h / 2 ≤ 1) (hΛ : 3 * B ≤ Λ)
    (hP : h ≤ Pp rj rk 1 - Pp rj rk u₀) (hm : m₁ ≤ 1 + u₀ - h / 2 - 2 * B - 2 * e) :
    2 * (h * min m₁ h) ≤ c * LP Λ c μj μk ν rc rj rk := by
  set S := 1 + u₀ - h / 2 with hS
  have hA := pair_amp (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hj hk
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

end AxayCO
