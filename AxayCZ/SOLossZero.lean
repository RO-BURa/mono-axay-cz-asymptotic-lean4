/-
  AxayCZ.SOLossZero — the window loss from J₋ red within `t₀` of `0` (loss₀) is paid by T₃.

  `win_link_net` leaves, for each pair, `loss₀ = (2/a)∫₀^{m−¾} ν(m − s) Q₋(min(s, t₀)) ds`.
  On `ω ∈ [0, 1/λ]` the red part of T₃ is `cc·(cP̄)₊ ≥ cc·cP̄`, and `cP̄` contains `+2ΣQ₋(ω)`
  (the term that L1 drops). So T₃ has the extra `2∫₀^{1/λ} cc·ΣQ₋`, with
  `cc(ω) = (1/c)Σ_j μ_j(λω)` (`λ = a/c`); for each pair it is at least `(1/c)(1 − ν(λω))`, the red
  multiples of its own J₊ class.
  * `gain_ge`: `∫₀^U cc·Q₋ ≥ Q₋(t₀)·∫_{t₀}^U cc`.
  * `gain_sub`: `∫_{t₀}^U cc ≥ (1/a)∫_{λt₀}^m (1 − ν)` (change of variable `y = λω`).
  * `loss0_pay`: `loss₀ ≤ 2Q₋(t₀)·K + (2/a)Q₋(t₀)·Qν(¾)` whenever `K ≥ (1/a)∫_{λt₀}^m (1 − ν)`.
    The point: the window mass `N = ∫_{¾}^m ν ≤ m − ¾` satisfies `2N ≤ m/2 ≤ m − λt₀` (`m ≤ 1`).
  * `loss0_by_T3`: the two together.
  * `rest_loss0_pay`: if every pair has `Q₋(1) ≤ 1/48`, the β credit `1/12` of `pair_win_num3`
    pays both the low-blue rest and the β part of `loss₀`.
-/
import AxayCZ.SOWinRedNet
import AxayCZ.SOPairRest

open MeasureTheory Set Asym

noncomputable section

namespace AxaySO

/-- the T₃ gain from J₋ red, without Fubini -/
lemma gain_ge {cc f : ℝ → ℝ} (hcc : Col cc) (hf : Col f) {t₀ U : ℝ} (ht0 : 0 ≤ t₀)
    (htU : t₀ ≤ U) :
    Q f t₀ * ∫ ω in t₀..U, cc ω ≤ ∫ ω in (0:ℝ)..U, cc ω * Q f ω := by
  have cQ : Continuous (Q f) := continuous_Q hf
  have i1 : ∀ p q : ℝ, IntervalIntegrable (fun ω => cc ω * Q f ω) volume p q := fun p q =>
    (ii_col hcc p q).mul_continuousOn cQ.continuousOn
  have hU0 : 0 ≤ U := ht0.trans htU
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 0 t₀) (i1 t₀ U)]
  have h0 : 0 ≤ ∫ ω in (0:ℝ)..t₀, cc ω * Q f ω :=
    intervalIntegral.integral_nonneg ht0 (fun ω hω => mul_nonneg (hcc.nonneg ω) (Q_nonneg hf hω.1))
  have h1 : ∫ ω in t₀..U, cc ω * Q f t₀ ≤ ∫ ω in t₀..U, cc ω * Q f ω :=
    intervalIntegral.integral_mono_on htU ((ii_col hcc _ _).mul_const _) (i1 _ _)
      (fun ω hω => mul_le_mul_of_nonneg_left (Q_mono hf hω.1) (hcc.nonneg ω))
  rw [intervalIntegral.integral_mul_const] at h1
  linarith

/-- change of variable: the J₊ red multiples inside `cc` -/
lemma gain_sub {cc ν : ℝ → ℝ} (hcc : Col cc) (hν : Col ν) {a c t₀ m U : ℝ} (ha : 0 < a)
    (hc : 0 < c) (ht0 : 0 ≤ t₀) (hpm : a / c * t₀ ≤ m) (hmU : m / (a / c) ≤ U)
    (hlow : ∀ ω ∈ Icc t₀ (m / (a / c)), (1 / c) * (1 - ν (a / c * ω)) ≤ cc ω) :
    (1 / a) * ∫ y in (a / c * t₀)..m, (1 - ν y) ≤ ∫ ω in t₀..U, cc ω := by
  set l := a / c with hl
  have hl0 : 0 < l := by positivity
  have htm : t₀ ≤ m / l := by rw [le_div_iff₀ hl0]; linarith
  have i1 : ∀ p q : ℝ, IntervalIntegrable cc volume p q := ii_col hcc
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 t₀ (m / l)) (i1 (m / l) U)]
  have hrest : 0 ≤ ∫ ω in (m / l)..U, cc ω := intervalIntegral.integral_nonneg hmU (fun ω _ => hcc.nonneg ω)
  have hνc : Col (fun ω => ν (l * ω)) :=
    ⟨hν.meas.comp (measurable_const.mul measurable_id), fun _ => hν.nonneg _, fun _ => hν.le_one _⟩
  have iL : IntervalIntegrable (fun ω => (1 / c) * (1 - ν (l * ω))) volume t₀ (m / l) :=
    ((ii_col hνc.compl t₀ (m / l)).const_mul (1 / c))
  have hmono : ∫ ω in t₀..(m / l), (1 / c) * (1 - ν (l * ω)) ≤ ∫ ω in t₀..(m / l), cc ω :=
    intervalIntegral.integral_mono_on htm iL (i1 _ _) hlow
  have e : ∫ ω in t₀..(m / l), (1 / c) * (1 - ν (l * ω))
      = (1 / a) * ∫ y in (l * t₀)..m, (1 - ν y) := by
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_mul_left (fun y => 1 - ν y) (c := l) hl0.ne'
      (a := t₀) (b := m / l)
    rw [this, show l * (m / l) = m by field_simp, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [hl]; field_simp
  rw [e] at hmono
  linarith

/-- **loss₀ is paid by the T₃ share `K` up to a β term.** -/
theorem loss0_pay {ν f : ℝ → ℝ} (hν : Col ν) (hf : Col f) {a m t₀ p K : ℝ} (ha : 0 < a)
    (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1) (ht0 : 0 ≤ t₀) (hp0 : 0 ≤ p) (hpm : p ≤ m / 2)
    (hK : (1 / a) * ∫ y in p..m, (1 - ν y) ≤ K) :
    2 / a * ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)
      ≤ 2 * Q f t₀ * K + 2 / a * Q f t₀ * Q ν (3 / 4) := by
  have hνw : Col (fun s => ν (m - s)) :=
    ⟨hν.meas.comp (measurable_const.sub measurable_id), fun s => hν.nonneg _, fun s => hν.le_one _⟩
  have hD : (0:ℝ) ≤ m - 3 / 4 := by linarith
  have hQt : 0 ≤ Q f t₀ := Q_nonneg hf ht0
  -- pointwise Q₋(min(s, t₀)) ≤ Q₋(t₀)
  have i1 : IntervalIntegrable (fun s => ν (m - s) * Q f (min s t₀)) volume 0 (m - 3 / 4) :=
    (ii_col hνw _ _).mul_continuousOn
      ((continuous_Q hf).comp (continuous_id.min continuous_const)).continuousOn
  have hle : ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)
      ≤ ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f t₀ :=
    intervalIntegral.integral_mono_on hD i1 ((ii_col hνw _ _).mul_const _)
      (fun s _ => mul_le_mul_of_nonneg_left (Q_mono hf (min_le_right _ _)) (hν.nonneg _))
  rw [intervalIntegral.integral_mul_const] at hle
  -- the window mass
  have eN : ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) = ∫ x in (3 / 4 : ℝ)..m, ν x := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := m - 3 / 4) ν m
    rw [this, show m - (m - 3 / 4) = 3 / 4 by ring, sub_zero]
  rw [eN] at hle
  set N := ∫ x in (3 / 4 : ℝ)..m, ν x with hN
  have hN1 : N ≤ m - 3 / 4 := by
    have := intervalIntegral.integral_mono_on hm (ii_col hν _ _) (continuous_const.intervalIntegrable
      (μ := volume) (3 / 4) m) (fun x _ => hν.le_one x)
    simp at this; rw [hN]; linarith
  -- the red multiples of J₊ above p
  have hp34 : p ≤ 3 / 4 := by linarith
  have eR : ∫ y in p..m, (1 - ν y) = (m - p) - ((Q ν (3 / 4) - Q ν p) + N) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (ii_col hν _ _)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hν p (3 / 4)) (ii_col hν (3 / 4) m),
      ← Q_sub hν]
  rw [eR] at hK
  have hQp : 0 ≤ Q ν p := Q_nonneg hν hp0
  -- 2N ≤ m − p, so K ≥ (N − Qν(¾))/a
  have hKa : (1 / a) * (N - Q ν (3 / 4)) ≤ K := by
    have : N - Q ν (3 / 4) ≤ (m - p) - ((Q ν (3 / 4) - Q ν p) + N) := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 1 / a)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hKa (by positivity : (0:ℝ) ≤ 2 * Q f t₀)
  have e3 : 2 / a * (N * Q f t₀) = 2 * Q f t₀ * ((1 / a) * (N - Q ν (3 / 4)))
      + 2 / a * Q f t₀ * Q ν (3 / 4) := by ring
  have h4 := mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2 / a)
  linarith

/-- **loss₀ against the T₃ gain.** `U = 1/λ` is the range where T₃ sees the red multiples. -/
theorem loss0_by_T3 {ν f cc : ℝ → ℝ} (hν : Col ν) (hf : Col f) (hcc : Col cc) {a c m t₀ U : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1) (ht0 : 0 ≤ t₀)
    (hpm : a / c * t₀ ≤ m / 2) (hmU : m / (a / c) ≤ U)
    (hlow : ∀ ω ∈ Icc t₀ (m / (a / c)), (1 / c) * (1 - ν (a / c * ω)) ≤ cc ω) :
    2 / a * ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)
      ≤ 2 * (∫ ω in (0:ℝ)..U, cc ω * Q f ω) + 2 / a * Q f t₀ * Q ν (3 / 4) := by
  have hp0 : 0 ≤ a / c * t₀ := by positivity
  have hS := gain_sub hcc hν ha hc ht0 (by linarith) hmU hlow
  have hL := loss0_pay hν hf ha hm hm1 ht0 hp0 hpm hS
  have htU : t₀ ≤ U := by
    have hl0 : 0 < a / c := by positivity
    have : t₀ ≤ m / (a / c) := by rw [le_div_iff₀ hl0]; linarith
    linarith
  have hG := gain_ge hcc hf ht0 htU
  have e : 2 * Q f t₀ * (∫ ω in t₀..U, cc ω) = 2 * (Q f t₀ * ∫ ω in t₀..U, cc ω) := by ring
  rw [e] at hL
  linarith

/-- **the β credit `1/12` pays the low-blue rest and the β part of loss₀**, when every pair has
  `Q₋(1) ≤ 1/48`. -/
theorem rest_loss0_pay {ι : Type*} (S : Finset ι) (f kl ν : ι → ℝ → ℝ) (hf : ∀ i, Col (f i))
    (hkl : ∀ i, Col (kl i)) (hν : ∀ i, Col (ν i)) (ξs β : ι → ℝ) {a t₀ : ℝ} (ha : 0 < a)
    (ht0 : 0 ≤ t₀) (ht1 : t₀ ≤ 1)
    (hQf : ∀ i ∈ S, Q (f i) 1 ≤ 1 / 48) (hkβ : ∀ i ∈ S, Q (kl i) 1 ≤ β i)
    (hνβ : ∀ i ∈ S, 1 / a * Q (ν i) (3 / 4) ≤ β i) :
    2 * (∑ i ∈ S, (∫ ξ in (0:ℝ)..1, f i ξ * min (max (ξs i - ξ) 0) (Q (kl i) 1)))
      + ∑ i ∈ S, 2 / a * Q (f i) t₀ * Q (ν i) (3 / 4)
      ≤ 1 / 12 * ∑ i ∈ S, β i := by
  have each : ∀ i ∈ S, 2 * (∫ ξ in (0:ℝ)..1, f i ξ * min (max (ξs i - ξ) 0) (Q (kl i) 1))
      + 2 / a * Q (f i) t₀ * Q (ν i) (3 / 4) ≤ 1 / 12 * β i := by
    intro i hi
    have hK0 : 0 ≤ Q (kl i) 1 := Q_nonneg (hkl i) (by norm_num)
    have hF0 : 0 ≤ Q (f i) t₀ := Q_nonneg (hf i) ht0
    have hFt : Q (f i) t₀ ≤ Q (f i) 1 := Q_mono (hf i) ht1
    have cM : Continuous fun ξ : ℝ => min (max (ξs i - ξ) 0) (Q (kl i) 1) := by fun_prop
    have i1 : IntervalIntegrable (fun ξ => f i ξ * min (max (ξs i - ξ) 0) (Q (kl i) 1))
        volume 0 1 := (ii_col (hf i) 0 1).mul_continuousOn cM.continuousOn
    have i2 : IntervalIntegrable (fun ξ => f i ξ * Q (kl i) 1) volume 0 1 :=
      (ii_col (hf i) 0 1).mul_const _
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) i1 i2
      (fun ξ _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ((hf i).nonneg ξ))
    have e : (∫ ξ in (0:ℝ)..1, f i ξ * Q (kl i) 1) = Q (f i) 1 * Q (kl i) 1 := by
      rw [intervalIntegral.integral_mul_const]; rfl
    rw [e] at hmono
    have h1 := hkβ i hi
    have h2 := hQf i hi
    have h3 := hνβ i hi
    have hF1 : 0 ≤ Q (f i) 1 := hF0.trans hFt
    have hνQ : 0 ≤ 1 / a * Q (ν i) (3 / 4) :=
      mul_nonneg (by positivity) (Q_nonneg (hν i) (by norm_num))
    have e2 : 2 / a * Q (f i) t₀ * Q (ν i) (3 / 4) = 2 * Q (f i) t₀ * (1 / a * Q (ν i) (3 / 4)) := by ring
    rw [e2]
    have hb0 : 0 ≤ β i := hK0.trans h1
    have k1 : Q (f i) 1 * Q (kl i) 1 ≤ 1 / 48 * β i := by
      calc Q (f i) 1 * Q (kl i) 1 ≤ Q (f i) 1 * β i := mul_le_mul_of_nonneg_left h1 hF1
        _ ≤ 1 / 48 * β i := mul_le_mul_of_nonneg_right h2 hb0
    have k2 : Q (f i) t₀ * (1 / a * Q (ν i) (3 / 4)) ≤ 1 / 48 * β i := by
      calc Q (f i) t₀ * (1 / a * Q (ν i) (3 / 4)) ≤ Q (f i) t₀ * β i :=
            mul_le_mul_of_nonneg_left h3 hF0
        _ ≤ 1 / 48 * β i := mul_le_mul_of_nonneg_right (hFt.trans h2) hb0
    linarith
  have hs := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  exact hs

end AxaySO
