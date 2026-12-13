/-
  AxayCZ.SOPairRest — the low-blue rest of the pair loss is paid by the β credit.

  `pair_net_win` leaves, for each pair, the rest `∫₀¹ r₋(ξ)·min((ξ* − ξ)₊, Q kl 1)`, where `kl` is
  the J₊ blue below ¾ (its mass is the β of the class at ¾). The T₁ loss counts it twice.
  * `rest_pay`: if every pair has `Q₋(1) ≤ 1/24` and `Q kl 1 ≤ β`, then
    `2Σ rest ≤ (1/12)Σβ`.
  * `pair_acct_win3`: the class tradeoff has room for a weight `1/3` (not only `1/4`) on the blue
    below ¾; the extra `1/12` is returned as a separate term.
  * `pair_win_num3`: the model constants (a ≥ 100c, 12/13 ≤ m ≤ 1) allow that weight, since
    the threshold `ts = 2am/(2a + c) ≥ 11/12`.
-/
import AxayCZ.SOPairWin
import AxayCZ.SOPairWinLoss

open MeasureTheory Set Asym

noncomputable section

namespace AxaySO

theorem pair_acct_win3 {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i, Col (ν i))
    (hu : ∀ i, Col (u i)) {α κ w m X₀ ts c1 k : ℝ} (hk : (S.card : ℝ) = k)
    (hα : 0 < α) (hκ : 0 < κ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hts : ts * (α + κ) = κ * m)
    (hX0 : 0 ≤ X₀) (hX34 : X₀ ≤ 3 / 4) (h34 : 3 / 4 ≤ ts) (htsm : ts ≤ m)
    (hA : (c1 + 1 / 3) * w ≤ (α + κ) * (ts - X₀))
    (hB : 1 / 3 * w ≤ (α + κ) * (ts - 3 / 4))
    (hD1 : c1 + 1 / 3 ≤ 2 * (m - X₀)) (hD2 : 1 / 3 ≤ 2 * (m - 3 / 4))
    (hε : 2 * ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4)) ≤ 1 / 64) :
    k * (α * κ * m ^ 2 / (2 * (α + κ)))
      ≤ ∑ i ∈ S, ((∫ x in (0:ℝ)..m, (α * x * (1 - ν i x) + κ * (m - x) * ν i x))
            + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x)))
        - c1 * ∑ i ∈ S, (w * Q (ν i) X₀ + (1 - w) * Q (u i) X₀)
        - 8 * (2 * ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4))) ^ 2
        - (α + κ) * (∑ i ∈ S, ∫ x in (3 / 4 : ℝ)..ts, ν i x * (ts - x))
        - 1 / 12 * ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4)) := by
  have each : ∀ i ∈ S, α * κ * m ^ 2 / (2 * (α + κ))
      ≤ (∫ x in (0:ℝ)..m, (α * x * (1 - ν i x) + κ * (m - x) * ν i x))
        + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x))
        - c1 * (w * Q (ν i) X₀ + (1 - w) * Q (u i) X₀)
        - 1 / 3 * (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4))
        - (α + κ) * ∫ x in (3 / 4 : ℝ)..ts, ν i x * (ts - x) := fun i _ =>
    class_acct_win (hν i) (hu i) hα hκ hw1 hts hX0 hX34 h34 htsm hA hB hD1 hD2
  have hsum := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul, hk] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  set E := ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4)) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun i _ => by
    have := Q_nonneg (hν i) (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (hu i) (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have : 0 ≤ 1 - w := by linarith
    positivity)
  have hramp : 8 * (2 * E) ^ 2 ≤ 1 / 4 * E := by nlinarith
  set A := ∑ i ∈ S, ((∫ x in (0:ℝ)..m, (α * x * (1 - ν i x) + κ * (m - x) * ν i x))
            + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x))) with hAdef
  set C := ∑ i ∈ S, (w * Q (ν i) X₀ + (1 - w) * Q (u i) X₀) with hCdef
  set D := ∑ i ∈ S, ∫ x in (3 / 4 : ℝ)..ts, ν i x * (ts - x) with hDdef
  linarith

lemma num_ts_ge {a c m : ℝ} (hc : 1 ≤ c) (ha : 100 * c ≤ a) (hm1 : 12 / 13 ≤ m) (hm2 : m ≤ 1) :
    11 / 12 ≤ 2 * a * m / (2 * a + c) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hac : 0 < 2 * a + c := by linarith
  have eT : 2 * a * m / (2 * a + c) = m - c * m / (2 * a + c) := by field_simp; ring
  have hcm : c * m / (2 * a + c) ≤ c / (2 * a) := by
    rw [div_le_div_iff₀ hac (by positivity)]
    have : 0 ≤ c * (2 * a) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm2 this]
  have hca : c / (2 * a) ≤ 1 / 200 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [eT]; linarith

lemma num_weights3 {a c ts X₀ c1 : ℝ} (hc : 0 < c) (ha : 0 < a) (hX : 0 ≤ ts - X₀)
    (h : c1 + 1 / 3 ≤ 2 * (ts - X₀)) :
    (c1 + 1 / 3) * (1 / a) ≤ (c / a ^ 2 + 2 / a) * (ts - X₀) := by
  have h1 : (c1 + 1 / 3) * (1 / a) ≤ 2 / a * (ts - X₀) := by
    rw [show (c1 + 1 / 3) * (1 / a) = (c1 + 1 / 3) / a by ring,
      show 2 / a * (ts - X₀) = 2 * (ts - X₀) / a by ring]
    exact div_le_div_of_nonneg_right h ha.le
  have h2 : 0 ≤ c / a ^ 2 * (ts - X₀) := mul_nonneg (by positivity) hX
  nlinarith

/-- **the pair side with the model constants and the extra β credit `1/12`.** -/
theorem pair_win_num3 {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i, Col (ν i))
    (hu : ∀ i, Col (u i)) {a c m X₀ c1 : ℝ} (hc : 1 ≤ c) (ha : 100 * c ≤ a)
    (hk : (S.card : ℝ) = (c - 1) / 2)
    (hm1 : 12 / 13 ≤ m) (hm2 : m ≤ 1) (hX0 : 0 ≤ X₀) (hX0' : X₀ ≤ 27 / 100)
    (hc1' : c1 ≤ 55 / 100)
    (hε : 2 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4)) ≤ 1 / 64) :
    (c - 1) / 2 * (c * m ^ 2 / (a * (2 * a + c)))
      ≤ ∑ i ∈ S, ((∫ x in (0:ℝ)..m, (c / a ^ 2 * x * (1 - ν i x) + 2 / a * (m - x) * ν i x))
            + 2 * (1 - 1 / a) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x)))
        - c1 * ∑ i ∈ S, (1 / a * Q (ν i) X₀ + (1 - 1 / a) * Q (u i) X₀)
        - 8 * (2 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4))) ^ 2
        - (c / a ^ 2 + 2 / a) * (∑ i ∈ S, ∫ x in (3 / 4 : ℝ)..(2 * a * m / (2 * a + c)),
            ν i x * (2 * a * m / (2 * a + c) - x))
        - 1 / 12 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4)) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hts, h34, htsm, hη0, hts78, _⟩ := num_ts hc ha hm1 hm2
  have h1112 := num_ts_ge hc ha hm1 hm2
  have hw1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have main := pair_acct_win3 S ν u hν hu (c1 := c1) hk (by positivity : 0 < c / a ^ 2)
    (by positivity : 0 < 2 / a) (by positivity) hw1 hts hX0 (by linarith) (by linarith) htsm
    (num_weights3 hc0 ha0 (by linarith) (by linarith))
    (num_weights3 (c1 := 0) hc0 ha0 (by linarith) (by linarith) |>.trans_eq' (by ring))
    (by linarith) (by linarith) hε
  rw [num_tri hc0 ha0] at main
  exact main

/-- **the low-blue rest is paid by the extra β credit.** -/
theorem rest_pay {ι : Type*} (S : Finset ι) (f kl : ι → ℝ → ℝ) (hf : ∀ i, Col (f i))
    (hkl : ∀ i, Col (kl i)) (ξs β : ι → ℝ)
    (hQf : ∀ i ∈ S, Q (f i) 1 ≤ 1 / 24) (hkβ : ∀ i ∈ S, Q (kl i) 1 ≤ β i) :
    2 * ∑ i ∈ S, (∫ ξ in (0:ℝ)..1, f i ξ * min (max (ξs i - ξ) 0) (Q (kl i) 1))
      ≤ 1 / 12 * ∑ i ∈ S, β i := by
  have each : ∀ i ∈ S, (∫ ξ in (0:ℝ)..1, f i ξ * min (max (ξs i - ξ) 0) (Q (kl i) 1))
      ≤ β i / 24 := by
    intro i hi
    have hK0 : 0 ≤ Q (kl i) 1 := Q_nonneg (hkl i) (by norm_num)
    have hF0 : 0 ≤ Q (f i) 1 := Q_nonneg (hf i) (by norm_num)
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
    have := hkβ i hi
    have := hQf i hi
    nlinarith
  have hs := Finset.sum_le_sum each
  rw [← Finset.sum_div] at hs
  linarith

end AxaySO
