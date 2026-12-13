/-
  AxayCZ.SOPairSideA — bookkeeping for the pair side (odd c).

  * `Q_one_sub_rd`: the J₊ blue mass splits as `(1/a)·(blue multiples) + (1 − 1/a)·(blue rest)`.
  * `Q_klF_eq`: `Q kl (x) = (1/a)Qν(min(x, ¾)) + (1 − 1/a)Qu(min(x, ¾))`, `ν = 1 − μ₊`, `u = 1 − q₊`.
  * `Q_khF_low`: no blue multiple of the window `(¾, m]` below `¾`.
  * `int_YloYhi`: `∫₀^m (Ylo + Yhi) = Σ_j [(2/a)∫₀^m ν_j(m − x) + 2(1 − 1/a)∫₀^{¾} u_j(m − x)]`,
    the `κ` part of the pair accounting.
  * `pair_win_num3S`, `rest_payS`: `pair_win_num3` and `rest_pay` with the colour hypotheses only on
    the pairs (the members outside `S` need not be colourings).
-/
import AxayCZ.SOT1Ts
import AxayCZ.SOPairRest

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {a : ℝ} {μ q : ℝ → ℝ}

lemma Q_one_sub_rd (hμ : Col μ) (hq : Col q) (y : ℝ) :
    Q (fun x => 1 - rd a μ q x) y
      = 1 / a * Q (fun x => 1 - μ x) y + (1 - 1 / a) * Q (fun x => 1 - q x) y := by
  unfold Q
  rw [intervalIntegral.integral_congr (g := fun x => 1 / a * (1 - μ x) + (1 - 1 / a) * (1 - q x))
    (fun x _ => by simp only; unfold rd; ring)]
  rw [intervalIntegral.integral_add ((ii_col hμ.compl 0 y).const_mul _)
    ((ii_col hq.compl 0 y).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma Q_klF_eq (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {x : ℝ} (hx : 0 ≤ x) :
    Q (klF (rd a μ q)) x
      = 1 / a * Q (fun y => 1 - μ y) (min x (3 / 4))
        + (1 - 1 / a) * Q (fun y => 1 - q y) (min x (3 / 4)) := by
  have hr := Col.rd ha hμ hq
  unfold klF
  rw [Q_cutF_min hr.compl (by norm_num) hx]
  exact Q_one_sub_rd hμ hq _

lemma Q_khF_low {m ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 3 / 4) : Q (khF a μ m) ω = 0 := by
  unfold Q
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  · intro x hx
    rw [uIcc_of_le hω0] at hx
    unfold khF winF
    simp only
    rw [if_neg (by intro h; linarith [h.1, hx.2])]

theorem int_YloYhi {κ : Type*} (S : Finset κ) (μp qp : κ → ℝ → ℝ) (ha : 1 ≤ a)
    (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j)) {m : ℝ} (hm : 3 / 4 ≤ m) :
    (∫ ω in (0:ℝ)..m, (YloC S a μp qp ω + YhiC S a μp m ω))
      = ∑ j ∈ S, (2 / a * (∫ x in (0:ℝ)..m, (1 - μp j x) * (m - x))
          + 2 * (1 - 1 / a) * ∫ x in (0:ℝ)..(3 / 4), (1 - qp j x) * (m - x)) := by
  have hm0 : (0:ℝ) ≤ m := by linarith
  have h34 : (0:ℝ) ≤ 3 / 4 := by norm_num
  have e0 : ∀ ω, YloC S a μp qp ω + YhiC S a μp m ω
      = ∑ j ∈ S, (2 * Q (klF (rd a (μp j) (qp j))) ω + 2 * Q (khF a (μp j) m) ω) := by
    intro ω; unfold YloC YhiC
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [e0]
  have cK : ∀ j ∈ S, Col (klF (rd a (μp j) (qp j))) := fun j hj =>
    col_klF (Col.rd ha (hμ j hj) (hq j hj))
  have cH : ∀ j ∈ S, Col (khF a (μp j) m) := fun j hj => col_khF ha (hμ j hj) m
  rw [intervalIntegral.integral_finsetSum (fun j hj =>
    ((continuous_Q (cK j hj)).intervalIntegrable _ _).const_mul _ |>.add
      (((continuous_Q (cH j hj)).intervalIntegrable _ _).const_mul _))]
  apply Finset.sum_congr rfl
  intro j hj
  have hμj := hμ j hj
  have hqj := hq j hj
  have hr := Col.rd ha hμj hqj
  rw [intervalIntegral.integral_add (((continuous_Q (cK j hj)).intervalIntegrable _ _).const_mul _)
      (((continuous_Q (cH j hj)).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_Q (cK j hj) hm0, int_Q (cH j hj) hm0]
  have cmx : Continuous fun x : ℝ => m - x := by fun_prop
  have iP : ∀ g : ℝ → ℝ, Col g → ∀ u v : ℝ,
      IntervalIntegrable (fun x => g x * (m - x)) volume u v :=
    fun g hg u v => (ii_col hg u v).mul_continuousOn cmx.continuousOn
  -- kl part
  have eK : (∫ x in (0:ℝ)..m, klF (rd a (μp j) (qp j)) x * (m - x))
      = ∫ x in (0:ℝ)..(3 / 4), (1 - rd a (μp j) (qp j) x) * (m - x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4)
      (iP _ (cK j hj) 0 (3 / 4)) (iP _ (cK j hj) (3 / 4) m)]
    have z : (∫ x in (3 / 4 : ℝ)..m, klF (rd a (μp j) (qp j)) x * (m - x)) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
      · simp
      · refine Filter.Eventually.of_forall (fun x hx => ?_)
        rw [uIoc_of_le hm] at hx
        unfold klF cutF; rw [if_neg (by linarith [hx.1])]; ring
    rw [z, add_zero]
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le h34] at hx
    unfold klF cutF; simp only; rw [if_pos hx.2]
  -- kh part
  have eH : (∫ x in (0:ℝ)..m, khF a (μp j) m x * (m - x))
      = 1 / a * ∫ x in (3 / 4 : ℝ)..m, (1 - μp j x) * (m - x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4)
      (iP _ (cH j hj) 0 (3 / 4)) (iP _ (cH j hj) (3 / 4) m)]
    have z : (∫ x in (0:ℝ)..(3 / 4), khF a (μp j) m x * (m - x)) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
      · simp
      · refine Filter.Eventually.of_forall (fun x hx => ?_)
        rw [uIoc_of_le h34] at hx
        unfold khF winF; rw [if_neg (by intro h; linarith [h.1, hx.2])]; ring
    rw [z, zero_add, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr_ae (g := fun x => 1 / a * ((1 - μp j x) * (m - x)))]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [uIoc_of_le hm] at hx
    unfold khF winF; simp only; rw [if_pos ⟨hx.1, hx.2⟩]; ring
  rw [eK, eH]
  -- split the kl part
  have eK2 : (∫ x in (0:ℝ)..(3 / 4), (1 - rd a (μp j) (qp j) x) * (m - x))
      = 1 / a * (∫ x in (0:ℝ)..(3 / 4), (1 - μp j x) * (m - x))
        + (1 - 1 / a) * ∫ x in (0:ℝ)..(3 / 4), (1 - qp j x) * (m - x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((iP _ hμj.compl 0 (3 / 4)).const_mul _)
        ((iP _ hqj.compl 0 (3 / 4)).const_mul _)]
    apply intervalIntegral.integral_congr; intro x _
    simp only; unfold rd; ring
  rw [eK2]
  have eS : (∫ x in (0:ℝ)..m, (1 - μp j x) * (m - x))
      = (∫ x in (0:ℝ)..(3 / 4), (1 - μp j x) * (m - x))
        + ∫ x in (3 / 4 : ℝ)..m, (1 - μp j x) * (m - x) :=
    (intervalIntegral.integral_add_adjacent_intervals (iP _ hμj.compl 0 (3 / 4))
      (iP _ hμj.compl (3 / 4) m)).symm
  rw [eS]; ring

/-- `pair_acct_win3` with the colour hypotheses on `S` only. -/
theorem pair_acct_win3S {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i ∈ S, Col (ν i))
    (hu : ∀ i ∈ S, Col (u i)) {α κ w m X₀ ts c1 k : ℝ} (hk : (S.card : ℝ) = k)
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
        - (α + κ) * ∫ x in (3 / 4 : ℝ)..ts, ν i x * (ts - x) := fun i hi =>
    AxaySO.class_acct_win (hν i hi) (hu i hi) hα hκ hw1 hts hX0 hX34 h34 htsm hA hB hD1 hD2
  have hsum := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul, hk] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  set E := ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4)) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun i hi => by
    have := Q_nonneg (hν i hi) (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (hu i hi) (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have : 0 ≤ 1 - w := by linarith
    positivity)
  have hramp : 8 * (2 * E) ^ 2 ≤ 1 / 4 * E := by nlinarith
  linarith

theorem pair_win_num3S {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i ∈ S, Col (ν i))
    (hu : ∀ i ∈ S, Col (u i)) {a c m X₀ c1 : ℝ} (hc : 1 ≤ c) (ha : 100 * c ≤ a)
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
  obtain ⟨hts, h34, htsm, hη0, hts78, _⟩ := AxaySO.num_ts hc ha hm1 hm2
  have h1112 := AxaySO.num_ts_ge hc ha hm1 hm2
  have hw1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have main := pair_acct_win3S S ν u hν hu (c1 := c1) hk (by positivity : 0 < c / a ^ 2)
    (by positivity : 0 < 2 / a) (by positivity) hw1 hts hX0 (by linarith) (by linarith) htsm
    (AxaySO.num_weights3 hc0 ha0 (by linarith) (by linarith))
    (AxaySO.num_weights3 (c1 := 0) hc0 ha0 (by linarith) (by linarith) |>.trans_eq' (by ring))
    (by linarith) (by linarith) hε
  rw [AxaySO.num_tri hc0 ha0] at main
  exact main

end AxayCO
