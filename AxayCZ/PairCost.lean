/-
  AxayCZ.PairCost — pointwise lower bounds of the pair cost `costP` and the master inequality
  of the pair lemma P3: tiny sums, middle sums and free sums.
-/
import AxayCZ.PairBits

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {Λ c : ℝ} {μj μk ν rc rj rk : ℝ → ℝ}

/-- `c · costP ≥ 2 min(RR + 2φ, BB + 2ψ)` for every sum (`c ≥ 2`) -/
lemma costP_G (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) :
    2 * min (RR rc ω + 2 * RRx rj rk ω) (BB rc ω + 2 * BBx rj rk ω)
      ≤ c * costP Λ c μj μk ν rc rj rk ω := by
  have hc0 : 0 < c := by linarith
  have r1 := RR_nonneg hc hω; have b1 := BB_nonneg hc hω
  have r2 := RRx_nonneg hj hk hω
  have b2 : 0 ≤ BBx rj rk ω := by have h := RRx_nonneg hj.compl hk.compl hω; exact h
  set P := RR rc ω + 2 * RRx rj rk ω
  set N := BB rc ω + 2 * BBx rj rk ω
  have m1 := min_le_left P N; have m2 := min_le_right P N
  unfold costP
  have u1 := hμj.nonneg (Λ * ω); have u2 := hμj.le_one (Λ * ω)
  have v1 := hμk.nonneg (Λ * ω); have v2 := hμk.le_one (Λ * ω)
  have n1 := hν.nonneg ω; have n2 := hν.le_one ω
  split_ifs
  · rw [← mul_assoc, mul_one_div_cancel hc0.ne', one_mul]
    nlinarith
  · have e : c * (ν ω * (2 / c * RR rc ω + 2 * RRx rj rk ω)
        + (1 - ν ω) * (2 / c * BB rc ω + 2 * BBx rj rk ω))
        = ν ω * (2 * RR rc ω + 2 * c * RRx rj rk ω)
          + (1 - ν ω) * (2 * BB rc ω + 2 * c * BBx rj rk ω) := by
      field_simp
    rw [e]
    have f1 : 2 * min P N ≤ 2 * RR rc ω + 2 * c * RRx rj rk ω := by nlinarith
    have f2 : 2 * min P N ≤ 2 * BB rc ω + 2 * c * BBx rj rk ω := by nlinarith
    nlinarith

/-- the red multiples of the tiny sums -/
lemma costP_T (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω)
      ≤ c * costP Λ c μj μk ν rc rj rk ω := by
  have hc0 : 0 < c := by linarith
  have b1 := BB_nonneg hc hω
  have b2 : 0 ≤ BBx rj rk ω := by have h := RRx_nonneg hj.compl hk.compl hω; exact h
  have u2 := hμj.le_one (Λ * ω); have v2 := hμk.le_one (Λ * ω)
  unfold costP
  rw [if_pos hω1, ← mul_assoc, mul_one_div_cancel hc0.ne', one_mul]
  nlinarith

/-- the middle split -/
lemma min_split {A X Y Z cap : ℝ} (hXZ : X + Z ≤ A / 2) (hcap : cap ≤ A / 2) :
    X + Z + min cap Y ≤ min A (X + Y + Z) := by
  rcases le_total A (X + Y + Z) with h | h
  · rw [min_eq_left h]; have := min_le_left cap Y; linarith
  · rw [min_eq_right h]; have := min_le_right cap Y; linarith

/-- the blue of two `rd` densities splits into multiple–nonmultiple and nonmultiple pairs -/
lemma BBx_rd_ge {a : ℝ} (ha : 1 ≤ a) {μj qj μk qk : ℝ → ℝ} (hμj : Col μj) (hqj : Col qj)
    (hμk : Col μk) (hqk : Col qk) {ω : ℝ} (hω : 0 ≤ ω) :
    1 / a * (1 - 1 / a) * (RRx (fun x => 1 - μj x) (fun x => 1 - qk x) ω
        + RRx (fun x => 1 - qj x) (fun x => 1 - μk x) ω)
      + (1 - 1 / a) ^ 2 * RRx (fun x => 1 - qj x) (fun x => 1 - qk x) ω
      ≤ BBx (rd a μj qj) (rd a μk qk) ω := by
  have w0 : 0 ≤ 1 / a := by positivity
  have w1 := one_sub_inv_nonneg ha
  have i1 := ii_prod hμj.compl hqk.compl ω 0 ω
  have i2 := ii_prod hqj.compl hμk.compl ω 0 ω
  have i3 := ii_prod hqj.compl hqk.compl ω 0 ω
  have i4 := ii_prod (Col.rd ha hμj hqj).compl (Col.rd ha hμk hqk).compl ω 0 ω
  unfold BBx RRx
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((i1.add i2).const_mul _) (i3.const_mul _)]
  apply intervalIntegral.integral_mono_on hω (((i1.add i2).const_mul _).add (i3.const_mul _)) i4
  intro ξ _
  simp only [rd]
  have a1 := hμj.nonneg ξ; have a2 := hμj.le_one ξ
  have b1 := hqj.nonneg ξ; have b2 := hqj.le_one ξ
  have c1 := hμk.nonneg (ω - ξ); have c2 := hμk.le_one (ω - ξ)
  have d1 := hqk.nonneg (ω - ξ); have d2 := hqk.le_one (ω - ξ)
  have e1 : 1 - (μj ξ / a + (1 - 1 / a) * qj ξ) = 1 / a * (1 - μj ξ) + (1 - 1 / a) * (1 - qj ξ) := by
    field_simp; ring
  have e2 : 1 - (μk (ω - ξ) / a + (1 - 1 / a) * qk (ω - ξ))
      = 1 / a * (1 - μk (ω - ξ)) + (1 - 1 / a) * (1 - qk (ω - ξ)) := by field_simp; ring
  rw [e1, e2]
  have : 0 ≤ 1 / a * (1 - μj ξ) * (1 / a * (1 - μk (ω - ξ))) :=
    mul_nonneg (mul_nonneg w0 (by linarith)) (mul_nonneg w0 (by linarith))
  nlinarith

/-- red of the class `c` in the middle: `RR ≥ min(ω, 2B − ω) − 2e` -/
lemma RR_mid (hr : Col rc) {B e ω : ℝ} (hS1 : B - Q rc B ≤ e) (hω0 : 0 ≤ ω) (hω : ω ≤ 2 * B) :
    min ω (2 * B - ω) - 2 * e ≤ RR rc ω := by
  rcases le_total ω B with h | h
  · have := AxayCK.RR_ge_blueK hr hω0 h
    have := min_le_left ω (2 * B - ω); linarith
  · have hw := RRx_window hr hr (ω := ω) (α := ω - B) (β := B) (by linarith) (by linarith) h
    have e1 : ω - (ω - B) = B := by ring
    have e2 : ω - B = ω - B := rfl
    rw [e1] at hw
    have b1 := blue_mono hr (show ω - B ≤ B by linarith)
    have b0 : 0 ≤ (ω - B) - Q rc (ω - B) := by have := Q_le hr (show 0 ≤ ω - B by linarith); linarith
    have := min_le_right ω (2 * B - ω)
    have hRR : RR rc ω = RRx rc rc ω := rfl
    rw [hRR]; linarith

/-- blue of the class `c` just above `2B`: `BB ≥ ω − 2B − 2e` -/
lemma BB_free (hr : Col rc) {B e ω : ℝ} (hS2 : Q rc (2 * B) - Q rc B ≤ e) (hB : 0 ≤ B)
    (hω0 : 2 * B ≤ ω) (hω : ω ≤ 3 * B) : ω - 2 * B - 2 * e ≤ BB rc ω := by
  have hb := hr.compl
  have hw := RRx_window hb hb (ω := ω) (α := B) (β := ω - B) hB (by linarith) (by linarith)
  have e1 : ω - (ω - B) = B := by ring
  rw [e1, Q_compl rc hr (ω - B), Q_compl rc hr B] at hw
  have m1 := Q_mono hr (show ω - B ≤ 2 * B by linarith)
  have hBB : BB rc ω = RRx (fun x => 1 - rc x) (fun x => 1 - rc x) ω := rfl
  rw [hBB]; linarith

lemma ii_c_costP (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun ω => c * costP Λ c μj μk ν rc rj rk ω) volume u v := by
  have hc1 : (1:ℝ) ≤ c := by linarith
  refine ii_of_bound_on (measurable_const.mul (measurable_costP hμj hμk hν hc hj hk)) huv
    (C := c * (12 * v)) (fun ω hω => ?_)
  have h0 := costP_nonneg (Λ := Λ) (ν := ν) hc1 hμj hμk hν hc hj hk (hu.trans hω.1)
  have h1 := costP_le (Λ := Λ) (ν := ν) hc1 hμj hμk hν hc hj hk (hu.trans hω.1)
  show |c * costP Λ c μj μk ν rc rj rk ω| ≤ _
  rw [abs_of_nonneg (mul_nonneg (by linarith) h0)]
  exact mul_le_mul_of_nonneg_left (h1.trans (by linarith [hω.2])) (by linarith)

/-- **master inequality** of the pair lemma: tiny, middle and free sums -/
theorem master (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {σ t s S L : ℝ} (hσ0 : 0 ≤ σ) (hσt : σ ≤ t) (hts : t ≤ s)
    (hsS : s ≤ S) (hL : 0 ≤ L) (hSL : S + L ≤ Λ) (hσ1 : σ ≤ 1)
    {Mid Fr : ℝ → ℝ} (iM : IntervalIntegrable Mid volume t s)
    (iF : IntervalIntegrable Fr volume S (S + L))
    (hM : ∀ ω ∈ Icc t s, Mid ω ≤ min (RR rc ω + 2 * RRx rj rk ω) (BB rc ω + 2 * BBx rj rk ω))
    (hF : ∀ ω ∈ Icc S (S + L),
      Fr ω ≤ min (RR rc ω + 2 * RRx rj rk ω) (BB rc ω + 2 * BBx rj rk ω)) :
    (∫ ω in (0:ℝ)..σ, (μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω))
      + 2 * (∫ ω in t..s, Mid ω) + 2 * (∫ ω in S..(S + L), Fr ω)
      ≤ c * LP Λ c μj μk ν rc rj rk := by
  have hc1 : (1:ℝ) ≤ c := by linarith
  have hS0 : 0 ≤ S := by linarith
  have ii : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun ω => c * costP Λ c μj μk ν rc rj rk ω) volume u v :=
    fun hu huv => ii_c_costP hc2 hμj hμk hν hc hj hk hu huv
  unfold LP
  have eL : c * ∫ ω in (0:ℝ)..Λ, costP Λ c μj μk ν rc rj rk ω
      = ∫ ω in (0:ℝ)..Λ, c * costP Λ c μj μk ν rc rj rk ω :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [eL]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii le_rfl hσ0) (ii hσ0 (by linarith : σ ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii hσ0 hσt) (ii (by linarith) (by linarith : t ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (by linarith) hts) (ii (by linarith) (by linarith : s ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (by linarith) hsS) (ii hS0 (by linarith : S ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii hS0 (by linarith : S ≤ S + L)) (ii (by linarith) hSL)]
  have nn : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      0 ≤ ∫ ω in u..v, c * costP Λ c μj μk ν rc rj rk ω := fun hu huv =>
    intervalIntegral.integral_nonneg huv (fun ω hω =>
      mul_nonneg (by linarith) (costP_nonneg hc1 hμj hμk hν hc hj hk (hu.trans hω.1)))
  have p2 := nn hσ0 hσt
  have p4 := nn (by linarith) hsS
  have p6 := nn (by linarith : 0 ≤ S + L) hSL
  -- tiny sums
  have mT : Measurable (fun ω => (μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω)) :=
    ((hμj.meas.comp (measurable_const_mul Λ)).add (hμk.meas.comp (measurable_const_mul Λ))).mul
      ((measurable_RR hc).add (measurable_const.mul (measurable_RRx hj hk)))
  have p1 : ∫ ω in (0:ℝ)..σ, (μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω)
      ≤ ∫ ω in (0:ℝ)..σ, c * costP Λ c μj μk ν rc rj rk ω := by
    apply intervalIntegral.integral_mono_on hσ0 _ (ii le_rfl hσ0)
    · intro ω hω
      exact costP_T hc2 hμj hμk hc hj hk hω.1 (hω.2.trans hσ1)
    · refine ii_of_bound_on mT hσ0 (C := 2 * (3 * σ)) (fun ω hω => ?_)
      have a1 := hμj.nonneg (Λ * ω); have a2 := hμj.le_one (Λ * ω)
      have b1 := hμk.nonneg (Λ * ω); have b2 := hμk.le_one (Λ * ω)
      have r1 := RR_nonneg hc hω.1; have r2 := RR_le hc hω.1
      have f1 := RRx_nonneg hj hk hω.1; have f2 := RRx_le hj hk hω.1
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      apply mul_le_mul (by linarith) (by linarith [hω.2]) (by linarith) (by norm_num)
  -- middle sums
  have p3 : 2 * ∫ ω in t..s, Mid ω ≤ ∫ ω in t..s, c * costP Λ c μj μk ν rc rj rk ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hts (iM.const_mul 2) (ii (by linarith) hts)
    intro ω hω
    have := costP_G (Λ := Λ) (ν := ν) hc2 hμj hμk hν hc hj hk (show 0 ≤ ω by linarith [hω.1])
    have := hM ω hω; linarith
  -- free sums
  have p5 : 2 * ∫ ω in S..(S + L), Fr ω
      ≤ ∫ ω in S..(S + L), c * costP Λ c μj μk ν rc rj rk ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (iF.const_mul 2) (ii hS0 (by linarith))
    intro ω hω
    have := costP_G (Λ := Λ) (ν := ν) hc2 hμj hμk hν hc hj hk (show 0 ≤ ω by linarith [hω.1])
    have := hF ω hω; linarith
  linarith

end AxayCO
