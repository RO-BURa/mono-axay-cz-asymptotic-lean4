/-
  AxayCZ.SOPairAcct — the position-by-position accounting of the pair side.

  For each J₊ class i, ν i is the blue-multiple density and u i the blue non-multiple density
  (both colour densities on the scaled window). The main terms that T₁ and T₃ give to class i are
    ∫₀^m [αx(1 − ν) + κ(m − x)ν] + 2(1 − w)∫₀^{3/4} u(m − x).
  The losses are linear in the blue mass β = wQν + (1 − w)Qu below X₀ and below 3/4, plus a
  quadratic term in the high blue multiples. The theorem says that after paying all losses each
  class still gives the trade-off value ακm²/(2(α + κ)), up to one constant loss.
-/
import AxayCZ.SOPair
import AxayCZ.SOBasic

open MeasureTheory Set Asym

noncomputable section

namespace AxaySO

/-- one piece: a pointwise bound integrates to the same bound with the pieces split off -/
lemma acct_piece {ν u : ℝ → ℝ} (hν : Col ν) (hu : Col u) {s t α κ m cu A B : ℝ} (hst : s ≤ t)
    (hpt : ∀ x ∈ Icc s t, min (α * x) (κ * (m - x))
      ≤ α * x * (1 - ν x) + κ * (m - x) * ν x + cu * (u x * (m - x)) - A * u x - B * ν x) :
    ∫ x in s..t, min (α * x) (κ * (m - x))
      ≤ (∫ x in s..t, (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + cu * (∫ x in s..t, u x * (m - x)) - A * (∫ x in s..t, u x) - B * (∫ x in s..t, ν x) := by
  have iF : IntervalIntegrable (fun x => α * x * (1 - ν x) + κ * (m - x) * ν x) volume s t :=
    ((ii_col hν.compl s t).continuousOn_mul (by fun_prop : Continuous fun x : ℝ => α * x).continuousOn).add
      ((ii_col hν s t).continuousOn_mul (by fun_prop : Continuous fun x : ℝ => κ * (m - x)).continuousOn)
  have iU : IntervalIntegrable (fun x => u x * (m - x)) volume s t :=
    (ii_col hu s t).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => m - x).continuousOn
  have i1 : IntervalIntegrable (fun x => α * x * (1 - ν x) + κ * (m - x) * ν x + cu * (u x * (m - x)))
      volume s t := iF.add (iU.const_mul _)
  have i2 : IntervalIntegrable (fun x => α * x * (1 - ν x) + κ * (m - x) * ν x + cu * (u x * (m - x))
      - A * u x) volume s t := i1.sub ((ii_col hu s t).const_mul _)
  have i3 : IntervalIntegrable (fun x => α * x * (1 - ν x) + κ * (m - x) * ν x + cu * (u x * (m - x))
      - A * u x - B * ν x) volume s t := i2.sub ((ii_col hν s t).const_mul _)
  have h := intervalIntegral.integral_mono_on (μ := volume) hst
    ((by fun_prop : Continuous fun x : ℝ => min (α * x) (κ * (m - x))).intervalIntegrable _ _) i3 hpt
  rw [intervalIntegral.integral_sub i2 ((ii_col hν s t).const_mul _),
    intervalIntegral.integral_sub i1 ((ii_col hu s t).const_mul _),
    intervalIntegral.integral_add iF (iU.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  exact h

/-- the pointwise inequality behind every piece -/
lemma acct_pt {α κ m ts x ν u cu A B : ℝ}
    (hts : ts * (α + κ) = κ * m) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hu0 : 0 ≤ u)
    (hcu : A ≤ cu * (m - x)) (hB : B ≤ 0 ∨ B ≤ (α + κ) * (ts - x)) :
    min (α * x) (κ * (m - x))
      ≤ α * x * (1 - ν) + κ * (m - x) * ν + cu * (u * (m - x)) - A * u - B * ν := by
  have hU : 0 ≤ u * (cu * (m - x) - A) := mul_nonneg hu0 (by linarith)
  have hm1 := min_le_left (α * x) (κ * (m - x))
  have hm2 := min_le_right (α * x) (κ * (m - x))
  rcases hB with hB | hB
  · -- B ≤ 0: convex combination
    have : min (α * x) (κ * (m - x)) ≤ α * x * (1 - ν) + κ * (m - x) * ν := by nlinarith
    nlinarith
  · have hkey : κ * (m - x) - α * x = (α + κ) * (ts - x) := by linarith
    have : α * x ≤ α * x * (1 - ν) + κ * (m - x) * ν - B * ν := by nlinarith
    nlinarith

/-- **one class pays its losses.** -/
theorem class_acct {ν u : ℝ → ℝ} (hν : Col ν) (hu : Col u)
    {α κ w m X₀ ts η c1 g1 G2 : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hw1 : w ≤ 1)
    (hts : ts * (α + κ) = κ * m)
    (hX0 : 0 ≤ X₀) (hX34 : X₀ ≤ 3 / 4) (h34 : 3 / 4 ≤ ts - η) (hη : 0 ≤ η) (htsm : ts ≤ m)
    (hA : (c1 + g1) * w ≤ (α + κ) * (ts - X₀))
    (hB : g1 * w ≤ (α + κ) * (ts - 3 / 4))
    (hC : G2 ≤ (α + κ) * η)
    (hD1 : c1 + g1 ≤ 2 * (m - X₀)) (hD2 : g1 ≤ 2 * (m - 3 / 4)) :
    α * κ * m ^ 2 / (2 * (α + κ))
      ≤ (∫ x in (0:ℝ)..m, (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u x * (m - x))
        - c1 * (w * Q ν X₀ + (1 - w) * Q u X₀) - g1 * (w * Q ν (3 / 4) + (1 - w) * Q u (3 / 4))
        - G2 * (Q ν (ts - η) - Q ν (3 / 4)) := by
  have hak : 0 < α + κ := by linarith
  have hm0 : 0 ≤ m := le_trans (by linarith) htsm
  have h34m : (3:ℝ) / 4 ≤ m := by linarith
  have htm : ts - η ≤ m := by linarith
  -- piece 1
  have p1 := acct_piece hν hu (s := 0) (t := X₀) (α := α) (κ := κ) (m := m)
    (cu := 2 * (1 - w)) (A := (c1 + g1) * (1 - w)) (B := (c1 + g1) * w) hX0 (fun x hx => by
      refine acct_pt hts (hν.nonneg x) (hν.le_one x) (hu.nonneg x) ?_ ?_
      · have : c1 + g1 ≤ 2 * (m - x) := by linarith [hx.2]
        have : 0 ≤ 1 - w := by linarith
        nlinarith
      · right; nlinarith [hx.2])
  -- piece 2
  have p2 := acct_piece hν hu (s := X₀) (t := 3 / 4) (α := α) (κ := κ) (m := m)
    (cu := 2 * (1 - w)) (A := g1 * (1 - w)) (B := g1 * w) hX34 (fun x hx => by
      refine acct_pt hts (hν.nonneg x) (hν.le_one x) (hu.nonneg x) ?_ ?_
      · have : g1 ≤ 2 * (m - x) := by linarith [hx.2]
        have : 0 ≤ 1 - w := by linarith
        nlinarith
      · right; nlinarith [hx.2])
  -- piece 3
  have p3 := acct_piece hν hu (s := 3 / 4) (t := ts - η) (α := α) (κ := κ) (m := m)
    (cu := 0) (A := 0) (B := G2) h34 (fun x hx => by
      refine acct_pt hts (hν.nonneg x) (hν.le_one x) (hu.nonneg x) ?_ ?_
      · simp
      · right; nlinarith [hx.2])
  -- piece 4
  have p4 := acct_piece hν hu (s := ts - η) (t := m) (α := α) (κ := κ) (m := m)
    (cu := 0) (A := 0) (B := 0) htm (fun x hx => by
      refine acct_pt hts (hν.nonneg x) (hν.le_one x) (hu.nonneg x) ?_ ?_
      · simp
      · left; exact le_rfl)
  -- glue
  have cmin : Continuous fun x : ℝ => min (α * x) (κ * (m - x)) := by fun_prop
  have iF : ∀ s t : ℝ, IntervalIntegrable (fun x => α * x * (1 - ν x) + κ * (m - x) * ν x)
      volume s t := fun s t =>
    ((ii_col hν.compl s t).continuousOn_mul (by fun_prop : Continuous fun x : ℝ => α * x).continuousOn).add
      ((ii_col hν s t).continuousOn_mul (by fun_prop : Continuous fun x : ℝ => κ * (m - x)).continuousOn)
  have iU : ∀ s t : ℝ, IntervalIntegrable (fun x => u x * (m - x)) volume s t := fun s t =>
    (ii_col hu s t).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => m - x).continuousOn
  have eMin : ∫ x in (0:ℝ)..m, min (α * x) (κ * (m - x))
      = (∫ x in (0:ℝ)..X₀, min (α * x) (κ * (m - x))) + (∫ x in X₀..(3 / 4), min (α * x) (κ * (m - x)))
        + (∫ x in (3 / 4 : ℝ)..(ts - η), min (α * x) (κ * (m - x)))
        + ∫ x in (ts - η)..m, min (α * x) (κ * (m - x)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (cmin.intervalIntegrable _ _)
        (cmin.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (cmin.intervalIntegrable _ _)
        (cmin.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (cmin.intervalIntegrable _ _)
        (cmin.intervalIntegrable _ _)]
  have eF : ∫ x in (0:ℝ)..m, (α * x * (1 - ν x) + κ * (m - x) * ν x)
      = (∫ x in (0:ℝ)..X₀, (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + (∫ x in X₀..(3 / 4), (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + (∫ x in (3 / 4 : ℝ)..(ts - η), (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + ∫ x in (ts - η)..m, (α * x * (1 - ν x) + κ * (m - x) * ν x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iF _ _) (iF _ _),
      intervalIntegral.integral_add_adjacent_intervals (iF _ _) (iF _ _),
      intervalIntegral.integral_add_adjacent_intervals (iF _ _) (iF _ _)]
  have eU : ∫ x in (0:ℝ)..(3 / 4), u x * (m - x)
      = (∫ x in (0:ℝ)..X₀, u x * (m - x)) + ∫ x in X₀..(3 / 4), u x * (m - x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iU _ _) (iU _ _)]
  have eQu : Q u (3 / 4) = Q u X₀ + ∫ x in X₀..(3 / 4), u x := by
    have := Q_sub hu X₀ (3 / 4); linarith
  have eQν : Q ν (3 / 4) = Q ν X₀ + ∫ x in X₀..(3 / 4), ν x := by
    have := Q_sub hν X₀ (3 / 4); linarith
  have eQν2 : Q ν (ts - η) - Q ν (3 / 4) = ∫ x in (3 / 4 : ℝ)..(ts - η), ν x := Q_sub hν _ _
  have eQu0 : Q u X₀ = ∫ x in (0:ℝ)..X₀, u x := rfl
  have eQν0 : Q ν X₀ = ∫ x in (0:ℝ)..X₀, ν x := rfl
  have hmin := int_min_tri hα hκ hm0
  rw [eQν2, eF, eU, eQu, eQν, eQu0, eQν0]
  rw [eMin] at hmin
  simp only [zero_mul, sub_zero, add_zero] at p3 p4
  linarith

lemma Q_diff_le {f : ℝ → ℝ} (hf : Col f) {x y : ℝ} (hxy : x ≤ y) : Q f y - Q f x ≤ y - x := by
  rw [Q_sub hf]
  have := intervalIntegral.integral_mono_on (μ := volume) hxy (ii_col hf x y)
    (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => hf.le_one t)
  simp at this; linarith

lemma Q_diff_nonneg {f : ℝ → ℝ} (hf : Col f) {x y : ℝ} (hxy : x ≤ y) : 0 ≤ Q f y - Q f x := by
  have := Q_mono hf hxy; linarith

/-- **all J₊ classes pay their losses**, the quadratic loss of the high blue multiples included -/
theorem pair_acct {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i, Col (ν i))
    (hu : ∀ i, Col (u i)) {α κ w m X₀ ts η c1 k : ℝ} (hk : (S.card : ℝ) = k)
    (hα : 0 < α) (hκ : 0 < κ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hts : ts * (α + κ) = κ * m)
    (hX0 : 0 ≤ X₀) (hX34 : X₀ ≤ 3 / 4) (h34 : 3 / 4 ≤ ts - η) (hη : 0 ≤ η) (htsm : ts ≤ m)
    (hts1 : ts - η ≤ 1)
    (hA : (c1 + 1 / 4) * w ≤ (α + κ) * (ts - X₀))
    (hB : 1 / 4 * w ≤ (α + κ) * (ts - 3 / 4))
    (hC : 16 * k * w ^ 2 ≤ (α + κ) * η)
    (hD1 : c1 + 1 / 4 ≤ 2 * (m - X₀)) (hD2 : 1 / 4 ≤ 2 * (m - 3 / 4))
    (hε : 2 * ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4)) ≤ 1 / 64) :
    k * (α * κ * m ^ 2 / (2 * (α + κ))) - 64 * w ^ 2 * (k * (m - ts + η)) ^ 2
      ≤ ∑ i ∈ S, ((∫ x in (0:ℝ)..m, (α * x * (1 - ν i x) + κ * (m - x) * ν i x))
            + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x)))
        - c1 * ∑ i ∈ S, (w * Q (ν i) X₀ + (1 - w) * Q (u i) X₀)
        - 8 * (2 * ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4))) ^ 2
        - 8 * (2 * w * ∑ i ∈ S, (Q (ν i) m - Q (ν i) (3 / 4))) ^ 2 := by
  have hm34 : (3:ℝ) / 4 ≤ m := by linarith
  have htm : ts - η ≤ m := by linarith
  -- each class
  have each : ∀ i ∈ S, α * κ * m ^ 2 / (2 * (α + κ))
      ≤ (∫ x in (0:ℝ)..m, (α * x * (1 - ν i x) + κ * (m - x) * ν i x))
        + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x))
        - c1 * (w * Q (ν i) X₀ + (1 - w) * Q (u i) X₀)
        - 1 / 4 * (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4))
        - 16 * k * w ^ 2 * (Q (ν i) (ts - η) - Q (ν i) (3 / 4)) := fun i _ =>
    class_acct (hν i) (hu i) hα hκ hw1 hts hX0 hX34 h34 hη htsm hA hB hC hD1 hD2
  have hsum := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul, hk] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  -- the linear ramp term
  set E := ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4)) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun i _ => by
    have := Q_nonneg (hν i) (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (hu i) (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have : 0 ≤ 1 - w := by linarith
    positivity)
  have hramp : 8 * (2 * E) ^ 2 ≤ 1 / 4 * E := by nlinarith
  -- the quadratic term
  set M := ∑ i ∈ S, (Q (ν i) (ts - η) - Q (ν i) (3 / 4)) with hM
  set K := ∑ i ∈ S, (Q (ν i) m - Q (ν i) (ts - η)) with hK
  have hMK : ∑ i ∈ S, (Q (ν i) m - Q (ν i) (3 / 4)) = M + K := by
    rw [hM, hK, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => Q_diff_nonneg (hν i) h34)
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun i _ => Q_diff_nonneg (hν i) htm)
  have hMle : M ≤ k * (1 / 4) := by
    have : M ≤ ∑ _i ∈ S, (1 / 4 : ℝ) := Finset.sum_le_sum (fun i _ => by
      have := Q_diff_le (hν i) h34; linarith)
    rwa [Finset.sum_const, nsmul_eq_mul, hk] at this
  have hKle : K ≤ k * (m - ts + η) := by
    have : K ≤ ∑ _i ∈ S, (m - ts + η) := Finset.sum_le_sum (fun i _ => by
      have := Q_diff_le (hν i) htm; linarith)
    rwa [Finset.sum_const, nsmul_eq_mul, hk] at this
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hq1 : 8 * (2 * w * (M + K)) ^ 2 ≤ 64 * w ^ 2 * M ^ 2 + 64 * w ^ 2 * K ^ 2 := by
    nlinarith [sq_nonneg (M - K)]
  have hq2 : 64 * w ^ 2 * M ^ 2 ≤ 16 * k * w ^ 2 * M := by
    have : M ^ 2 ≤ M * (k * (1 / 4)) := by nlinarith
    nlinarith
  have hq3 : 64 * w ^ 2 * K ^ 2 ≤ 64 * w ^ 2 * (k * (m - ts + η)) ^ 2 := by
    have : K ^ 2 ≤ (k * (m - ts + η)) ^ 2 := by nlinarith
    nlinarith
  have hM' : ∑ x ∈ S, Q (ν x) (ts - η) - ∑ x ∈ S, Q (ν x) (3 / 4) = M := by
    rw [hM, Finset.sum_sub_distrib]
  rw [hM'] at hsum
  rw [hMK]
  linarith

/-- numerical facts about the threshold `ts = 2am/(2a + c)` and the cut `η = 4(c − 1)/a` -/
lemma num_ts {a c m : ℝ} (hc : 1 ≤ c) (ha : 100 * c ≤ a) (hm1 : 12 / 13 ≤ m) (hm2 : m ≤ 1) :
    (2 * a * m / (2 * a + c)) * (c / a ^ 2 + 2 / a) = 2 / a * m
      ∧ 3 / 4 ≤ 2 * a * m / (2 * a + c) - 4 * (c - 1) / a
      ∧ 2 * a * m / (2 * a + c) ≤ m
      ∧ 0 ≤ 4 * (c - 1) / a
      ∧ 7 / 8 ≤ 2 * a * m / (2 * a + c)
      ∧ m - 2 * a * m / (2 * a + c) + 4 * (c - 1) / a ≤ 9 * c / (2 * a) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hac : 0 < 2 * a + c := by linarith
  have eT : 2 * a * m / (2 * a + c) = m - c * m / (2 * a + c) := by field_simp; ring
  have hcm : c * m / (2 * a + c) ≤ c / (2 * a) := by
    rw [div_le_div_iff₀ hac (by positivity)]
    have : 0 ≤ c * (2 * a) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm2 this]
  have hcm0 : 0 ≤ c * m / (2 * a + c) := by
    apply div_nonneg _ hac.le; nlinarith
  have hca : c / (2 * a) ≤ 1 / 200 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hη : 4 * (c - 1) / a ≤ 4 / 100 := by rw [div_le_iff₀ ha0]; nlinarith
  have hη' : 4 * (c - 1) / a ≤ 4 * c / a := by
    apply div_le_div_of_nonneg_right _ ha0.le; linarith
  have e4 : c / (2 * a) + 4 * c / a = 9 * c / (2 * a) := by field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · rw [eT]; linarith
  · rw [eT]; linarith
  · apply div_nonneg <;> linarith
  · rw [eT]; linarith
  · rw [eT]; linarith

lemma num_loss {a c G : ℝ} (hc : 1 ≤ c) (ha : 0 < a) (hG0 : 0 ≤ G) (hG : G ≤ 9 * c / (2 * a)) :
    64 * (1 / a) ^ 2 * ((c - 1) / 2 * G) ^ 2 ≤ 324 * c ^ 4 / a ^ 4 := by
  have h1 : (c - 1) / 2 * G ≤ c / 2 * (9 * c / (2 * a)) :=
    mul_le_mul (by linarith) hG hG0 (by linarith)
  have h0 : 0 ≤ (c - 1) / 2 * G := mul_nonneg (by linarith) hG0
  have h2 : ((c - 1) / 2 * G) ^ 2 ≤ (c / 2 * (9 * c / (2 * a))) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have e : 64 * (1 / a) ^ 2 * (c / 2 * (9 * c / (2 * a))) ^ 2 = 324 * c ^ 4 / a ^ 4 := by
    field_simp; ring
  have : 0 ≤ 64 * (1 / a) ^ 2 := by positivity
  nlinarith

lemma num_tri {a c m : ℝ} (hc : 0 < c) (ha : 0 < a) :
    c / a ^ 2 * (2 / a) * m ^ 2 / (2 * (c / a ^ 2 + 2 / a)) = c * m ^ 2 / (a * (2 * a + c)) := by
  have : 0 < 2 * a + c := by linarith
  field_simp; ring

lemma num_weights {a c ts X₀ c1 : ℝ} (hc : 0 < c) (ha : 0 < a) (hX : 0 ≤ ts - X₀)
    (h : c1 + 1 / 4 ≤ 2 * (ts - X₀)) :
    (c1 + 1 / 4) * (1 / a) ≤ (c / a ^ 2 + 2 / a) * (ts - X₀) := by
  have h1 : (c1 + 1 / 4) * (1 / a) ≤ 2 / a * (ts - X₀) := by
    rw [show (c1 + 1 / 4) * (1 / a) = (c1 + 1 / 4) / a by ring,
      show 2 / a * (ts - X₀) = 2 * (ts - X₀) / a by ring]
    exact div_le_div_of_nonneg_right h ha.le
  have h2 : 0 ≤ c / a ^ 2 * (ts - X₀) := mul_nonneg (by positivity) hX
  nlinarith

lemma num_eta {a c : ℝ} (hc : 0 < c) (ha : 0 < a) (hc1 : 1 ≤ c) :
    16 * ((c - 1) / 2) * (1 / a) ^ 2 ≤ (c / a ^ 2 + 2 / a) * (4 * (c - 1) / a) := by
  have e : 2 / a * (4 * (c - 1) / a) = 16 * ((c - 1) / 2) * (1 / a) ^ 2 := by field_simp; ring
  have h2 : 0 ≤ c / a ^ 2 * (4 * (c - 1) / a) := mul_nonneg (by positivity)
    (div_nonneg (by linarith) ha.le)
  nlinarith

/-- **the pair side with the model's constants.** α = c/a², κ = 2/a, w = 1/a, threshold
  θm = 2am/(2a + c), η = 4(c − 1)/a, k = (c − 1)/2 J₊ classes. If a ≥ 100c, 12/13 ≤ m ≤ 1, the
  low cut X₀ ≤ 27/100 and its weight c₁ ≤ 55/100, and ε* ≤ 1/64, then every loss is paid and the
  pair classes give k·cm²/(a(2a + c)) up to 324c⁴/a⁴. -/
theorem pair_acct_num {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i, Col (ν i))
    (hu : ∀ i, Col (u i)) {a c m X₀ c1 : ℝ} (hc : 1 ≤ c) (ha : 100 * c ≤ a)
    (hk : (S.card : ℝ) = (c - 1) / 2)
    (hm1 : 12 / 13 ≤ m) (hm2 : m ≤ 1) (hX0 : 0 ≤ X₀) (hX0' : X₀ ≤ 27 / 100)
    (hc1' : c1 ≤ 55 / 100)
    (hε : 2 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4)) ≤ 1 / 64) :
    (c - 1) / 2 * (c * m ^ 2 / (a * (2 * a + c))) - 324 * c ^ 4 / a ^ 4
      ≤ ∑ i ∈ S, ((∫ x in (0:ℝ)..m, (c / a ^ 2 * x * (1 - ν i x) + 2 / a * (m - x) * ν i x))
            + 2 * (1 - 1 / a) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x)))
        - c1 * ∑ i ∈ S, (1 / a * Q (ν i) X₀ + (1 - 1 / a) * Q (u i) X₀)
        - 8 * (2 * ∑ i ∈ S, (1 / a * Q (ν i) (3 / 4) + (1 - 1 / a) * Q (u i) (3 / 4))) ^ 2
        - 8 * (2 * (1 / a) * ∑ i ∈ S, (Q (ν i) m - Q (ν i) (3 / 4))) ^ 2 := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hts, h34, htsm, hη0, hts78, hgap⟩ := num_ts hc ha hm1 hm2
  have hw1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have main := pair_acct S ν u hν hu (c1 := c1) hk (by positivity : 0 < c / a ^ 2)
    (by positivity : 0 < 2 / a) (by positivity) hw1 hts hX0 (by linarith) h34 hη0 htsm
    (by linarith) (num_weights hc0 ha0 (by linarith) (by linarith))
    (num_weights (c1 := 0) hc0 ha0 (by linarith) (by linarith) |>.trans_eq' (by ring))
    (num_eta hc0 ha0 hc) (by linarith) (by linarith) hε
  rw [num_tri hc0 ha0] at main
  have hloss := num_loss hc ha0 (by linarith) hgap
  linarith

end AxaySO
