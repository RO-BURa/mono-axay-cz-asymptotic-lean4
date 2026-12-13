/-
  AxayCZ.SOPairWin — the pair accounting with the window surplus handed to the ledger.

  `pair_acct` paid the slope term of T₁ inside the pair accounting, with the cut `η` and the
  quadratic loss `16kw²·M`. Lemma R (the ledger, `ledger_*_full`) pays the same slope term from the
  packing share of the window multiples, so using both would spend the window surplus twice.
  This file gives the pair accounting that does not touch the slope term: for each J₊ class the
  blue multiples on `[3/4, ts]` keep their whole surplus `(α + κ)(ts − x)`, and that surplus is
  returned as a separate term.
  * `class_acct_win`: one class, exact on `[3/4, ts]`.
  * `pair_acct_win`: all classes, the ramp term `8(2E)²` paid as before.
  * `win_link`: in the window coordinate `s = m − x` (depth below `m`, `t₀ = m − ts`), if the
    window red `G` satisfies `min(s, t₀) ≤ G(s)`, then `(2/a)∫ν_w(s − G) ≤ (α + κ)∫ν(ts − x)`, so
    the ledger's packing share `2Σ∫ν(t − G)/a` is paid by the surplus returned here.
  * `pair_win_num`: the model constants α = c/a², κ = 2/a, w = 1/a, ts = 2am/(2a + c).
-/
import AxayCZ.SOPairAcct

open MeasureTheory Set Asym

noncomputable section

namespace AxaySO

/-- **one class, window surplus returned.** -/
theorem class_acct_win {ν u : ℝ → ℝ} (hν : Col ν) (hu : Col u)
    {α κ w m X₀ ts c1 g1 : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hw1 : w ≤ 1)
    (hts : ts * (α + κ) = κ * m)
    (hX0 : 0 ≤ X₀) (hX34 : X₀ ≤ 3 / 4) (h34 : 3 / 4 ≤ ts) (htsm : ts ≤ m)
    (hA : (c1 + g1) * w ≤ (α + κ) * (ts - X₀))
    (hB : g1 * w ≤ (α + κ) * (ts - 3 / 4))
    (hD1 : c1 + g1 ≤ 2 * (m - X₀)) (hD2 : g1 ≤ 2 * (m - 3 / 4)) :
    α * κ * m ^ 2 / (2 * (α + κ))
      ≤ (∫ x in (0:ℝ)..m, (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u x * (m - x))
        - c1 * (w * Q ν X₀ + (1 - w) * Q u X₀) - g1 * (w * Q ν (3 / 4) + (1 - w) * Q u (3 / 4))
        - (α + κ) * ∫ x in (3 / 4 : ℝ)..ts, ν x * (ts - x) := by
  have hak : 0 < α + κ := by linarith
  have hm0 : 0 ≤ m := le_trans (by linarith) htsm
  have p1 := acct_piece hν hu (s := 0) (t := X₀) (α := α) (κ := κ) (m := m)
    (cu := 2 * (1 - w)) (A := (c1 + g1) * (1 - w)) (B := (c1 + g1) * w) hX0 (fun x hx => by
      refine acct_pt hts (hν.nonneg x) (hν.le_one x) (hu.nonneg x) ?_ ?_
      · have : c1 + g1 ≤ 2 * (m - x) := by linarith [hx.2]
        have : 0 ≤ 1 - w := by linarith
        nlinarith
      · right; nlinarith [hx.2])
  have p2 := acct_piece hν hu (s := X₀) (t := 3 / 4) (α := α) (κ := κ) (m := m)
    (cu := 2 * (1 - w)) (A := g1 * (1 - w)) (B := g1 * w) hX34 (fun x hx => by
      refine acct_pt hts (hν.nonneg x) (hν.le_one x) (hu.nonneg x) ?_ ?_
      · have : g1 ≤ 2 * (m - x) := by linarith [hx.2]
        have : 0 ≤ 1 - w := by linarith
        nlinarith
      · right; nlinarith [hx.2])
  have p4 := acct_piece hν hu (s := ts) (t := m) (α := α) (κ := κ) (m := m)
    (cu := 0) (A := 0) (B := 0) htsm (fun x hx => by
      refine acct_pt hts (hν.nonneg x) (hν.le_one x) (hu.nonneg x) ?_ ?_
      · simp
      · left; exact le_rfl)
  have cmin : Continuous fun x : ℝ => min (α * x) (κ * (m - x)) := by fun_prop
  have iF : ∀ s t : ℝ, IntervalIntegrable (fun x => α * x * (1 - ν x) + κ * (m - x) * ν x)
      volume s t := fun s t =>
    ((ii_col hν.compl s t).continuousOn_mul (by fun_prop : Continuous fun x : ℝ => α * x).continuousOn).add
      ((ii_col hν s t).continuousOn_mul (by fun_prop : Continuous fun x : ℝ => κ * (m - x)).continuousOn)
  have iU : ∀ s t : ℝ, IntervalIntegrable (fun x => u x * (m - x)) volume s t := fun s t =>
    (ii_col hu s t).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => m - x).continuousOn
  have iW : IntervalIntegrable (fun x => ν x * (ts - x)) volume (3 / 4) ts :=
    (ii_col hν _ _).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => ts - x).continuousOn
  -- piece 3: exact on [3/4, ts]
  have e3 : ∫ x in (3 / 4 : ℝ)..ts, min (α * x) (κ * (m - x))
      = ∫ x in (3 / 4 : ℝ)..ts, ((α * x * (1 - ν x) + κ * (m - x) * ν x) - (α + κ) * (ν x * (ts - x))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h34] at hx
    have hle : α * x ≤ κ * (m - x) := by nlinarith [hx.2]
    simp only
    rw [min_eq_left hle]
    linear_combination (ν x) * hts
  rw [intervalIntegral.integral_sub (iF _ _) (iW.const_mul _),
    intervalIntegral.integral_const_mul] at e3
  have eMin : ∫ x in (0:ℝ)..m, min (α * x) (κ * (m - x))
      = (∫ x in (0:ℝ)..X₀, min (α * x) (κ * (m - x))) + (∫ x in X₀..(3 / 4), min (α * x) (κ * (m - x)))
        + (∫ x in (3 / 4 : ℝ)..ts, min (α * x) (κ * (m - x)))
        + ∫ x in ts..m, min (α * x) (κ * (m - x)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (cmin.intervalIntegrable _ _)
        (cmin.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (cmin.intervalIntegrable _ _)
        (cmin.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (cmin.intervalIntegrable _ _)
        (cmin.intervalIntegrable _ _)]
  have eF : ∫ x in (0:ℝ)..m, (α * x * (1 - ν x) + κ * (m - x) * ν x)
      = (∫ x in (0:ℝ)..X₀, (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + (∫ x in X₀..(3 / 4), (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + (∫ x in (3 / 4 : ℝ)..ts, (α * x * (1 - ν x) + κ * (m - x) * ν x))
        + ∫ x in ts..m, (α * x * (1 - ν x) + κ * (m - x) * ν x) := by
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
  have eQu0 : Q u X₀ = ∫ x in (0:ℝ)..X₀, u x := rfl
  have eQν0 : Q ν X₀ = ∫ x in (0:ℝ)..X₀, ν x := rfl
  have hmin := int_min_tri hα hκ hm0
  rw [eF, eU, eQu, eQν, eQu0, eQν0]
  rw [eMin] at hmin
  simp only [zero_mul, sub_zero, add_zero] at p4
  linarith

/-- **all J₊ classes, window surplus returned.** -/
theorem pair_acct_win {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i, Col (ν i))
    (hu : ∀ i, Col (u i)) {α κ w m X₀ ts c1 k : ℝ} (hk : (S.card : ℝ) = k)
    (hα : 0 < α) (hκ : 0 < κ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hts : ts * (α + κ) = κ * m)
    (hX0 : 0 ≤ X₀) (hX34 : X₀ ≤ 3 / 4) (h34 : 3 / 4 ≤ ts) (htsm : ts ≤ m)
    (hA : (c1 + 1 / 4) * w ≤ (α + κ) * (ts - X₀))
    (hB : 1 / 4 * w ≤ (α + κ) * (ts - 3 / 4))
    (hD1 : c1 + 1 / 4 ≤ 2 * (m - X₀)) (hD2 : 1 / 4 ≤ 2 * (m - 3 / 4))
    (hε : 2 * ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4)) ≤ 1 / 64) :
    k * (α * κ * m ^ 2 / (2 * (α + κ)))
      ≤ ∑ i ∈ S, ((∫ x in (0:ℝ)..m, (α * x * (1 - ν i x) + κ * (m - x) * ν i x))
            + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x)))
        - c1 * ∑ i ∈ S, (w * Q (ν i) X₀ + (1 - w) * Q (u i) X₀)
        - 8 * (2 * ∑ i ∈ S, (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4))) ^ 2
        - (α + κ) * ∑ i ∈ S, ∫ x in (3 / 4 : ℝ)..ts, ν i x * (ts - x) := by
  have each : ∀ i ∈ S, α * κ * m ^ 2 / (2 * (α + κ))
      ≤ (∫ x in (0:ℝ)..m, (α * x * (1 - ν i x) + κ * (m - x) * ν i x))
        + 2 * (1 - w) * (∫ x in (0:ℝ)..(3 / 4), u i x * (m - x))
        - c1 * (w * Q (ν i) X₀ + (1 - w) * Q (u i) X₀)
        - 1 / 4 * (w * Q (ν i) (3 / 4) + (1 - w) * Q (u i) (3 / 4))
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
  linarith

/-- **the window surplus pays the ledger's packing share.** Window coordinate `s = m − x`,
  `t₀ = m − ts`; the window red `G` is at least `min(s, t₀)` (the stretch `(ts, m]` has no
  surplus, and it is counted as red-covered). -/
theorem win_link {ν G : ℝ → ℝ} (hν : Col ν) {m ts t₀ ακ a : ℝ} (ht : ts = m - t₀)
    (ht0 : 0 ≤ t₀) (h34 : 3 / 4 ≤ ts) (ha : 0 < a) (hακ : 2 / a ≤ ακ)
    (iG : IntervalIntegrable (fun s => ν (m - s) * G s) volume 0 (m - 3 / 4))
    (hG : ∀ s ∈ Icc 0 (m - 3 / 4), min s t₀ ≤ G s) :
    2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - G s)) / a
      ≤ ακ * ∫ x in (3 / 4 : ℝ)..ts, ν x * (ts - x) := by
  have hm : 3 / 4 ≤ m := by linarith
  have hνw : Col (fun s => ν (m - s)) :=
    ⟨hν.meas.comp (measurable_const.sub measurable_id), fun s => hν.nonneg _, fun s => hν.le_one _⟩
  set f : ℝ → ℝ := fun s => ν (m - s) * max (s - t₀) 0 with hf
  have iP : IntervalIntegrable (fun x => ν x * max (ts - x) 0) volume (3 / 4) m :=
    (ii_col hν _ _).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => max (ts - x) 0).continuousOn
  -- the surplus integral, in the window coordinate
  have e1 : ∫ x in (3 / 4 : ℝ)..ts, ν x * (ts - x) = ∫ x in (3 / 4 : ℝ)..m, ν x * max (ts - x) 0 := by
    have iP1 : IntervalIntegrable (fun x => ν x * max (ts - x) 0) volume (3 / 4) ts :=
      (ii_col hν _ _).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => max (ts - x) 0).continuousOn
    have iP2 : IntervalIntegrable (fun x => ν x * max (ts - x) 0) volume ts m :=
      (ii_col hν _ _).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => max (ts - x) 0).continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals iP1 iP2]
    have z : ∫ x in ts..m, ν x * max (ts - x) 0 = 0 := by
      have htsm : ts ≤ m := by linarith
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => by
        rw [uIcc_of_le htsm] at hx
        simp only
        rw [max_eq_right (by linarith [hx.1])]; ring)]
      simp
    rw [z, add_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h34] at hx
    simp only
    rw [max_eq_left (by linarith [hx.2])]
  have e2 : ∫ x in (3 / 4 : ℝ)..m, ν x * max (ts - x) 0 = ∫ s in (0:ℝ)..(m - 3 / 4), f s := by
    have := intervalIntegral.integral_comp_sub_left (a := 3 / 4) (b := m) f m
    rw [sub_self] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hf]
    rw [show m - (m - x) = x by ring, show m - x - t₀ = ts - x by rw [ht]; ring]
  rw [e1, e2]
  have hD : (0:ℝ) ≤ m - 3 / 4 := by linarith
  have iW : IntervalIntegrable (fun s => ν (m - s) * s) volume 0 (m - 3 / 4) :=
    (ii_col hνw _ _).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x).continuousOn
  have iF : IntervalIntegrable f volume 0 (m - 3 / 4) :=
    (ii_col hνw _ _).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => max (x - t₀) 0).continuousOn
  have iL : IntervalIntegrable (fun s => ν (m - s) * (s - G s)) volume 0 (m - 3 / 4) := by
    have := iW.sub iG
    refine this.congr ?_
    intro s _
    simp only; ring
  have hpt : ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - G s) ≤ ∫ s in (0:ℝ)..(m - 3 / 4), f s := by
    apply intervalIntegral.integral_mono_on hD iL iF
    intro s hs
    simp only [hf]
    have hG' := hG s hs
    have hle : s - G s ≤ max (s - t₀) 0 := by
      rcases le_total t₀ s with h | h
      · rw [min_eq_right h] at hG'; have := le_max_left (s - t₀) 0; linarith
      · rw [min_eq_left h] at hG'; have := le_max_right (s - t₀) 0; linarith
    exact mul_le_mul_of_nonneg_left hle (hν.nonneg _)
  have hF0 : 0 ≤ ∫ s in (0:ℝ)..(m - 3 / 4), f s :=
    intervalIntegral.integral_nonneg hD (fun s _ => mul_nonneg (hν.nonneg _) (le_max_right _ _))
  have h2 : 2 * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * (s - G s)) / a
      ≤ 2 / a * ∫ s in (0:ℝ)..(m - 3 / 4), f s := by
    rw [show 2 / a * ∫ s in (0:ℝ)..(m - 3 / 4), f s = 2 * (∫ s in (0:ℝ)..(m - 3 / 4), f s) / a by ring]
    apply div_le_div_of_nonneg_right _ ha.le
    linarith
  have h3 := mul_le_mul_of_nonneg_right hακ hF0
  linarith

/-- **the pair side with the model's constants, window surplus returned.** -/
theorem pair_win_num {ι : Type*} (S : Finset ι) (ν u : ι → ℝ → ℝ) (hν : ∀ i, Col (ν i))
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
        - (c / a ^ 2 + 2 / a) * ∑ i ∈ S, ∫ x in (3 / 4 : ℝ)..(2 * a * m / (2 * a + c)),
            ν i x * (2 * a * m / (2 * a + c) - x) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hts, h34, htsm, hη0, hts78, _⟩ := num_ts hc ha hm1 hm2
  have hw1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have main := pair_acct_win S ν u hν hu (c1 := c1) hk (by positivity : 0 < c / a ^ 2)
    (by positivity : 0 < 2 / a) (by positivity) hw1 hts hX0 (by linarith) (by linarith) htsm
    (num_weights hc0 ha0 (by linarith) (by linarith))
    (num_weights (c1 := 0) hc0 ha0 (by linarith) (by linarith) |>.trans_eq' (by ring))
    (by linarith) (by linarith) hε
  rw [num_tri hc0 ha0] at main
  exact main

end AxaySO
