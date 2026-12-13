/-
  AxayCZ.SOFlow4 — a sharper flow inequality for the even-`c` pair side (normalized units), with
  seven shifts `δ = (10, 11, 12, 13, 14, 16, 17)/20` and weights `(1/20, …, 1/20, 1/60)`:
  `∫₀¹ f·dm ≤ Σ cᵢ ∫₀^{1−δᵢ} (1 − f x) f (x + δᵢ)`, `dm v = min (v − 1/2) (1/4)`.
  The cell certificate was found by a linear program and is checked here exactly.
-/
import AxayCZ.SOFlow

open MeasureTheory Set

namespace AxayCO

theorem flow_ineq4 (f : ℝ → ℝ) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∫ x in (0:ℝ)..1, f x * dmF x ≤
      (1/20) * (∫ x in (0:ℝ)..(10/20), (1 - f x) * f (x + 1/2))
      + (1/20) * (∫ x in (0:ℝ)..(9/20), (1 - f x) * f (x + 11/20))
      + (1/20) * (∫ x in (0:ℝ)..(8/20), (1 - f x) * f (x + 3/5))
      + (1/20) * (∫ x in (0:ℝ)..(7/20), (1 - f x) * f (x + 13/20))
      + (1/20) * (∫ x in (0:ℝ)..(6/20), (1 - f x) * f (x + 7/10))
      + (1/20) * (∫ x in (0:ℝ)..(4/20), (1 - f x) * f (x + 4/5))
      + (1/60) * (∫ x in (0:ℝ)..(3/20), (1 - f x) * f (x + 17/20)) := by
  have iQ : ∀ δ a b : ℝ, IntervalIntegrable (fun x => (1 - f x) * f (x + δ)) volume a b :=
    fun δ a b => ii_bdd ((measurable_const.sub hm).mul (hm.comp (measurable_id.add_const δ)))
      (C := 1) (fun x _ => by
        show |(1 - f x) * f (x + δ)| ≤ 1
        have a := h0 x; have b := h1 x; have c' := h0 (x + δ); have d := h1 (x + δ)
        rw [abs_of_nonneg (mul_nonneg (by linarith) c')]
        nlinarith)
  have iL : ∀ a b : ℝ, IntervalIntegrable (fun x => f x * dmF x) volume a b :=
    fun a b => ii_bdd (hm.mul dmF_meas) (C := |a| + |b| + 1) (fun x hx => by
      show |f x * dmF x| ≤ |a| + |b| + 1
      have hx' := hx
      rw [mem_uIoc] at hx'
      have hxab : |x| ≤ |a| + |b| := by
        rcases hx' with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [abs_le] <;> constructor <;>
          linarith [abs_nonneg a, abs_nonneg b, neg_abs_le a, neg_abs_le b,
            le_abs_self a, le_abs_self b]
      have e1 : dmF x ≤ 1/4 := min_le_right _ _
      have e2 : -(|a| + |b| + 1) ≤ dmF x := by
        unfold dmF; apply le_min
        · linarith [neg_abs_le x]
        · linarith [abs_nonneg a, abs_nonneg b]
      rw [abs_mul, abs_of_nonneg (h0 x)]
      calc f x * |dmF x| ≤ 1 * |dmF x| := mul_le_mul_of_nonneg_right (h1 x) (abs_nonneg _)
        _ ≤ |a| + |b| + 1 := by
          rw [one_mul, abs_le]; constructor <;> linarith [abs_nonneg a, abs_nonneg b])
  have hQ0 : ∀ δ : ℝ, ∀ x, 0 ≤ (1 - f x) * f (x + δ) :=
    fun δ x => mul_nonneg (by linarith [h1 x]) (h0 _)
  rw [split20 _ iL 20 1 (by norm_num), split20 _ (iQ (1/2)) 10 (10/20) (by norm_num), split20 _ (iQ (11/20)) 9 (9/20) (by norm_num), split20 _ (iQ (3/5)) 8 (8/20) (by norm_num), split20 _ (iQ (13/20)) 7 (7/20) (by norm_num), split20 _ (iQ (7/10)) 6 (6/20) (by norm_num), split20 _ (iQ (4/5)) 4 (4/20) (by norm_num), split20 _ (iQ (17/20)) 3 (3/20) (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have d0 := dmCell hm h0 h1 0 (1/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f0 := cellI_nonneg f h0 0
  have d1 := dmCell hm h0 h1 1 (2/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f1 := cellI_nonneg f h0 1
  have d2 := dmCell hm h0 h1 2 (3/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f2 := cellI_nonneg f h0 2
  have d3 := dmCell hm h0 h1 3 (4/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f3 := cellI_nonneg f h0 3
  have d4 := dmCell hm h0 h1 4 (5/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f4 := cellI_nonneg f h0 4
  have d5 := dmCell hm h0 h1 5 (6/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f5 := cellI_nonneg f h0 5
  have d6 := dmCell hm h0 h1 6 (7/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f6 := cellI_nonneg f h0 6
  have d7 := dmCell hm h0 h1 7 (8/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f7 := cellI_nonneg f h0 7
  have d8 := dmCell hm h0 h1 8 (9/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f8 := cellI_nonneg f h0 8
  have d9 := dmCell hm h0 h1 9 (10/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f9 := cellI_nonneg f h0 9
  have d10 := dmCell hm h0 h1 10 (11/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f10 := cellI_nonneg f h0 10
  have d11 := dmCell hm h0 h1 11 (12/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f11 := cellI_nonneg f h0 11
  have d12 := dmCell hm h0 h1 12 (13/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f12 := cellI_nonneg f h0 12
  have d13 := dmCell hm h0 h1 13 (14/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f13 := cellI_nonneg f h0 13
  have d14 := dmCell hm h0 h1 14 (15/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))
  have f14 := cellI_nonneg f h0 14
  have d15 := dmCell hm h0 h1 15 (1/4) (by unfold dmF; push_cast; exact min_le_of_right_le (by norm_num))
  have f15 := cellI_nonneg f h0 15
  have d16 := dmCell hm h0 h1 16 (1/4) (by unfold dmF; push_cast; exact min_le_of_right_le (by norm_num))
  have f16 := cellI_nonneg f h0 16
  have d17 := dmCell hm h0 h1 17 (1/4) (by unfold dmF; push_cast; exact min_le_of_right_le (by norm_num))
  have f17 := cellI_nonneg f h0 17
  have d18 := dmCell hm h0 h1 18 (1/4) (by unfold dmF; push_cast; exact min_le_of_right_le (by norm_num))
  have f18 := cellI_nonneg f h0 18
  have d19 := dmCell hm h0 h1 19 (1/4) (by unfold dmF; push_cast; exact min_le_of_right_le (by norm_num))
  have f19 := cellI_nonneg f h0 19
  have q10_0 := cellI_nonneg _ (hQ0 (1/2)) 0
  have x10_0 := crossCell hm h0 h1 0 10 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q10_1 := cellI_nonneg _ (hQ0 (1/2)) 1
  have x10_1 := crossCell hm h0 h1 1 11 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q10_2 := cellI_nonneg _ (hQ0 (1/2)) 2
  have x10_2 := crossCell hm h0 h1 2 12 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q10_3 := cellI_nonneg _ (hQ0 (1/2)) 3
  have x10_3 := crossCell hm h0 h1 3 13 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q10_4 := cellI_nonneg _ (hQ0 (1/2)) 4
  have x10_4 := crossCell hm h0 h1 4 14 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q10_5 := cellI_nonneg _ (hQ0 (1/2)) 5
  have x10_5 := crossCell hm h0 h1 5 15 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q10_6 := cellI_nonneg _ (hQ0 (1/2)) 6
  have q10_7 := cellI_nonneg _ (hQ0 (1/2)) 7
  have q10_8 := cellI_nonneg _ (hQ0 (1/2)) 8
  have q10_9 := cellI_nonneg _ (hQ0 (1/2)) 9
  have q11_0 := cellI_nonneg _ (hQ0 (11/20)) 0
  have x11_0 := crossCell hm h0 h1 0 11 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_1 := cellI_nonneg _ (hQ0 (11/20)) 1
  have x11_1 := crossCell hm h0 h1 1 12 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_2 := cellI_nonneg _ (hQ0 (11/20)) 2
  have x11_2 := crossCell hm h0 h1 2 13 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_3 := cellI_nonneg _ (hQ0 (11/20)) 3
  have x11_3 := crossCell hm h0 h1 3 14 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_4 := cellI_nonneg _ (hQ0 (11/20)) 4
  have x11_4 := crossCell hm h0 h1 4 15 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_5 := cellI_nonneg _ (hQ0 (11/20)) 5
  have x11_5 := crossCell hm h0 h1 5 16 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_6 := cellI_nonneg _ (hQ0 (11/20)) 6
  have x11_6 := crossCell hm h0 h1 6 17 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_7 := cellI_nonneg _ (hQ0 (11/20)) 7
  have x11_7 := crossCell hm h0 h1 7 18 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q11_8 := cellI_nonneg _ (hQ0 (11/20)) 8
  have x11_8 := crossCell hm h0 h1 8 19 (11/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_0 := cellI_nonneg _ (hQ0 (3/5)) 0
  have x12_0 := crossCell hm h0 h1 0 12 (3/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_1 := cellI_nonneg _ (hQ0 (3/5)) 1
  have x12_1 := crossCell hm h0 h1 1 13 (3/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_2 := cellI_nonneg _ (hQ0 (3/5)) 2
  have x12_2 := crossCell hm h0 h1 2 14 (3/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_3 := cellI_nonneg _ (hQ0 (3/5)) 3
  have x12_3 := crossCell hm h0 h1 3 15 (3/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_4 := cellI_nonneg _ (hQ0 (3/5)) 4
  have x12_4 := crossCell hm h0 h1 4 16 (3/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_5 := cellI_nonneg _ (hQ0 (3/5)) 5
  have x12_5 := crossCell hm h0 h1 5 17 (3/5) (1/30) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_6 := cellI_nonneg _ (hQ0 (3/5)) 6
  have x12_6 := crossCell hm h0 h1 6 18 (3/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q12_7 := cellI_nonneg _ (hQ0 (3/5)) 7
  have x12_7 := crossCell hm h0 h1 7 19 (3/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q13_0 := cellI_nonneg _ (hQ0 (13/20)) 0
  have x13_0 := crossCell hm h0 h1 0 13 (13/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q13_1 := cellI_nonneg _ (hQ0 (13/20)) 1
  have x13_1 := crossCell hm h0 h1 1 14 (13/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q13_2 := cellI_nonneg _ (hQ0 (13/20)) 2
  have x13_2 := crossCell hm h0 h1 2 15 (13/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q13_3 := cellI_nonneg _ (hQ0 (13/20)) 3
  have x13_3 := crossCell hm h0 h1 3 16 (13/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q13_4 := cellI_nonneg _ (hQ0 (13/20)) 4
  have x13_4 := crossCell hm h0 h1 4 17 (13/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q13_5 := cellI_nonneg _ (hQ0 (13/20)) 5
  have x13_5 := crossCell hm h0 h1 5 18 (13/20) (1/30) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q13_6 := cellI_nonneg _ (hQ0 (13/20)) 6
  have x13_6 := crossCell hm h0 h1 6 19 (13/20) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q14_0 := cellI_nonneg _ (hQ0 (7/10)) 0
  have x14_0 := crossCell hm h0 h1 0 14 (7/10) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q14_1 := cellI_nonneg _ (hQ0 (7/10)) 1
  have x14_1 := crossCell hm h0 h1 1 15 (7/10) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q14_2 := cellI_nonneg _ (hQ0 (7/10)) 2
  have x14_2 := crossCell hm h0 h1 2 16 (7/10) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q14_3 := cellI_nonneg _ (hQ0 (7/10)) 3
  have x14_3 := crossCell hm h0 h1 3 17 (7/10) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q14_4 := cellI_nonneg _ (hQ0 (7/10)) 4
  have x14_4 := crossCell hm h0 h1 4 18 (7/10) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q14_5 := cellI_nonneg _ (hQ0 (7/10)) 5
  have x14_5 := crossCell hm h0 h1 5 19 (7/10) (1/30) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q16_0 := cellI_nonneg _ (hQ0 (4/5)) 0
  have x16_0 := crossCell hm h0 h1 0 16 (4/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q16_1 := cellI_nonneg _ (hQ0 (4/5)) 1
  have x16_1 := crossCell hm h0 h1 1 17 (4/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q16_2 := cellI_nonneg _ (hQ0 (4/5)) 2
  have x16_2 := crossCell hm h0 h1 2 18 (4/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q16_3 := cellI_nonneg _ (hQ0 (4/5)) 3
  have x16_3 := crossCell hm h0 h1 3 19 (4/5) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q17_0 := cellI_nonneg _ (hQ0 (17/20)) 0
  have x17_0 := crossCell hm h0 h1 0 17 (17/20) (1/60) (1/60) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q17_1 := cellI_nonneg _ (hQ0 (17/20)) 1
  have x17_1 := crossCell hm h0 h1 1 18 (17/20) (1/60) (1/60) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q17_2 := cellI_nonneg _ (hQ0 (17/20)) 2
  have x17_2 := crossCell hm h0 h1 2 19 (17/20) (1/60) (1/60) (by push_cast; norm_num) (by norm_num) (by norm_num)
  linarith

end AxayCO
