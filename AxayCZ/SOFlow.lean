import AxayCZ.SOChain

/-!
Flow inequality for the even-`c` pair side (normalized units).
For measurable `f` with values in `[0,1]`,
`∫₀¹ f·dm ≤ Σ cᵢ ∫₀^{1-δᵢ} (1 - f x) f (x + δᵢ)` with
`δ = (1/2, 11/20, 13/20, 3/4)` and `c = (1/20, 1/10, 1/10, 3/20)`,
where `dm v = min (v - 1/2) (1/4)`.
-/

open MeasureTheory Set

namespace AxayCO

noncomputable def dmF (v : ℝ) : ℝ := min (v - 1/2) (1/4)

noncomputable def cellI (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (k:ℝ)/20..((k:ℝ)+1)/20, g x

lemma dmF_meas : Measurable dmF := by
  unfold dmF; fun_prop

lemma split20 (g : ℝ → ℝ) (hint : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (n : ℕ) (T : ℝ) (hT : (n:ℝ)/20 = T) :
    ∫ x in (0:ℝ)..T, g x = ∑ k ∈ Finset.range n, cellI g k := by
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
    (a := fun k : ℕ => (k:ℝ)/20) (n := n) (fun k _ => hint _ _)
  simp only [Nat.cast_zero, zero_div, hT, Nat.cast_add, Nat.cast_one] at this
  rw [← this]; rfl

lemma cellI_nonneg (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) (k : ℕ) : 0 ≤ cellI g k :=
  intervalIntegral.integral_nonneg (by linarith) (fun x _ => hg x)

section
variable {f : ℝ → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
include hm h0 h1

lemma iiF (a b : ℝ) : IntervalIntegrable f volume a b :=
  ii_bdd hm (C := 1) (fun x _ => by rw [abs_of_nonneg (h0 x)]; exact h1 x)

lemma crossCell (k m : ℕ) (δ ψ c : ℝ) (hδ : (k:ℝ)/20 + δ = (m:ℝ)/20)
    (hψ : 0 ≤ ψ) (hψc : ψ ≤ c) :
    ψ * cellI f m ≤ c * cellI (fun x => (1 - f x) * f (x + δ)) k + ψ * cellI f k := by
  have hab : (k:ℝ)/20 ≤ ((k:ℝ)+1)/20 := by linarith
  have hδ2 : ((k:ℝ)+1)/20 + δ = ((m:ℝ)+1)/20 := by linarith
  have hsh : Measurable fun x => f (x + δ) := hm.comp (measurable_id.add_const δ)
  have i1 : IntervalIntegrable (fun x => f (x + δ)) volume ((k:ℝ)/20) (((k:ℝ)+1)/20) :=
    ii_bdd hsh (C := 1) (fun x _ => by
      show |f (x + δ)| ≤ 1; rw [abs_of_nonneg (h0 _)]; exact h1 _)
  have i2 : IntervalIntegrable (fun x => (1 - f x) * f (x + δ)) volume
      ((k:ℝ)/20) (((k:ℝ)+1)/20) :=
    ii_bdd (((measurable_const.sub hm)).mul hsh) (C := 1) (fun x _ => by
      show |(1 - f x) * f (x + δ)| ≤ 1
      have a := h0 x; have b := h1 x; have c' := h0 (x + δ); have d := h1 (x + δ)
      rw [abs_of_nonneg (mul_nonneg (by linarith) c')]
      nlinarith)
  have key : ∫ x in (k:ℝ)/20..((k:ℝ)+1)/20, ψ * f (x + δ) ≤
      ∫ x in (k:ℝ)/20..((k:ℝ)+1)/20, (c * ((1 - f x) * f (x + δ)) + ψ * f x) := by
    apply intervalIntegral.integral_mono_on hab (i1.const_mul ψ)
      ((i2.const_mul c).add ((iiF hm h0 h1 _ _).const_mul ψ))
    intro x _
    have a := h0 x; have b := h1 x; have c' := h0 (x + δ); have d := h1 (x + δ)
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hψc) (sub_nonneg.2 b)) c',
      mul_nonneg (mul_nonneg hψ a) (sub_nonneg.2 d)]
  rw [intervalIntegral.integral_add (i2.const_mul c) ((iiF hm h0 h1 _ _).const_mul ψ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right f δ,
    hδ, hδ2] at key
  exact key

lemma dmCell (j : ℕ) (M : ℝ) (hM : dmF (((j:ℝ)+1)/20) ≤ M) :
    cellI (fun x => f x * dmF x) j ≤ M * cellI f j := by
  unfold cellI
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
  · exact ii_bdd ((hm.mul dmF_meas)) (C := 1) (fun x hx => by
      show |f x * dmF x| ≤ 1
      rw [uIoc_of_le (by linarith)] at hx
      have a := h0 x; have b := h1 x
      have e1 : dmF x ≤ 1/4 := min_le_right _ _
      have e2 : -1/2 ≤ dmF x := by
        unfold dmF; apply le_min <;> [skip; norm_num]
        have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
        have : (0:ℝ) ≤ x := by linarith [hx.1, div_nonneg this (by norm_num : (0:ℝ) ≤ 20)]
        linarith
      rw [abs_le]; constructor <;> nlinarith)
  · exact (iiF hm h0 h1 _ _).const_mul M
  · intro x hx
    have hmono : dmF x ≤ dmF (((j:ℝ)+1)/20) := by
      unfold dmF; exact min_le_min_right _ (by linarith [hx.2])
    exact mul_le_mul_of_nonneg_left (hmono.trans hM) (h0 x) |>.trans_eq (mul_comm _ _)

end

theorem flow_ineq (f : ℝ → ℝ) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∫ x in (0:ℝ)..1, f x * dmF x ≤
      1/20 * (∫ x in (0:ℝ)..(1/2), (1 - f x) * f (x + 1/2))
      + 1/10 * (∫ x in (0:ℝ)..(9/20), (1 - f x) * f (x + 11/20))
      + 1/10 * (∫ x in (0:ℝ)..(7/20), (1 - f x) * f (x + 13/20))
      + 3/20 * (∫ x in (0:ℝ)..(1/4), (1 - f x) * f (x + 3/4)) := by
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
  rw [split20 _ iL 20 1 (by norm_num), split20 _ (iQ (1/2)) 10 (1/2) (by norm_num), split20 _ (iQ (11/20)) 9 (9/20) (by norm_num), split20 _ (iQ (13/20)) 7 (7/20) (by norm_num), split20 _ (iQ (3/4)) 5 (1/4) (by norm_num)]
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
  have q0_0 := cellI_nonneg _ (hQ0 (1/2)) 0
  have x0_0 := crossCell hm h0 h1 0 10 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q0_1 := cellI_nonneg _ (hQ0 (1/2)) 1
  have q0_2 := cellI_nonneg _ (hQ0 (1/2)) 2
  have x0_2 := crossCell hm h0 h1 2 12 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q0_3 := cellI_nonneg _ (hQ0 (1/2)) 3
  have x0_3 := crossCell hm h0 h1 3 13 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q0_4 := cellI_nonneg _ (hQ0 (1/2)) 4
  have x0_4 := crossCell hm h0 h1 4 14 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q0_5 := cellI_nonneg _ (hQ0 (1/2)) 5
  have x0_5 := crossCell hm h0 h1 5 15 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q0_6 := cellI_nonneg _ (hQ0 (1/2)) 6
  have x0_6 := crossCell hm h0 h1 6 16 (1/2) (1/20) (1/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q0_7 := cellI_nonneg _ (hQ0 (1/2)) 7
  have q0_8 := cellI_nonneg _ (hQ0 (1/2)) 8
  have q0_9 := cellI_nonneg _ (hQ0 (1/2)) 9
  have q1_0 := cellI_nonneg _ (hQ0 (11/20)) 0
  have x1_0 := crossCell hm h0 h1 0 11 (11/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q1_1 := cellI_nonneg _ (hQ0 (11/20)) 1
  have x1_1 := crossCell hm h0 h1 1 12 (11/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q1_2 := cellI_nonneg _ (hQ0 (11/20)) 2
  have x1_2 := crossCell hm h0 h1 2 13 (11/20) (1/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q1_3 := cellI_nonneg _ (hQ0 (11/20)) 3
  have x1_3 := crossCell hm h0 h1 3 14 (11/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q1_4 := cellI_nonneg _ (hQ0 (11/20)) 4
  have q1_5 := cellI_nonneg _ (hQ0 (11/20)) 5
  have x1_5 := crossCell hm h0 h1 5 16 (11/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q1_6 := cellI_nonneg _ (hQ0 (11/20)) 6
  have q1_7 := cellI_nonneg _ (hQ0 (11/20)) 7
  have x1_7 := crossCell hm h0 h1 7 18 (11/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q1_8 := cellI_nonneg _ (hQ0 (11/20)) 8
  have x1_8 := crossCell hm h0 h1 8 19 (11/20) (1/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q3_0 := cellI_nonneg _ (hQ0 (13/20)) 0
  have x3_0 := crossCell hm h0 h1 0 13 (13/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q3_1 := cellI_nonneg _ (hQ0 (13/20)) 1
  have x3_1 := crossCell hm h0 h1 1 14 (13/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q3_2 := cellI_nonneg _ (hQ0 (13/20)) 2
  have x3_2 := crossCell hm h0 h1 2 15 (13/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q3_3 := cellI_nonneg _ (hQ0 (13/20)) 3
  have q3_4 := cellI_nonneg _ (hQ0 (13/20)) 4
  have x3_4 := crossCell hm h0 h1 4 17 (13/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q3_5 := cellI_nonneg _ (hQ0 (13/20)) 5
  have q3_6 := cellI_nonneg _ (hQ0 (13/20)) 6
  have x3_6 := crossCell hm h0 h1 6 19 (13/20) (2/20) (1/10) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q5_0 := cellI_nonneg _ (hQ0 (3/4)) 0
  have x5_0 := crossCell hm h0 h1 0 15 (3/4) (2/20) (3/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q5_1 := cellI_nonneg _ (hQ0 (3/4)) 1
  have x5_1 := crossCell hm h0 h1 1 16 (3/4) (2/20) (3/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q5_2 := cellI_nonneg _ (hQ0 (3/4)) 2
  have x5_2 := crossCell hm h0 h1 2 17 (3/4) (3/20) (3/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q5_3 := cellI_nonneg _ (hQ0 (3/4)) 3
  have x5_3 := crossCell hm h0 h1 3 18 (3/4) (3/20) (3/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  have q5_4 := cellI_nonneg _ (hQ0 (3/4)) 4
  have x5_4 := crossCell hm h0 h1 4 19 (3/4) (2/20) (3/20) (by push_cast; norm_num) (by norm_num) (by norm_num)
  linarith

end AxayCO
