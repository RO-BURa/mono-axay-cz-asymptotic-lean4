/-
  AxayCZ.SOT1HBNet — the high-blue gain with the J₋ red inside the square.

  `HB_gain_conc` subtracts the whole integral `2Σ∫_γ^m Q₋((ω − ¾)₊)` from the ledger's
  high-blue gain. Here the J₋ red is kept pair by pair inside the quantity that grows:
    `Znet(ω) = Σ_j (Q hb_j(ω) − Q₋_j((ω − ¾)₊))₊`.
  * `YhbC_ge_net`: `2·Znet(ω) ≤ Yhb(ω)` on `[0, m]` (`hb ∗ r₋ ≤ min(Q hb, Q₋(ω − ¾))`).
  * `ZnetC_lip`: `Znet` grows at rate at most `|S|` (the J₋ part only decreases it).
  * `HB_net`: `Znet(m)²/(96k²) ≤ ∫_γ^m min(Yhb, (2γ − ω)/12)`.
  * `ZnetC_ge`: `Znet(m) ≥ (1 − 1/a)·highBlue(m) − Σ_j min(Q hb_j(m), Q₋_j(m − ¾))`,
    so the deficit against the ledger's `Z` is at most `Σ_j min(Q hb_j(m), Q₋_j(m − ¾))`.
-/
import AxayCZ.SOT1HB

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {a : ℝ} {κ : Type*} (S : Finset κ) (qp fm : κ → ℝ → ℝ)

/-- the net high blue: J₊ high blue minus the J₋ red that meets it, pair by pair -/
def ZnetC (S : Finset κ) (a : ℝ) (qp fm : κ → ℝ → ℝ) (m ω : ℝ) : ℝ :=
  ∑ j ∈ S, max (Q (hbF a (qp j) m) ω - Q (fm j) (max (ω - 3 / 4) 0)) 0

lemma ZnetC_nonneg (m ω : ℝ) : 0 ≤ ZnetC S a qp fm m ω :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

/-- the J₊ high blue against the J₋ red is at most each of the two masses -/
lemma RRx_hb_min (ha : 1 ≤ a) {q f : ℝ → ℝ} (hq : Col q) (hf : Col f) {m ω : ℝ}
    (hω0 : 0 ≤ ω) (hωm : ω ≤ m) :
    RRx (hbF a q m) f ω ≤ Q f (max (ω - 3 / 4) 0) := by
  have hH := col_hbF ha hq m
  rcases le_total ω (3 / 4) with h34 | h34
  · rw [max_eq_right (by linarith)]
    have hQ0 : Q f 0 = 0 := by unfold Q; simp
    have h1 := RRx_le_Q hH hf hω0
    have hz : Q (hbF a q m) ω = 0 := by
      rw [Q_hbF ha hq hω0 hωm, max_eq_right h34]; ring
    rw [hQ0]; linarith
  · rw [max_eq_left (by linarith)]
    exact RRx_hb_le (m := m) ha hq hf h34

lemma YhbC_ge_net (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {m ω : ℝ} (hω0 : 0 ≤ ω) (hωm : ω ≤ m) :
    2 * ZnetC S a qp fm m ω ≤ YhbC S a qp fm m ω := by
  unfold YhbC ZnetC
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hH := col_hbF ha (hq j hj) m
  have e : RRx (hbF a (qp j) m) (fun x => 1 - fm j x) ω
      = Q (hbF a (qp j) m) ω - RRx (hbF a (qp j) m) (fm j) ω := by
    unfold RRx Q
    rw [← intervalIntegral.integral_sub (ii_col hH 0 ω) (ii_prod hH (hf j hj) ω 0 ω)]
    apply intervalIntegral.integral_congr; intro x _; simp only; ring
  rw [e]
  have h1 := RRx_hb_min ha (hq j hj) (hf j hj) hω0 hωm
  have h2 := RRx_le_Q hH (hf j hj) hω0
  rcases le_total (Q (hbF a (qp j) m) ω - Q (fm j) (max (ω - 3 / 4) 0)) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma ZnetC_lip (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {k m ω : ℝ} (hcard : (S.card : ℝ) ≤ k) (hω0 : 0 ≤ ω) (hωm : ω ≤ m) :
    ZnetC S a qp fm m m - k * (m - ω) ≤ ZnetC S a qp fm m ω := by
  have h : ZnetC S a qp fm m m - ZnetC S a qp fm m ω ≤ ∑ j ∈ S, (m - ω) := by
    unfold ZnetC
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hH := col_hbF ha (hq j hj) m
    have l1 := Q_lip hH hωm
    have l2 := Q_mono (hf j hj) (max_le_max (by linarith : ω - 3 / 4 ≤ m - 3 / 4) (le_refl (0:ℝ)))
    set A := Q (hbF a (qp j) m) m - Q (fm j) (max (m - 3 / 4) 0)
    set B := Q (hbF a (qp j) m) ω - Q (fm j) (max (ω - 3 / 4) 0)
    have hAB : A - B ≤ m - ω := by simp only [A, B]; linarith
    have h0 : 0 ≤ m - ω := by linarith
    rcases le_total A 0 with hA | hA
    · rw [max_eq_right hA]; have := le_max_right B 0; linarith
    · rw [max_eq_left hA]; have := le_max_left B 0; linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have h1 : 0 ≤ m - ω := by linarith
  have := mul_le_mul_of_nonneg_right hcard h1
  linarith

lemma continuous_ZnetC (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    (m : ℝ) : Continuous (ZnetC S a qp fm m) := by
  unfold ZnetC
  refine continuous_finsetSum _ (fun j hj => ?_)
  have hH := col_hbF ha (hq j hj) m
  exact ((continuous_Q hH).sub ((continuous_Q (hf j hj)).comp
    ((continuous_id.sub continuous_const).max continuous_const))).max continuous_const

lemma ZnetC_le (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {k m : ℝ} (hcard : (S.card : ℝ) ≤ k) (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1) :
    ZnetC S a qp fm m m ≤ k / 4 := by
  have h : ZnetC S a qp fm m m ≤ ∑ j ∈ S, (1 / 4 : ℝ) := by
    unfold ZnetC
    apply Finset.sum_le_sum
    intro j hj
    have hH := col_hbF ha (hq j hj) m
    have hm0 : (0:ℝ) ≤ m := by linarith
    have e := Q_hbF ha (hq j hj) hm0 (le_refl m)
    rw [max_eq_left hm] at e
    have hQq := Q_mono (hq j hj) hm
    have hQql := Q_lip (hq j hj) hm
    have hs0 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
    have hs1 : 1 - 1 / a ≤ 1 := by
      have : 0 ≤ 1 / a := by have : (0:ℝ) < a := by linarith
                             positivity
      linarith
    have hQf := Q_nonneg (hf j hj) (le_max_right (m - 3 / 4) 0)
    have hb : Q (hbF a (qp j) m) m ≤ 1 / 4 := by
      rw [e]
      have h0 : 0 ≤ m - 3 / 4 - (Q (qp j) m - Q (qp j) (3 / 4)) := by linarith
      have : (1 - 1 / a) * (m - 3 / 4 - (Q (qp j) m - Q (qp j) (3 / 4)))
          ≤ 1 * (m - 3 / 4 - (Q (qp j) m - Q (qp j) (3 / 4))) :=
        mul_le_mul_of_nonneg_right hs1 h0
      linarith
    apply max_le _ (by norm_num)
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith

/-- **the high-blue gain with the J₋ red inside the square** (`3/4 ≤ m ≤ 1`, `m ≤ 2γ`,
  `γ ≤ m − 1/8`) -/
theorem HB_net (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) (hf : ∀ j ∈ S, Col (fm j))
    {k γ m : ℝ} (hk : 1 ≤ k) (hcard : (S.card : ℝ) ≤ k) (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1)
    (hm2 : m ≤ 2 * γ) (hγm : γ ≤ m - 1 / 8) :
    (ZnetC S a qp fm m m) ^ 2 / (96 * k ^ 2)
      ≤ ∫ ω in γ..m, min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12) := by
  have hk0 : 0 < k := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hγm' : γ ≤ m := by linarith
  have hZm0 := ZnetC_nonneg S qp fm (a := a) m m
  have hZmk := ZnetC_le S qp fm ha hq hf hcard hm hm1
  have hL : γ ≤ m - ZnetC S a qp fm m m / (2 * k) := by
    have : ZnetC S a qp fm m m / (2 * k) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hc : Continuous (fun ω => min (2 * (1 - 0) * ZnetC S a qp fm m ω) ((2 * γ - ω) / 12)) :=
    (continuous_const.mul (continuous_ZnetC S qp fm ha hq hf m)).min
      ((continuous_const.sub continuous_id).div_const 12)
  have h := AxaySO.hb_gain_lip (γ := γ) (m := m) (w := 0) (k := k)
    (Zm := ZnetC S a qp fm m m) (Z := ZnetC S a qp fm m) (by linarith) (by norm_num) hZm0 hL hm2
    (fun ω _ => ZnetC_nonneg S qp fm m ω)
    (fun ω hω => ZnetC_lip S qp fm ha hq hf hcard (le_trans hγ0 hω.1) hω.2)
    (hc.intervalIntegrable _ _)
  have iM : IntervalIntegrable (fun ω => min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)) volume γ m :=
    ii_of_bound_on ((meas_YhbC S qp fm ha hq hf m).min
      (by fun_prop : Measurable fun ω : ℝ => (2 * γ - ω) / 12)) hγm' (C := 2 * (S.card * m))
      (fun ω hω => by
        show |min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)| ≤ _
        have hω0 : 0 ≤ ω := le_trans hγ0 hω.1
        have h0 := YhbC_nonneg S qp fm (m := m) ha hq hf hω0
        have h1 := YhbC_le S qp fm (m := m) ha hq hf hω0
        have hD : 0 ≤ (2 * γ - ω) / 12 := by linarith [hω.2]
        rw [abs_of_nonneg (le_min h0 hD)]
        have : (S.card : ℝ) * ω ≤ S.card * m :=
          mul_le_mul_of_nonneg_left hω.2 (Nat.cast_nonneg _)
        linarith [min_le_left (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)])
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hγm' (hc.intervalIntegrable γ m) iM
    (fun ω hω => by
      have hY := YhbC_ge_net S qp fm ha hq hf (le_trans hγ0 hω.1) hω.2
      show min (2 * (1 - 0) * ZnetC S a qp fm m ω) ((2 * γ - ω) / 12)
          ≤ min (YhbC S a qp fm m ω) ((2 * γ - ω) / 12)
      apply min_le_min_right
      linarith)
  linarith

/-- the deficit against the ledger's `Z = (1 − 1/a)·highBlue(m)` is, pair by pair, at most the
  smaller of the J₊ high blue and the J₋ red on `[0, m − ¾]` -/
theorem ZnetC_ge (ha : 1 ≤ a) (hq : ∀ j ∈ S, Col (qp j)) {m : ℝ} (hm : 3 / 4 ≤ m) :
    (1 - 1 / a) * highBlue S qp m
        - ∑ j ∈ S, min (Q (hbF a (qp j) m) m) (Q (fm j) (m - 3 / 4))
      ≤ ZnetC S a qp fm m m := by
  have hm0 : (0:ℝ) ≤ m := by linarith
  have e : (1 - 1 / a) * highBlue S qp m = ∑ j ∈ S, Q (hbF a (qp j) m) m := by
    have := QhbC_eq S qp ha hq hm0 (le_refl m)
    linarith
  rw [e, ← Finset.sum_sub_distrib]
  unfold ZnetC
  apply Finset.sum_le_sum
  intro j _
  rw [max_eq_left (by linarith : (0:ℝ) ≤ m - 3 / 4)]
  rcases le_total (Q (hbF a (qp j) m) m) (Q (fm j) (m - 3 / 4)) with h | h
  · rw [min_eq_left h]; simp
  · rw [min_eq_right h]; exact le_max_left _ _

end AxayCO
