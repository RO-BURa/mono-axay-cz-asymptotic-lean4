/-
  AxayCZ.SOEvenH1 — the even chain at `h = 1` (`c = 2`): there are no pairs (`Ico 1 1 = ∅`), so
  the pair-side inequalities reduce to `−(nonnegative) ≤ 0`.
-/
import AxayCZ.SOPairSideEL

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma minmax0 (x : ℝ) : min (max x 0) 0 = 0 := min_eq_right (le_max_right _ _)

set_option maxHeartbeats 4000000 in
theorem pair_side_even_ge_h1 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh1 : h = 1)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ρ : ℝ → ℝ}
    {γ : ℝ} (hγ1 : γ ≤ 3 / 4) (hρ0 : ∀ ω ∈ Icc γ 1, 0 ≤ ρ ω) :
    ((c:ℝ) - 2) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (a + c)))
        - (4 / 3) * (∫ ω in γ..1, ρ ω)
        - 2 * (∫ ω in (1 - (c:ℝ) / (a + c))..1, ρ ω)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) / (a + c)) / c) ^ 2 / 2))
        + 1 / 100 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
            + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4))
      ≤ (∫ ω in (0:ℝ)..1, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((∑ j ∈ Finset.Ico 1 h,
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
            - max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
              - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (RRall a c (c * m) col ω - BBall a c (c * m) col ω) 0
            + ((2 - muC a c j (c * m) col ((a:ℝ) / c * ω)
                - muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (-(RRall a c (c * m) col ω - BBall a c (c * m) col ω)) 0)) := by
  have hc : 1 ≤ c := by omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 _ col
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have ha0 : (0:ℝ) < a := by linarith
  have hac : (0:ℝ) < a + c := by linarith
  have hΛ : 0 ≤ 1 / ((a:ℝ) / c) := by positivity
  have b1 := Q_le hrc hΛ
  have b2 := Q_le hrh hΛ
  have k1 : 0 ≤ 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c))) :=
    by have : 0 ≤ 1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)) := by linarith
       positivity
  have k2 : 0 ≤ 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c))) :=
    by have : 0 ≤ 1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)) := by linarith
       positivity
  have I1 : 0 ≤ ∫ ω in γ..1, ρ ω :=
    intervalIntegral.integral_nonneg (by linarith) (fun ω hω => hρ0 ω hω)
  have ht : (c:ℝ) / (a + c) ≤ 1 / 200 := by rw [div_le_iff₀ hac]; linarith
  have ht0 : 0 ≤ (c:ℝ) / (a + c) := by positivity
  have I2 : 0 ≤ ∫ ω in (1 - (c:ℝ) / (a + c))..1, ρ ω :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun ω hω => hρ0 ω ⟨by linarith [hω.1], hω.2⟩)
  have hcR : (c:ℝ) = 2 := by
    have : c = 2 := by omega
    rw [this]; norm_num
  have hhR : (h:ℝ) = 1 := by rw [hh1]; norm_num
  subst hh1
  simp only [Finset.Ico_self, Finset.sum_empty, minmax0, intervalIntegral.integral_zero,
    mul_zero, zero_sub, add_zero]
  rw [hcR, hhR]
  have e : ((2:ℝ) - 2) / 2 * (2 * 1 ^ 2 / ((a:ℝ) * (a + 2))) = 0 := by ring
  have e2 : ((1:ℝ) - 1) * (2 * 2 / (a:ℝ) ^ 2 * ((2 / ((a:ℝ) + 2)
      + 32 * ((1:ℝ) - 1) * (2 / ((a:ℝ) + 2)) / 2) ^ 2 / 2)) = 0 := by ring
  rw [hcR] at k1 k2 I2
  linarith

set_option maxHeartbeats 4000000 in
theorem pair_side_even_lt_h1 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh1 : h = 1)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ρ : ℝ → ℝ}
    {γ mm : ℝ} (hγm : γ ≤ mm) (hmm : 12 / 13 ≤ mm) (hγ1 : γ ≤ 3 / 4)
    (hρ0 : ∀ ω ∈ Icc γ mm, 0 ≤ ρ ω) :
    ((c:ℝ) - 2) / 2 * ((c:ℝ) * mm ^ 2 / ((a:ℝ) * (a + c)))
        - (4 / 3) * (∫ ω in γ..mm, ρ ω)
        - 2 * (∫ ω in (mm - (c:ℝ) * mm / (a + c))..mm, ρ ω)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * mm / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) * mm / (a + c)) / c) ^ 2 / 2))
        + 1 / 100 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
            + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4))
        + 1 / (h:ℝ) * (∫ ω in mm..1, min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
      ≤ (∫ ω in (0:ℝ)..mm, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in mm..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in mm..((a:ℝ) / c),
          min (max ((∑ j ∈ Finset.Ico 1 h,
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
            - max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
              - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (RRall a c (c * m) col ω - BBall a c (c * m) col ω) 0
            + ((2 - muC a c j (c * m) col ((a:ℝ) / c * ω)
                - muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (-(RRall a c (c * m) col ω - BBall a c (c * m) col ω)) 0)) := by
  have hc : 1 ≤ c := by omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 _ col
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have ha0 : (0:ℝ) < a := by linarith
  have hac : (0:ℝ) < a + c := by linarith
  have hΛ : 0 ≤ 1 / ((a:ℝ) / c) := by positivity
  have b1 := Q_le hrc hΛ
  have b2 := Q_le hrh hΛ
  have k1 : 0 ≤ 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c))) :=
    by have : 0 ≤ 1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)) := by linarith
       positivity
  have k2 : 0 ≤ 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c))) :=
    by have : 0 ≤ 1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)) := by linarith
       positivity
  have I1 : 0 ≤ ∫ ω in γ..mm, ρ ω :=
    intervalIntegral.integral_nonneg hγm (fun ω hω => hρ0 ω hω)
  have ht : (c:ℝ) / (a + c) ≤ 1 / 200 := by rw [div_le_iff₀ hac]; linarith
  have ht0 : 0 ≤ (c:ℝ) / (a + c) := by positivity
  have hmt : (c:ℝ) * mm / (a + c) = mm * ((c:ℝ) / (a + c)) := by ring
  have hmt2 : mm * ((c:ℝ) / (a + c)) ≤ mm * (1 / 200) := mul_le_mul_of_nonneg_left ht (by linarith)
  have hmt3 : 0 ≤ mm * ((c:ℝ) / (a + c)) := mul_nonneg (by linarith) ht0
  have I2 : 0 ≤ ∫ ω in (mm - (c:ℝ) * mm / (a + c))..mm, ρ ω :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun ω hω => hρ0 ω ⟨by nlinarith [hω.1], hω.2⟩)
  have hcR : (c:ℝ) = 2 := by
    have : c = 2 := by omega
    rw [this]; norm_num
  have hhR : (h:ℝ) = 1 := by rw [hh1]; norm_num
  subst hh1
  simp only [Finset.Ico_self, Finset.sum_empty, minmax0, intervalIntegral.integral_zero,
    mul_zero, zero_sub, add_zero]
  rw [hcR, hhR]
  rw [hcR] at k1 k2 I2
  have e : ((2:ℝ) - 2) / 2 * (2 * mm ^ 2 / ((a:ℝ) * (a + 2))) = 0 := by ring
  have e2 : ((1:ℝ) - 1) * (2 * 2 / (a:ℝ) ^ 2 * ((2 * mm / ((a:ℝ) + 2)
      + 32 * ((1:ℝ) - 1) * (2 * mm / ((a:ℝ) + 2)) / 2) ^ 2 / 2)) = 0 := by ring
  linarith


set_option maxHeartbeats 4000000 in
theorem pair_side_even_ge' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ρ : ℝ → ℝ}
    {γ x₁ ε₁ : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ) (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (iρ : IntervalIntegrable ρ volume γ 1)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) 1 ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hP : ∀ ω ∈ Icc γ 1, (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
        = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ 1, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ 1, ρ ω ≤ 2 * γ - ω)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6),
        2 * (t - ε₁) ≤ -(Pf (rC a c c (c * m) col) (1 + t) + Pf (rC a c h (c * m) col) (1 + t))) :
    ((c:ℝ) - 2) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (a + c)))
        - (4 / 3) * (∫ ω in γ..1, ρ ω)
        - 2 * (∫ ω in (1 - (c:ℝ) / (a + c))..1, ρ ω)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) / (a + c)) / c) ^ 2 / 2))
        + 1 / 100 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
            + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4))
      ≤ (∫ ω in (0:ℝ)..1, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (1:ℝ)..((a:ℝ) / c),
          min (max ((∑ j ∈ Finset.Ico 1 h,
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
            - max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
              - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (RRall a c (c * m) col ω - BBall a c (c * m) col ω) 0
            + ((2 - muC a c j (c * m) col ((a:ℝ) / c * ω)
                - muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (-(RRall a c (c * m) col ω - BBall a c (c * m) col ω)) 0)) := by
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · exact pair_side_even_ge_h1 hco hch (by omega) hca ha2 ha200 col σ hγ1 hρ0
  · exact pair_side_even_ge hco hch hca ha2 h2 ha200 col σ hx₁0 hx₁ hx₁γ hγ hγ1 iρ hlow hP hρ0 hρD
      hε hQf hX2 hε₁0 hε₁ hXr

set_option maxHeartbeats 4000000 in
theorem pair_side_even_lt' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hh : h = 1 ∨ 3 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {ρ : ℝ → ℝ}
    {γ mm x₁ ε₁ : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ mm) (hm2 : mm ≤ 2 * γ) (hmm : 12 / 13 ≤ mm) (hmm1 : mm ≤ 1)
    (hγ1 : γ ≤ 3 / 4)
    (iρ : IntervalIntegrable ρ volume γ mm)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) mm ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hP : ∀ ω ∈ Icc γ mm, (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
        = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ mm, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ mm, ρ ω ≤ 2 * γ - ω)
    (hneg : ∀ ω ∈ Icc mm 1, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6),
        2 * (t - ε₁) ≤ -(Pf (rC a c c (c * m) col) (mm + t) + Pf (rC a c h (c * m) col) (mm + t))) :
    ((c:ℝ) - 2) / 2 * ((c:ℝ) * mm ^ 2 / ((a:ℝ) * (a + c)))
        - (4 / 3) * (∫ ω in γ..mm, ρ ω)
        - 2 * (∫ ω in (mm - (c:ℝ) * mm / (a + c))..mm, ρ ω)
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c c (c * m) col) (1 / ((a:ℝ) / c)))
        - 2 * (1 / ((a:ℝ) / c)) * (1 / ((a:ℝ) / c) - Q (rC a c h (c * m) col) (1 / ((a:ℝ) / c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * mm / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) * mm / (a + c)) / c) ^ 2 / 2))
        + 1 / 100 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
            + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4))
        + 1 / (h:ℝ) * (∫ ω in mm..1, min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
      ≤ (∫ ω in (0:ℝ)..mm, min (max ((RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)
            - (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in mm..((a:ℝ) / c),
          min (max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
            - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in mm..((a:ℝ) / c),
          min (max ((∑ j ∈ Finset.Ico 1 h,
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
            - max ((BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
              - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω)) 0) 0)
          (∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω))
        + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (RRall a c (c * m) col ω - BBall a c (c * m) col ω) 0
            + ((2 - muC a c j (c * m) col ((a:ℝ) / c * ω)
                - muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)) / c)
              * max (-(RRall a c (c * m) col ω - BBall a c (c * m) col ω)) 0)) := by
  rcases hh with h1 | h3
  · exact pair_side_even_lt_h1 hco hch h1 hca ha2 ha200 col σ hγm hmm hγ1 hρ0
  · exact pair_side_even_lt hco hch hca ha2 h3 ha200 col σ hx₁0 hx₁ hx₁γ hγm hm2 hmm hmm1 hγ1 iρ hlow hP
      hρ0 hρD hneg hε hQf hX2 hε₁0 hε₁ hXr

end AxayCO
