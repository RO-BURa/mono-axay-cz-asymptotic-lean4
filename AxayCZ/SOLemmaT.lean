/-
  AxayCZ.SOLemmaT — Lemma T (the shell count of the T₂ tail), as a certified inequality.

  The J₋ red that Lemma R leaves uncovered is cut into dyadic shells `[x_j, 2x_j)`,
  `x_j = 2^j ξ`. Shell `j` is paid by the T₂ tail on the block `ω ∈ [1 + x_j/2, 1 + x_j]`
  (`T2_tail_block` with `τ = x_j/4`, window red `R_j`), which gives
  `(x_j/2) · min(x_j/4, 2(R_j − TB))`. The loss of the shell is at most `(2n/a) R_j`.
  * `shell_pay`: when `x_j ≥ 16nk/a` (and `R_j ≤ k x_j`) the loss is at most the tail plus
    `4n·TB/a`. This merges the three cases of the hand proof (`R_j < 2TB`,
    `2TB ≤ R_j ≤ x_j/4`, `R_j > x_j/4`); the bound `ξ ≥ c/(2a)` is not needed separately.
  * `lemmaT`: the blocks of consecutive shells are adjacent, so the tails add up to at most
    `∫_1^{7/6}` of the (nonnegative) T₂ integrand, and the leftover is `J · 4n·TB/a` for `J`
    shells.
-/
import AxayCZ.SOLemmaR
import AxayCZ.SOT2TailBlock

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

/-- **One shell.** -/
theorem shell_pay {x n a k R TB I : ℝ} (ha : 0 < a) (hk : 1 / 4 ≤ k) (hn : 0 ≤ n)
    (hx : 16 * n * k / a ≤ x) (hTB : 0 ≤ TB) (hR0 : 0 ≤ R) (hRk : R ≤ k * x) (hI0 : 0 ≤ I)
    (hI : x / 2 * min (x / 4) (2 * (R - TB)) ≤ I) :
    2 * n * R / a ≤ I + 4 * n * TB / a := by
  set m := 2 * n / a with hm
  have hm0 : 0 ≤ m := by positivity
  have e1 : 2 * n * R / a = m * R := by rw [hm]; ring
  have e2 : 4 * n * TB / a = m * (2 * TB) := by rw [hm]; ring
  have e3 : 16 * n * k / a = 8 * m * k := by rw [hm]; ring
  rw [e1, e2]
  rw [e3] at hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h2m : 2 * m ≤ x := by nlinarith
  have hTB' : 0 ≤ m * (2 * TB) := by positivity
  rcases lt_or_ge R (2 * TB) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1.le hm0; linarith
  · have hRT : R ≤ 2 * (R - TB) := by linarith
    rcases le_or_gt R (x / 4) with h2 | h2
    · have hmin : R ≤ min (x / 4) (2 * (R - TB)) := le_min h2 hRT
      have := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ x / 2)
      have : m * R ≤ x / 2 * R := mul_le_mul_of_nonneg_right (by linarith) hR0
      nlinarith
    · have hmin : x / 4 ≤ min (x / 4) (2 * (R - TB)) := le_min le_rfl (by linarith)
      have := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ x / 2)
      have h3 : m * R ≤ m * (k * x) := mul_le_mul_of_nonneg_left hRk hm0
      have h4 : m * (k * x) ≤ x / 8 * x := by
        have := mul_le_mul_of_nonneg_right hx hx0; nlinarith
      nlinarith

/-- the block points `1 + 2^j ξ / 2` -/
def blk (ξ : ℝ) (j : ℕ) : ℝ := 1 + 2 ^ j * ξ / 2

lemma blk_succ (ξ : ℝ) (j : ℕ) : blk ξ (j + 1) = 1 + 2 ^ j * ξ := by
  unfold blk; rw [pow_succ]; ring

lemma blk_mono {ξ : ℝ} (hξ : 0 ≤ ξ) {i j : ℕ} (hij : i ≤ j) : blk ξ i ≤ blk ξ j := by
  unfold blk
  have : (2:ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
  have := mul_le_mul_of_nonneg_right this hξ
  linarith

/-- **Lemma T.** `J` dyadic shells `[2^j ξ, 2^{j+1} ξ)` (`j < J`, top block end `2^{J−1} ξ ≤ 1/6`),
  each with window red `R_j ≤ k 2^j ξ` and its T₂ block bound. If `ξ ≥ 16nk/a`, the total shell
  loss is at most `∫_1^{7/6}` of the T₂ integrand plus `J · 4n·TB/a`. -/
theorem lemmaT {f : ℝ → ℝ} {ξ n a k TB : ℝ} {J : ℕ} (R : ℕ → ℝ) (ha : 0 < a) (hk : 1 / 4 ≤ k)
    (hn : 0 ≤ n) (hTB : 0 ≤ TB) (hξ : 16 * n * k / a ≤ ξ) (hξ0 : 0 ≤ ξ) (htop : 2 ^ J * ξ / 2 ≤ 1 / 6)
    (hf0 : ∀ ω ∈ Icc (1:ℝ) (7 / 6), 0 ≤ f ω) (hfi : IntervalIntegrable f volume 1 (7 / 6))
    (hR0 : ∀ j < J, 0 ≤ R j) (hRk : ∀ j < J, R j ≤ k * (2 ^ j * ξ))
    (htail : ∀ j < J, (2 ^ j * ξ) / 2 * min ((2 ^ j * ξ) / 4) (2 * (R j - TB))
      ≤ ∫ ω in (1 + 2 ^ j * ξ / 2)..(1 + 2 ^ j * ξ), f ω) :
    ∑ j ∈ Finset.range J, 2 * n * R j / a
      ≤ (∫ ω in (1:ℝ)..(7 / 6), f ω) + J * (4 * n * TB / a) := by
  have hb0 : (1:ℝ) ≤ blk ξ 0 := by unfold blk; simp; linarith
  have hbJ : blk ξ J ≤ 7 / 6 := by unfold blk; linarith
  have hsub : ∀ j ≤ J, blk ξ j ∈ Icc (1:ℝ) (7 / 6) := fun j hj =>
    ⟨le_trans hb0 (blk_mono hξ0 (Nat.zero_le j)), le_trans (blk_mono hξ0 hj) hbJ⟩
  have hint : ∀ j < J, IntervalIntegrable f volume (blk ξ j) (blk ξ (j + 1)) := by
    intro j hj
    apply hfi.mono_set
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 7 / 6),
      uIcc_of_le (blk_mono hξ0 (Nat.le_succ j))]
    exact Icc_subset_Icc (hsub j hj.le).1 (hsub (j + 1) hj).2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hshell : ∀ j ∈ Finset.range J, 2 * n * R j / a
      ≤ (∫ ω in (blk ξ j)..(blk ξ (j + 1)), f ω) + 4 * n * TB / a := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hxj : 16 * n * k / a ≤ 2 ^ j * ξ := by
      have : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right this hξ0; linarith
    have hI0 : 0 ≤ ∫ ω in (blk ξ j)..(blk ξ (j + 1)), f ω := by
      apply intervalIntegral.integral_nonneg (blk_mono hξ0 (Nat.le_succ j))
      intro ω hω
      exact hf0 ω ⟨le_trans (hsub j hj.le).1 hω.1, le_trans hω.2 (hsub (j + 1) hj).2⟩
    have hT := htail j hj
    rw [show 1 + 2 ^ j * ξ / 2 = blk ξ j by rfl, ← blk_succ] at hT
    exact shell_pay ha hk hn hxj hTB (hR0 j hj) (hRk j hj) hI0 hT
  have h1 := Finset.sum_le_sum hshell
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 : ∫ ω in (blk ξ 0)..(blk ξ J), f ω ≤ ∫ ω in (1:ℝ)..(7 / 6), f ω := by
    apply intervalIntegral.integral_mono_interval hb0 (blk_mono hξ0 (Nat.zero_le J)) hbJ
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall (fun ω hω => hf0 ω ⟨hω.1.le, hω.2⟩))
    · exact hfi
  linarith

/-- **Lemma T with the T₂ integrand.** The block bounds come from `T2_tail_block`: on
  `ω = 1 + t` the linear part is `X(1 + t) ≥ t − ε₁` with `ε₁ ≤ ξ/4`, the J₋ red in every
  window `[t, t + ¼]` of block `j` is at least `R_j`, and `TB` bounds the J₊ blue on `[¾, 1]`. -/
theorem lemmaT_T2 {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {ξ ε₁ n a k TB : ℝ} {J : ℕ} (R : ℕ → ℝ) (ha : 0 < a) (hk : 1 / 4 ≤ k)
    (hn : 0 ≤ n) (hTB0 : 0 ≤ TB) (hξ : 16 * n * k / a ≤ ξ) (hξ0 : 0 ≤ ξ)
    (htop : 2 ^ J * ξ / 2 ≤ 1 / 6) (hε : ε₁ ≤ ξ / 4)
    (hX : ∀ t ∈ Icc (0:ℝ) (1 / 6), t - ε₁ ≤ X (1 + t))
    (hR0 : ∀ j < J, 0 ≤ R j) (hRk : ∀ j < J, R j ≤ k * (2 ^ j * ξ))
    (hRw : ∀ j < J, ∀ t ∈ Icc (2 ^ j * ξ / 2) (2 ^ j * ξ),
      R j ≤ ∑ i ∈ S, (Q (fm i) (t + 1 / 4) - Q (fm i) t))
    (hTB : ∑ i ∈ S, AxaySO.topBlue (fp i) ≤ TB) :
    ∑ j ∈ Finset.range J, 2 * n * R j / a
      ≤ (∫ ω in (1:ℝ)..(7 / 6), AxaySO.T2f S fm fp X ω) + J * (4 * n * TB / a) := by
  apply lemmaT R ha hk hn hTB0 hξ hξ0 htop
  · intro ω hω
    exact le_min (le_max_right _ _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun i _ => RRx_nonneg (hfm i) (hfp i) (by linarith [hω.1]))))
  · exact AxaySO.ii_T2f S fm fp hfm hfp hXm (by norm_num) (by norm_num)
  · exact hR0
  · exact hRk
  · intro j hj
    have hx1 : ξ ≤ 2 ^ j * ξ := by
      have : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right this hξ0; linarith
    have hxJ : 2 ^ j * ξ ≤ 1 / 6 := by
      have : (2:ℝ) ^ (j + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
      have := mul_le_mul_of_nonneg_right this hξ0
      rw [pow_succ] at this; linarith
    have hblk := AxaySO.T2_tail_block S fm fp hfm hfp X (t₁ := 2 ^ j * ξ / 2) (t₂ := 2 ^ j * ξ)
      (τ := 2 ^ j * ξ / 4) (Rg := R j) (TB := TB) (by positivity) (by linarith)
      (fun t ht => by
        have := hX t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [ht.1])
      (hRw j hj) hTB
      (AxaySO.ii_T2f S fm fp hfm hfp hXm (by positivity) (by linarith))
    have e : 2 ^ j * ξ - 2 ^ j * ξ / 2 = 2 ^ j * ξ / 2 := by ring
    rw [e] at hblk
    exact hblk

end AxayCO
