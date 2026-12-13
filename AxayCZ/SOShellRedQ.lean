import AxayCZ.SOShellRed
import AxayCZ.SOShellChoiceQ
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOShellRed — the shell reds of Lemma T defined from the J₋ red densities.

  With the cut points `y_j = min(2^j ξ, 1/4)` the red of shell `j` is
    `R_j = Σ_S (Q(fm i)(y_{j+1}) − Q(fm i)(y_j))`,
  the J₋ red mass on `[y_j, y_{j+1}]`. Then
  * `shellR_nonneg`, `shellR_le`: `0 ≤ R_j ≤ k·2^j ξ` (each density is `≤ 1`, `|S| ≤ k`);
  * `shellR_tail`: `Σ_{j ≤ i < J} R_i = Σ_S (Q(fm i)(y_J) − Q(fm i)(y_j))`;
  * `shellR_win`: every window `[t, t + ¼]` with `t ∈ [2^j ξ/2, 2^j ξ]` contains `[y_j, y_J]`
    when `2^J ξ/2 ≤ 1/6`, which is the hypothesis `hRw` of `lemmaTC_T2`;
  * `hT_auto`: with `ξ = max(16nk/a, 4ε₁) > 0`, `16nk/a ≤ 1/6` and `ε₁ < 1/24`, the J₋ red on
    `[ξ, 1/6]` is paid: `2n·Rsum/a ≤ ∫₁^{7/6} T2f + 4n·TB/a` for every
    `Rsum ≤ Σ_S (Q(fm i)(1/6) − Q(fm i)(ξ))`.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

/-- the cut points of the shells -/
def shellY (ξ : ℝ) (j : ℕ) : ℝ := min (2 ^ j * ξ) (1 / 4)

/-- the J₋ red of shell `j` -/
def shellR {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) (ξ : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ S, (Q (fm i) (shellY ξ (j + 1)) - Q (fm i) (shellY ξ j))

lemma shellY_mono {ξ : ℝ} (hξ : 0 ≤ ξ) {j l : ℕ} (hjl : j ≤ l) : shellY ξ j ≤ shellY ξ l := by
  unfold shellY
  apply min_le_min_right
  apply mul_le_mul_of_nonneg_right _ hξ
  exact pow_le_pow_right₀ (by norm_num) hjl

lemma shellY_step {ξ : ℝ} (hξ : 0 ≤ ξ) (j : ℕ) : shellY ξ (j + 1) - shellY ξ j ≤ 2 ^ j * ξ := by
  unfold shellY
  have h2 : (2:ℝ) ^ (j + 1) * ξ = 2 * (2 ^ j * ξ) := by rw [pow_succ]; ring
  have h0 : 0 ≤ 2 ^ j * ξ := by positivity
  rw [h2]
  rcases le_total (2 ^ j * ξ) (1 / 4) with h | h
  · rw [min_eq_left h]
    have := min_le_left (2 * (2 ^ j * ξ)) (1 / 4); linarith
  · rw [min_eq_right h, min_eq_right (by linarith)]; linarith

lemma shellR_nonneg {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) (hfm : ∀ i, Col (fm i))
    {ξ : ℝ} (hξ : 0 ≤ ξ) (j : ℕ) : 0 ≤ shellR S fm ξ j := by
  unfold shellR
  apply Finset.sum_nonneg
  intro i _
  have := Q_mono (hfm i) (shellY_mono hξ (Nat.le_succ j))
  linarith

lemma shellR_le {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) (hfm : ∀ i, Col (fm i))
    {ξ k : ℝ} (hξ : 0 ≤ ξ) (hcard : (S.card : ℝ) ≤ k) (j : ℕ) :
    shellR S fm ξ j ≤ k * (2 ^ j * ξ) := by
  unfold shellR
  have h1 : ∑ i ∈ S, (Q (fm i) (shellY ξ (j + 1)) - Q (fm i) (shellY ξ j))
      ≤ ∑ i ∈ S, (2 ^ j * ξ) := by
    apply Finset.sum_le_sum
    intro i _
    have := Q_lip (hfm i) (shellY_mono hξ (Nat.le_succ j))
    linarith [shellY_step hξ j]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h0 : 0 ≤ 2 ^ j * ξ := by positivity
  nlinarith

lemma shellR_tail {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) (ξ : ℝ) {j J : ℕ} (hjJ : j ≤ J) :
    ∑ l ∈ Finset.Ico j J, shellR S fm ξ l
      = ∑ i ∈ S, (Q (fm i) (shellY ξ J) - Q (fm i) (shellY ξ j)) := by
  induction J, hjJ using Nat.le_induction with
  | base => simp
  | succ J hj ih =>
    rw [Finset.sum_Ico_succ_top hj, ih]
    unfold shellR
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring

lemma shellR_win {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) (hfm : ∀ i, Col (fm i))
    {ξ : ℝ} (hξ : 0 ≤ ξ) {J : ℕ} (htop : 2 ^ J * ξ / 2 ≤ 1 / 4) :
    ∀ j < J, ∀ t ∈ Icc (2 ^ j * ξ / 2) (2 ^ j * ξ),
      ∑ l ∈ Finset.Ico j J, shellR S fm ξ l ≤ ∑ i ∈ S, (Q (fm i) (t + 1 / 4) - Q (fm i) t) := by
  intro j hj t ht
  rw [shellR_tail S fm ξ hj.le]
  apply Finset.sum_le_sum
  intro i _
  have hj1 : (2:ℝ) ^ (j + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
  have hpow : (2:ℝ) ^ j * ξ ≤ 2 ^ J * ξ / 2 := by
    have : (2:ℝ) ^ (j + 1) * ξ ≤ 2 ^ J * ξ := mul_le_mul_of_nonneg_right hj1 hξ
    rw [pow_succ] at this; linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have htj : t ≤ shellY ξ j := by
    unfold shellY; exact le_min ht.2 (by linarith [ht.2])
  have hJq : shellY ξ J ≤ t + 1 / 4 := by
    unfold shellY; have := min_le_right (2 ^ J * ξ) (1 / 4 : ℝ); linarith
  have h1 := Q_mono (hfm i) htj
  have h2 := Q_mono (hfm i) hJq
  linarith

theorem hT_auto {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {ε₁ n a k TB Rsum : ℝ} (ha : 0 < a) (hk : 1 / 4 ≤ k) (hcard : (S.card : ℝ) ≤ k)
    (hn : 0 ≤ n) (hTB0 : 0 ≤ TB) (hb : 16 * n * k / a ≤ 1 / 4) (he : ε₁ < 1 / 24)
    (hpos : 0 < max (16 * n * k / a) (4 * ε₁))
    (hX : ∀ t ∈ Icc (0:ℝ) (1 / 4), t - ε₁ ≤ X (1 + t))
    (hTB : ∑ i ∈ S, AxaySO.topBlue (fp i) ≤ TB)
    (hRs : Rsum ≤ ∑ i ∈ S, (Q (fm i) (1 / 4) - Q (fm i) (max (16 * n * k / a) (4 * ε₁)))) :
    2 * n * Rsum / a ≤ (∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω) + 4 * n * TB / a := by
  set ξ := max (16 * n * k / a) (4 * ε₁) with hξdef
  have hξ6 : ξ ≤ 1 / 4 := max_le hb (by linarith)
  obtain ⟨J, htop, hcov⟩ := shell_choice hpos hξ6
  have hξ0 := hpos.le
  apply hT_shells S fm fp hfm hfp hXm (J := J) (ξ := ξ) (shellR S fm ξ) ha hk hn hTB0
    (le_max_left _ _) hξ0 htop (by have := le_max_right (16 * n * k / a) (4 * ε₁); linarith) hX
    (fun j _ => shellR_nonneg S fm hfm hξ0 j) (fun j _ => shellR_le S fm hfm hξ0 hcard j)
    (shellR_win S fm hfm hξ0 htop) hTB
  have htail := shellR_tail S fm ξ (Nat.zero_le J)
  rw [Finset.range_eq_Ico, htail]
  refine le_trans hRs (Finset.sum_le_sum fun i _ => ?_)
  have hy0 : shellY ξ 0 = ξ := by unfold shellY; simp; linarith
  have hyJ : 1 / 4 ≤ shellY ξ J := by unfold shellY; exact le_min hcov.le (by norm_num)
  rw [hy0]
  have := Q_mono (hfm i) hyJ
  linarith

end AxayCO.QT
