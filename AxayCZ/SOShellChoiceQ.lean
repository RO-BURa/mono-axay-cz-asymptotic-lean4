import AxayCZ.SOShellChoice
import AxayCZ.SOLemmaTCQ
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOShellChoice — choosing the shells of Lemma T when `ε₁ < 1/24`.

  * `shell_choice`: for `0 < ξ ≤ 1/6` there is `J` with `2^J ξ/2 ≤ 1/6 < 2^J ξ`. With
    `ξ = max(16nk/a, 4ε₁)` (which is `≤ 1/6` when `16nk/a ≤ 1/6` and `ε₁ < 1/24`) the dyadic
    shells `[2^j ξ/2, 2^j ξ]`, `j < J`, have tops below `1/3` and reach past `1/12`.
  * `hT_shells`: if the window red `Rsum` is at most the shell reds `Σ_{j<J} R_j`, the T₂ input
    `hT` of the ledger (`lemmaRT_all`) follows from `lemmaTC_T2`, with `T2 = ∫₁^{7/6} T2f`.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

theorem shell_choice {ξ : ℝ} (hξ0 : 0 < ξ) (hξ6 : ξ ≤ 1 / 4) :
    ∃ J : ℕ, 2 ^ J * ξ / 2 ≤ 1 / 4 ∧ 1 / 4 < 2 ^ J * ξ := by
  have hex : ∃ m : ℕ, (1:ℝ) / 2 < 2 ^ m * ξ := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((1 / 2) / ξ) (by norm_num : (1:ℝ) < 2)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hξ0] at hm; linarith
  classical
  set m := Nat.find hex with hmdef
  have hm : (1:ℝ) / 2 < 2 ^ m * ξ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm; simp at hm; linarith
  obtain ⟨J, hJ⟩ : ∃ J, m = J + 1 := ⟨m - 1, by omega⟩
  have hJlt : J < m := by omega
  have hJle : 2 ^ J * ξ ≤ (1:ℝ) / 2 := not_lt.mp (Nat.find_min hex hJlt)
  refine ⟨J, by linarith, ?_⟩
  rw [hJ, pow_succ] at hm
  linarith

theorem hT_shells {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {ξ ε₁ n a k TB Rsum : ℝ} {J : ℕ} (R : ℕ → ℝ) (ha : 0 < a) (hk : 1 / 4 ≤ k)
    (hn : 0 ≤ n) (hTB0 : 0 ≤ TB) (hξ : 16 * n * k / a ≤ ξ) (hξ0 : 0 ≤ ξ)
    (htop : 2 ^ J * ξ / 2 ≤ 1 / 4) (hε : ε₁ ≤ ξ / 4)
    (hX : ∀ t ∈ Icc (0:ℝ) (1 / 4), t - ε₁ ≤ X (1 + t))
    (hR0 : ∀ j < J, 0 ≤ R j) (hRk : ∀ j < J, R j ≤ k * (2 ^ j * ξ))
    (hRw : ∀ j < J, ∀ t ∈ Icc (2 ^ j * ξ / 2) (2 ^ j * ξ),
      ∑ i ∈ Finset.Ico j J, R i ≤ ∑ i ∈ S, (Q (fm i) (t + 1 / 4) - Q (fm i) t))
    (hTB : ∑ i ∈ S, AxaySO.topBlue (fp i) ≤ TB)
    (hRs : Rsum ≤ ∑ j ∈ Finset.range J, R j) :
    2 * n * Rsum / a ≤ (∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω) + 4 * n * TB / a := by
  have h := lemmaTC_T2 S fm fp hfm hfp hXm R ha hk hn hTB0 hξ hξ0 htop hε hX hR0 hRk hRw hTB
  have e : ∑ j ∈ Finset.range J, 2 * n * R j / a = 2 * n * (∑ j ∈ Finset.range J, R j) / a := by
    rw [Finset.mul_sum, Finset.sum_div]
  have hm : 2 * n * Rsum / a ≤ 2 * n * (∑ j ∈ Finset.range J, R j) / a := by
    apply div_le_div_of_nonneg_right _ ha.le
    exact mul_le_mul_of_nonneg_left hRs (by linarith)
  linarith

end AxayCO.QT
