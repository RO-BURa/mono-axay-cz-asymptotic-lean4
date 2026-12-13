import AxayCZ.SOLemmaTC
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOLemmaTC — Lemma T without the shell count (cumulative windows).

  In `SOLemmaT` each shell `j` is paid by the T₂ tail on its own block with the window red
  `R_j` of that shell alone, so the J₊ top blue `TB` is lost once per shell and the leftover is
  `J · 4n·TB/a` (this is where `log² a` entered the constant of `SOLemmaRT`).
  But every window `[t, t + ¼]` with `t ∈ [x_j/2, x_j]` and `x_j ≤ 1/6` contains the whole range
  `[x_j, 1/6]`, so it sees the red of shell `j` *and of all higher shells*. With this cumulative
  red `S_j = Σ_{i ≥ j} R_i` the top blue is lost only once:
  * `shell_cum`: if `x_j ≥ 16nk/a`, `R_j ≤ k x_j` and block `j` pays at least
    `(x_j/2)·min(x_j/4, 2(S_j − TB))`, then `Σ_j 2nR_j/a ≤ Σ_j I_j + 4n·TB/a`.
    (Downward induction: once the remaining red `S_j` is below `2TB` it is paid by the single
    `4n·TB/a`; while `S_j ≥ 2TB`, `2(S_j − TB) ≥ S_j ≥ R_j` and block `j` pays shell `j`.)
  * `lemmaTC`, `lemmaTC_T2`: the integral versions (blocks adjacent inside `[1, 7/6]`).
  * `lemmaRT_nolog`: `lemmaRT_windows` with `J = 1`; the constant `32(16k²/a)²/a²` has no
    `log a`, and the conditions become `a ≥ 6144k³`, `128k³δ_m²/a ≤ DEF`.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

/-- one shell when the cumulative red is at least `2TB` -/
lemma shell_big {x n a k R S TB I : ℝ} (ha : 0 < a) (hk : 1 / 4 ≤ k) (hn : 0 ≤ n)
    (hx : 16 * n * k / a ≤ x) (hR0 : 0 ≤ R) (hRk : R ≤ k * x) (hRS : R ≤ S)
    (hS : 2 * TB ≤ S) (hI : x / 2 * min (x / 4) (2 * (S - TB)) ≤ I) :
    2 * n * R / a ≤ I := by
  set m := 2 * n / a with hm
  have hm0 : 0 ≤ m := by positivity
  have e1 : 2 * n * R / a = m * R := by rw [hm]; ring
  have e3 : 16 * n * k / a = 8 * m * k := by rw [hm]; ring
  rw [e1]
  rw [e3] at hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h2m : 2 * m ≤ x := by nlinarith
  have hRT : R ≤ 2 * (S - TB) := by linarith
  rcases le_or_gt R (x / 4) with h2 | h2
  · have hmin : R ≤ min (x / 4) (2 * (S - TB)) := le_min h2 hRT
    have := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ x / 2)
    have : m * R ≤ x / 2 * R := mul_le_mul_of_nonneg_right (by linarith) hR0
    linarith
  · have hmin : x / 4 ≤ min (x / 4) (2 * (S - TB)) := le_min le_rfl (by linarith)
    have := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ x / 2)
    have h3 : m * R ≤ m * (k * x) := mul_le_mul_of_nonneg_left hRk hm0
    have h4 : m * (k * x) ≤ x / 8 * x := by
      have := mul_le_mul_of_nonneg_right hx hx0; nlinarith
    nlinarith

/-- **Cumulative shells.** -/
theorem shell_cum {J : ℕ} (x R I : ℕ → ℝ) {n a k TB : ℝ} (ha : 0 < a) (hk : 1 / 4 ≤ k)
    (hn : 0 ≤ n) (hTB : 0 ≤ TB)
    (hx : ∀ j < J, 16 * n * k / a ≤ x j) (hR0 : ∀ j < J, 0 ≤ R j)
    (hRk : ∀ j < J, R j ≤ k * x j) (hI0 : ∀ j < J, 0 ≤ I j)
    (hI : ∀ j < J, x j / 2 * min (x j / 4) (2 * ((∑ i ∈ Finset.Ico j J, R i) - TB)) ≤ I j) :
    ∑ j ∈ Finset.range J, 2 * n * R j / a ≤ (∑ j ∈ Finset.range J, I j) + 4 * n * TB / a := by
  have hc0 : 0 ≤ 2 * n / a := by positivity
  -- claim for every tail `Ico m J`
  have key : ∀ d : ℕ, d ≤ J →
      ∑ j ∈ Finset.Ico (J - d) J, 2 * n * R j / a
        ≤ (∑ j ∈ Finset.Ico (J - d) J, I j) + 4 * n * TB / a := by
    intro d
    induction d with
    | zero => intro _; simp; positivity
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      set m := J - (d + 1) with hmdef
      have hm1 : J - d = m + 1 := by omega
      have hmJ : m < J := by omega
      rw [hm1] at ih'
      have split : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Ico m J, g j = g m + ∑ j ∈ Finset.Ico (m + 1) J, g j :=
        fun g => Finset.sum_eq_sum_Ico_succ_bot hmJ g
      have hIsum0 : 0 ≤ ∑ j ∈ Finset.Ico (m + 1) J, I j :=
        Finset.sum_nonneg (fun j hj => hI0 j (Finset.mem_Ico.mp hj).2)
      rcases le_or_gt (∑ i ∈ Finset.Ico m J, R i) (2 * TB) with hsmall | hbig
      · -- the whole remaining red is below 2TB
        have e : ∑ j ∈ Finset.Ico m J, 2 * n * R j / a = 2 * n / a * ∑ j ∈ Finset.Ico m J, R j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hsmall hc0
        have hIall : 0 ≤ ∑ j ∈ Finset.Ico m J, I j :=
          Finset.sum_nonneg (fun j hj => hI0 j (Finset.mem_Ico.mp hj).2)
        have e2 : 2 * n / a * (2 * TB) = 4 * n * TB / a := by ring
        linarith
      · have hRm : R m ≤ ∑ i ∈ Finset.Ico m J, R i := by
          rw [split R]
          have : 0 ≤ ∑ i ∈ Finset.Ico (m + 1) J, R i :=
            Finset.sum_nonneg (fun j hj => hR0 j (Finset.mem_Ico.mp hj).2)
          linarith
        have hpay := shell_big ha hk hn (hx m hmJ) (hR0 m hmJ) (hRk m hmJ) hRm hbig.le (hI m hmJ)
        rw [split (fun j => 2 * n * R j / a), split I]
        linarith
  have := key J le_rfl
  simp only [Nat.sub_self] at this
  rw [Finset.range_eq_Ico]
  exact this

/-- **Lemma T, cumulative.** Shells `[2^j ξ, 2^{j+1} ξ)`, `j < J`, top block end `2^{J−1} ξ ≤ 1/6`;
  block `j` pays `(x_j/2)·min(x_j/4, 2(Σ_{i ≥ j} R_i − TB))`. The total shell loss is at most
  `∫_1^{7/6}` of the T₂ integrand plus a single `4n·TB/a`. -/
theorem lemmaTC {f : ℝ → ℝ} {ξ n a k TB : ℝ} {J : ℕ} (R : ℕ → ℝ) (ha : 0 < a) (hk : 1 / 4 ≤ k)
    (hn : 0 ≤ n) (hTB : 0 ≤ TB) (hξ : 16 * n * k / a ≤ ξ) (hξ0 : 0 ≤ ξ) (htop : 2 ^ J * ξ / 2 ≤ 1 / 4)
    (hf0 : ∀ ω ∈ Icc (1:ℝ) (5 / 4), 0 ≤ f ω) (hfi : IntervalIntegrable f volume 1 (5 / 4))
    (hR0 : ∀ j < J, 0 ≤ R j) (hRk : ∀ j < J, R j ≤ k * (2 ^ j * ξ))
    (htail : ∀ j < J, (2 ^ j * ξ) / 2 * min ((2 ^ j * ξ) / 4)
        (2 * ((∑ i ∈ Finset.Ico j J, R i) - TB))
      ≤ ∫ ω in (1 + 2 ^ j * ξ / 2)..(1 + 2 ^ j * ξ), f ω) :
    ∑ j ∈ Finset.range J, 2 * n * R j / a
      ≤ (∫ ω in (1:ℝ)..(5 / 4), f ω) + 4 * n * TB / a := by
  have hb0 : (1:ℝ) ≤ blk ξ 0 := by unfold blk; simp; linarith
  have hbJ : blk ξ J ≤ 5 / 4 := by unfold blk; linarith
  have hsub : ∀ j ≤ J, blk ξ j ∈ Icc (1:ℝ) (5 / 4) := fun j hj =>
    ⟨le_trans hb0 (blk_mono hξ0 (Nat.zero_le j)), le_trans (blk_mono hξ0 hj) hbJ⟩
  have hint : ∀ j < J, IntervalIntegrable f volume (blk ξ j) (blk ξ (j + 1)) := by
    intro j hj
    apply hfi.mono_set
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 5 / 4),
      uIcc_of_le (blk_mono hξ0 (Nat.le_succ j))]
    exact Icc_subset_Icc (hsub j hj.le).1 (hsub (j + 1) hj).2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hI0 : ∀ j < J, 0 ≤ ∫ ω in (blk ξ j)..(blk ξ (j + 1)), f ω := by
    intro j hj
    apply intervalIntegral.integral_nonneg (blk_mono hξ0 (Nat.le_succ j))
    intro ω hω
    exact hf0 ω ⟨le_trans (hsub j hj.le).1 hω.1, le_trans hω.2 (hsub (j + 1) hj).2⟩
  have hx : ∀ j < J, 16 * n * k / a ≤ 2 ^ j * ξ := by
    intro j _
    have : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have := mul_le_mul_of_nonneg_right this hξ0; linarith
  have h1 := shell_cum (fun j => 2 ^ j * ξ) R (fun j => ∫ ω in (blk ξ j)..(blk ξ (j + 1)), f ω)
    ha hk hn hTB hx hR0 hRk hI0 (by
      intro j hj
      have hT := htail j hj
      rw [show 1 + 2 ^ j * ξ / 2 = blk ξ j by rfl, ← blk_succ] at hT
      exact hT)
  rw [hsum] at h1
  have h2 : ∫ ω in (blk ξ 0)..(blk ξ J), f ω ≤ ∫ ω in (1:ℝ)..(5 / 4), f ω := by
    apply intervalIntegral.integral_mono_interval hb0 (blk_mono hξ0 (Nat.zero_le J)) hbJ
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall (fun ω hω => hf0 ω ⟨hω.1.le, hω.2⟩))
    · exact hfi
  linarith

/-- **Lemma T, cumulative, with the T₂ integrand.** As `lemmaT_T2`, but every window
  `[t, t + ¼]` of block `j` is only asked to hold the red of shells `i ≥ j` together. -/
theorem lemmaTC_T2 {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {ξ ε₁ n a k TB : ℝ} {J : ℕ} (R : ℕ → ℝ) (ha : 0 < a) (hk : 1 / 4 ≤ k)
    (hn : 0 ≤ n) (hTB0 : 0 ≤ TB) (hξ : 16 * n * k / a ≤ ξ) (hξ0 : 0 ≤ ξ)
    (htop : 2 ^ J * ξ / 2 ≤ 1 / 4) (hε : ε₁ ≤ ξ / 4)
    (hX : ∀ t ∈ Icc (0:ℝ) (1 / 4), t - ε₁ ≤ X (1 + t))
    (hR0 : ∀ j < J, 0 ≤ R j) (hRk : ∀ j < J, R j ≤ k * (2 ^ j * ξ))
    (hRw : ∀ j < J, ∀ t ∈ Icc (2 ^ j * ξ / 2) (2 ^ j * ξ),
      ∑ i ∈ Finset.Ico j J, R i ≤ ∑ i ∈ S, (Q (fm i) (t + 1 / 4) - Q (fm i) t))
    (hTB : ∑ i ∈ S, AxaySO.topBlue (fp i) ≤ TB) :
    ∑ j ∈ Finset.range J, 2 * n * R j / a
      ≤ (∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω) + 4 * n * TB / a := by
  apply lemmaTC R ha hk hn hTB0 hξ hξ0 htop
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
    have hxJ : 2 ^ j * ξ ≤ 1 / 4 := by
      have : (2:ℝ) ^ (j + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
      have := mul_le_mul_of_nonneg_right this hξ0
      rw [pow_succ] at this; linarith
    have hblk := AxaySO.T2_tail_block S fm fp hfm hfp X (t₁ := 2 ^ j * ξ / 2) (t₂ := 2 ^ j * ξ)
      (τ := 2 ^ j * ξ / 4) (Rg := ∑ i ∈ Finset.Ico j J, R i) (TB := TB) (by positivity)
      (by linarith)
      (fun t ht => by
        have := hX t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [ht.1])
      (hRw j hj) hTB
      (AxaySO.ii_T2f S fm fp hfm hfp hXm (by positivity) (by linarith))
    have e : 2 ^ j * ξ - 2 ^ j * ξ / 2 = 2 ^ j * ξ / 2 := by ring
    rw [e] at hblk
    exact hblk

/-- **Lemma R + T without `log a`.** `lemmaRT_windows` with the cumulative shell count
  (`lemmaTC_T2` gives `hT` with a single `4n·TB/a`, i.e. `J = 1`). -/
theorem lemmaRT_nolog {ι : Type*} (s : Finset ι) (ν G Gt : ι → ℝ → ℝ)
    {a k ℓ A β δ Z E TE Rsum T2 TB NA δm HB DEF γ b κ D : ℝ}
    (hk : 1 ≤ k) (ha : 8192 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (iGt : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * Gt i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hGtℓ : ∀ i ∈ s, ∀ t ∈ Icc 0 D, Gt i t ≤ ℓ)
    (hGG : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t - Gt i t ≤ Rsum)
    (hκ0 : 0 ≤ κ) (hδ : δ = b - 1 / 2) (hγb : b - κ ≤ γ) (hβ : 4096 * k * β ≤ 1)
    (hE0 : 0 ≤ E) (hℓ : ℓ ≤ A + β * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) + 8 * max δ 0 + 2 * Z + 8 * E)
    (hTE : 16 * E * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) / a ≤ TE)
    (hT : 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * Rsum / a
      ≤ T2 + 4 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * TB / a)
    (hT2 : 0 ≤ T2) (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a + (T2 + TE) + HB / 2 + DEF
        + 32 * (27 * k * A) ^ 2 / a ^ 2 + 8 * (1024 * k * κ / a) ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have h := lemmaRT_windows s ν G Gt (J := 1) hk ha (by simpa using haJ) hcard hD hν iG iGt h0 h1
    hGs hGtℓ hGG hκ0 hδ hγb hβ hE0 hℓ hTE (by simpa using hT) hT2 (by norm_num) hTB hNA hHB
    (by simpa using hDEF)
  simpa using h

end AxayCO.QT
