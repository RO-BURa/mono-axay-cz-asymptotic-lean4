import AxayCZ.SOShellLedger
import AxayCZ.SOShellRedQ
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOShellLedger — the ledger with the shells built in.

  `lemmaRT_all` takes the shell inputs (the paid part `G − G̃ ≤ Rsum`, the uncovered part
  `G̃ ≤ ℓ`, and the T₂ input `hT` when `ε₁ < 1/24`). Here they are all produced:
  * the shell red is the J₋ red on `[ξ, 1/6]`, `Rsum = Σ_S (Q(fm j)(1/6) − Q(fm j)(ξ))`,
    `ξ = max(16nk/a, 4ε₁)`, `ε₁ = (2γ − 1)₊ + 2F` (`hT_auto` pays it from `∫₁^{7/6} T2f`);
  * the uncovered red is `G̃ = (G − Rsum)₊`, so `G − G̃ ≤ Rsum` always, and `G̃ ≤ t₀ + ξ`
    whenever the window red is at most `Rsum + t₀ + ξ` (hypothesis `hGb`: the window sees
    the shell red, at most `ξ` below the first shell and at most `t₀` past the last).
  The result is the bound of `lemmaRT_selfg` with `T2 = ∫₁^{7/6} T2f`.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

lemma ii_cut {ν G : ℝ → ℝ} {R D : ℝ} (hD : 0 ≤ D)
    (hν : IntervalIntegrable ν volume 0 D)
    (iG : IntervalIntegrable (fun t => ν t * G t) volume 0 D)
    (h0 : ∀ t ∈ Icc 0 D, 0 ≤ ν t) :
    IntervalIntegrable (fun t => ν t * max (G t - R) 0) volume 0 D := by
  have hf : IntervalIntegrable (fun t => ν t * G t - ν t * R) volume 0 D :=
    iG.sub (hν.mul_const R)
  have hg : IntervalIntegrable (fun t => ((ν t * G t - ν t * R) + |ν t * G t - ν t * R|) / 2)
      volume 0 D := (hf.add hf.abs).div_const 2
  refine (intervalIntegrable_congr_uIoo ?_).mp hg
  intro t ht
  have ht' : t ∈ Icc 0 D := by
    rw [uIoo_of_le hD] at ht; exact ⟨ht.1.le, ht.2.le⟩
  have hn := h0 t ht'
  simp only
  rcases le_total (G t - R) 0 with h | h
  · rw [max_eq_right h]
    have : ν t * G t - ν t * R ≤ 0 := by nlinarith
    rw [abs_of_nonpos this]; ring
  · rw [max_eq_left h]
    have : 0 ≤ ν t * G t - ν t * R := by nlinarith
    rw [abs_of_nonneg this]; ring

theorem lemmaRT_shells {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm fp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hfp : ∀ j, Col (fp j))
    {X : ℝ → ℝ} (hXm : Measurable X)
    {a k t₀ U F g Z TB NA δm HB DEF γ D : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g) (hZ : 0 ≤ Z) (hF0 : 0 ≤ F) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hU : U - 2 * γ ≤ 1 / 2) (hF : F ≤ (U - 2 * γ) / a + g)
    (hX : ∀ t ∈ Icc (0:ℝ) (1 / 4), t - (max (2 * γ - 1) 0 + 2 * F) ≤ X (1 + t))
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * F))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a) (4 * (max (2 * γ - 1) 0 + 2 * F)))
    (hTBS : ∑ j ∈ S, AxaySO.topBlue (fp j) ≤ TB)
    (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω) + γ / 2 * g) + HB / 2 + DEF
        + 32 * (27 * k * (t₀ + 8 * (U - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by nlinarith
  set n := ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t with hndef
  set ε₁ := max (2 * γ - 1) 0 + 2 * F with hε₁
  set ξ := max (16 * n * k / a) (4 * ε₁) with hξ
  set Rsum := ∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) ξ)) with hRsum
  have hn0 : 0 ≤ n := by
    apply Finset.sum_nonneg; intro i hi
    exact intervalIntegral.integral_nonneg hD (fun t ht => h0 i hi t ht)
  have hε0 : 0 ≤ ε₁ := by have := le_max_right (2 * γ - 1) 0; linarith
  have hb0 : 0 ≤ 16 * n * k / a := by positivity
  have hξle : ξ ≤ 16 * n * k / a + 4 * ε₁ := max_le (by linarith) (by linarith)
  have hT20 : 0 ≤ ∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    exact le_min (le_max_right _ _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun j _ => RRx_nonneg (hfm j) (hfp j) hω0)))
  -- the slope term vanishes when there are no window multiples
  rcases eq_or_lt_of_le (le_max_left (16 * n * k / a) (4 * ε₁) |>.trans' hb0 |> fun h => h)
    with hz | hpos
  · -- ξ = 0, so n = 0
    have hnz : n = 0 := by
      have h16 : 16 * n * k / a ≤ 0 := by rw [← hξ] at hz; rw [hz]; exact le_max_left _ _
      have : 16 * n * k / a = 0 := le_antisymm h16 hb0
      rcases (div_eq_zero_iff.mp this) with h | h
      · rcases mul_eq_zero.mp h with h2 | h2
        · linarith
        · linarith
      · linarith
    have hs0 : slopeR a n γ = 0 := by
      unfold slopeR; rw [hnz]
      have : max (2 * 0 / a - max (2 * γ - 1) 0 / 8) 0 = 0 :=
        max_eq_right (by have := le_max_right (2 * γ - 1) 0; simp; linarith)
      rw [this]; norm_num
    have hW : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t) := by
      apply Finset.sum_nonneg; intro i hi
      apply intervalIntegral.integral_nonneg hD; intro t ht
      exact mul_nonneg (h0 i hi t ht) (by linarith [hGs i hi t ht])
    have hHB0 : 0 ≤ HB := le_trans (by positivity) hHB
    have hDEF0 : 0 ≤ DEF := le_trans (by positivity) hDEF
    have p0 : 0 ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a := by positivity
    have p1 : 0 ≤ 32 * (27 * k * (t₀ + 8 * (U - 2 * γ) / a)) ^ 2 / a ^ 2 := by positivity
    have p2 : 0 ≤ 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by positivity
    have p3 : 0 ≤ γ / 2 * g := by positivity
    rw [hs0]; linarith
  · have hb : 16 * n * k / a ≤ 1 / 4 := by
      rw [div_le_iff₀ ha0]
      have : n * k ≤ k ^ 2 / 4 := by nlinarith
      nlinarith
    refine lemmaRT_all s ν G (fun i t => max (G i t - Rsum) 0) (ℓ := t₀ + ξ) (Rsum := Rsum)
      (T2 := ∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω) (TB := TB) (F := F)
      hk ha haJ hcard hD hν iG
      (fun i hi => ii_cut hD (hν i hi) (iG i hi) (h0 i hi)) h0 h1 hGs ?_ ?_ hγ hg0 hZ hn hnk hU
      (by linarith) hF ?_ hT20 hTB hNA hHB hDEF
    · intro i hi t ht
      have := hGb i hi t ht
      exact max_le (by linarith) (by linarith)
    · intro i hi t ht
      have := le_max_left (G i t - Rsum) 0
      linarith
    · intro hs
      have hTB0 : 0 ≤ TB := le_trans (Finset.sum_nonneg (fun j _ => AxaySO.topBlue_nonneg (hfp j))) hTBS
      exact hT_auto S fm fp hfm hfp hXm ha0 (by linarith) hcardS hn0 hTB0 hb hs hpos hX hTBS (by
        have hξq : ξ ≤ 1 / 4 := max_le (by linarith) (by linarith)
        rw [hRsum, min_eq_right hξq])

end AxayCO.QT
