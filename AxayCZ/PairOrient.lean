/-
  AxayCZ.PairOrient — **orientation of a near-optimal pair.**
  If a pair pays at most `Pm ≤ 11/20` in the normalised ledger `Λ² · c · LP` (the share is `≈ 1/2`),
  then its two reduced colours together carry blue at least `1/(48 Λ)` on the tiny window
  `[0, σ]`, `σ = 2B/Λ`. Otherwise both are red there, the tiny red pairs triple the red multiples
  (θ = 1 in `P3_core`) and the pair pays `≥ 3/4 · (1 − γ)²`; the free sums (case II) cost even more.
-/
import AxayCZ.PairAmp2

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μj μk qj qk ν rc : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
theorem pair_orient (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hrc : Col rc) {a Λ c B e t δ γ Pm : ℝ} (ha : 12 ≤ a) (hc2 : 2 ≤ c) (hΛ8 : 8 ≤ Λ) (hB : 0 < B)
    (he : 0 ≤ e) (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (h1 : 8 * (2 * B / Λ) ≤ t) (h2 : 16 * B / a + 4 * e ≤ t) (h3 : t + 2 * B / Λ + e ≤ B / 2)
    (h4 : 3 * (2 * B / Λ) ≤ 4 * (1 / a) * (1 - 1 / a) * δ * Λ) (hσ1 : 2 * B / Λ ≤ 1)
    (hδ0 : 0 ≤ δ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 20) (h5 : 24 * δ ≤ γ) (h6 : 24 * e ≤ γ)
    (h7 : 4 ≤ Λ * γ) (h9 : 2 * B + γ / 3 ≤ Λ) (h10 : 1 + 2 * t ≤ 2 * B + γ / 6)
    (hB34 : B ≤ 3 / 4)
    (hPi : Λ ^ 2 * (c * LP Λ c μj μk ν rc (rd a μj qj) (rd a μk qk)) ≤ Pm) (hPi1 : Pm ≤ 11 / 20) :
    1 / (48 * Λ) ≤ (2 * B / Λ - Q (rd a μj qj) (2 * B / Λ))
      + (2 * B / Λ - Q (rd a μk qk) (2 * B / Λ)) := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hσ0 : 0 ≤ 2 * B / Λ := by positivity
  have ht0 : 0 ≤ t := le_trans (by positivity) h1
  have hts : t ≤ 2 * B - t := by linarith
  have hrj := Col.rd ha1 hμj hqj
  have hrk := Col.rd ha1 hμk hqk
  have hv0 : 0 ≤ (1 - 1 / a) ^ 2 := sq_nonneg _
  have hv56 : 5 / 6 ≤ (1 - 1 / a) ^ 2 := by
    have : 1 / a ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) ha
    have : 0 < 1 / a := by positivity
    nlinarith
  have thr : ∀ {q : ℝ → ℝ}, Col q → ∃ g, t ≤ g ∧ g ≤ 2 * B - t ∧
      Q (fun z => 1 - q z) g - Q (fun z => 1 - q z) t ≤ δ ∧
      (g = 2 * B - t ∨ Q (fun z => 1 - q z) g - Q (fun z => 1 - q z) t = δ) := by
    intro q hq
    by_cases hd : δ ≤ Q (fun z => 1 - q z) (2 * B - t) - Q (fun z => 1 - q z) t
    · obtain ⟨g, hg, hge⟩ := threshold hq.compl hts hδ0 hd
      exact ⟨g, hg.1, hg.2, hge.le, Or.inr hge⟩
    · exact ⟨2 * B - t, hts, le_rfl, (not_le.mp hd).le, Or.inl rfl⟩
  obtain ⟨gh, hg1, hg2, hg3, hg4⟩ := thr hqk
  obtain ⟨fh, hf1, hf2, hf3, hf4⟩ := thr hqj
  have hx0 : 0 ≤ 2 * B - t - gh := by linarith
  have hy0 : 0 ≤ 2 * B - t - fh := by linarith
  have hxs : 2 * B - t - gh ≤ 2 * B - 2 * t := by linarith
  have hys : 2 * B - t - fh ≤ 2 * B - 2 * t := by linarith
  have hmx : 2 * B - t - gh = 0 ∨ ∀ ξ ∈ Icc 0 (2 * B - t - gh),
      δ ≤ Q (fun z => 1 - qk z) (2 * B - t - ξ) - Q (fun z => 1 - qk z) t := by
    rcases hg4 with h | h
    · left; rw [h]; ring
    · right; intro ξ hξ
      have := Q_mono hqk.compl (show gh ≤ 2 * B - t - ξ by linarith [hξ.2])
      linarith
  have hmy : 2 * B - t - fh = 0 ∨ ∀ ξ ∈ Icc 0 (2 * B - t - fh),
      δ ≤ Q (fun z => 1 - qj z) (2 * B - t - ξ) - Q (fun z => 1 - qj z) t := by
    rcases hf4 with h | h
    · left; rw [h]; ring
    · right; intro ξ hξ
      have := Q_mono hqj.compl (show fh ≤ 2 * B - t - ξ by linarith [hξ.2])
      linarith
  have hY0 : ∀ ω ∈ Icc t (2 * B - t), 0 ≤ (fun _ : ℝ => (0:ℝ)) ω
      ∧ (fun _ : ℝ => (0:ℝ)) ω ≤ 2 * (2 * B / Λ)
      ∧ (fun _ : ℝ => (0:ℝ)) ω ≤ 2 * (1 - 1 / a) ^ 2
        * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω := by
    intro ω hω
    have := RRx_nonneg hqj.compl hqk.compl (ht0.trans hω.1)
    exact ⟨le_rfl, by positivity, by positivity⟩
  have hI0 : ∫ ω in t..(2 * B - t), (fun _ : ℝ => (0:ℝ)) ω = 0 := by simp
  set σ := 2 * B / Λ with hσ
  set βj := σ - Q (rd a μj qj) σ
  set βk := σ - Q (rd a μk qk) σ
  have hβj0 : 0 ≤ βj := by have := Q_le hrj hσ0; linarith
  have hβk0 : 0 ≤ βk := by have := Q_le hrk hσ0; linarith
  by_cases hII : 2 * (2 * B - t) - 1 + γ ≤ fh + gh
  · -- case II: the free sums just above 2B cost Λ² γ² / 18 > Pm
    exfalso
    have hφ0 : ∀ ω ∈ Icc 0 σ, 0 * ω - 0 ≤ RRx (rd a μj qj) (rd a μk qk) ω :=
      fun ω hω => by have := RRx_nonneg hrj hrk hω.1; linarith
    have hFr : ∀ ω ∈ Icc (2 * B) (2 * B + γ / 3),
        ω - 2 * B ≤ 2 * RRx (rd a μj qj) (rd a μk qk) ω := by
      intro ω hω
      have ω0 : 0 ≤ ω := by linarith [hω.1]
      have hw := red_window hqj hqk ht0 (fh := fh) (gh := gh) (ω := ω) (by linarith [hω.1])
        (by linarith [hω.1]) (by linarith [hω.2])
      have hp := phi_ge_q ha1 hμj hqj hμk hqk ω0
      have hq : 5 * γ / 12 ≤ RRx qj qk ω := by linarith [hω.2]
      have hq0 : 0 ≤ 5 * γ / 12 := by positivity
      have : 5 / 6 * (5 * γ / 12) ≤ (1 - 1 / a) ^ 2 * RRx qj qk ω :=
        mul_le_mul hv56 hq hq0 hv0
      linarith [hω.2]
    have core := P3_core (ν := ν) hμj hμk hν hqj hqk hrc ha hc2 hΛ8 hB he hS1 hS2 h1 h2 h3 h4
      hσ1 hx0 hxs hy0 hys hmx hmy le_rfl zero_le_one le_rfl hφ0 measurable_const hY0
      (L := γ / 3) (by positivity) h9 (by linarith) hFr
    rw [hI0] at core
    have k1 : 4 * e * (γ / 3) ≤ γ ^ 2 / 18 := by nlinarith
    have k2 : 16 ≤ (Λ * γ) ^ 2 := by nlinarith
    have k3 : 16 / 18 ≤ Λ ^ 2 * ((γ / 3) ^ 2 - 4 * e * (γ / 3)) := by
      have : Λ ^ 2 * (γ ^ 2 / 18) ≤ Λ ^ 2 * ((γ / 3) ^ 2 - 4 * e * (γ / 3)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Λ)
      have e2 : Λ ^ 2 * (γ ^ 2 / 18) = (Λ * γ) ^ 2 / 18 := by ring
      linarith
    have hsq0 : 0 ≤ (1 + 2 * 0) * ((2 * B - t - gh) ^ 2 + (2 * B - t - fh) ^ 2) / 2
        - 2 * Λ * 0 * ((2 * B - t - gh) + (2 * B - t - fh)) + 2 * Λ ^ 2 * 0 := by
      have := sq_nonneg (2 * B - t - gh); have := sq_nonneg (2 * B - t - fh)
      norm_num; positivity
    linarith only [core, hsq0, k3, hPi, hPi1]
  · -- case III: θ = 1 with b = βj + βk
    rw [not_le] at hII
    have hxy : 1 - γ < (2 * B - t - gh) + (2 * B - t - fh) := by linarith
    have hφ1 : ∀ ω ∈ Icc 0 σ, 1 * ω - (βj + βk) ≤ RRx (rd a μj qj) (rd a μk qk) ω := by
      intro ω hω
      have := RRx_ge hrj hrk hω.1
      have := blue_mono hrj hω.2
      have := blue_mono hrk hω.2
      linarith
    have hF0 : ∀ ω ∈ Icc (2 * B) (2 * B + 0), ω - 2 * B ≤ 2 * RRx (rd a μj qj) (rd a μk qk) ω := by
      intro ω hω
      have := RRx_nonneg hrj hrk (show 0 ≤ ω by linarith [hω.1]); linarith [hω.2]
    have core := P3_core (ν := ν) hμj hμk hν hqj hqk hrc ha hc2 hΛ8 hB he hS1 hS2 h1 h2 h3 h4
      hσ1 hx0 hxs hy0 hys hmx hmy zero_le_one le_rfl (add_nonneg hβj0 hβk0) hφ1
      measurable_const hY0 (L := 0) le_rfl (by linarith) hB.le hF0
    rw [hI0] at core
    set X := 2 * B - t - gh
    set Y := 2 * B - t - fh
    have hS0 : 0 < X + Y := by linarith
    have hS3 : X + Y ≤ 3 := by linarith
    have hsq : (1 - γ) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith
    have hq : 3 * (1 - γ) ^ 2 / 4 - 11 / 20 ≥ 1 / 8 := by nlinarith
    -- 3 (X² + Y²)/2 ≥ 3 (X + Y)²/4
    have hXY : 3 * (X + Y) ^ 2 / 4 ≤ (1 + 2 * 1) * (X ^ 2 + Y ^ 2) / 2 := by
      nlinarith [sq_nonneg (X - Y)]
    have hmain : 1 / 8 ≤ 2 * Λ * (βj + βk) * (X + Y) := by nlinarith
    have hb : 1 / 8 ≤ 2 * Λ * (βj + βk) * 3 := by
      have : 2 * Λ * (βj + βk) * (X + Y) ≤ 2 * Λ * (βj + βk) * 3 :=
        mul_le_mul_of_nonneg_left hS3 (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end AxayCO
