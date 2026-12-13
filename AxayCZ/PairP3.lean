/-
  AxayCZ.PairP3 — **the pair lemma P3**: if the class `c` has the red–blue structure at a
  threshold `B` (any `B ≥ ½ − η`), every residue pair `{j, c − j}` pays at least `U(1 − 2γ)²/2`.
  Three cases on the red thresholds of the two classes; the free sums just above `2B`
  (case II), the multiples (case III), or a blue pair of non-multiples (case III, blue tiny sums).
-/
import AxayCZ.PairCore

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μj μk qj qk : ℝ → ℝ}

/-- non-multiples alone: `φ ≥ (1 − 1/a)² RRx q_j q_k` -/
lemma phi_ge_q {a : ℝ} (ha : 1 ≤ a) (hμj : Col μj) (hqj : Col qj) (hμk : Col μk) (hqk : Col qk)
    {ω : ℝ} (hω : 0 ≤ ω) :
    (1 - 1 / a) ^ 2 * RRx qj qk ω ≤ RRx (rd a μj qj) (rd a μk qk) ω := by
  have w0 := one_sub_inv_nonneg ha
  have w1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                linarith
  have h := RRx_mono (Col.smul' hqj w0 w1) (Col.rd ha hμj hqj) (Col.smul' hqk w0 w1) (Col.rd ha hμk hqk)
    (fun x => by simp only [rd]; have := hμj.nonneg x; have : 0 ≤ μj x / a := by positivity
                 linarith)
    (fun x => by simp only [rd]; have := hμk.nonneg x; have : 0 ≤ μk x / a := by positivity
                 linarith) hω
  rw [RRx_smul] at h
  calc (1 - 1 / a) ^ 2 * RRx qj qk ω = (1 - 1 / a) * (1 - 1 / a) * RRx qj qk ω := by ring
    _ ≤ _ := h

/-- **red pair on a window**: first parts red on `[t, fh]`, second parts red on `[t, gh]` -/
lemma red_window (hqj : Col qj) (hqk : Col qk) {t fh gh ω : ℝ} (ht : 0 ≤ t)
    (h1 : t ≤ ω - gh) (h2 : t ≤ ω - fh) (h3 : ω ≤ fh + gh) :
    (fh + gh - ω) - (Q (fun z => 1 - qj z) fh - Q (fun z => 1 - qj z) t)
      - (Q (fun z => 1 - qk z) gh - Q (fun z => 1 - qk z) t) ≤ RRx qj qk ω := by
  have hw := RRx_window hqj hqk (ω := ω) (α := ω - gh) (β := fh) (by linarith) (by linarith)
    (by linarith)
  have e1 : ω - (ω - gh) = gh := by ring
  rw [e1] at hw
  have b1 := blue_mono hqj h1
  have b2 := blue_mono hqk h2
  rw [Q_compl qj hqj, Q_compl qj hqj, Q_compl qk hqk, Q_compl qk hqk]
  linarith

/-- the blue-pair density of case III(b) and its facts -/
lemma blue_pair_piece {q1 q2 : ℝ → ℝ} (hq1 : Col q1) (hq2 : Col q2) {t p σ s v : ℝ} (ht0 : 0 ≤ t)
    (htp : t ≤ p) (hσ0 : 0 ≤ σ) (hps : p + σ ≤ s) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Measurable (fun ω => 2 * v * RRx (winF t p (fun z => 1 - q1 z)) (cutF σ (fun z => 1 - q2 z)) ω)
    ∧ (∀ ω, 0 ≤ ω → 0 ≤ 2 * v * RRx (winF t p (fun z => 1 - q1 z)) (cutF σ (fun z => 1 - q2 z)) ω
        ∧ 2 * v * RRx (winF t p (fun z => 1 - q1 z)) (cutF σ (fun z => 1 - q2 z)) ω ≤ 2 * σ
        ∧ 2 * v * RRx (winF t p (fun z => 1 - q1 z)) (cutF σ (fun z => 1 - q2 z)) ω
          ≤ 2 * v * RRx (fun z => 1 - q1 z) (fun z => 1 - q2 z) ω)
    ∧ 2 * v * ((Q (fun z => 1 - q1 z) p - Q (fun z => 1 - q1 z) t) * Q (fun z => 1 - q2 z) σ)
      ≤ ∫ ω in t..s, 2 * v * RRx (winF t p (fun z => 1 - q1 z)) (cutF σ (fun z => 1 - q2 z)) ω := by
  have hw := hq1.compl.winF t p
  have hc := hq2.compl.cutF σ
  refine ⟨measurable_const.mul (measurable_RRx hw hc), fun ω hω => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact mul_nonneg (by positivity) (RRx_nonneg hw hc hω)
  · have h1 : RRx (winF t p (fun z => 1 - q1 z)) (cutF σ (fun z => 1 - q2 z)) ω ≤ σ := by
      rw [RRx_comm]
      exact (RRx_le_Q hc hw hω).trans (Q_cutF_le_σ hq2.compl hσ0 hω)
    have h0 := RRx_nonneg hw hc hω
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact RRx_mono hw hq1.compl hc hq2.compl (fun z => winF_le hq1.compl t p z)
      (fun z => cutF_le hq2.compl σ z) hω
  · rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact int_win_cut hq1.compl hq2.compl ht0 htp hσ0 hps

variable {ν rc : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **the pair lemma P3** -/
theorem pair_P3 (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hrc : Col rc) {a Λ c B e t δ γ : ℝ} (ha : 12 ≤ a) (hc2 : 2 ≤ c) (hΛ8 : 8 ≤ Λ) (hB : 0 < B)
    (he : 0 ≤ e) (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (h1 : 8 * (2 * B / Λ) ≤ t) (h2 : 16 * B / a + 4 * e ≤ t) (h3 : t + 2 * B / Λ + e ≤ B / 2)
    (h4 : 3 * (2 * B / Λ) ≤ 4 * (1 / a) * (1 - 1 / a) * δ * Λ) (hσ1 : 2 * B / Λ ≤ 1)
    (hδ0 : 0 ≤ δ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 4) (h5 : 24 * δ ≤ γ) (h6 : 24 * e ≤ γ)
    (h7 : 3 ≤ Λ * γ) (h8 : γ ≤ 3 * B) (h9 : 2 * B + γ / 3 ≤ Λ) (h10 : 1 + 2 * t ≤ 2 * B + γ / 6)
    (h11 : 256 * B ≤ a) (h12 : 16 ≤ Λ * (1 - 1 / a) ^ 2 * δ) (h13 : 2 * B / Λ ≤ γ) :
    (1 - 2 * γ) ^ 2 / 2 ≤ Λ ^ 2 * (c * LP Λ c μj μk ν rc (rd a μj qj) (rd a μk qk)) := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hσ0 : 0 ≤ 2 * B / Λ := by positivity
  have ht0 : 0 ≤ t := le_trans (by positivity) h1
  have hts : t ≤ 2 * B - t := by linarith
  have hrj := Col.rd ha1 hμj hqj
  have hrk := Col.rd ha1 hμk hqk
  have hw0 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hwa : 1 / a ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) ha
  have hv0 : 0 ≤ (1 - 1 / a) ^ 2 := sq_nonneg _
  have hv1 : (1 - 1 / a) ^ 2 ≤ 1 := by
    have : 0 < 1 / a := by positivity
    nlinarith
  have hv56 : 5 / 6 ≤ (1 - 1 / a) ^ 2 := by nlinarith
  -- thresholds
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
  -- trivial choices
  have hφ0 : ∀ ω ∈ Icc 0 (2 * B / Λ), 0 * ω - 0 ≤ RRx (rd a μj qj) (rd a μk qk) ω :=
    fun ω hω => by have := RRx_nonneg hrj hrk hω.1; linarith
  have hY0 : ∀ ω ∈ Icc t (2 * B - t), 0 ≤ (fun _ : ℝ => (0:ℝ)) ω
      ∧ (fun _ : ℝ => (0:ℝ)) ω ≤ 2 * (2 * B / Λ)
      ∧ (fun _ : ℝ => (0:ℝ)) ω ≤ 2 * (1 - 1 / a) ^ 2
        * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω := by
    intro ω hω
    have := RRx_nonneg hqj.compl hqk.compl (ht0.trans hω.1)
    exact ⟨le_rfl, by positivity, by positivity⟩
  have hF0 : ∀ ω ∈ Icc (2 * B) (2 * B + 0), ω - 2 * B ≤ 2 * RRx (rd a μj qj) (rd a μk qk) ω := by
    intro ω hω
    have := RRx_nonneg hrj hrk (show 0 ≤ ω by linarith [hω.1]); linarith [hω.2]
  have hI0 : ∫ ω in t..(2 * B - t), (fun _ : ℝ => (0:ℝ)) ω = 0 := by simp
  have hγ2 : 0 ≤ 1 - 2 * γ := by linarith
  have hsq : (1 - 2 * γ) ^ 2 ≤ 1 := by nlinarith
  by_cases hII : 2 * (2 * B - t) - 1 + γ ≤ fh + gh
  · -- case II: the free sums just above 2B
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
    have k2 : 9 ≤ (Λ * γ) ^ 2 := by nlinarith
    have k3 : 1 / 2 ≤ Λ ^ 2 * ((γ / 3) ^ 2 - 4 * e * (γ / 3)) := by
      have : Λ ^ 2 * (γ ^ 2 / 18) ≤ Λ ^ 2 * ((γ / 3) ^ 2 - 4 * e * (γ / 3)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Λ)
      nlinarith
    nlinarith [sq_nonneg (2 * B - t - gh), sq_nonneg (2 * B - t - fh)]
  · -- case III
    have hxy : 1 - γ < (2 * B - t - gh) + (2 * B - t - fh) := by linarith
    by_cases hmax : 1 - 2 * γ ≤ 2 * B - t - gh ∨ 1 - 2 * γ ≤ 2 * B - t - fh
    · have core := P3_core (ν := ν) hμj hμk hν hqj hqk hrc ha hc2 hΛ8 hB he hS1 hS2 h1 h2 h3 h4
        hσ1 hx0 hxs hy0 hys hmx hmy le_rfl zero_le_one le_rfl hφ0 measurable_const hY0
        (L := 0) le_rfl (by linarith) hB.le hF0
      rw [hI0] at core
      rcases hmax with h | h
      · nlinarith [sq_nonneg (2 * B - t - fh)]
      · nlinarith [sq_nonneg (2 * B - t - gh)]
    · push_neg at hmax
      have hxg : γ < 2 * B - t - gh := by linarith [hmax.2]
      have hyg : γ < 2 * B - t - fh := by linarith [hmax.1]
      have hGk : Q (fun z => 1 - qk z) gh - Q (fun z => 1 - qk z) t = δ := by
        rcases hg4 with h | h
        · exfalso; rw [h] at hxg; linarith
        · exact h
      have hGj : Q (fun z => 1 - qj z) fh - Q (fun z => 1 - qj z) t = δ := by
        rcases hf4 with h | h
        · exfalso; rw [h] at hyg; linarith
        · exact h
      set σ := 2 * B / Λ with hσ
      set βj := σ - Q (rd a μj qj) σ
      set βk := σ - Q (rd a μk qk) σ
      have hβj0 : 0 ≤ βj := by have := Q_le hrj hσ0; linarith
      have hβk0 : 0 ≤ βk := by have := Q_le hrk hσ0; linarith
      by_cases hIIIa : βj + βk ≤ 1 / (32 * Λ)
      · -- case III(a): the tiny red pairs double the red multiples
        have hφ1 : ∀ ω ∈ Icc 0 σ, 1 * ω - (βj + βk) ≤ RRx (rd a μj qj) (rd a μk qk) ω := by
          intro ω hω
          have := RRx_ge hrj hrk hω.1
          have := blue_mono hrj hω.2
          have := blue_mono hrk hω.2
          linarith
        have core := P3_core (ν := ν) hμj hμk hν hqj hqk hrc ha hc2 hΛ8 hB he hS1 hS2 h1 h2 h3 h4
          hσ1 hx0 hxs hy0 hys hmx hmy zero_le_one le_rfl (add_nonneg hβj0 hβk0) hφ1
          measurable_const hY0 (L := 0) le_rfl (by linarith) hB.le hF0
        rw [hI0] at core
        have hb : 2 * Λ * (βj + βk) ≤ 1 / 16 := by
          have := mul_le_mul_of_nonneg_left hIIIa (by linarith : (0:ℝ) ≤ 2 * Λ)
          have e : 2 * Λ * (1 / (32 * Λ)) = 1 / 16 := by field_simp; ring
          linarith
        set X := 2 * B - t - gh
        set Y := 2 * B - t - fh
        have hb2 : 2 * Λ * (βj + βk) * (X + Y) ≤ (X + Y) / 16 := by
          have := mul_le_mul_of_nonneg_right hb (by linarith : (0:ℝ) ≤ X + Y)
          linarith
        have hS : (1 - 2 * γ) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (X - Y)]
      · -- case III(b): a blue pair of non-multiples in the middle
        push_neg at hIIIa
        have hσa : σ / a ≤ 1 / (128 * Λ) := by
          rw [hσ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h64 : 1 / (32 * Λ) = 2 * (1 / (64 * Λ)) := by field_simp; ring
        have hcase : 1 / (64 * Λ) ≤ βk ∨ 1 / (64 * Λ) ≤ βj := by
          by_contra hc; push_neg at hc; linarith [hc.1, hc.2]
        have hfin : ∀ {Yf : ℝ → ℝ} {D : ℝ}, Measurable Yf →
            (∀ ω ∈ Icc t (2 * B - t), 0 ≤ Yf ω ∧ Yf ω ≤ 2 * (2 * B / Λ)
              ∧ Yf ω ≤ 2 * (1 - 1 / a) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) →
            1 / (128 * Λ) ≤ D →
            2 * (1 - 1 / a) ^ 2 * (δ * D) ≤ ∫ ω in t..(2 * B - t), Yf ω →
            (1 - 2 * γ) ^ 2 / 2 ≤ Λ ^ 2 * (c * LP Λ c μj μk ν rc (rd a μj qj) (rd a μk qk)) := by
          intro Yf D hYm hY hD hI
          have core := P3_core (ν := ν) hμj hμk hν hqj hqk hrc ha hc2 hΛ8 hB he hS1 hS2 h1 h2 h3
            h4 hσ1 hx0 hxs hy0 hys hmx hmy le_rfl zero_le_one le_rfl hφ0 hYm hY (L := 0) le_rfl
            (by linarith) hB.le hF0
          have hΛD : 1 / 128 ≤ Λ * D := by
            have := mul_le_mul_of_nonneg_left hD hΛ0.le
            have e : Λ * (1 / (128 * Λ)) = 1 / 128 := by field_simp
            linarith
          have k1 : 1 / 2 ≤ 2 * Λ ^ 2 * (2 * (1 - 1 / a) ^ 2 * (δ * D)) := by
            have e : 2 * Λ ^ 2 * (2 * (1 - 1 / a) ^ 2 * (δ * D))
                = 4 * (Λ * (1 - 1 / a) ^ 2 * δ) * (Λ * D) := by ring
            rw [e]
            have := mul_le_mul h12 hΛD (by norm_num) (by positivity)
            linarith
          have k2 := mul_le_mul_of_nonneg_left hI (by positivity : (0:ℝ) ≤ 2 * Λ ^ 2)
          nlinarith [sq_nonneg (2 * B - t - gh), sq_nonneg (2 * B - t - fh)]
        rcases hcase with hk | hj
        · -- tiny blue of class k, window of class j
          have hD : 1 / (128 * Λ) ≤ Q (fun z => 1 - qk z) σ := by
            rw [Q_compl qk hqk]
            have := blue_rd_le ha1 hμk hqk hσ0
            have e : 1 / (64 * Λ) - 1 / (128 * Λ) = 1 / (128 * Λ) := by field_simp; ring
            linarith
          obtain ⟨hm, hb, hI⟩ := blue_pair_piece hqj hqk ht0 hf1 hσ0 (s := 2 * B - t)
            (by linarith) hv0 hv1
          rw [hGj] at hI
          exact hfin hm (fun ω hω => hb ω (ht0.trans hω.1)) hD hI
        · -- tiny blue of class j, window of class k
          have hD : 1 / (128 * Λ) ≤ Q (fun z => 1 - qj z) σ := by
            rw [Q_compl qj hqj]
            have := blue_rd_le ha1 hμj hqj hσ0
            have e : 1 / (64 * Λ) - 1 / (128 * Λ) = 1 / (128 * Λ) := by field_simp; ring
            linarith
          obtain ⟨hm, hb, hI⟩ := blue_pair_piece hqk hqj ht0 hg1 hσ0 (s := 2 * B - t)
            (by linarith) hv0 hv1
          rw [hGk] at hI
          refine hfin hm (fun ω hω => ?_) hD hI
          obtain ⟨b1, b2, b3⟩ := hb ω (ht0.trans hω.1)
          refine ⟨b1, b2, ?_⟩
          rw [RRx_comm (fun z => 1 - qj z)]; exact b3

end AxayCO
