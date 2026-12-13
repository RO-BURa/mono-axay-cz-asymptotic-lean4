/-
  AxayCZ.PairP3E — **the pair lemma for even `c`**: if both self-paired classes `c` and `c/2`
  have the red–blue structure at a common threshold `B`, every residue pair `{j, c − j}` pays at
  least `U(1 − 2γ)²` — twice the odd bound. Case II (free sums above `2B`), case III with a
  dominant class (multiples alone), and case III with two balanced classes, where the tiny red
  pairs and a blue pair of non-multiples are used together.
-/
import AxayCZ.PairCoreE

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μj μk qj qk ν r0 r1 : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **the even pair lemma** -/
theorem pair_P3e (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hr0 : Col r0) (hr1 : Col r1) {a Λ c B e t δ γ : ℝ} (ha : 12 ≤ a) (hc2 : 2 ≤ c)
    (hΛ8 : 8 ≤ Λ) (hB : 0 < B) (he : 0 ≤ e)
    (hS1 : B - Q r0 B ≤ e) (hS2 : Q r0 (2 * B) - Q r0 B ≤ e)
    (hS1' : B - Q r1 B ≤ e) (hS2' : Q r1 (2 * B) - Q r1 B ≤ e)
    (h1 : 8 * (2 * B / Λ) ≤ t) (h2 : 16 * B / a + 4 * e ≤ t) (h3 : t + 2 * B / Λ + e ≤ B / 2)
    (h4 : 3 * (2 * B / Λ) ≤ 2 * (1 / a) * (1 - 1 / a) * δ * Λ) (hσ1 : 2 * B / Λ ≤ 1)
    (hδ0 : 0 ≤ δ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 4) (h5 : 24 * δ ≤ γ) (h6 : 24 * e ≤ γ)
    (h7 : 3 ≤ Λ * γ) (h8 : γ ≤ 3 * B) (h9 : 2 * B + γ / 3 ≤ Λ) (h10 : 1 + 2 * t ≤ 2 * B + γ / 6)
    (h13 : 2 * B / Λ ≤ γ) (h14 : 8 * Λ * δ * B ≤ γ * a)
    (h15 : 4 * B ≤ Λ * (1 - 1 / a) ^ 2 * δ) :
    (1 - 2 * γ) ^ 2 ≤ Λ ^ 2 * (c * LPe Λ c μj μk ν r0 r1 (rd a μj qj) (rd a μk qk)) := by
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
  have hF0 : ∀ ω ∈ Icc (2 * B) (2 * B + 0), ω - 2 * B ≤ RRx (rd a μj qj) (rd a μk qk) ω := by
    intro ω hω
    have := RRx_nonneg hrj hrk (show 0 ≤ ω by linarith [hω.1]); linarith [hω.2]
  have hI0 : ∫ ω in t..(2 * B - t), (fun _ : ℝ => (0:ℝ)) ω = 0 := by simp
  have hL00 : (0:ℝ) ^ 2 - 4 * e * 0 = 0 := by ring
  have hγ2 : 0 ≤ 1 - 2 * γ := by linarith
  have hsq : (1 - 2 * γ) ^ 2 ≤ 1 := by nlinarith
  by_cases hII : 2 * (2 * B - t) - 1 + γ ≤ fh + gh
  · -- case II: the free sums just above 2B
    have hFr : ∀ ω ∈ Icc (2 * B) (2 * B + γ / 3),
        ω - 2 * B ≤ RRx (rd a μj qj) (rd a μk qk) ω := by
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
    have core := P3e_core (ν := ν) hμj hμk hν hqj hqk hr0 hr1 ha hc2 hΛ8 hB he hS1 hS2 hS1' hS2'
      h1 h2 h3 h4 hσ1 hx0 hxs hy0 hys hmx hmy le_rfl zero_le_one le_rfl hφ0 measurable_const hY0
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
    · have core := P3e_core (ν := ν) hμj hμk hν hqj hqk hr0 hr1 ha hc2 hΛ8 hB he hS1 hS2 hS1'
        hS2' h1 h2 h3 h4 hσ1 hx0 hxs hy0 hys hmx hmy le_rfl zero_le_one le_rfl hφ0
        measurable_const hY0 (L := 0) le_rfl (by linarith) hB.le hF0
      rw [hI0, hL00] at core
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
      -- the tiny red pairs double the red multiples
      have hφ1 : ∀ ω ∈ Icc 0 σ, 1 * ω - (βj + βk) ≤ RRx (rd a μj qj) (rd a μk qk) ω := by
        intro ω hω
        have := RRx_ge hrj hrk hω.1
        have := blue_mono hrj hω.2
        have := blue_mono hrk hω.2
        linarith
      set X := 2 * B - t - gh with hX
      set Y := 2 * B - t - fh with hY
      set v := (1 - 1 / a) ^ 2 with hv
      -- the combined estimate, once a blue pair of non-multiples is found
      have hfin : ∀ {Yf : ℝ → ℝ} {D : ℝ}, Measurable Yf →
          (∀ ω ∈ Icc t (2 * B - t), 0 ≤ Yf ω ∧ Yf ω ≤ 2 * (2 * B / Λ)
            ∧ Yf ω ≤ 2 * v * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) →
          (βj + βk) / 2 - σ / a ≤ D →
          2 * v * (δ * D) ≤ ∫ ω in t..(2 * B - t), Yf ω →
          (1 - 2 * γ) ^ 2 ≤ Λ ^ 2 * (c * LPe Λ c μj μk ν r0 r1 (rd a μj qj) (rd a μk qk)) := by
        intro Yf D hYm hYb hD hI
        have core := P3e_core (ν := ν) hμj hμk hν hqj hqk hr0 hr1 ha hc2 hΛ8 hB he hS1 hS2 hS1'
          hS2' h1 h2 h3 h4 hσ1 hx0 hxs hy0 hys hmx hmy zero_le_one le_rfl (add_nonneg hβj0 hβk0)
          hφ1 hYm hYb (L := 0) le_rfl (by linarith) hB.le hF0
        rw [hL00] at core
        have hc4 : 0 ≤ 4 * Λ ^ 2 * v * δ := by positivity
        have k1 : 4 * Λ ^ 2 * v * δ * ((βj + βk) / 2 - σ / a) ≤ 4 * Λ ^ 2 * v * δ * D :=
          mul_le_mul_of_nonneg_left hD hc4
        have k2 : 2 * Λ ^ 2 * (2 * v * (δ * D)) ≤ 2 * Λ ^ 2 * ∫ ω in t..(2 * B - t), Yf ω :=
          mul_le_mul_of_nonneg_left hI (by positivity)
        have hS : X + Y ≤ Λ * v * δ := by linarith
        have k3 : 2 * Λ * (βj + βk) * (X + Y) ≤ 2 * Λ * (βj + βk) * (Λ * v * δ) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
        have k4 : 4 * Λ ^ 2 * v * δ * (σ / a) ≤ γ := by
          have e1 : 4 * Λ ^ 2 * v * δ * (σ / a) = 8 * Λ * δ * B * v / a := by
            rw [hσ]; field_simp; ring
          rw [e1, div_le_iff₀ ha0]
          have : 8 * Λ * δ * B * v ≤ 8 * Λ * δ * B * 1 :=
            mul_le_mul_of_nonneg_left hv1 (by positivity)
          linarith
        have k5 : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith [sq_nonneg (X - Y)]
        have k6 : (1 - γ) ^ 2 ≤ (X + Y) ^ 2 := by
          have : 0 ≤ 1 - γ := by linarith
          nlinarith
        have k7 : (1 - 2 * γ) ^ 2 ≤ (1 - γ) ^ 2 - γ := by nlinarith
        nlinarith
      rcases le_total βj βk with hjk | hjk
      · -- tiny blue of class k, window of class j
        have hD : (βj + βk) / 2 - σ / a ≤ Q (fun z => 1 - qk z) σ := by
          rw [Q_compl qk hqk]
          have := blue_rd_le ha1 hμk hqk hσ0
          linarith
        obtain ⟨hm, hb, hI⟩ := blue_pair_piece hqj hqk ht0 hf1 hσ0 (s := 2 * B - t)
          (by linarith) hv0 hv1
        rw [hGj] at hI
        exact hfin hm (fun ω hω => hb ω (ht0.trans hω.1)) hD hI
      · -- tiny blue of class j, window of class k
        have hD : (βj + βk) / 2 - σ / a ≤ Q (fun z => 1 - qj z) σ := by
          rw [Q_compl qj hqj]
          have := blue_rd_le ha1 hμj hqj hσ0
          linarith
        obtain ⟨hm, hb, hI⟩ := blue_pair_piece hqk hqj ht0 hg1 hσ0 (s := 2 * B - t)
          (by linarith) hv0 hv1
        rw [hGk] at hI
        refine hfin hm (fun ω hω => ?_) hD hI
        obtain ⟨b1, b2, b3⟩ := hb ω (ht0.trans hω.1)
        refine ⟨b1, b2, ?_⟩
        rw [RRx_comm (fun z => 1 - qj z)]; exact b3

end AxayCO
