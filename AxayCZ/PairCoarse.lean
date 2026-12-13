/-
  AxayCZ.PairCoarse — **the coarse pair structure from a near-optimal pair ledger.**
  For a pair that pays at most `Pm ≤ 11/20` in `Λ² · c · LP`:
  * one member (`J₋`) has blue `≥ 1/(96Λ)` on `[0, σ]`, `σ = 2B/Λ` (`pair_orient`);
  * the other member (`J₊`) has blue `≤ 2σ + 2e + 24 Pm/Λ` on `[0, 3/4]` (window Fubini);
  * `J₋` has red `≤ 2d + 4e + 5σ + (5/2 + 24 Pm)/Λ` on `[0, 1]`, where `|2B − 1| ≤ d`
    (the free sums just above `2B`, `pair_amp_free`).
  These are the coarse conditions `ε* ≤ 1/64` and `(P2′)`, `(P2″)` of the second-order count,
  with explicit `O(1/Λ + e + d)` sizes.
-/
import AxayCZ.PairOrient

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μj μk ν rc rj rk qj qk : ℝ → ℝ}

lemma LP_comm (Λ c : ℝ) (μj μk ν rc rj rk : ℝ → ℝ) :
    LP Λ c μj μk ν rc rj rk = LP Λ c μk μj ν rc rk rj := by
  unfold LP costP
  congr 1; funext ω
  rw [RRx_comm rj rk, BBx_comm rj rk, add_comm (μj (Λ * ω)) (μk (Λ * ω))]
  congr 2; ring

/-- the free sums just above `2B` force `Pp 1 − Pp u₀ ≤ 1/Λ` -/
lemma pair_free_red (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {Λ B e u₀ Pm : ℝ} (hΛ0 : 0 < Λ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (hlo : 2 * B + 2 * e + 1 / Λ ≤ 1 + u₀ - 1 / (2 * Λ)) (hlo1 : 1 / (2 * Λ) ≤ u₀)
    (hhi : 1 + u₀ + 1 / (2 * Λ) ≤ 3 * B) (hhi2 : u₀ + 1 / (2 * Λ) ≤ 1) (hΛ : 3 * B ≤ Λ)
    (hLP : Λ ^ 2 * (c * LP Λ c μj μk ν rc rj rk) ≤ Pm) (hPm : Pm < 2) :
    Pp rj rk 1 - Pp rj rk u₀ ≤ 1 / Λ := by
  by_contra hcon
  push Not at hcon
  have e2 : 1 / (2 * Λ) = (1 / Λ) / 2 := by field_simp
  have ip : 0 < 1 / Λ := by positivity
  have hA := pair_amp_free (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hj hk
    (u₀ := u₀) (h := 1 / Λ) (m₁ := 1 / Λ) hB he hS2 (by positivity) (by rw [← e2]; linarith)
    (by rw [← e2]; linarith) (by rw [← e2]; linarith) (by rw [← e2]; linarith) hΛ hcon.le
    (by rw [← e2]; linarith)
  rw [min_self] at hA
  have k : Λ ^ 2 * (2 * (1 / Λ * (1 / Λ))) = 2 := by field_simp
  have := mul_le_mul_of_nonneg_left hA (sq_nonneg Λ)
  linarith

/-- an oriented pair: `rk` has blue `≥ 1/(96Λ)` on `[0, σ]` -/
theorem pair_oriented (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {Λ B e σ d Pm : ℝ} (hΛ0 : 0 < Λ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hσ : 0 ≤ σ) (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (hLP : Λ ^ 2 * (c * LP Λ c μj μk ν rc rj rk) ≤ Pm) (hPm : Pm ≤ 11 / 20)
    (hβ : 1 / (96 * Λ) ≤ σ - Q rk σ) (hd1 : 2 * B - 1 ≤ d) (hd2 : 1 - 2 * B ≤ d)
    (hw1 : 3 / 4 + σ ≤ 2 * B - 2 * σ - 2 * e) (hw2 : 2 * σ + 2 * e ≤ 3 / 4)
    (hw3 : 2 * e + 2 * σ + 2 / Λ + d ≤ 3 * B - 1) (hw4 : 2 * e + 2 * σ + 2 / Λ + d ≤ 1)
    (hΛB : 3 * B ≤ Λ) :
    3 / 4 - Q rj (3 / 4) ≤ 2 * σ + 2 * e + 24 * Pm / Λ
      ∧ Q rk 1 ≤ 2 * d + 4 * e + 5 * σ + (5 / 2 + 24 * Pm) / Λ := by
  set u := 2 * σ + 2 * e with hu
  set v := 2 * B - 2 * σ - 2 * e with hv
  have hu0 : 0 ≤ u := by positivity
  have hbc := pair_blue_clear (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hj hk
    (σ := σ) (u := u) (v := v) hB he hS1 hS2 hσ (by linarith) (by linarith) (by linarith)
    (by linarith)
    (fun ω hω => by
      have := le_min (show 2 * σ + 2 * e ≤ ω by linarith [hω.1])
        (show 2 * σ + 2 * e ≤ 2 * B - ω by linarith [hω.2])
      linarith)
  rw [Asym.Q_compl _ hk, Asym.Q_compl _ hj, Asym.Q_compl _ hj] at hbc
  set X := (v - σ - Q rj (v - σ)) - (u - Q rj u) with hX
  have hX0 : 0 ≤ X := by have := blue_mono hj (show u ≤ v - σ by linarith); linarith
  have hXb : X ≤ 24 * Pm / Λ := by
    have h1 : 4 * (1 / (96 * Λ)) * X ≤ c * LP Λ c μj μk ν rc rj rk := by
      have := mul_le_mul_of_nonneg_right hβ hX0
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Λ)
    have e1 : Λ ^ 2 * (4 * (1 / (96 * Λ)) * X) = Λ * X / 24 := by field_simp; ring
    rw [le_div_iff₀ hΛ0]; nlinarith
  have hQ0 : ∀ x, 0 ≤ x → 0 ≤ Q rj x := fun x hx => by
    have := Q_mono hj hx; simpa [Q] using this
  refine ⟨?_, ?_⟩
  · have := blue_mono hj (show 3 / 4 ≤ v - σ by linarith)
    have := hQ0 u hu0
    linarith
  · set u₀ := 2 * e + 2 * σ + 3 / (2 * Λ) + d with hu0d
    have hd0 : 0 ≤ d := by linarith
    have ei : 3 / (2 * Λ) = 1 / Λ + 1 / (2 * Λ) := by field_simp; ring
    have ei2 : 2 / Λ = 1 / Λ + 1 / Λ := by ring
    have ip : 0 < 1 / (2 * Λ) := by positivity
    have ip1 : 0 < 1 / Λ := by positivity
    have ih : 1 / (2 * Λ) + 1 / (2 * Λ) = 1 / Λ := by field_simp; ring
    have hfr := pair_free_red (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hj hk
      (u₀ := u₀) (Pm := Pm) hΛ0 hB he hS2 (by rw [hu0d, ei]; linarith) (by rw [hu0d, ei]; linarith)
      (by rw [hu0d, ei]; linarith) (by rw [hu0d, ei]; linarith) hΛB hLP (by linarith)
    unfold Pp at hfr
    have hku := Q_le hk (show 0 ≤ u₀ by rw [hu0d]; positivity)
    have hbl : (1 - Q rj 1) - (u₀ - Q rj u₀) ≤ X + d + 3 * σ + 2 * e := by
      have b1 := blue_mono hj (show u ≤ u₀ by rw [hu0d]; linarith)
      rcases le_or_gt 1 (v - σ) with h1 | h1
      · have := blue_mono hj h1; linarith
      · have := Q_mono hj h1.le
        linarith
    have : 24 * Pm / Λ + 3 / (2 * Λ) + 1 / Λ = (5 / 2 + 24 * Pm) / Λ := by field_simp; ring
    linarith

set_option maxHeartbeats 4000000 in
/-- **the coarse pair structure**: a near-optimal pair is oriented, with explicit sizes -/
theorem pair_coarse (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hrc : Col rc) {a Λ c B e t δ γ d Pm : ℝ} (ha : 12 ≤ a) (hc2 : 2 ≤ c) (hΛ8 : 8 ≤ Λ)
    (hB : 0 < B) (he : 0 ≤ e) (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (h1 : 8 * (2 * B / Λ) ≤ t) (h2 : 16 * B / a + 4 * e ≤ t) (h3 : t + 2 * B / Λ + e ≤ B / 2)
    (h4 : 3 * (2 * B / Λ) ≤ 4 * (1 / a) * (1 - 1 / a) * δ * Λ) (hσ1 : 2 * B / Λ ≤ 1)
    (hδ0 : 0 ≤ δ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 20) (h5 : 24 * δ ≤ γ) (h6 : 24 * e ≤ γ)
    (h7 : 4 ≤ Λ * γ) (h9 : 2 * B + γ / 3 ≤ Λ) (h10 : 1 + 2 * t ≤ 2 * B + γ / 6)
    (hB34 : B ≤ 3 / 4)
    (hPi : Λ ^ 2 * (c * LP Λ c μj μk ν rc (rd a μj qj) (rd a μk qk)) ≤ Pm) (hPi1 : Pm ≤ 11 / 20)
    (hd1 : 2 * B - 1 ≤ d) (hd2 : 1 - 2 * B ≤ d)
    (hw1 : 3 / 4 + 2 * B / Λ ≤ 2 * B - 2 * (2 * B / Λ) - 2 * e)
    (hw2 : 2 * (2 * B / Λ) + 2 * e ≤ 3 / 4)
    (hw3 : 2 * e + 2 * (2 * B / Λ) + 2 / Λ + d ≤ 3 * B - 1)
    (hw4 : 2 * e + 2 * (2 * B / Λ) + 2 / Λ + d ≤ 1) (hΛB : 3 * B ≤ Λ) :
    (1 / (96 * Λ) ≤ 2 * B / Λ - Q (rd a μk qk) (2 * B / Λ)
      ∧ 3 / 4 - Q (rd a μj qj) (3 / 4) ≤ 2 * (2 * B / Λ) + 2 * e + 24 * Pm / Λ
      ∧ Q (rd a μk qk) 1 ≤ 2 * d + 4 * e + 5 * (2 * B / Λ) + (5 / 2 + 24 * Pm) / Λ)
    ∨ (1 / (96 * Λ) ≤ 2 * B / Λ - Q (rd a μj qj) (2 * B / Λ)
      ∧ 3 / 4 - Q (rd a μk qk) (3 / 4) ≤ 2 * (2 * B / Λ) + 2 * e + 24 * Pm / Λ
      ∧ Q (rd a μj qj) 1 ≤ 2 * d + 4 * e + 5 * (2 * B / Λ) + (5 / 2 + 24 * Pm) / Λ) := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hσ0 : 0 ≤ 2 * B / Λ := by positivity
  have hrj := Col.rd ha1 hμj hqj
  have hrk := Col.rd ha1 hμk hqk
  have hO := pair_orient hμj hμk hν hqj hqk hrc ha hc2 hΛ8 hB he hS1 hS2 h1 h2 h3 h4 hσ1
    hδ0 hγ0 hγ h5 h6 h7 h9 h10 hB34 hPi hPi1
  have hsplit : 1 / (96 * Λ) + 1 / (96 * Λ) = 1 / (48 * Λ) := by field_simp; ring
  rcases le_or_gt (1 / (96 * Λ)) (2 * B / Λ - Q (rd a μk qk) (2 * B / Λ)) with hk | hk
  · left
    obtain ⟨r1, r2⟩ := pair_oriented (Λ := Λ) hc2 hμj hμk hν hrc hrj hrk hΛ0 hB.le he hσ0 hS1 hS2
      hPi hPi1 hk hd1 hd2 hw1 hw2 hw3 hw4 hΛB
    exact ⟨hk, r1, r2⟩
  · right
    have hj : 1 / (96 * Λ) ≤ 2 * B / Λ - Q (rd a μj qj) (2 * B / Λ) := by linarith
    rw [LP_comm] at hPi
    obtain ⟨r1, r2⟩ := pair_oriented (Λ := Λ) hc2 hμk hμj hν hrc hrk hrj hΛ0 hB.le he hσ0 hS1 hS2
      hPi hPi1 hj hd1 hd2 hw1 hw2 hw3 hw4 hΛB
    exact ⟨hj, r1, r2⟩

end AxayCO
