/-
  AxayCZ.PairStruct — **the pair lemma at the structured class-c colouring**: if the class-c
  colour `q` (or its complement) is red on `[0, B]` and blue on `[B, 2B]` up to `5εB`, then every
  residue pair pays at least `(1 − 6τ)²/(2 c Λ²)`.
-/
import AxayCZ.PairP3
import AxayCZ.CKStructE

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μj μk qj qk ν μ q : ℝ → ℝ}

/-- the complement of a reduced colour is the reduced colour of the complements -/
lemma rd_compl (a : ℝ) (μ q : ℝ → ℝ) :
    rd a (fun x => 1 - μ x) (fun x => 1 - q x) = fun x => 1 - rd a μ q x := by
  funext x; unfold rd; ring

lemma one_sub_one_sub (f : ℝ → ℝ) : (fun x => 1 - (fun x => 1 - f x) x) = f := by
  funext x; ring

/-- the pair ledger does not see a global colour swap -/
lemma LP_swap (Λ c : ℝ) (μj μk ν rc rj rk : ℝ → ℝ) :
    LP Λ c (fun x => 1 - μj x) (fun x => 1 - μk x) (fun x => 1 - ν x) (fun x => 1 - rc x)
      (fun x => 1 - rj x) (fun x => 1 - rk x) = LP Λ c μj μk ν rc rj rk := by
  unfold LP
  congr 1; funext ω
  unfold costP BBx
  simp only [RR_compl, BB_compl, one_sub_one_sub]
  split_ifs <;> unfold BB <;> ring

set_option maxHeartbeats 2000000 in
/-- the pair lemma from a red-then-blue class-c colour -/
theorem pair_struct_red (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hμ : Col μ) (hq : Col q) {a Λ c K τ ε B : ℝ} (hK1 : 1 ≤ K) (hc2 : 2 ≤ c)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 12) (hε0 : 0 ≤ ε) (hετ : ε ≤ τ / 400) (hεK : ε * K ≤ τ / 400)
    (ha12 : 12 ≤ a) (hΛ8 : 8 ≤ Λ) (hs1 : 160 * K ≤ τ * Λ) (hs2 : 400 * K ≤ τ * a)
    (hs3 : 14 * K * a ≤ τ * Λ ^ 2) (hs4 : 2 * K + 1 ≤ Λ)
    (hB1 : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B) (hB2 : B ^ 2 ≤ K)
    (hBS : (B - Q q B) + (Q q (2 * B) - Q q B) ≤ 5 * ε * B) :
    (1 - 6 * τ) ^ 2 / 2
      ≤ Λ ^ 2 * (c * LP Λ c μj μk ν (rd a μ q) (rd a μj qj) (rd a μk qk)) := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hΛ0 : (0:ℝ) < Λ := by linarith
  have hε1 : ε ≤ 1 / 4800 := by linarith
  have hB48 : 12 / 25 ≤ B := by nlinarith
  have hB0 : 0 < B := by linarith
  have hBK : B ≤ K := by
    rcases le_or_gt B 1 with h | h
    · linarith
    · nlinarith
  have hεB : ε * B ≤ τ / 400 := le_trans (mul_le_mul_of_nonneg_left hBK hε0) hεK
  have hBa : B / a ≤ τ / 400 := by
    rw [div_le_iff₀ ha0]; nlinarith
  have hrc := Col.rd ha1 hμ hq
  set e := 5 * ε * B + B / a with he_def
  have he : 0 ≤ e := by positivity
  have hb1 := blue_rd_le ha1 hμ hq hB0.le
  have hr1 := red_rd_le ha1 hμ hq (show B ≤ 2 * B by linarith)
  have hqB := blue_mono hq (show 0 ≤ B by linarith)
  have hqB2 := Q_mono hq (show B ≤ 2 * B by linarith)
  have hq0 : 0 ≤ B - Q q B := by have := Q_le hq hB0.le; linarith
  have hq1 : 0 ≤ Q q (2 * B) - Q q B := by linarith
  have hS1 : B - Q (rd a μ q) B ≤ e := by
    have : 2 * B - B = B := by ring
    linarith
  have hS2 : Q (rd a μ q) (2 * B) - Q (rd a μ q) B ≤ e := by
    have e2 : (2 * B - B) / a = B / a := by ring
    rw [e2] at hr1; linarith
  have hBΛ : 160 * B ≤ τ * Λ := by linarith
  have hσ : 2 * B / Λ ≤ τ / 80 := by rw [div_le_iff₀ hΛ0]; linarith
  have hσ0 : 0 ≤ 2 * B / Λ := by positivity
  have hBa' : 16 * B / a ≤ 16 * (τ / 400) := by
    have : 16 * B / a = 16 * (B / a) := by ring
    rw [this]; linarith
  have hw : 11 / 12 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) ha12; linarith
  have h4 : 3 * (2 * B / Λ) ≤ 4 * (1 / a) * (1 - 1 / a) * (τ / 8) * Λ := by
    have l : 3 * (2 * B / Λ) = 6 * B / Λ := by ring
    have r : 4 * (1 / a) * (1 - 1 / a) * (τ / 8) * Λ = (1 - 1 / a) * τ * Λ / (2 * a) := by
      field_simp; ring
    rw [l, r, div_le_div_iff₀ hΛ0 (by positivity)]
    have k1 : 14 * B * a ≤ τ * Λ ^ 2 := le_trans (by nlinarith) hs3
    have k2 : 11 / 12 * (τ * Λ ^ 2) ≤ (1 - 1 / a) * (τ * Λ ^ 2) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    nlinarith
  have h12 : 16 ≤ Λ * (1 - 1 / a) ^ 2 * (τ / 8) := by
    have hv : 5 / 6 ≤ (1 - 1 / a) ^ 2 := by nlinarith
    have h160 : 160 ≤ τ * Λ := by linarith
    have k := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ τ * Λ / 8)
    have e1 : Λ * (1 - 1 / a) ^ 2 * (τ / 8) = τ * Λ / 8 * (1 - 1 / a) ^ 2 := by ring
    rw [e1]; linarith
  have hP := pair_P3 (ν := ν) (rc := rd a μ q) hμj hμk hν hqj hqk hrc (a := a) (Λ := Λ) (c := c)
    (B := B) (e := e) (t := τ / 10) (δ := τ / 8) (γ := 3 * τ) ha12 hc2 hΛ8 hB0 he hS1 hS2
    (by linarith) (by linarith) (by linarith) h4 (by linarith) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    (by nlinarith) (by nlinarith) h12 (by linarith)
  have e6 : (1 - 2 * (3 * τ)) = 1 - 6 * τ := by ring
  rw [e6] at hP; exact hP

/-- the pair lemma from a blue-then-red class-c colour (global colour swap) -/
theorem pair_struct_blue (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hμ : Col μ) (hq : Col q) {a Λ c K τ ε B : ℝ} (hK1 : 1 ≤ K) (hc2 : 2 ≤ c)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 12) (hε0 : 0 ≤ ε) (hετ : ε ≤ τ / 400) (hεK : ε * K ≤ τ / 400)
    (ha12 : 12 ≤ a) (hΛ8 : 8 ≤ Λ) (hs1 : 160 * K ≤ τ * Λ) (hs2 : 400 * K ≤ τ * a)
    (hs3 : 14 * K * a ≤ τ * Λ ^ 2) (hs4 : 2 * K + 1 ≤ Λ)
    (hB1 : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B) (hB2 : B ^ 2 ≤ K)
    (hBS : (B - Q (fun y => 1 - q y) B) + (Q (fun y => 1 - q y) (2 * B)
      - Q (fun y => 1 - q y) B) ≤ 5 * ε * B) :
    (1 - 6 * τ) ^ 2 / 2
      ≤ Λ ^ 2 * (c * LP Λ c μj μk ν (rd a μ q) (rd a μj qj) (rd a μk qk)) := by
  have h := pair_struct_red (ν := fun y => 1 - ν y) hμj.swap hμk.swap hν.swap hqj.swap hqk.swap
    hμ.swap hq.swap hK1 hc2 hτ0 hτ hε0 hετ hεK ha12 hΛ8 hs1 hs2 hs3 hs4 hB1 hB2 hBS
  rw [rd_compl, rd_compl, rd_compl, LP_swap] at h
  exact h

end AxayCO
