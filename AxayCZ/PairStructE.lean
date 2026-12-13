/-
  AxayCZ.PairStructE — **the even pair lemma at the structured self-paired colourings**: if the
  mean of the two self-paired class colours `q0`, `q1` (classes `c` and `c/2`) is red on `[0, B]`
  and blue on `[B, 2B]` up to `5εB`, then each of them is so up to `10εB`, and every residue pair
  pays at least `(1 − 6τ)²/(c Λ²)`.
-/
import AxayCZ.PairP3E
import AxayCZ.PairStruct

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μj μk qj qk ν μ0 q0 μ1 q1 : ℝ → ℝ}

/-- the even pair ledger does not see a global colour swap -/
lemma LPe_swap (Λ c : ℝ) (μj μk ν r0 r1 rj rk : ℝ → ℝ) :
    LPe Λ c (fun x => 1 - μj x) (fun x => 1 - μk x) (fun x => 1 - ν x) (fun x => 1 - r0 x)
      (fun x => 1 - r1 x) (fun x => 1 - rj x) (fun x => 1 - rk x)
      = LPe Λ c μj μk ν r0 r1 rj rk := by
  unfold LPe
  congr 1; funext ω
  unfold costPe BBx
  simp only [RR_compl, BB_compl, one_sub_one_sub]
  split_ifs <;> unfold BB <;> ring

/-- structure of the mean gives the structure of each half, with twice the error -/
lemma struct_halves {f g : ℝ → ℝ} (hf : Col f) (hg : Col g) {B E : ℝ} (hB : 0 ≤ B)
    (h : (B - Q (AxayC2.avg f g) B) + (Q (AxayC2.avg f g) (2 * B) - Q (AxayC2.avg f g) B) ≤ E) :
    (B - Q f B) + (Q f (2 * B) - Q f B) ≤ 2 * E
      ∧ (B - Q g B) + (Q g (2 * B) - Q g B) ≤ 2 * E := by
  rw [AxayC2.Q_avg hf hg, AxayC2.Q_avg hf hg] at h
  have f1 := Q_le hf hB; have g1 := Q_le hg hB
  have f2 := Q_mono hf (show B ≤ 2 * B by linarith)
  have g2 := Q_mono hg (show B ≤ 2 * B by linarith)
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
/-- the even pair lemma from red-then-blue self-paired colours -/
theorem pair_struct_e_red (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj)
    (hqk : Col qk) (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a Λ c K τ ε B : ℝ} (hK1 : 1 ≤ K) (hc2 : 2 ≤ c)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 12) (hε0 : 0 ≤ ε) (hετ : ε ≤ τ / 400) (hεK : ε * K ≤ τ / 400)
    (ha12 : 12 ≤ a) (hΛ8 : 8 ≤ Λ) (hs1 : 160 * K ≤ τ * Λ) (hs2 : 400 * K ≤ τ * a)
    (hs3 : 28 * K * a ≤ τ * Λ ^ 2) (hs4 : 2 * K + 1 ≤ Λ) (hs5 : Λ * K ≤ 3 * a)
    (hB1 : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B) (hB2 : B ^ 2 ≤ K)
    (hBS0 : (B - Q q0 B) + (Q q0 (2 * B) - Q q0 B) ≤ 5 * ε * B)
    (hBS1 : (B - Q q1 B) + (Q q1 (2 * B) - Q q1 B) ≤ 5 * ε * B) :
    (1 - 6 * τ) ^ 2
      ≤ Λ ^ 2 * (c * LPe Λ c μj μk ν (rd a μ0 q0) (rd a μ1 q1) (rd a μj qj) (rd a μk qk)) := by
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
  have hr0 := Col.rd ha1 hμ0 hq0
  have hr1 := Col.rd ha1 hμ1 hq1
  set e := 5 * ε * B + B / a with he_def
  have he : 0 ≤ e := by positivity
  have hS : ∀ {μ q : ℝ → ℝ}, Col μ → Col q → (B - Q q B) + (Q q (2 * B) - Q q B) ≤ 5 * ε * B →
      B - Q (rd a μ q) B ≤ e ∧ Q (rd a μ q) (2 * B) - Q (rd a μ q) B ≤ e := by
    intro μ q hμ hq hBS
    have hb1 := blue_rd_le ha1 hμ hq hB0.le
    have hr1 := red_rd_le ha1 hμ hq (show B ≤ 2 * B by linarith)
    have hqB := blue_mono hq (show 0 ≤ B by linarith)
    have hqB2 := Q_mono hq (show B ≤ 2 * B by linarith)
    have hq0 : 0 ≤ B - Q q B := by have := Q_le hq hB0.le; linarith
    have hq1 : 0 ≤ Q q (2 * B) - Q q B := by linarith
    constructor
    · have : 2 * B - B = B := by ring
      linarith
    · have e2 : (2 * B - B) / a = B / a := by ring
      rw [e2] at hr1; linarith
  obtain ⟨hS1, hS2⟩ := hS hμ0 hq0 hBS0
  obtain ⟨hS1', hS2'⟩ := hS hμ1 hq1 hBS1
  have hBΛ : 160 * B ≤ τ * Λ := by linarith
  have hσ : 2 * B / Λ ≤ τ / 80 := by rw [div_le_iff₀ hΛ0]; linarith
  have hσ0 : 0 ≤ 2 * B / Λ := by positivity
  have hBa' : 16 * B / a ≤ 16 * (τ / 400) := by
    have : 16 * B / a = 16 * (B / a) := by ring
    rw [this]; linarith
  have hw : 11 / 12 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) ha12; linarith
  have h4 : 3 * (2 * B / Λ) ≤ 2 * (1 / a) * (1 - 1 / a) * (τ / 8) * Λ := by
    have l : 3 * (2 * B / Λ) = 6 * B / Λ := by ring
    have r : 2 * (1 / a) * (1 - 1 / a) * (τ / 8) * Λ = (1 - 1 / a) * τ * Λ / (4 * a) := by
      field_simp; ring
    rw [l, r, div_le_div_iff₀ hΛ0 (by positivity)]
    have k1 : 28 * B * a ≤ τ * Λ ^ 2 := le_trans (by nlinarith) hs3
    have k2 : 11 / 12 * (τ * Λ ^ 2) ≤ (1 - 1 / a) * (τ * Λ ^ 2) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    nlinarith
  have hv : 5 / 6 ≤ (1 - 1 / a) ^ 2 := by nlinarith
  have h15 : 4 * B ≤ Λ * (1 - 1 / a) ^ 2 * (τ / 8) := by
    have k := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ τ * Λ / 8)
    have e1 : Λ * (1 - 1 / a) ^ 2 * (τ / 8) = τ * Λ / 8 * (1 - 1 / a) ^ 2 := by ring
    rw [e1]; nlinarith
  have h14 : 8 * Λ * (τ / 8) * B ≤ 3 * τ * a := by
    have : Λ * B ≤ Λ * K := mul_le_mul_of_nonneg_left hBK hΛ0.le
    have e1 : 8 * Λ * (τ / 8) * B = τ * (Λ * B) := by ring
    rw [e1]
    have : τ * (Λ * B) ≤ τ * (3 * a) := mul_le_mul_of_nonneg_left (by linarith) hτ0.le
    linarith
  have hP := pair_P3e (ν := ν) (r0 := rd a μ0 q0) (r1 := rd a μ1 q1) hμj hμk hν hqj hqk hr0 hr1
    (a := a) (Λ := Λ) (c := c) (B := B) (e := e) (t := τ / 10) (δ := τ / 8) (γ := 3 * τ)
    ha12 hc2 hΛ8 hB0 he hS1 hS2 hS1' hS2'
    (by linarith) (by linarith) (by linarith) h4 (by linarith) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    (by nlinarith) (by linarith) h14 h15
  have e6 : (1 - 2 * (3 * τ)) = 1 - 6 * τ := by ring
  rw [e6] at hP; exact hP

/-- the even pair lemma from blue-then-red self-paired colours (global colour swap) -/
theorem pair_struct_e_blue (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj)
    (hqk : Col qk) (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a Λ c K τ ε B : ℝ} (hK1 : 1 ≤ K) (hc2 : 2 ≤ c)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 12) (hε0 : 0 ≤ ε) (hετ : ε ≤ τ / 400) (hεK : ε * K ≤ τ / 400)
    (ha12 : 12 ≤ a) (hΛ8 : 8 ≤ Λ) (hs1 : 160 * K ≤ τ * Λ) (hs2 : 400 * K ≤ τ * a)
    (hs3 : 28 * K * a ≤ τ * Λ ^ 2) (hs4 : 2 * K + 1 ≤ Λ) (hs5 : Λ * K ≤ 3 * a)
    (hB1 : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B) (hB2 : B ^ 2 ≤ K)
    (hBS0 : (B - Q (fun y => 1 - q0 y) B) + (Q (fun y => 1 - q0 y) (2 * B)
      - Q (fun y => 1 - q0 y) B) ≤ 5 * ε * B)
    (hBS1 : (B - Q (fun y => 1 - q1 y) B) + (Q (fun y => 1 - q1 y) (2 * B)
      - Q (fun y => 1 - q1 y) B) ≤ 5 * ε * B) :
    (1 - 6 * τ) ^ 2
      ≤ Λ ^ 2 * (c * LPe Λ c μj μk ν (rd a μ0 q0) (rd a μ1 q1) (rd a μj qj) (rd a μk qk)) := by
  have h := pair_struct_e_red (ν := fun y => 1 - ν y) hμj.swap hμk.swap hν.swap hqj.swap
    hqk.swap hμ0.swap hq0.swap hμ1.swap hq1.swap hK1 hc2 hτ0 hτ hε0 hετ hεK ha12 hΛ8 hs1 hs2
    hs3 hs4 hs5 hB1 hB2 hBS0 hBS1
  rw [rd_compl, rd_compl, rd_compl, rd_compl, LPe_swap] at h
  exact h

end AxayCO
