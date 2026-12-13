/-
  AxayCZ.CKStructB — `asymptotic_lower_c2K_Sε` with the threshold `B` of the structured branch
  also bounding the class-c cost from below: `JK ≥ (B (1 − 50ε − 5/a))² / (2Λ² + a)`.
  Near optimality this caps `B` at `1/2 + O(·)` (the other side `B ≥ (1 − 12ε)(1/2 − τ/8)` is
  already in `StructQ`). Same proof as `CKStruct` / `CKStructE`; only the witness carries `hU`.
-/
import AxayCZ.CKStructE

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {μ0 q0 μ1 q1 ρ f g : ℝ → ℝ} {a Λ : ℝ}

/-- the threshold structure of a density `q`, with the cost bound of its threshold -/
def StructQB (q : ℝ → ℝ) (ε τ Λ K a J : ℝ) : Prop :=
  ∃ B, (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B ∧ B < Λ / 16 ∧ B ^ 2 ≤ K
    ∧ (B - Q q B) + (Q q (2 * B) - Q q B) ≤ 5 * ε * B
    ∧ (B * (1 - 50 * ε - 5 / a)) ^ 2 / (2 * Λ ^ 2 + a) ≤ J

set_option maxHeartbeats 8000000 in
/-- the case analysis after a red-first threshold `b` of the mean at scale 2 -/
theorem main2_redK_SB {K : ℝ} (hK1 : 1 ≤ K) (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) (hε0 : 0 < ε) (hετ : ε ≤ τ / 400)
    (hε2 : ε ≤ 1 / 65536) (ha : 16384 ≤ a) (haτ : 200 / τ ≤ a)
    (hΛ : 4096 ≤ Λ) (hΛτ2 : 32 ≤ τ * Λ) (hΛa : 2 * Λ ≤ a) (hΛτ : 4 * a ≤ τ * Λ ^ 2)
    (hΛ4 : 2048 * a ^ 2 ≤ Λ ^ 4) (hΛ4K : 2048 * K * a ^ 2 ≤ Λ ^ 4)
    (hKm : 2 * K ≤ Λ * min (1 / 2048 : ℝ) (τ / 16)) (hΛτK : K * a ≤ τ * Λ ^ 2)
    (hSq : ∀ X, 1 ≤ X → X ≤ Λ →
      ∃ c, RedFirst (avg q0 q1) (X / 2) c (ε * X) ∨ BlueFirst (avg q0 q1) (X / 2) c (ε * X))
    (hSq' : ∀ X, 1 ≤ X → X ≤ Λ →
      ∃ c, RedFirst (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (X / 2) c (ε * X)
        ∨ BlueFirst (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (X / 2) c (ε * X))
    {b : ℝ} (hb : RedFirst (avg q0 q1) 1 b (2 * ε)) :
    K * (1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ
      ∨ ((1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ
        ∧ (StructQB (avg q0 q1) ε τ Λ K a (JK a Λ μ0 q0 μ1 q1 ρ)
          ∨ StructQB (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) ε τ Λ K a
              (JK a Λ μ0 q0 μ1 q1 ρ))) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hκ8 : 4 * a ≤ Λ ^ 2 := by nlinarith
  have hRcmp : ∀ L, Λ / 16 ≤ L → K * (1 - τ) / (8 * Λ ^ 2) ≤ L ^ 2 / (64 * a ^ 2) := by
    intro L hL
    have hL2 : Λ ^ 2 / 256 ≤ L ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hK0 : 0 ≤ K * τ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL2 (show (0:ℝ) ≤ 8 * Λ ^ 2 by positivity)]
  have hk9 : 9 / 10 ≤ 1 - 50 * ε - 5 / a := by
    have : 5 / a ≤ 5 / 16384 := by gcongr
    linarith
  have haτ' : 200 ≤ a * τ := by rw [div_le_iff₀ hτ0] at haτ; linarith
  have hqb : Col (avg q0 q1) := Col.avg hq0 hq1
  obtain ⟨hb0, hb1, hbl⟩ := hb
  have hQb1 : 0 ≤ Q (avg q0 q1) 1 - Q (avg q0 q1) b := by linarith [Q_mono hqb hb1]
  have hblb : 0 ≤ b - Q (avg q0 q1) b := by linarith [Q_le hqb hb0]
  rcases le_or_gt (1 / 2 - τ / 8) b with hI | hb_lt
  · -- Case I: b ≥ 1/2 − δ
    have hb14 : 1 / 4 ≤ b := by linarith
    rcases ladder hqb hε0 (by linarith) (le_refl (8 * ε)) (by linarith) hb14 (by linarith)
        (by nlinarith) hSq with ⟨c, hc1, hca, hcl⟩ | ⟨L, hL1, hL2, hLb⟩
    · have hc' : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ c := by
        have : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ (1 - 8 * ε - 4 * ε) * b := by
          have e : (1 - 8 * ε - 4 * ε) = (1 - 12 * ε) := by ring
          rw [e]; exact mul_le_mul_of_nonneg_left hI (by linarith)
        linarith
      have hc0 : 0 < c := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hc'
      have hU := useC2K hμ0 hq0 hμ1 hq1 hρ ha (by linarith) hκ8 hε0.le hε2 hc0 hca hcl
      have eU : c - 5 * (10 * ε * c + c / a) = c * (1 - 50 * ε - 5 / a) := by ring
      rw [eU] at hU
      rcases big_or_bounded hK1 hc0.le hk9 hτ0 hΛ0 ha0 hκ8 hU with hbig | hbd
      · exact Or.inl hbig
      right
      refine ⟨le_trans (caseI_arith2K hτ0 hτ1 hε0 hετ haτ ha hΛ0 hΛτ hc') (by rw [eU]; exact hU), ?_⟩
      exact Or.inl ⟨c, hc', hca, hbd, hcl, hU⟩
    · have hR := lemmaR2K hμ0 hq0 hμ1 hq1 hρ (a := a) (Λ := Λ) (L := L) (by linarith) (by linarith)
        hΛa hL1 hL2 (by nlinarith)
        (by have := blue_mono hqb (show 1 / 16 ≤ b by linarith); linarith)
      left; linarith [hRcmp L hL1]
  rcases le_or_gt (1 / 2048) b with hII | hIII
  · -- Case II: δ₀ ≤ b < 1/2 − δ
    set e := 4 * ε + 1 / a with he
    have h1a0 : 0 < 1 / a := by positivity
    have he0 : 0 < e := by rw [he]; linarith
    have hae : 1 / a ≤ e := by rw [he]; linarith
    have h1a : 1 / a ≤ 1 / 16384 := by gcongr
    have h1aτ : 1 / a ≤ τ / 200 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
    have he1 : e ≤ 1 / 8192 := by rw [he]; linarith
    have he2 : e ≤ τ / 64 := by rw [he]; linarith
    have hm : 4 * e ≤ min b (1 / 2 - b - e) := le_min (by linarith) (by linarith)
    have hba : b / (Λ) ≤ τ / 32 := by
      rw [div_le_iff₀ hΛ0]; nlinarith
    have hY : τ / 8 ≤ 1 - (2 * b + 4 * e) - b / (Λ) := by linarith
    have hbc0 := blue_cls0K hq0 hq1 hb0
    have hbc1 := blue_cls1K hq0 hq1 hb0
    have hrc0 := red_cls0K hq0 hq1 hb1
    have hrc1 := red_cls1K hq0 hq1 hb1
    have hba1 : b / a ≤ 1 / a := by gcongr
    have hba2 : (1 - b) / a ≤ 1 / a := by gcongr; linarith
    have hH := lemmaH2K hμ0 hq0 hμ1 hq1 hρ (a := a) (Λ := Λ) (b := b) (e := e) (by linarith)
      (by linarith) hΛa (by linarith) he0
      (by have := blue_rd_le ha1 hμ0 hq0 hb0; rw [he]; linarith)
      (by have := red_rd_le ha1 hμ0 hq0 hb1; rw [he]; linarith)
      (by have := blue_rd_le ha1 hμ1 hq1 hb0; rw [he]; linarith)
      (by have := red_rd_le ha1 hμ1 hq1 hb1; rw [he]; linarith)
      hm (by linarith)
    have hm0 : min (1 / 2048) (τ / 16) ≤ min b (1 / 2 - b - e) :=
      le_min (le_trans (min_le_left _ _) hII) (le_trans (min_le_right _ _) (by linarith))
    have hm00 : 0 < min (1 / 2048 : ℝ) (τ / 16) := lt_min (by norm_num) (by linarith)
    have hA : K * (1 - τ) / (8 * Λ ^ 2) ≤ (min b (1 / 2 - b - e)) ^ 2 / 4 := by
      have hsq : (min (1 / 2048 : ℝ) (τ / 16)) ^ 2 ≤ (min b (1 / 2 - b - e)) ^ 2 :=
        pow_le_pow_left₀ hm00.le hm0 2
      have hma2 : 4 * K ≤ (Λ * min (1 / 2048 : ℝ) (τ / 16)) ^ 2 := by nlinarith
      have hK0 : 0 ≤ K * τ := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg Λ, mul_pow Λ (min (1 / 2048 : ℝ) (τ / 16)) 2]
    have hB : K * (1 - τ) / (8 * Λ ^ 2)
        ≤ min ((b - e) * (2 * Λ / a)) (2 * e) * (1 - (2 * b + 4 * e) - b / (Λ)) := by
      have hlow : 2 / a ≤ min ((b - e) * (2 * Λ / a)) (2 * e) := by
        apply le_min
        · have hbe : 1 ≤ (b - e) * Λ := by nlinarith
          rw [show (b - e) * (2 * Λ / a) = 2 * ((b - e) * Λ) / a by ring]
          gcongr; linarith
        · have : 2 * (1 / a) ≤ 2 * e := by linarith
          rw [show 2 / a = 2 * (1 / a) by ring]; exact this
      have h1 : 2 / a * (τ / 8) ≤ min ((b - e) * (2 * Λ / a)) (2 * e) * (1 - (2 * b + 4 * e) - b / (Λ)) :=
        mul_le_mul hlow hY (by positivity) (le_trans (by positivity) hlow)
      have h2 : K * (1 - τ) / (8 * Λ ^ 2) ≤ 2 / a * (τ / 8) := by
        rw [div_le_iff₀ (by positivity)]
        have e2 : 2 / a * (τ / 8) * (8 * Λ ^ 2) = 2 * (τ * Λ ^ 2) / a := by field_simp
        have hK0 : 0 ≤ K * τ := by nlinarith
        rw [e2, le_div_iff₀ ha0]; nlinarith
      linarith
    exact Or.inl (le_trans (le_min hA hB) hH)
  · -- Case III: b < δ₀ : swap colours
    have hq0' := hq0.swap; have hμ0' := hμ0.swap
    have hq1' := hq1.swap; have hμ1' := hμ1.swap; have hρ' := hρ.swap
    have hqb' : Col (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) := Col.avg hq0' hq1'
    have hQ' : ∀ x, Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) x = x - Q (avg q0 q1) x := by
      intro x; rw [avg_compl, Q_compl _ hqb]
    rw [← J2_swapK ha0.ne' μ0 q0 μ1 q1 ρ]
    have hQ1 : Q (avg q0 q1) 1 ≤ b + 2 * ε := by linarith [Q_le hqb hb0]
    have hbl' : 1 - Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) 1 ≤ (1 / 2048 + 10 * ε) * 1 := by
      rw [hQ']; linarith
    rcases ladder hqb' hε0 (by linarith) (by linarith) (by linarith) (by norm_num) (by linarith)
        hbl' hSq' with ⟨c, hc1, hca, hcl⟩ | ⟨L, hL1, hL2, hLb⟩
    · have hc : 99 / 100 ≤ c := by linarith
      have hU := useC2K hμ0' hq0' hμ1' hq1' hρ' ha (by linarith) hκ8 hε0.le hε2 (by linarith) hca hcl
      have eU : c - 5 * (10 * ε * c + c / a) = c * (1 - 50 * ε - 5 / a) := by ring
      rw [eU] at hU
      rcases big_or_bounded hK1 (by linarith) hk9 hτ0 hΛ0 ha0 hκ8 hU with hbig | hbd
      · exact Or.inl hbig
      right
      refine ⟨le_trans (caseIII_arith2K hε0 hε2 ha hc hτ0 hΛ0 hκ8) (by rw [eU]; exact hU), ?_⟩
      refine Or.inr ⟨c, ?_, hca, hbd, hcl, hU⟩
      have : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ 1 / 2 := by nlinarith
      linarith
    · have h16 : 1 / 16 - Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (1 / 16) ≤ 1 / 1024 := by
        have := blue_mono hqb' (show (1:ℝ) / 16 ≤ 1 by norm_num)
        have h1 := hQ' 1
        linarith
      have hR := lemmaR2K hμ0' hq0' hμ1' hq1' hρ' (a := a) (Λ := Λ) (L := L) (by linarith)
        (by linarith) hΛa hL1 hL2 (by nlinarith) h16
      left; linarith [hRcmp L hL1]


theorem asymptotic_lower_c2K_SεB {K : ℝ} (hK1 : 1 ≤ K) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) {a ε : ℝ}
    (hε0 : 0 < ε) (hετ : ε ≤ τ / 400) (hε2 : ε ≤ 1 / 65536)
    (hΛε' : 4 ≤ Λ * ε) (hΛa : 2 * Λ ≤ a) (hΛτ : 4 * a ≤ τ * Λ ^ 2)
    (hΛ4 : 2048 * a ^ 2 ≤ Λ ^ 4) (hΛ4K : 2048 * K * a ^ 2 ≤ Λ ^ 4)
    (hKm : 2 * K ≤ Λ * min (1 / 2048 : ℝ) (τ / 16)) (hΛτK : K * a ≤ τ * Λ ^ 2)
    (hΛεK : 4 * K ≤ (Λ * ε) ^ 2)
    (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ) :
    K * (1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ
      ∨ ((1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ
        ∧ (StructQB (avg q0 q1) ε τ Λ K a (JK a Λ μ0 q0 μ1 q1 ρ)
          ∨ StructQB (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) ε τ Λ K a
              (JK a Λ μ0 q0 μ1 q1 ρ))) := by
  have hΛpos : 0 < Λ := by
    by_contra h; push_neg at h; nlinarith
  have hΛb : 262144 ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hε2 hΛpos.le
    have hΛε2 : Λ * ε = ε * Λ := mul_comm _ _
    nlinarith
  have hΛ : 4096 ≤ Λ := by linarith
  have hΛτ2 : 32 ≤ τ * Λ := by nlinarith [mul_le_mul_of_nonneg_left hετ hΛpos.le]
  have ha1 : 16384 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha2 : 200 / τ ≤ a := by rw [div_le_iff₀ hτ0]; nlinarith
  rcases le_or_gt (K / (8 * Λ ^ 2)) (JK a Λ μ0 q0 μ1 q1 ρ) with hbig | hsmall
  · left
    have : K * (1 - τ) / (8 * Λ ^ 2) ≤ K / (8 * Λ ^ 2) := by
      gcongr; nlinarith
    linarith
  -- small cost: stability for the mean at every scale X ∈ [1, a/2]
  have hE : ∀ (μ₀ p₀ μ₁ p₁ ρ₁ : ℝ → ℝ), Col μ₀ → Col p₀ → Col μ₁ → Col p₁ → Col ρ₁ →
      JK a Λ μ₀ p₀ μ₁ p₁ ρ₁ < K / (8 * Λ ^ 2) →
      ∀ X, 1 ≤ X → X ≤ Λ →
        ∃ c, RedFirst (avg p₀ p₁) (X / 2) c (ε * X) ∨ BlueFirst (avg p₀ p₁) (X / 2) c (ε * X) := by
    intro μ₀ p₀ μ₁ p₁ ρ₁ hμ₀ hp₀ hμ₁ hp₁ hρ₁ hJ X hX1 hXa
    apply lemmaS2_explicit hε0 (by linarith) hp₀ hp₁
    have h1 := E2_le_two_J2K hμ₀ hp₀ hμ₁ hp₁ hρ₁ (a := a) (Λ := Λ) (by linarith) (by linarith) hXa
    have h2 : 2 * JK a Λ μ₀ p₀ μ₁ p₁ ρ₁ ≤ K / (4 * Λ ^ 2) := by
      have e : 2 * (K / (8 * Λ ^ 2)) = K / (4 * Λ ^ 2) := by field_simp; ring
      linarith
    have h3 : K / (4 * Λ ^ 2) ≤ ε ^ 2 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (Λ * ε) ^ 2 = Λ ^ 2 * ε ^ 2 := by ring
      nlinarith
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    have h4 : ε ^ 2 / 16 ≤ ε ^ 2 / 16 * X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX2 (by positivity : (0:ℝ) ≤ ε ^ 2 / 16); linarith
    linarith
  have hSq := hE μ0 q0 μ1 q1 ρ hμ0 hq0 hμ1 hq1 hρ hsmall
  have hsmall' : JK a Λ (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y)
      (fun y => 1 - q1 y) (fun y => 1 - ρ y) < K / (8 * Λ ^ 2) := by
    rw [J2_swapK ha0.ne']; exact hsmall
  have hSq' := hE _ _ _ _ _ hμ0.swap hq0.swap hμ1.swap hq1.swap hρ.swap hsmall'
  obtain ⟨b, hb⟩ := hSq 2 (by norm_num) (by linarith)
  have e2 : (2:ℝ) / 2 = 1 := by norm_num
  rw [e2, mul_comm] at hb
  have ha' : 16384 ≤ a := ha1
  rcases hb with hRF | hBF
  · exact main2_redK_SB hK1 hμ0 hq0 hμ1 hq1 hρ hτ0 hτ1 hε0 hετ hε2 ha' ha2 hΛ hΛτ2 hΛa hΛτ hΛ4
      hΛ4K hKm hΛτK hSq hSq' hRF
  · -- blue-first: swap the colours
    have hqb := Col.avg hq0 hq1
    have hRF' := BlueFirst.swap hqb hBF
    rw [← avg_compl] at hRF'
    have hqq0 : (fun y => 1 - (fun y => 1 - q0 y) y) = q0 := by funext y; simp
    have hqq1 : (fun y => 1 - (fun y => 1 - q1 y) y) = q1 := by funext y; simp
    have hSq'' : ∀ X, 1 ≤ X → X ≤ Λ → ∃ c,
        RedFirst (avg (fun y => 1 - (fun y => 1 - q0 y) y) (fun y => 1 - (fun y => 1 - q1 y) y))
          (X / 2) c (ε * X)
        ∨ BlueFirst (avg (fun y => 1 - (fun y => 1 - q0 y) y) (fun y => 1 - (fun y => 1 - q1 y) y))
          (X / 2) c (ε * X) := by
      rw [hqq0, hqq1]; exact hSq
    have hM := main2_redK_SB hK1 hμ0.swap hq0.swap hμ1.swap hq1.swap hρ.swap hτ0 hτ1 hε0 hετ hε2
      ha' ha2 hΛ hΛτ2 hΛa hΛτ hΛ4 hΛ4K hKm hΛτK hSq' hSq'' hRF'
    rw [J2_swapK ha0.ne' μ0 q0 μ1 q1 ρ] at hM
    rw [hqq0, hqq1] at hM
    rcases hM with h | ⟨h1, h2 | h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h1, Or.inl h2⟩




end AxayCK
