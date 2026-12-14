/-
  AxayCZ.AllCOddNear6 — the near-optimal structure for odd c with everything the final assembly
  uses in one statement: threshold `b ∈ [0.48, 0.53]`, `|γ − b| ≤ 9c²/a`, `X₁ ≤ 1/(128h)` and the
  stronger `h·X₂ ≤ 1/48` (from `near_numbers_P2R`, under `a ≥ 2³⁴c⁷`, `h ζ (2c − 1) ≤ 1/100`).
-/
import AxayCZ.AllCOddCaseC
import AxayCZ.AllCOddNear5R
import AxayCZ.AllCOddNum2R
/-
Prepared with an AI Assistant.

A copy of `AxayCZ/AllCOddNear6.lean` in which the lemma `near_numbers` of `AllCOddNum` is named
`near_numbers_oddR`, so that these results can be imported together with `AxayCZ.CleanNear`
(which has its own `near_numbers`). Every mention of that name is changed; nothing else is.
-/


open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

set_option maxHeartbeats 4000000 in
theorem odd_near_fullR {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ B X₁ X₂ : ℝ, X₁ ≤ 1 / (128 * h) ∧ (h:ℝ) * X₂ ≤ 1 / 48
      ∧ ((∃ b γ, RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c))
            ∧ Q (rd a (muC a c c (c * m) col) (qC a c c (c * m) col)) (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ γ - b ≤ 9 * (c:ℝ) ^ 2 / a ∧ b - γ ≤ 9 * (c:ℝ) ^ 2 / a
            ∧ 48 / 100 ≤ b ∧ b ≤ 53 / 100
            ∧ ∀ j ∈ Finset.Ico 1 (h + 1),
              CoarseQR ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
        ∨ (∃ b γ, RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
                (2 * (2 * c) / ((a:ℝ) / c))
            ∧ Q (rd a (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - qC a c c (c * m) col y))
                (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ γ - b ≤ 9 * (c:ℝ) ^ 2 / a ∧ b - γ ≤ 9 * (c:ℝ) ^ 2 / a
            ∧ 48 / 100 ≤ b ∧ b ≤ 53 / 100
            ∧ ∀ j ∈ Finset.Ico 1 (h + 1),
              CoarseQR ((a:ℝ) / c) B X₁ X₂
                (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
                (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
                  (fun x => 1 - qC a c (c - j) (c * m) col x)))) := by
  have hc7N : 2 ^ 30 * c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.mul_le_mul_right _ (by norm_num)
  have ha : 2 ^ 30 * c ^ 7 ≤ a := le_trans hc7N ha34
  have hζh30 : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 30 := by linarith
  obtain ⟨B, hB1, h2B, hBb, hbr⟩ := odd_near_coarse hco hch hc3 ha hm col hζ0 hζ hN
  have hchr : (c:ℝ) = 2 * (h:ℝ) + 1 := by exact_mod_cast hch
  have hcr' : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have har' : (2:ℝ) ^ 30 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha
  have har34 : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  obtain ⟨n1, -, -⟩ := near_numbers_oddR hchr hcr' har' hζ0 hζ hζh30 hB1 hBb
  have n4 := near_numbers_P2R hchr hcr' har34 hζ0 hζ hζh hB1 hBb
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have har7 : (2:ℝ) ^ 30 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha
  have hc0 : (0:ℝ) < c := by linarith
  have hc5 := pow_pos hc0 5
  have hc7 := pow_pos hc0 7
  have hc79 : 9 * (c:ℝ) ^ 5 ≤ (c:ℝ) ^ 7 := by
    have e7 : (c:ℝ) ^ 7 = (c:ℝ) ^ 5 * c ^ 2 := by ring
    have h1 : (9:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
    rw [e7]; nlinarith
  have hc27 : 9 * (c:ℝ) ^ 2 ≤ (c:ℝ) ^ 7 := by
    have e7 : (c:ℝ) ^ 7 = (c:ℝ) ^ 2 * c ^ 5 := by ring
    have h1 : (9:ℝ) ≤ (c:ℝ) ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hcr 5]
    rw [e7]; nlinarith [sq_nonneg (c:ℝ)]
  have ha0 : (0:ℝ) < a := by nlinarith
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 30 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have haΛ : (a:ℝ) = c * Λ := by rw [hΛ]; field_simp
  have ha4000 : (4000:ℝ) ≤ a := by nlinarith
  have h4c : 4000 * (c:ℝ) ^ 2 ≤ a := by nlinarith
  have hΛ0 : 0 < Λ := by positivity
  have hΛ8 : 8 ≤ Λ := by
    rw [hΛ, le_div_iff₀ hc0]; nlinarith
  have hMΛ : 2 * (2 * (c:ℝ)) / Λ ≤ 1 / 1000 := by
    rw [div_le_iff₀ hΛ0]
    have : 4000 * (c:ℝ) ≤ Λ := by rw [hΛ, le_div_iff₀ hc0]; nlinarith
    linarith
  have hM : (1:ℝ) ≤ 2 * c := by linarith
  -- small parameters
  set τv : ℝ := 2 ^ 22 * (c:ℝ) ^ 5 / a with hτv
  set εv : ℝ := τv / (65536 * (2 * c - 1)) with hεv
  have hτ0 : 0 ≤ τv := by positivity
  have hτ1 : τv ≤ 1 / 1000 := by
    rw [hτv, div_le_iff₀ ha0]; nlinarith
  have hK0 : (0:ℝ) < 65536 * (2 * c - 1) := by nlinarith
  have hε0 : 0 ≤ εv := by positivity
  have hε1 : εv ≤ 1 / 100000 := by
    rw [hεv, div_le_iff₀ hK0]; nlinarith
  have hεv' : 2 ^ 22 * (c:ℝ) ^ 5 / a / (65536 * (2 * c - 1)) = εv := rfl
  have hBlo : 49 / 100 ≤ B := by
    have : 49 / 100 ≤ (1 - 12 * εv) * (1 / 2 - τv / 8) := by nlinarith [mul_nonneg hε0 hτ0]
    linarith
  have hB2 : 2 * B ≤ 21 / 20 := by linarith
  have hδ0 : 0 ≤ 5 * εv * B := by positivity
  have hδ : 5 * εv * B ≤ 1 / 1000 := by nlinarith
  -- the self ledger is small
  have hcol : ∀ j ∈ Finset.Ico 1 (h + 1), Col (muC a c j (c * m) col) ∧ Col (qC a c j (c * m) col)
      ∧ Col (muC a c (c - j) (c * m) col) ∧ Col (qC a c (c - j) (c * m) col) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨col_muC a c j (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col,
      col_muC a c (c - j) (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col⟩
  have hc1 : (1:ℝ) ≤ c := by linarith
  have hμc := col_muC a c c (c * m) col
  have hqc := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hrcc : Col (rC a c c (c * m) col) := col_rC hco (by omega) le_rfl hca ha2 (c * m) col
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), LP Λ c (muC a c j (c * m) col)
      (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    exact LP_nonneg hc1 h1 h3 hν hrcc (Col.rd (by linarith) h1 h2) (Col.rd (by linarith) h3 h4)
      hΛ0.le
  set JKv := AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
    (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col) with hJKv
  have hJ : JKv ≤ 2 * c / (8 * Λ ^ 2) := by
    have k1 : (1 / (c:ℝ)) * JKv ≤ (1 + ζ) * (2 * c - 1) / (8 * c * Λ ^ 2) := by linarith
    have k2 : JKv = c * ((1 / (c:ℝ)) * JKv) := by field_simp
    have k3 : (c:ℝ) * ((1 + ζ) * (2 * c - 1) / (8 * c * Λ ^ 2))
        = (1 + ζ) * (2 * c - 1) / (8 * Λ ^ 2) := by field_simp
    have k4 : JKv ≤ (1 + ζ) * (2 * c - 1) / (8 * Λ ^ 2) := by
      rw [k2, ← k3]; exact mul_le_mul_of_nonneg_left k1 hc0.le
    have k5 : (1 + ζ) * (2 * c - 1) / (8 * Λ ^ 2) ≤ 2 * c / (8 * Λ ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    linarith
  have hκc : ∀ b : ℝ, b ≤ 53 / 100 →
      2 * (2 * (2 * (c:ℝ)) / Λ) + 2 * b / a ≤ 9 * (c:ℝ) ^ 2 / a := by
    intro b hb
    have e1 : 2 * (2 * (2 * (c:ℝ)) / Λ) = 8 * (c:ℝ) ^ 2 / a := by
      rw [hΛ]; field_simp; ring
    have hc9 : (9:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
    have e2 : 2 * b / a ≤ (c:ℝ) ^ 2 / a := by
      apply div_le_div_of_nonneg_right _ ha0.le; linarith
    have e3 : 8 * (c:ℝ) ^ 2 / a + (c:ℝ) ^ 2 / a = 9 * (c:ℝ) ^ 2 / a := by ring
    linarith
  rcases hbr with ⟨hBS, hP⟩ | ⟨hBS, hP⟩
  · obtain ⟨b, γ, hRF, hb1, hb1', hγ, hγ1, hγ2, hk1, hk2⟩ := branch_struct2 ha4000 hμc hqc hν hΛ8 hM
      hMΛ hJ hBlo hB2 hδ0 hδ hBS
    have hk := hκc b (by linarith)
    exact ⟨B, _, _, n1, n4, Or.inl ⟨b, γ, hRF, hγ, hγ1, hγ2, by linarith, by linarith, by linarith,
      by linarith, fun j hj => coarseP_QR (hP j hj) le_rfl le_rfl⟩⟩
  · have hJ' : AxayCK.JK (a:ℝ) Λ (fun y => 1 - muC a c c (c * m) col y)
        (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - muC a c c (c * m) col y)
        (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - ccG a c m col y)
        ≤ 2 * c / (8 * Λ ^ 2) := by
      rw [AxayCK.J2_swapK ha0.ne']; exact hJ
    obtain ⟨b, γ, hRF, hb1, hb1', hγ, hγ1, hγ2, hk1, hk2⟩ := branch_struct2 ha4000 hμc.swap hqc.swap
      hν.swap hΛ8 hM hMΛ hJ' hBlo hB2 hδ0 hδ hBS
    have hk := hκc b (by linarith)
    exact ⟨B, _, _, n1, n4, Or.inr ⟨b, γ, hRF, hγ, hγ1, hγ2, by linarith, by linarith, by linarith,
      by linarith, fun j hj => coarseP_QR (hP j hj) le_rfl le_rfl⟩⟩

end AxayCO
