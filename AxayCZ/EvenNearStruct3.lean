/-
  AxayCZ.EvenNearStruct3 — `even_near_struct2` with the lower bound `48/100 ≤ b` kept as well.
  `even_branch` also gives `B − b ≤ 2(e + B/a) + 2M/Λ`, and `B ≥ 49/100 + 5e`.
  `even_branch` gives `b − B ≤ 2(e + B/a) + 2M/Λ`; with `2B ≤ 21/20` and `e ≤ τ/1000` this is
  `b ≤ 53/100`, which the middle range of the T₂ ledger needs (`SOEps2Even`).
-/
import AxayCZ.EvenNearStruct

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

set_option maxHeartbeats 4000000 in
/-- **Structure of a near-optimal even colouring.** -/
theorem even_near_struct3 {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha : 2 ^ 30 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ B e : ℝ, 49 / 100 ≤ B - 5 * e ∧ 0 ≤ e ∧ 40 * e ≤ B ∧ 2 * B ≤ 1 + 1 / 20
      ∧ (2 * (B - 5 * e)) ^ 2 ≤ (1 + ζ * ((c:ℝ) - 1) + 12 * c * (2 ^ 22 * (c:ℝ) ^ 5 / a))
          * (1 + a / (2 * ((a:ℝ) / c) ^ 2))
      ∧ 1 - 2 * B ≤ 2 ^ 22 * (c:ℝ) ^ 5 / a / 2 ∧ e ≤ 2 ^ 22 * (c:ℝ) ^ 5 / a / 1000
      ∧ (∀ j ∈ Finset.Ico 1 h, ((a:ℝ) / c) ^ 2 * (c * LPe ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) ≤ 11 / 10)
      ∧ ((∃ b γ, RedFirst (AxayC2.avg (qC a c c (c * m) col) (qC a c h (c * m) col))
              ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c))
            ∧ Q (AxayC2.avg (rd a (muC a c c (c * m) col) (qC a c c (c * m) col))
                (rd a (muC a c h (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ b - (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ≤ γ
            ∧ γ ≤ b + (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ∧ b ≤ 53 / 100 ∧ 48 / 100 ≤ b
            ∧ ∀ j ∈ Finset.Ico 1 h, CoarsePE ((a:ℝ) / c) e B (max (2 * B - 1) (1 - 2 * B)) (11 / 10)
              (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
        ∨ (∃ b γ, RedFirst (AxayC2.avg (fun y => 1 - qC a c c (c * m) col y)
                (fun y => 1 - qC a c h (c * m) col y)) ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c))
            ∧ Q (AxayC2.avg (rd a (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - qC a c c (c * m) col y))
                (rd a (fun y => 1 - muC a c h (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)))
                (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ b - (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ≤ γ
            ∧ γ ≤ b + (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ∧ b ≤ 53 / 100 ∧ 48 / 100 ≤ b
            ∧ ∀ j ∈ Finset.Ico 1 h, CoarsePE ((a:ℝ) / c) e B (max (2 * B - 1) (1 - 2 * B)) (11 / 10)
              (fun x => 1 - rC a c j (c * m) col x) (fun x => 1 - rC a c (c - j) (c * m) col x))) := by
  obtain ⟨B, e, hB5, he0, he40, -, h2B, hBb, h1B, heτ, hLP, hbr⟩ :=
    even_near_coarse hco hch hh ha hm col hζ0 hζ hN
  have hJ := even_JK_small hco hch hh ha col hζ hN
  have hc2n : 2 ≤ c := by omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc2n
  have hc0 : (0:ℝ) < c := by linarith
  have har7 : (2:ℝ) ^ 30 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha
  have hc27 : (c:ℝ) ^ 2 ≤ (c:ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc2 : (4:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have ha2000 : 2000 * (c:ℝ) ^ 2 ≤ a := by nlinarith
  have ha4000 : (4000:ℝ) ≤ a := by nlinarith
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 30 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have ha1 : (1:ℝ) ≤ a := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛc : 2000 * (c:ℝ) ≤ Λ := by
    rw [hΛ, le_div_iff₀ hc0]; nlinarith
  have hΛ8 : (8:ℝ) ≤ Λ := by nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hMΛ : 2 * (c:ℝ) / Λ ≤ 1 / 1000 := by
    rw [div_le_iff₀ hΛ0]; linarith
  have hM : (1:ℝ) ≤ c := by linarith
  have hB1 : 49 / 100 ≤ B := by linarith
  have hB2 : 2 * B ≤ 21 / 20 := by linarith
  have he : e ≤ 1 / 100 := by linarith
  have hτ1 : 2 ^ 22 * (c:ℝ) ^ 5 / a ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : (c:ℝ) ^ 5 ≤ (c:ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have heS : e ≤ 1 / 1000 := by linarith
  have hBa : B / a ≤ 1 / 1000 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hb53 : ∀ {b : ℝ}, b - B ≤ 2 * (e + B / a) + 2 * (c:ℝ) / Λ → b ≤ 53 / 100 := by
    intro b hbB; linarith
  have hb48 : ∀ {b : ℝ}, B - b ≤ 2 * (e + B / a) + 2 * (c:ℝ) / Λ → 48 / 100 ≤ b := by
    intro b hbB; linarith
  have hμc := col_muC a c c (c * m) col
  have hqc := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hμh := col_muC a c h (c * m) col
  have hqh := col_qC hco hh (by omega) hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hrc : Col (rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col)) := Col.rd ha1 hμc hqc
  have hrh : Col (rd (a:ℝ) (muC a c h (c * m) col) (qC a c h (c * m) col)) := Col.rd ha1 hμh hqh
  rcases hbr with ⟨h0a, h0b, h1a, h1b, hP⟩ | ⟨h0a, h0b, h1a, h1b, hP⟩
  · unfold rC at h0a h0b h1a h1b
    obtain ⟨b, γ, hRF, hbB, hBb', hγ, hγ1, hγ2, hg1, hg2⟩ := even_branch ha4000 hμc hqc hμh hqh hν hΛ8 hM
      hMΛ hJ hB1 hB2 he0 he h0a h0b h1a h1b
    exact ⟨B, e, hB5, he0, he40, h2B, hBb, h1B, heτ, hLP, Or.inl ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hb53 hbB, hb48 hBb', hP⟩⟩
  · unfold rC at h0a h0b h1a h1b
    have hJ' : AxayCK.JK (a:ℝ) Λ (fun y => 1 - muC a c c (c * m) col y)
        (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - muC a c h (c * m) col y)
        (fun y => 1 - qC a c h (c * m) col y) (fun y => 1 - ccG a c m col y)
        ≤ c / (8 * Λ ^ 2) := by
      rw [AxayCK.J2_swapK (by linarith)]; exact hJ
    have k0a : B - Q (rd (a:ℝ) (fun y => 1 - muC a c c (c * m) col y)
        (fun y => 1 - qC a c c (c * m) col y)) B ≤ e := by
      rw [rd_compl, Q_one_sub hrc]; linarith
    have k0b : Q (rd (a:ℝ) (fun y => 1 - muC a c c (c * m) col y)
        (fun y => 1 - qC a c c (c * m) col y)) (2 * B)
        - Q (rd (a:ℝ) (fun y => 1 - muC a c c (c * m) col y)
        (fun y => 1 - qC a c c (c * m) col y)) B ≤ e := by
      rw [rd_compl, Q_one_sub hrc, Q_one_sub hrc]; linarith
    have k1a : B - Q (rd (a:ℝ) (fun y => 1 - muC a c h (c * m) col y)
        (fun y => 1 - qC a c h (c * m) col y)) B ≤ e := by
      rw [rd_compl, Q_one_sub hrh]; linarith
    have k1b : Q (rd (a:ℝ) (fun y => 1 - muC a c h (c * m) col y)
        (fun y => 1 - qC a c h (c * m) col y)) (2 * B)
        - Q (rd (a:ℝ) (fun y => 1 - muC a c h (c * m) col y)
        (fun y => 1 - qC a c h (c * m) col y)) B ≤ e := by
      rw [rd_compl, Q_one_sub hrh, Q_one_sub hrh]; linarith
    obtain ⟨b, γ, hRF, hbB, hBb', hγ, hγ1, hγ2, hg1, hg2⟩ := even_branch ha4000 hμc.compl hqc.compl
      hμh.compl hqh.compl hν.compl hΛ8 hM hMΛ hJ' hB1 hB2 he0 he k0a k0b k1a k1b
    exact ⟨B, e, hB5, he0, he40, h2B, hBb, h1B, heτ, hLP, Or.inr ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hb53 hbB, hb48 hBb', hP⟩⟩

end AxayCO
