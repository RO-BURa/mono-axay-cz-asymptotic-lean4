/-
  Even c, self side: the threshold window of the two self classes and the assembly of the
  second-order self bound for their mean colouring.
-/
import AxayCZ.SOEvenS

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a Λ θ : ℝ}

/-- **The threshold window for the two self classes.** A red-first threshold `b` of the mean
  (error `e ≤ 1/32768`) lies in `(15/32, Λ/16)` unless `JSelf2 ≥ θ/(16a)`. -/
theorem self_window_even (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 1048576 ≤ a) (hΛ : 4096 ≤ Λ)
    (hΛa : 2 * Λ ≤ a) (hΛ2 : 1024 * a ≤ Λ ^ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {b e : ℝ}
    (hRF : RedFirst (avg q0 q1) (Λ / 2) b e) (he : e ≤ 1 / 32768)
    (hJ : JSelf2 a Λ θ μ0 q0 μ1 q1 < θ / (16 * a)) :
    15 / 32 < b ∧ b < Λ / 16 := by
  have hq : Col (avg q0 q1) := Col.avg hq0 hq1
  set q := avg q0 q1 with hqdef
  obtain ⟨hb0, hbY, hAB⟩ := hRF
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hA : 0 ≤ b - Q q b := by have := Q_le hq hb0; linarith
  have hB : 0 ≤ Q q (Λ / 2) - Q q b := by have := Q_mono hq hbY; linarith
  have he0 : 0 ≤ e := by linarith
  have hAe : b - Q q b ≤ e := by linarith
  have hBe : Q q (Λ / 2) - Q q b ≤ e := by linarith
  -- the Lemma R bound beats θ/(16a)
  have hRbig : θ / (16 * a) ≤ θ * ((Λ / 16) ^ 2 / (64 * a ^ 2)) := by
    have e1 : θ * ((Λ / 16) ^ 2 / (64 * a ^ 2)) = θ * Λ ^ 2 / (16384 * a ^ 2) := by
      field_simp; ring
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : θ * (1024 * a) ≤ θ * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ2 hθ0.le
    have h2 : θ * (16384 * a ^ 2) = 16 * a * (θ * (1024 * a)) := by ring
    have h3 : θ * Λ ^ 2 * (16 * a) = 16 * a * (θ * Λ ^ 2) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨?_, ?_⟩
  · by_contra hlo
    push Not at hlo
    rcases lt_or_ge b (1 / 2048) with hsmall | hb1
    · -- tiny threshold: Lemma R for the swapped colours
      have hQL : Q q (Λ / 16) ≤ b + e := by
        have := Q_mono hq (show Λ / 16 ≤ Λ / 2 by linarith)
        have := Q_le hq hb0
        linarith
      have hblL : Λ / 16 - Q (fun y => 1 - q y) (Λ / 16) ≤ Λ / 16 / 32 := by
        rw [Q_compl q hq]
        have : (1:ℝ) / 2048 + 1 / 16384 ≤ Λ / 16 / 32 := by
          rw [div_div, le_div_iff₀ (by norm_num)]; linarith
        linarith
      have hbl16 : 1 / 16 - Q (fun y => 1 - q y) (1 / 16) ≤ 1 / 1024 := by
        rw [Q_compl q hq]
        have := Q_mono hq (show (1:ℝ) / 16 ≤ Λ / 2 by linarith)
        have := Q_le hq hb0
        linarith
      have hR := self_lemmaR2 (θ := θ) hμ0.swap hq0.swap hμ1.swap hq1.swap (by linarith)
        (by linarith) hΛa hθ0.le hθ1 le_rfl (by linarith)
        (by rw [avg_compl, ← hqdef]; exact hblL) (by rw [avg_compl, ← hqdef]; exact hbl16)
      rw [JSelf2_swap ha0.ne'] at hR
      linarith
    · -- intermediate threshold: Lemma H with e' = 2e + 1/a, per class
      set e' := 2 * e + 1 / a with he'
      have hia : 0 < 1 / a := by positivity
      have hia2 : 1 / a ≤ 1 / 1048576 := by
        rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      have he'0 : 0 < e' := by linarith
      have he'1 : e' ≤ 1 / 8192 := by linarith
      have p1 := Q_avg hq0 hq1 b
      have p2 := Q_avg hq0 hq1 (Λ / 2)
      have p3 := Q_le hq0 hb0
      have p4 := Q_le hq1 hb0
      have p5 := Q_mono hq0 hbY
      have p6 := Q_mono hq1 hbY
      rw [← hqdef] at p1 p2
      have hb1' : b ≤ 1 := by linarith
      have hbl0 : b - Q (rd a μ0 q0) b ≤ e' := by
        have := blue_rd_le ha1 hμ0 hq0 hb0
        have : b / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
        linarith
      have hbl1 : b - Q (rd a μ1 q1) b ≤ e' := by
        have := blue_rd_le ha1 hμ1 hq1 hb0
        have : b / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
        linarith
      have hrd0 : Q (rd a μ0 q0) 1 - Q (rd a μ0 q0) b ≤ e' := by
        have := red_rd_le ha1 hμ0 hq0 hb1'
        have : (1 - b) / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
        have := Q_mono hq0 (show (1:ℝ) ≤ Λ / 2 by linarith)
        linarith
      have hrd1 : Q (rd a μ1 q1) 1 - Q (rd a μ1 q1) b ≤ e' := by
        have := red_rd_le ha1 hμ1 hq1 hb1'
        have : (1 - b) / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
        have := Q_mono hq1 (show (1:ℝ) ≤ Λ / 2 by linarith)
        linarith
      have hmlo : 1 / 2048 ≤ min b (1 / 2 - b - e') := le_min hb1 (by linarith)
      have hm : 4 * e' ≤ min b (1 / 2 - b - e') := by linarith
      have hbΛ : b / Λ ≤ 1 / 4096 := by
        rw [div_le_div_iff₀ hΛ0 (by norm_num)]; nlinarith
      have hYlo : 1 / 32 ≤ 1 - (2 * b + 4 * e') - b / Λ := by linarith
      have hH := self_lemmaH2 (θ := θ) hμ0 hq0 hμ1 hq1 (by linarith) (by linarith) hΛa hθ0.le hθ1
        (by linarith) he'0 hbl0 hrd0 hbl1 hrd1 hm (by linarith)
      -- both parts of the minimum are at least 1/(16a)
      have hx1 : 1 / (16 * a) ≤ (min b (1 / 2 - b - e')) ^ 2 / 4 := by
        have := pow_le_pow_left₀ (by norm_num) hmlo 2
        have : 1 / (16 * a) ≤ 1 / 16777216 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith
      have hx2 : 1 / (16 * a) ≤ min ((b - e') * (2 * Λ / a)) (2 * e') * (1 - (2 * b + 4 * e') - b / Λ) := by
        have hk : 2 / a ≤ min ((b - e') * (2 * Λ / a)) (2 * e') := by
          apply le_min
          · have h1 : (3:ℝ) / 8192 ≤ b - e' := by linarith
            have h2 : 2 / a ≤ (3 / 8192) * (2 * Λ / a) := by
              rw [show (3:ℝ) / 8192 * (2 * Λ / a) = (6 * Λ / 8192) / a by ring]
              exact div_le_div_of_nonneg_right (by linarith) ha0.le
            have h3 : (3 / 8192) * (2 * Λ / a) ≤ (b - e') * (2 * Λ / a) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            linarith
          · have : 2 / a = 2 * (1 / a) := by ring
            linarith
        have h2a : 0 ≤ 2 / a := by positivity
        have := mul_le_mul hk hYlo (by norm_num) (le_trans h2a hk)
        have e1 : 2 / a * (1 / 32) = 1 / (16 * a) := by field_simp; ring
        linarith
      have hmin := le_min hx1 hx2
      have := mul_le_mul_of_nonneg_left hmin hθ0.le
      have e2 : θ * (1 / (16 * a)) = θ / (16 * a) := by ring
      linarith
  · by_contra hhi
    push Not at hhi
    have hblL : Λ / 16 - Q q (Λ / 16) ≤ Λ / 16 / 32 := by
      have := Asym.blue_mono hq hhi
      have : (1:ℝ) / 16384 ≤ Λ / 16 / 32 := by
        rw [div_div, le_div_iff₀ (by norm_num)]; linarith
      linarith
    have hbl16 : 1 / 16 - Q q (1 / 16) ≤ 1 / 1024 := by
      have := Asym.blue_mono hq (show (1:ℝ) / 16 ≤ b by linarith)
      linarith
    have hR := self_lemmaR2 (θ := θ) hμ0 hq0 hμ1 hq1 (by linarith) (by linarith) hΛa hθ0.le hθ1
      le_rfl (by linarith) hblL hbl16
    linarith

end AxayCK
