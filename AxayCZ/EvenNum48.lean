/-
  AxayCZ.EvenNum48 — the per-pair bound `X₂ ≤ 1/48` for even c.

  Same arithmetic as `EvenNum.even_numbers`, with `a ≥ 2³⁴c⁷` (the odd case already uses this
  size, `near_numbers_P2`). Then `12cτ ≤ 12/8192` and `X₂ ≤ 1/48`, so each pair has
  `Q₋(1) ≤ 1/48`, which `rest_loss0_pay` needs.
-/
import Mathlib

noncomputable section

set_option maxHeartbeats 4000000

namespace AxayCO

theorem even_numbers48 {c h a ζ B e : ℝ} (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hζ0 : 0 ≤ ζ) (hζ : ζ * (c - 1) ≤ 1 / 100)
    (hζh : h * (ζ * (c - 1)) ≤ 1 / 30) (he0 : 0 ≤ e) (he : e ≤ 2 ^ 22 * c ^ 5 / a / 1000)
    (h1B : 1 - 2 * B ≤ 2 ^ 22 * c ^ 5 / a / 2) (_hB5 : 49 / 100 ≤ B - 5 * e)
    (hBb : (2 * (B - 5 * e)) ^ 2 ≤ (1 + ζ * (c - 1) + 12 * c * (2 ^ 22 * c ^ 5 / a))
          * (1 + a / (2 * (a / c) ^ 2))) :
    2 * max (2 * B - 1) (1 - 2 * B) + 4 * e + 5 * (2 * B / (a / c))
          + (5 / 2 + 24 * (11 / 10)) / (a / c) ≤ 1 / 48 := by
  have hc2 : 2 ≤ c := by linarith
  have ha : 2 ^ 30 * c ^ 7 ≤ a := by nlinarith [pow_pos (show (0:ℝ) < c by linarith) 7]
  have hc0 : 0 < c := by linarith
  have hh0 : 0 < h := by linarith
  have c4 : 16 ≤ c ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hc2 4; norm_num at this; linarith
  have c3p : 0 < c ^ 3 := by positivity
  have c5p : 0 < c ^ 5 := by positivity
  have c6 : 64 ≤ c ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hc2 6; norm_num at this; linarith
  have ha0 : 0 < a := by nlinarith [pow_pos hc0 7]
  -- τ and its size
  set τ := 2 ^ 22 * c ^ 5 / a with hτ
  have hτa : τ * a = 2 ^ 22 * c ^ 5 := by rw [hτ]; field_simp
  have hτ0 : 0 ≤ τ := by positivity
  have hc2τ : c ^ 2 * τ ≤ 1 / 256 := by
    have e7 : c ^ 2 * τ * a = 2 ^ 22 * c ^ 7 := by
      rw [mul_assoc, hτa]; ring
    have : c ^ 2 * τ * a ≤ 1 / 256 * a := by rw [e7]; linarith
    exact le_of_mul_le_mul_right this ha0
  have hcτ : c * τ ≤ 1 / 512 := by
    have : 2 * (c * τ) ≤ c * (c * τ) := mul_le_mul_of_nonneg_right hc2 (by positivity)
    have e : c * (c * τ) = c ^ 2 * τ := by ring
    linarith
  have hτs : τ ≤ 1 / 1024 := by
    have : 2 * τ ≤ c * τ := mul_le_mul_of_nonneg_right hc2 hτ0
    linarith
  -- 1/Λ = c/a is tiny
  have hiΛ : 1 / (a / c) = c / a := by field_simp
  have hca : c / a ≤ 1 / 2 ^ 36 := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]
    have : c * 2 ^ 36 ≤ 2 ^ 30 * c ^ 7 := by
      have e : 2 ^ 30 * c ^ 7 = 2 ^ 30 * c * c ^ 6 := by ring
      rw [e]; nlinarith
    linarith
  have hc3a : c ^ 3 / a ≤ 1 / 2 ^ 34 := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]
    have : c ^ 3 * 2 ^ 34 ≤ 2 ^ 30 * c ^ 7 := by
      have e : 2 ^ 30 * c ^ 7 = 2 ^ 30 * c ^ 3 * c ^ 4 := by ring
      rw [e]; nlinarith
    linarith
  have hca0 : 0 ≤ c / a := by positivity
  have hB0 : 0 ≤ B := by linarith
  have hB1 : B ≤ 1 := by
    -- from the squared bound below we only need a crude bound
    by_contra hcon; push Not at hcon
    have hz : ζ * (c - 1) + 12 * c * τ ≤ 1 / 100 + 12 / 512 := by linarith
    have hw : a / (2 * (a / c) ^ 2) = c ^ 2 / a / 2 := by field_simp
    have hw2 : c ^ 2 / a ≤ 1 := by
      rw [div_le_one ha0]
      have : c ^ 2 ≤ c ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hM : (1 + ζ * (c - 1) + 12 * c * τ) * (1 + a / (2 * (a / c) ^ 2)) ≤ 2 := by
      rw [hw]
      have h1 : 0 ≤ c ^ 2 / a / 2 := by positivity
      have := mul_le_mul (show 1 + ζ * (c - 1) + 12 * c * τ ≤ 1 + 1 / 100 + 12 / 512 by linarith)
        (show 1 + c ^ 2 / a / 2 ≤ 1 + 1 / 2 by linarith) (by linarith) (by norm_num)
      linarith
    have hx : 2 * (B - 5 * e) > 1 * (49 / 25) := by
      have : 5 * e ≤ 5 * (τ / 1000) := by linarith
      nlinarith
    have : (49 / 25 : ℝ) ^ 2 < (2 * (B - 5 * e)) ^ 2 := pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
    norm_num at this; linarith
  -- σ and the 1/Λ terms
  have hσ : 2 * B / (a / c) ≤ 2 * (c / a) := by
    rw [div_eq_mul_one_div, hiΛ]
    have := mul_le_mul_of_nonneg_right (show 2 * B ≤ 2 by linarith) hca0
    linarith
  have hσ0 : 0 ≤ 2 * B / (a / c) := by positivity
  have hP : 24 * (11 / 10) / (a / c) = 26.4 * (c / a) := by rw [← hiΛ]; field_simp; norm_num
  have hP2 : (5 / 2 + 24 * (11 / 10)) / (a / c) = 28.9 * (c / a) := by
    rw [← hiΛ]; field_simp; norm_num
  -- the squared bound
  set z := ζ * (c - 1) + 12 * c * τ with hz
  set w := c ^ 2 / a / 2 with hw
  have hwd : a / (2 * (a / c) ^ 2) = w := by rw [hw]; field_simp
  have hz0 : 0 ≤ z := by
    have : 0 ≤ ζ * (c - 1) := mul_nonneg hζ0 (by linarith)
    positivity
  have hw0 : 0 ≤ w := by positivity
  have hz1 : z ≤ 1 := by linarith
  rw [show 1 + ζ * (c - 1) + 12 * c * τ = 1 + z by rw [hz]; ring, hwd] at hBb
  have hx2 : 2 * (2 * (B - 5 * e)) ≤ (1 + z) * (1 + w) + 1 := by
    nlinarith [sq_nonneg (2 * (B - 5 * e) - 1)]
  have hMd : (1 + z) * (1 + w) = 1 + (z + w + z * w) := by ring
  have hzw : z * w ≤ w := by nlinarith
  have hd : max (2 * B - 1) (1 - 2 * B) ≤ (z + 2 * w) / 2 + 10 * e + τ / 2 := by
    apply max_le
    · nlinarith
    · have : 0 ≤ (z + 2 * w) / 2 + 10 * e := by positivity
      linarith
  -- w is tiny
  have hwc : h * w ≤ c ^ 3 / a := by
    rw [hw]
    have e1 : h * (c ^ 2 / a / 2) = (h / 2) * (c ^ 2 / a) := by ring
    have e2 : c ^ 3 / a = c * (c ^ 2 / a) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hw' : w ≤ c ^ 3 / a := by
    have : w ≤ h * w := le_mul_of_one_le_left hw0 hh
    linarith
  have hhz : h * z ≤ 1 / 30 + 6 / 256 := by
    have e1 : h * z = h * (ζ * (c - 1)) + 6 * (c ^ 2 * τ) := by rw [hz, hch]; ring
    rw [e1]; linarith
  have hhτ : h * τ ≤ 1 / 1024 := by
    have : h * τ = (c * τ) / 2 := by rw [hch]; ring
    linarith
  have hhe : h * e ≤ 1 / 1024 / 1000 := by
    have := mul_le_mul_of_nonneg_left he hh0.le
    have e1 : h * (τ / 1000) = (h * τ) / 1000 := by ring
    linarith
  have hhca : h * (c / a) ≤ c ^ 3 / a := by
    have e1 : c ^ 3 / a = c ^ 2 * (c / a) := by ring
    rw [e1]
    have : h ≤ c ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hca0
  have hc2τ' : c ^ 2 * τ ≤ 1 / 4096 := by
    have e7 : c ^ 2 * τ * a = 2 ^ 22 * c ^ 7 := by
      rw [mul_assoc, hτa]; ring
    have : c ^ 2 * τ * a ≤ 1 / 4096 * a := by rw [e7]; linarith
    exact le_of_mul_le_mul_right this ha0
  have hcτ' : c * τ ≤ 1 / 8192 := by
    have : 2 * (c * τ) ≤ c * (c * τ) := mul_le_mul_of_nonneg_right hc2 (by positivity)
    have e : c * (c * τ) = c ^ 2 * τ := by ring
    linarith
  rw [hP2]
  have : (z + 2 * w) / 2 ≤ (1 / 100 + 12 / 8192 + 2 / 2 ^ 34) / 2 := by
    have : z ≤ 1 / 100 + 12 / 8192 := by rw [hz]; nlinarith
    linarith
  have : e ≤ 1 / 1024 / 1000 := by linarith
  linarith

end AxayCO
