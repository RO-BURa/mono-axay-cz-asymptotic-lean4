/-
  AxayCZ.AllCOddNum2 — (P2″) with room to spare.

  The T₂ ledger (`SOT2Ledger`, `SOT2Mid`) uses the pair count on `[7/6, 2]`, which needs
  `2ΣQ₋(1) ≤ 1/6 − ε₂`. `near_numbers_oddR` gives `ΣQ₋(1) ≤ 1/12`, with no room. Under the stronger
  `a ≥ 2³⁴c⁷` and `h ζ (2c − 1) ≤ 1/100` the same arithmetic gives `h·X₂ ≤ 1/48`, so
  `2ΣQ₋(1) ≤ 1/24` and `ε₂ ≤ 1/8` is enough.
-/
import AxayCZ.AllCOddNumR
/-
Prepared with an AI Assistant.

A copy of `AxayCZ/AllCOddNum2.lean` in which the lemma `near_numbers` of `AllCOddNum` is named
`near_numbers_oddR`, so that these results can be imported together with `AxayCZ.CleanNear`
(which has its own `near_numbers`). Every mention of that name is changed; nothing else is.
-/


noncomputable section

set_option maxHeartbeats 4000000

namespace AxayCO

theorem near_numbers_P2R {c h a ζ B : ℝ} (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hζh : h * (ζ * (2 * c - 1)) ≤ 1 / 100)
    (hB1 : (1 - 12 * (2 ^ 22 * c ^ 5 / a / (65536 * (2 * c - 1))))
          * (1 / 2 - 2 ^ 22 * c ^ 5 / a / 8) ≤ B)
    (hBb : (2 * B * (1 - 50 * (2 ^ 22 * c ^ 5 / a / (65536 * (2 * c - 1))) - 5 / a)) ^ 2
          ≤ (1 + ζ * (2 * c - 1) + 48 * h * (2 ^ 22 * c ^ 5 / a)) * (1 + a / (2 * (a / c) ^ 2))) :
    let ε := 2 ^ 22 * c ^ 5 / a / (65536 * (2 * c - 1))
    let τ := 2 ^ 22 * c ^ 5 / a
    let Λ := a / c
    h * (2 * (max (2 * B - 1) 0 + 12 * ε + τ / 4) + 4 * (5 * ε * B + B / a)
          + 5 * (2 * B / Λ) + (5 / 2 + 24 * (11 / 20)) / Λ) ≤ 1 / 48 := by
  have hc7p : 0 < c ^ 7 := pow_pos (by linarith) 7
  have ha : 2 ^ 30 * c ^ 7 ≤ a := by nlinarith
  intro ε τ Λ
  have hc0 : 0 < c := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hhc : 2 * h ≤ c := by linarith
  have c2 : 9 ≤ c ^ 2 := by nlinarith
  have c5 : 0 < c ^ 5 := by positivity
  have c7 : c ^ 7 = c ^ 2 * c ^ 5 := by ring
  have c7' : c ^ 7 = c * c ^ 6 := by ring
  have c6 : 729 ≤ c ^ 6 := by
    have : (3:ℝ) ^ 6 ≤ c ^ 6 := pow_le_pow_left₀ (by norm_num) hc3 6
    norm_num at this; linarith
  have ha0 : 0 < a := by nlinarith [pow_pos hc0 7]
  have hΛ : Λ = a / c := rfl
  -- basic smallness
  have hτa : τ * a = 2 ^ 22 * c ^ 5 := by show 2 ^ 22 * c ^ 5 / a * a = _; field_simp
  have hτ0 : 0 ≤ τ := by positivity
  have hτc : 256 * c ^ 2 * τ ≤ 1 := by
    have : 256 * c ^ 2 * τ * a ≤ 1 * a := by
      have e : 256 * c ^ 2 * τ * a = 2 ^ 30 * c ^ 7 := by
        rw [mul_assoc, hτa, c7]; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right this ha0
  have hτ1 : τ ≤ 1 / 2304 := by nlinarith
  have hK5 : 5 ≤ 2 * c - 1 := by linarith
  have hεdef : ε = τ / (65536 * (2 * c - 1)) := rfl
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hετ : ε ≤ τ / 327680 := by
    rw [hεdef]; apply div_le_div_of_nonneg_left hτ0 (by norm_num); nlinarith
  have hca : c * (2 ^ 30 * 729) ≤ a := by nlinarith
  have hcaR : c / a ≤ 1 / (2 ^ 30 * 729) := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hc2a : c ^ 2 * (2 ^ 30 * 243) ≤ a := by
    have : c ^ 2 * 243 ≤ c ^ 7 := by
      rw [c7]; have : (243:ℝ) ≤ c ^ 5 := by
        have : (3:ℝ) ^ 5 ≤ c ^ 5 := pow_le_pow_left₀ (by norm_num) hc3 5
        norm_num at this; linarith
      nlinarith
    nlinarith
  have hc2aR : c ^ 2 / a ≤ 1 / (2 ^ 30 * 243) := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have h1a : 1 / a ≤ c / a := div_le_div_of_nonneg_right (by linarith) ha0.le
  have hiΛ : 1 / Λ = c / a := by rw [hΛ]; field_simp
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hca0 : 0 ≤ c / a := by positivity
  -- B bounds
  have hk : 99 / 100 ≤ 1 - 50 * ε - 5 / a := by
    have : 5 / a ≤ 5 * (c / a) := by
      have := h1a; have e : 5 / a = 5 * (1 / a) := by ring
      rw [e]; linarith
    have : ε ≤ 1 / 10 ^ 8 := by nlinarith
    nlinarith
  have hk1 : 1 - 50 * ε - 5 / a ≤ 1 := by
    have : 0 ≤ 5 / a := by positivity
    linarith
  have hBlo : 49 / 100 ≤ B := by
    have : 49 / 100 ≤ (1 - 12 * ε) * (1 / 2 - τ / 8) := by nlinarith [mul_nonneg hε0 hτ0]
    exact this.trans hB1
  have hB0 : 0 ≤ B := by linarith
  have haΛ : a / (2 * (a / c) ^ 2) = c ^ 2 / a / 2 := by field_simp
  have hcτ' : c * (c * τ) ≤ 1 / 256 := by
    have e : c * (c * τ) = c ^ 2 * τ := by ring
    rw [e]; linarith
  have h48 : 48 * h * τ ≤ 24 * c * τ := by
    have := mul_le_mul_of_nonneg_right hhc hτ0
    linarith
  have hhτ : 48 * h * τ ≤ 3 / 32 / c := by
    rw [le_div_iff₀ hc0]
    have := mul_le_mul_of_nonneg_right h48 hc0.le
    nlinarith
  have hhτ' : 48 * h * τ ≤ 1 / 32 := by
    have : 3 / 32 / c ≤ 1 / 32 := by rw [div_le_iff₀ hc0]; nlinarith
    linarith
  have hh2τ : h * (48 * h * τ) ≤ 12 / 256 := by
    have : h * (48 * h * τ) ≤ 12 * c ^ 2 * τ := by nlinarith
    nlinarith
  set M := (1 + ζ * (2 * c - 1) + 48 * h * τ) * (1 + a / (2 * (a / c) ^ 2)) with hMdef
  have hs : a / (2 * (a / c) ^ 2) ≤ 1 / (2 ^ 31 * 243) := by
    rw [haΛ]; have := hc2aR; linarith
  have hs0 : 0 ≤ a / (2 * (a / c) ^ 2) := by positivity
  have hM : M ≤ 11 / 10 := by
    rw [hMdef]; nlinarith
  have hD := twoB_sub_oneR hB0 hk hk1 hM hBb
  have hB2 : B ≤ 53 / 100 := by nlinarith
  -- M − 1
  have hM1 : M - 1 ≤ ζ * (2 * c - 1) + 48 * h * τ + 2 * (a / (2 * (a / c) ^ 2)) := by
    rw [hMdef]; nlinarith
  have hDm : max (2 * B - 1) 0 ≤ (ζ * (2 * c - 1) + 48 * h * τ + 2 * (a / (2 * (a / c) ^ 2))) / 2
      + 109 / 100 * (50 * ε + 5 / a) := by
    apply max_le
    · linarith
    · have : 0 ≤ ζ * (2 * c - 1) := by positivity
      have : 0 ≤ 48 * h * τ := by positivity
      have : 0 ≤ 5 / a := by positivity
      nlinarith
  -- small leftovers, in terms of q := c / a
  have hσ : 2 * B / Λ = 2 * B * (c / a) := by rw [hΛ]; field_simp
  have hiΛ' : (1:ℝ) / Λ = c / a := hiΛ
  have hca0' : 0 ≤ 1 / a := by positivity
  have pB1 := mul_le_mul_of_nonneg_right hB2 hca0
  have pB2 := mul_le_mul_of_nonneg_left hB2 hε0
  have pB3 := mul_le_mul_of_nonneg_left h1a hB0
  have hX1 : 2 * (2 * B / Λ) + 2 * (5 * ε * B + B / a) + 24 * (11 / 20) / Λ
      ≤ 17 * (c / a) + 6 * ε := by
    have e1 : 24 * (11 / 20) / Λ = 132 / 10 * (1 / Λ) := by ring
    have e2 : B / a = B * (1 / a) := by ring
    rw [hσ, e1, hiΛ', e2]
    linarith
  have hX2rest : 2 * (12 * ε + τ / 4) + 4 * (5 * ε * B + B / a) + 5 * (2 * B / Λ)
      + (5 / 2 + 24 * (11 / 20)) / Λ ≤ 45 * ε + τ / 2 + 24 * (c / a) := by
    have e1 : (5 / 2 + 24 * (11 / 20)) / Λ = 157 / 10 * (1 / Λ) := by ring
    have e2 : B / a = B * (1 / a) := by ring
    rw [hσ, e1, hiΛ', e2]
    linarith
  have hX2 : 2 * (max (2 * B - 1) 0 + 12 * ε + τ / 4) + 4 * (5 * ε * B + B / a)
      + 5 * (2 * B / Λ) + (5 / 2 + 24 * (11 / 20)) / Λ
      ≤ ζ * (2 * c - 1) + 48 * h * τ + 2 * (a / (2 * (a / c) ^ 2))
        + 2 * (109 / 100 * (50 * ε + 5 / a)) + 45 * ε + τ / 2 + 24 * (c / a) := by
    linarith
  have h5a : 5 / a ≤ 5 * (c / a) := by
    have e : 5 / a = 5 * (1 / a) := by ring
    rw [e]; linarith
  have k0 : 0 ≤ h := hh0.le
  have k4 : c * τ ≤ 1 / 768 := by
    have e : c * τ * (256 * c) = 256 * c ^ 2 * τ := by ring
    have h1 : c * τ * (256 * c) ≤ 1 := by rw [e]; exact hτc
    have h2 := mul_le_mul_of_nonneg_left (show (768:ℝ) ≤ 256 * c by linarith)
      (show 0 ≤ c * τ by positivity)
    linarith
  have kC : h * τ ≤ 1 / 1536 := by
    have := mul_le_mul_of_nonneg_right hhc hτ0
    linarith
  have kD : h * ε ≤ 1 / 10 ^ 8 := by
    have := mul_le_mul_of_nonneg_left hετ k0
    linarith
  have kB : h * (c / a) ≤ 1 / (2 ^ 30 * 243) := by
    have : h * (c / a) ≤ c * (c / a) := mul_le_mul_of_nonneg_right (by linarith) hca0
    have e : c * (c / a) = c ^ 2 / a := by ring
    linarith
  have hε8 : ε ≤ 1 / 10 ^ 8 := by linarith
  have hτc4 : 4096 * c ^ 2 * τ ≤ 1 := by
    have : 4096 * c ^ 2 * τ * a ≤ 1 * a := by
      have e : 4096 * c ^ 2 * τ * a = 2 ^ 34 * c ^ 7 := by
        rw [mul_assoc, hτa, c7]; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right this ha0
  have hh2τ' : h * (48 * h * τ) ≤ 12 / 4096 := by
    have : h * (48 * h * τ) ≤ 12 * c ^ 2 * τ := by nlinarith
    nlinarith
  have kC' : h * τ ≤ 1 / 4096 := by
    have := mul_le_mul_of_nonneg_right hhc hτ0
    nlinarith
  have kA : h * (2 * (a / (2 * (a / c) ^ 2))) ≤ 1 / (2 ^ 30 * 81) := by
    rw [haΛ]
    have e2 : 2 * (c ^ 2 / a / 2) = c ^ 2 / a := by ring
    rw [e2]
    have : h * (c ^ 2 / a) ≤ c * (c ^ 2 / a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : c * (c ^ 2 / a) = c ^ 3 / a := by ring
    have hc3a : c ^ 3 / a ≤ 1 / (2 ^ 30 * 81) := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]
      have e7 : c ^ 7 = c ^ 3 * c ^ 4 := by ring
      have h81 : (81:ℝ) ≤ c ^ 4 := by
        have : (3:ℝ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc3 4
        norm_num at this; linarith
      have : c ^ 3 * 81 ≤ c ^ 3 * c ^ 4 := mul_le_mul_of_nonneg_left h81 (by positivity)
      linarith
    linarith
  have kE : h * (5 / a) ≤ 5 / 10 ^ 11 := by
    have := mul_le_mul_of_nonneg_left h5a k0
    have e : h * (5 * (c / a)) = 5 * (h * (c / a)) := by ring
    linarith
  have hmain := mul_le_mul_of_nonneg_left hX2 k0
  have e : h * (ζ * (2 * c - 1) + 48 * h * τ + 2 * (a / (2 * (a / c) ^ 2))
      + 2 * (109 / 100 * (50 * ε + 5 / a)) + 45 * ε + τ / 2 + 24 * (c / a))
      = h * (ζ * (2 * c - 1)) + h * (48 * h * τ) + h * (2 * (a / (2 * (a / c) ^ 2)))
        + 109 / 100 * 100 * (h * ε) + 218 / 100 * (h * (5 / a)) + 45 * (h * ε)
        + (h * τ) / 2 + 24 * (h * (c / a)) := by ring
  linarith

end AxayCO
