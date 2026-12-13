/-
  AxayCZ.SOKeepPos — what the new route keeps is positive.
  * `gain_ge`: `(y₊)²/c² ≤ 2((δ − A)₊)²/c² + (max(min(A, y), 0))²/h` for `A ≥ 0`, `y ≤ δ`,
    `2h ≤ c²`.
  * `keep_pos`: for `a ≥ 8c(c + 2)`, the self deficit `D`, the loss `(1/c)(2δ² − 2((δ − A)₊)²/c)`,
    the T₂ gain `B²/h` and the `q` gain `(γ/2)g` together are at least `δ²/(2c²)`.
-/
import Mathlib

noncomputable section

namespace AxayCO

lemma gain_ge {A δ y c h : ℝ} (hA : 0 ≤ A) (hyδ : y ≤ δ) (hc : 0 < c) (hh : 0 < h)
    (hhc : 2 * h ≤ c ^ 2) :
    (max y 0) ^ 2 / c ^ 2 ≤ 2 * (max (δ - A) 0) ^ 2 / c ^ 2 + (max (min A y) 0) ^ 2 / h := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hinv : ∀ z : ℝ, 0 ≤ z → 2 * z / c ^ 2 ≤ z / h := by
    intro z hz
    rw [div_le_div_iff₀ hc2 hh]; nlinarith
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy]
    have : 0 ≤ 2 * (max (δ - A) 0) ^ 2 / c ^ 2 := by positivity
    have : 0 ≤ (max (min A y) 0) ^ 2 / h := by positivity
    simp; linarith
  · rw [max_eq_left hy]
    rcases le_total y A with hyA | hAy
    · rw [min_eq_right hyA, max_eq_left hy]
      have h1 := hinv (y ^ 2) (by positivity)
      have h2 : y ^ 2 / c ^ 2 ≤ 2 * y ^ 2 / c ^ 2 := by
        apply div_le_div_of_nonneg_right _ hc2.le; nlinarith
      have : 0 ≤ 2 * (max (δ - A) 0) ^ 2 / c ^ 2 := by positivity
      linarith
    · rw [min_eq_left hAy, max_eq_left hA, max_eq_left (by linarith : 0 ≤ δ - A)]
      have h1 := hinv (A ^ 2) (by positivity)
      have h3 : (y - A) ^ 2 ≤ (δ - A) ^ 2 := by nlinarith
      have h4 : y ^ 2 ≤ 2 * (δ - A) ^ 2 + 2 * A ^ 2 := by nlinarith [sq_nonneg (y - 2 * A)]
      have h5 : y ^ 2 / c ^ 2 ≤ (2 * (δ - A) ^ 2 + 2 * A ^ 2) / c ^ 2 :=
        div_le_div_of_nonneg_right h4 hc2.le
      rw [add_div] at h5
      linarith

set_option maxHeartbeats 4000000 in
/-- **the kept part is positive.** -/
theorem keep_pos {a c h γ δ A g : ℝ} (hcR : c = 2 * h + 1) (hh : 1 ≤ h)
    (ha : 8 * c * (c + 2) ≤ a) (hδ0 : 0 ≤ δ) (hδγ : δ ≤ γ / 12) (hg : 0 ≤ g) (hA : 0 ≤ A) :
    δ ^ 2 / (2 * c ^ 2)
      ≤ ((a / c / a) * ((1 - 2 / a) * (2 * δ - δ / (a / c)) ^ 2 / 2))
        - (1 / c) * (2 * δ ^ 2 - 2 * (max (δ - A) 0) ^ 2 / c)
        + (max (min A ((1 - 2 / a) * δ - g)) 0) ^ 2 / h
        + (γ / 2) * g := by
  have hc0 : 0 < c := by linarith
  have hc3 : 3 ≤ c := by linarith
  have ha0 : 0 < a := by nlinarith
  set t : ℝ := c / a with ht
  set u : ℝ := 2 / a with hu
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hta : t * (2 * c + 4) ≤ 1 / 4 := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ ha0]; nlinarith
  have hu' : u * c ≤ t * 2 := by rw [hu, ht]; field_simp; linarith
  have ha120 : 120 ≤ a := by nlinarith
  have hu1 : u ≤ 1 / 60 := by rw [hu, div_le_iff₀ ha0]; linarith
  have ht1 : t ≤ 1 / 40 := by nlinarith
  -- D
  have eD : (a / c / a) * ((1 - 2 / a) * (2 * δ - δ / (a / c)) ^ 2 / 2)
      = (δ ^ 2 / c) * ((1 - u) * (2 - t) ^ 2 / 2) := by
    rw [hu, ht]; first | (first | (field_simp; ring) | field_simp) | field_simp
  have hD1 : 2 - 2 * u - 2 * t ≤ (1 - u) * (2 - t) ^ 2 / 2 := by
    have h1u : 0 ≤ 1 - u := by linarith
    nlinarith [mul_nonneg hu0 ht0, sq_nonneg t, mul_nonneg h1u (sq_nonneg t)]
  have hD : (δ ^ 2 / c) * (2 - 2 * u - 2 * t) ≤ (a / c / a) * ((1 - 2 / a) * (2 * δ - δ / (a / c)) ^ 2 / 2) := by
    rw [eD]; exact mul_le_mul_of_nonneg_left hD1 (by positivity)
  -- the gain
  set κ : ℝ := 1 - 2 / a with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ, show (2:ℝ) / a = u from hu.symm]; linarith
  have hκ1 : κ ≤ 1 := by rw [hκ, show (2:ℝ) / a = u from hu.symm]; linarith
  have hyδ : κ * δ - g ≤ δ := by nlinarith
  have hhc : 2 * h ≤ c ^ 2 := by nlinarith
  have hG := gain_ge (c := c) (h := h) hA hyδ hc0 (by linarith) hhc
  have hy2 : κ ^ 2 * δ ^ 2 - 2 * δ * g ≤ (max (κ * δ - g) 0) ^ 2 := by
    rcases le_total (κ * δ - g) 0 with hy | hy
    · rw [max_eq_right hy]
      have hkd : 0 ≤ κ * δ := mul_nonneg hκ0 hδ0
      have h1 : κ * δ * (κ * δ) ≤ κ * δ * g := mul_le_mul_of_nonneg_left (by linarith) hkd
      have h2 : κ * δ * g ≤ δ * g := by
        have := mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hδ0 hg); nlinarith
      nlinarith [mul_nonneg hδ0 hg]
    · rw [max_eq_left hy]
      have h2 : κ * δ * g ≤ δ * g := by
        have := mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hδ0 hg); nlinarith
      nlinarith [sq_nonneg g]
  have hc2 : 0 < c ^ 2 := by positivity
  have hy3 : (κ ^ 2 * δ ^ 2 - 2 * δ * g) / c ^ 2 ≤ (max (κ * δ - g) 0) ^ 2 / c ^ 2 :=
    div_le_div_of_nonneg_right hy2 hc2.le
  have hgg : 2 * δ * g / c ^ 2 ≤ (γ / 2) * g := by
    have hγ0 : 0 ≤ γ := by linarith
    have hc9 : 9 ≤ c ^ 2 := by nlinarith
    have h1 : 2 * δ * g ≤ γ / 6 * g := by nlinarith [mul_le_mul_of_nonneg_right hδγ hg]
    have h2 : γ / 2 * g * 9 ≤ γ / 2 * g * c ^ 2 :=
      mul_le_mul_of_nonneg_left hc9 (by positivity)
    rw [div_le_iff₀ hc2]; nlinarith [mul_nonneg hγ0 hg]
  have hκu : κ = 1 - u := by rw [hκ, hu]
  have hκ2 : 1 - 2 * u ≤ κ ^ 2 := by rw [hκu]; nlinarith [sq_nonneg u]
  -- the loss
  have eL : (1 / c) * (2 * δ ^ 2 - 2 * (max (δ - A) 0) ^ 2 / c)
      = 2 * δ ^ 2 / c - 2 * (max (δ - A) 0) ^ 2 / c ^ 2 := by first | (field_simp; ring) | field_simp
  rw [eL]
  -- assemble: D − 2δ²/c ≥ −(δ²/c)(2u + 2t), and (δ²/c)(2u + 2t) ≤ δ²/(4c²)·…
  have hloss : (δ ^ 2 / c) * (2 * u + 2 * t) ≤ δ ^ 2 / c ^ 2 * (1 / 4 + 2 * u) := by
    have e : δ ^ 2 / c ^ 2 = (δ ^ 2 / c) * (1 / c) := by field_simp
    rw [e, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc0]
    nlinarith
  have hfin : δ ^ 2 / (2 * c ^ 2) + δ ^ 2 / c ^ 2 * (1 / 4 + 2 * u)
      ≤ (κ ^ 2 * δ ^ 2) / c ^ 2 := by
    have e : δ ^ 2 / (2 * c ^ 2) + δ ^ 2 / c ^ 2 * (1 / 4 + 2 * u)
        = (δ ^ 2 * (3 / 4 + 2 * u)) / c ^ 2 := by first | (field_simp; ring) | field_simp
    rw [e]; apply div_le_div_of_nonneg_right _ hc2.le
    nlinarith [sq_nonneg δ]
  have e2 : (κ ^ 2 * δ ^ 2 - 2 * δ * g) / c ^ 2 = κ ^ 2 * δ ^ 2 / c ^ 2 - 2 * δ * g / c ^ 2 := by
    rw [sub_div]
  have e3 : (δ ^ 2 / c) * (2 - 2 * u - 2 * t) = 2 * δ ^ 2 / c - (δ ^ 2 / c) * (2 * u + 2 * t) := by
    ring
  linarith

end AxayCO
