/-
  AxayCZ.SOOddMin — minimising the two lower bounds of `SOOddStruct` over the balance point.
  With `P = (2c − 1)c/(4a(2a + c))` (the leading constant times `θ = 2a/(2a + c)`):
    * `oddGE a c h γ ≥ P − 69c⁴/a⁴` for `γ ≥ ½`;
    * `oddLT a c h γ ≥ P − c⁶/(2a⁴) − 69c⁴/a⁴` for `γ ≤ ½` (the self deficit `(½ − γ)²/(2c²)`
      pays the shrinking of the pair term `(2γ)²`).
-/
import AxayCZ.SOOddStruct

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

/-- quadratic minimum: `P x² + K(1 − x)² ≥ P − P²/K` -/
lemma quad_min {P K x : ℝ} (hP : 0 ≤ P) (hK : 0 < K) : P - P ^ 2 / K ≤ P * x ^ 2 + K * (1 - x) ^ 2 := by
  have key : K * (P * x ^ 2 + K * (1 - x) ^ 2 - (P - P ^ 2 / K))
      = (K * (1 - x) - P) ^ 2 + P * K * (1 - x) ^ 2 := by
    field_simp; ring
  have : 0 ≤ K * (P * x ^ 2 + K * (1 - x) ^ 2 - (P - P ^ 2 / K)) := by
    rw [key]; positivity
  have h2 := (mul_nonneg_iff_of_pos_left hK).mp this
  linarith

/-- the second-order error of the pair window -/
lemma win_err_le {a c h x : ℝ} (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha : c ≤ a)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    h * (c / a ^ 2 * ((c * x / (2 * a + c) + 64 * h * (c * x / (2 * a + c)) / c) ^ 2 / 2))
      ≤ 69 * c ^ 4 / a ^ 4 := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hd : 0 < 2 * a + c := by linarith
  have t1 : c * x / (2 * a + c) ≤ c / (2 * a) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have k1 : c * x * (2 * a) ≤ c * (2 * a) := by
      have := mul_le_mul_of_nonneg_left hx1 (le_of_lt (mul_pos hc0 ha0))
      nlinarith
    nlinarith [mul_pos hc0 hc0]
  have t10 : 0 ≤ c * x / (2 * a + c) := by positivity
  have t2 : 64 * h * (c * x / (2 * a + c)) / c ≤ 16 * c / a := by
    have e : 64 * h * (c * x / (2 * a + c)) / c = 64 * h * x / (2 * a + c) := by
      field_simp
    rw [e, div_le_div_iff₀ hd ha0]
    have h0 : 0 ≤ h := by linarith
    have k1 : h * x ≤ h := by nlinarith
    have k2 : h * x * a ≤ c / 2 * a := mul_le_mul_of_nonneg_right (by linarith) ha0.le
    nlinarith [mul_pos hc0 hc0]
  have t20 : 0 ≤ 64 * h * (c * x / (2 * a + c)) / c := by
    apply div_nonneg _ hc0.le; have : 0 ≤ h := by linarith
    positivity
  set u := c * x / (2 * a + c) + 64 * h * (c * x / (2 * a + c)) / c with hu
  have hu1 : u ≤ 33 * c / (2 * a) := by
    have : c / (2 * a) + 16 * c / a = 33 * c / (2 * a) := by field_simp; ring
    linarith
  have hu0 : 0 ≤ u := by linarith
  have hu2 : u ^ 2 ≤ (33 * c / (2 * a)) ^ 2 := by nlinarith
  have hh2 : h ≤ c / 2 := by linarith
  have h0 : 0 ≤ h := by linarith
  have e3 : h * (c / a ^ 2 * (u ^ 2 / 2)) ≤ (c / 2) * (c / a ^ 2 * ((33 * c / (2 * a)) ^ 2 / 2)) := by
    have k1 : 0 ≤ c / a ^ 2 := by positivity
    have k2 : c / a ^ 2 * (u ^ 2 / 2) ≤ c / a ^ 2 * ((33 * c / (2 * a)) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) k1
    have k3 : 0 ≤ c / a ^ 2 * (u ^ 2 / 2) := by positivity
    calc h * (c / a ^ 2 * (u ^ 2 / 2)) ≤ (c / 2) * (c / a ^ 2 * (u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hh2 k3
      _ ≤ (c / 2) * (c / a ^ 2 * ((33 * c / (2 * a)) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left k2 (by linarith)
  have e4 : (c / 2) * (c / a ^ 2 * ((33 * c / (2 * a)) ^ 2 / 2)) = (1089 / 16) * c ^ 4 / a ^ 4 := by
    field_simp; ring
  have e5 : (1089 / 16) * c ^ 4 / a ^ 4 ≤ 69 * c ^ 4 / a ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [pow_pos hc0 4]
  linarith

lemma first_terms {a c γ : ℝ} (hc0 : 0 < c) (ha0 : 0 < a) :
    γ ^ 2 / (a * (2 * (a / c) + 1)) + (c - 1) / 2 * (c * (2 * γ) ^ 2 / (a * (2 * a + c)))
      = (2 * c - 1) * c / (4 * a * (2 * a + c)) * (2 * γ) ^ 2 := by
  have hd : 0 < 2 * a + c := by linarith
  field_simp; ring

variable {a c h : ℕ}

theorem oddGE_ge (hch : c = 2 * h + 1) (hh : 1 ≤ h) (hca : c ≤ a) {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    (2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c)) - 69 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4 ≤ oddGE a c h γ := by
  have hcr : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hW := win_err_le (x := 1) hcr hh1 hcar (by norm_num) le_rfl
  have hF := first_terms (γ := 1 / 2) hc0 ha0
  have hmono : (1 / 2 : ℝ) ^ 2 / ((a:ℝ) * (2 * ((a:ℝ) / c) + 1))
      ≤ γ ^ 2 / ((a:ℝ) * (2 * ((a:ℝ) / c) + 1)) := by
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  unfold oddGE
  have e : (2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c)) * (2 * (1 / 2)) ^ 2
      = (2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c)) := by ring
  have e2 : (c:ℝ) * (2 * (1 / 2)) ^ 2 = (c:ℝ) * 1 ^ 2 := by ring
  have e3 : (c:ℝ) * 1 / (2 * a + c) = (c:ℝ) * 1 / (2 * a + c) := rfl
  rw [e2] at hF
  simp only [mul_one] at hW ⊢
  nlinarith [hF, hW, hmono, e]

theorem oddLT_ge (hch : c = 2 * h + 1) (hh : 1 ≤ h) (hca : c ≤ a) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 1 / 2) :
    (2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c)) - (c:ℝ) ^ 6 / (2 * (a:ℝ) ^ 4)
      - 69 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4 ≤ oddLT a c h γ := by
  have hcr : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hW := win_err_le (x := 2 * γ) hcr hh1 hcar (by linarith) (by linarith)
  have hF := first_terms (γ := γ) hc0 ha0
  set P : ℝ := (2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c)) with hP
  have hP0 : 0 ≤ P := by rw [hP]; apply div_nonneg _ (by positivity); nlinarith
  have hPle : P ≤ (c:ℝ) ^ 2 / (4 * (a:ℝ) ^ 2) := by
    rw [hP, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 4 * (a:ℝ) * (c:ℝ) ^ 3 + 4 * (a:ℝ) ^ 2 * c := by positivity
    nlinarith [this]
  set K : ℝ := 1 / (8 * (c:ℝ) ^ 2) with hK
  have hK0 : 0 < K := by positivity
  have hq := quad_min (x := 2 * γ) hP0 hK0
  have hdef : (1 / 2 - γ) ^ 2 / (2 * (c:ℝ) ^ 2) = K * (1 - 2 * γ) ^ 2 := by
    rw [hK]; field_simp; ring
  have hPK : P ^ 2 / K ≤ (c:ℝ) ^ 6 / (2 * (a:ℝ) ^ 4) := by
    have e : P ^ 2 / K = 8 * (c:ℝ) ^ 2 * P ^ 2 := by rw [hK]; field_simp
    rw [e]
    have h1 : P ^ 2 ≤ ((c:ℝ) ^ 2 / (4 * (a:ℝ) ^ 2)) ^ 2 := by nlinarith
    have e2 : 8 * (c:ℝ) ^ 2 * ((c:ℝ) ^ 2 / (4 * (a:ℝ) ^ 2)) ^ 2 = (c:ℝ) ^ 6 / (2 * (a:ℝ) ^ 4) := by
      field_simp; ring
    nlinarith [sq_nonneg (c:ℝ)]
  unfold oddLT
  rw [hdef]
  linarith

end AxayCO
