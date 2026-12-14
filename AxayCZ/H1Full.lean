/-
  AxayCZ.H1Full — condition (H1) for all c ≥ 2 in the near-extremal regime, composed with the
  coarse localisation theorems.

  `odd_H1_full` (c = 2h + 1 ≥ 3) and `even_H1_full` (c = 2h ≥ 2): under exactly the hypotheses of
  `odd_near_full` / `even_near_full` (a ≥ 2^34·c^7, ledger within (1 + ζ) of the family value),
  either RRall(x0) < BBall(x0) for every x0 ∈ [Λ/2, Λ] (red-first branch) or
  BBall(x0) < RRall(x0) for every such x0 (blue-first branch), Λ = a/c.
  The numeric side conditions (Λ ≥ 200, e + 1/a ≤ 1/25, ledger ≤ 1/c) follow from a ≥ 2^34·c^7.
  Prepared with an AI Assistant.
-/
import AxayCZ.SwapH1
import AxayCZ.AllCOddNear6
import AxayCZ.EvenNearFinal2

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma big_numbers {A C : ℝ} (hC : 1 ≤ C) (hA : 2 ^ 34 * C ^ 7 ≤ A) :
    200 ≤ A / C ∧ C ≤ A / C ∧ 125 * C ^ 2 ≤ A := by
  have hC0 : 0 < C := by linarith
  have h7 : C ≤ C ^ 7 := by
    calc C = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ 7 := pow_le_pow_right₀ hC (by norm_num)
  have h2 : C ^ 2 ≤ C ^ 7 := pow_le_pow_right₀ hC (by norm_num)
  have h70 : 0 ≤ C ^ 7 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hC0]; nlinarith
  · rw [le_div_iff₀ hC0]; nlinarith
  · nlinarith

lemma c_le_a {a c : ℕ} (ha34 : 2 ^ 34 * c ^ 7 ≤ a) : c ≤ a :=
  le_trans (Nat.le_self_pow (by norm_num) c) (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) ha34)

/-- **(H1) for odd c ≥ 3**, both branches of the coarse localisation. -/
theorem odd_H1_full (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    (∀ x0 : ℝ, (a:ℝ) / c / 2 ≤ x0 → x0 ≤ (a:ℝ) / c →
        RRall a c (c * m) col x0 < BBall a c (c * m) col x0)
      ∨ (∀ x0 : ℝ, (a:ℝ) / c / 2 ≤ x0 → x0 ≤ (a:ℝ) / c →
        BBall a c (c * m) col x0 < RRall a c (c * m) col x0) := by
  have hca : c ≤ a := c_le_a ha34
  have ha2 : 2 ≤ a := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  obtain ⟨hΛ, hΛc, h125⟩ := big_numbers hc1 har
  have hΛ0 : (0:ℝ) < (a:ℝ) / c := by positivity
  have he : 2 * (2 * (c:ℝ)) / ((a:ℝ) / c) + 1 / (a:ℝ) ≤ 1 / 25 := by
    have e1 : 2 * (2 * (c:ℝ)) / ((a:ℝ) / c) = 4 * (c:ℝ) ^ 2 / a := by rw [div_div_eq_mul_div]; ring
    rw [e1, ← add_div, div_le_div_iff₀ ha0 (by norm_num)]
    nlinarith
  have hfam : (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2) ≤ 1 / (c:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hc0]
    have hsq : (c:ℝ) ≤ ((a:ℝ) / c) ^ 2 := by nlinarith
    have hz : (1 + ζ) * (2 * c - 1) ≤ 2 * c := by nlinarith
    nlinarith
  have hN' := hN.trans hfam
  obtain ⟨B, X₁, X₂, -, -, hbr⟩ := odd_near_full hco hch hc3 ha34 hm col hζ0 hζ hζh hN
  rcases hbr with ⟨b, γ, hRF, -, -, -, -, -, hb48, hb53, -⟩ | ⟨b, γ, hRF, -, -, -, -, -, hb48, hb53, -⟩
  · left
    intro x0 hx1 hx2
    exact odd_H1_window hco hch hca ha2 m col hΛ hRF hb48 hb53 he hN' hx1 hx2
  · right
    intro x0 hx1 hx2
    exact odd_H1_window_blue hco hch hca ha2 m col hΛ hRF hb48 hb53 he hN' hx1 hx2

/-- **(H1) for even c ≥ 2**, both branches of the coarse localisation. -/
theorem even_H1_full (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    (∀ x0 : ℝ, (a:ℝ) / c / 2 ≤ x0 → x0 ≤ (a:ℝ) / c →
        RRall a c (c * m) col x0 < BBall a c (c * m) col x0)
      ∨ (∀ x0 : ℝ, (a:ℝ) / c / 2 ≤ x0 → x0 ≤ (a:ℝ) / c →
        BBall a c (c * m) col x0 < RRall a c (c * m) col x0) := by
  have hca : c ≤ a := c_le_a ha34
  have ha2 : 2 ≤ a := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  obtain ⟨hΛ, hΛc, h125⟩ := big_numbers hc1 har
  have hΛ0 : (0:ℝ) < (a:ℝ) / c := by positivity
  have he : 2 * (c:ℝ) / ((a:ℝ) / c) + 1 / (a:ℝ) ≤ 1 / 25 := by
    have e1 : 2 * (c:ℝ) / ((a:ℝ) / c) = 2 * (c:ℝ) ^ 2 / a := by rw [div_div_eq_mul_div]; ring
    rw [e1, ← add_div, div_le_div_iff₀ ha0 (by norm_num)]
    nlinarith
  have hfam : (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2) ≤ 1 / (c:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hc0]
    have hsq : (c:ℝ) ≤ ((a:ℝ) / c) ^ 2 := by nlinarith
    have hz : (1 + ζ) * (4 * c - 4) ≤ 4 * c := by nlinarith
    nlinarith
  have hN' := hN.trans hfam
  obtain ⟨B, X₁, X₂, -, -, -, hbr⟩ := even_near_full hco hch hh ha34 hm col hζ0 hζ hζh hN
  rcases hbr with ⟨b, γ, hRF, -, -, -, -, -, hb53, hb48, -⟩ | ⟨b, γ, hRF, -, -, -, -, -, hb53, hb48, -⟩
  · left
    intro x0 hx1 hx2
    exact even_H1_window hco hch hh hca ha2 m col hΛ hRF hb48 hb53 he hN' hx1 hx2
  · right
    intro x0 hx1 hx2
    exact even_H1_window_blue hco hch hh hca ha2 m col hΛ hRF hb48 hb53 he hN' hx1 hx2

end AxayCO
