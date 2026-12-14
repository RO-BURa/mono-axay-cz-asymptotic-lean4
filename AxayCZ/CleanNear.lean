/-
  AxayCZ.CleanNear — the coupled mass in the near-optimal regime.

  In the regime of `odd_near_full` / `even_near_full` (`a ≥ 2³⁴c⁷`, ledger at most
  `(1 + ζ)·(the construction's value)`), the red-first branch with threshold `b ≥ 12/25` and the
  error that those theorems produce forces the coupled mass `∫₀¹ cc ≤ 3/50`:
  * `odd_cc_near`  (c = 2h + 1, error `2·(2c)/Λ`);
  * `even_cc_near` (c = 2h, mean self class, error `2c/Λ`).
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanTotal
import AxayCZ.CleanTotalE

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the numbers of the near regime -/
lemma near_numbers_cl {a c : ℕ} (hc : 1 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) {b ζ : ℝ}
    (hb : b ≤ 53 / 100) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1) :
    b / a + 2 * (2 * c) / ((a:ℝ) / c) ≤ 1 / 2000
      ∧ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2) ≤ 1 / 100000
      ∧ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2) ≤ 1 / 100000 := by
  have hcr : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  have hc2 : (1:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have hc5 : (1:ℝ) ≤ (c:ℝ) ^ 5 := one_le_pow₀ hcr
  have hc7 : (c:ℝ) ^ 2 ≤ (c:ℝ) ^ 7 := by
    have : (c:ℝ) ^ 7 = (c:ℝ) ^ 2 * (c:ℝ) ^ 5 := by ring
    rw [this]; nlinarith
  have hc71 : (c:ℝ) ≤ (c:ℝ) ^ 7 := by nlinarith
  have ha0 : (0:ℝ) < a := by nlinarith [pow_pos hc0 7]
  have hΛ : (1000:ℝ) ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hc0]; nlinarith [pow_pos hc0 7]
  refine ⟨?_, ?_, ?_⟩
  · have e1 : 2 * (2 * (c:ℝ)) / ((a:ℝ) / c) = 4 * (c:ℝ) ^ 2 / a := by
      field_simp; norm_num
    rw [e1, ← add_div, div_le_iff₀ ha0]
    nlinarith
  · have hΛ2 : (1000000:ℝ) ≤ ((a:ℝ) / c) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hΛ2 : (1000000:ℝ) ≤ ((a:ℝ) / c) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem odd_cc_near (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (ha34 : 2 ^ 34 * c ^ 7 ≤ a)
    (m : ℕ) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) :
    ∫ ω in (0:ℝ)..1, ccOdd a c h m col ω ≤ 3 / 50 := by
  have hc : 1 ≤ c := by omega
  have hcr : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hζ1 : ζ ≤ 1 := by nlinarith
  obtain ⟨n1, -, n3⟩ := near_numbers_cl hc ha34 hb53 hζ0 hζ1
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have ha2 : 2 ≤ a := by
    have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ 2 ^ 34 * c ^ 7 := by nlinarith
    omega
  exact odd_cc_total hco hch hca ha2 m col hRF (by linarith) n1 hN n3

theorem even_cc_near (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b
      (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) :
    ∫ ω in (0:ℝ)..1, ccEven a c h m col ω ≤ 3 / 50 := by
  have hc : 1 ≤ c := by omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have hζ1 : ζ ≤ 1 := by nlinarith
  obtain ⟨n1, n2, -⟩ := near_numbers_cl hc ha34 hb53 hζ0 hζ1
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have ha2 : 2 ≤ a := by
    have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ 2 ^ 34 * c ^ 7 := by nlinarith
    omega
  have hcpos : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < (a:ℝ) / c := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha2
    positivity
  have he : b / a + 2 * c / ((a:ℝ) / c) ≤ 1 / 2000 := by
    have : 2 * (c:ℝ) / ((a:ℝ) / c) ≤ 2 * (2 * c) / ((a:ℝ) / c) := by
      gcongr; linarith
    linarith
  exact even_cc_total hco hch hh hca ha2 m col hRF (by linarith) he hN n2

end AxayCO
