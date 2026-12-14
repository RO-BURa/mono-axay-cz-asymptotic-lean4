/-
  AxayCZ.U6Gcd — **the refined upper bound for every `(a, c)`**, through `M_{da,dc} = M_{a,c}`.
  With `a' = a/gcd(a, c)`, `c' = c/gcd(a, c)` and `a' ≥ 2c' + 1`:
      M_{a,c}(n) ≤ s(2c' − s)c'³n²/(8a'⁶) · ratio*(a', c') + C(n + 1),   s = gcd(2, c').
  Prepared with an AI Assistant.
-/
import AxayCZ.U6Fin
import AxayCZ.DivExact

open AxayCZ

noncomputable section

namespace AxayU6

theorem MminC_upper_all_gcd {a c : ℕ} (hc : 0 < c)
    (ha : 2 * (c / Nat.gcd a c) + 1 ≤ a / Nat.gcd a c) :
    ∃ C : ℝ, ∀ n : ℕ, (AxayCZ.MminC a c n : ℝ)
      ≤ ((AxayCZ.sC (c / Nat.gcd a c) : ℝ) * (2 * ((c / Nat.gcd a c : ℕ) : ℝ)
            - AxayCZ.sC (c / Nat.gcd a c)) * ((c / Nat.gcd a c : ℕ) : ℝ) ^ 3) * (n:ℝ) ^ 2
          / (8 * ((a / Nat.gcd a c : ℕ) : ℝ) ^ 6)
          * ratioStar (a / Nat.gcd a c) (c / Nat.gcd a c) + C * ((n:ℝ) + 1) := by
  have hg : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_right a hc
  have hcop : Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c) := Nat.coprime_div_gcd_div_gcd hg
  have hc1 : 1 ≤ c / Nat.gcd a c :=
    Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_right a c)) hg
  obtain ⟨C, hC⟩ := MminC_upper_all hcop hc1 ha
  exact ⟨C, fun n => by rw [AxayAll.MminC_reduce hc]; exact hC n⟩

end AxayU6
