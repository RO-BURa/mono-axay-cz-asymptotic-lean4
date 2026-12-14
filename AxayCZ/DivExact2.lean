/-
  AxayCZ.DivExact2 — **exact constant, two-sided, when `c' = c/gcd(a, c) = 2`**.
  With `a' = a/gcd(a, c)` (then odd) and `D₂ = a'³ + 2a'² − a' + 2`, for `a' ≥ 262144` and every n:
      4n²/(a'³D₂) − 8n ≤ M_{a,c}(n) ≤ 4n²/(a'³D₂) + 20n + 4a' + 30.
-/
import AxayCZ.C2X10
import AxayCZ.DivExact

open AxayCZ

noncomputable section

namespace AxayAll

theorem MminC_exact_c2' {a c : ℕ} (hc : 0 < c) (hc2 : c / Nat.gcd a c = 2)
    (ha : 262144 ≤ a / Nat.gcd a c) (n : ℕ) :
    4 * (n:ℝ) ^ 2 / (((a / Nat.gcd a c : ℕ):ℝ) ^ 3 * AxayC2.D2 ((a / Nat.gcd a c : ℕ):ℝ)) - 8 * n
        ≤ (MminC a c n : ℝ)
    ∧ (MminC a c n : ℝ) ≤ 4 * (n:ℝ) ^ 2 / (((a / Nat.gcd a c : ℕ):ℝ) ^ 3
        * AxayC2.D2 ((a / Nat.gcd a c : ℕ):ℝ)) + 20 * n + 4 * ((a / Nat.gcd a c : ℕ):ℝ) + 30 := by
  have hodd : Odd (a / Nat.gcd a c) := by
    have hcop : Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hc)
    rw [hc2] at hcop
    rcases Nat.even_or_odd (a / Nat.gcd a c) with h | h
    · exfalso
      have h2 : 2 ∣ Nat.gcd (a / Nat.gcd a c) 2 := Nat.dvd_gcd (even_iff_two_dvd.mp h) dvd_rfl
      rw [hcop] at h2
      omega
    · exact h
  rw [MminC_reduce hc, hc2]
  exact AxayC2.MminC_c2_exact hodd ha n

end AxayAll
