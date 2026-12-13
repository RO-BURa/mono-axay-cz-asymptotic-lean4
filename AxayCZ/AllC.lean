import AxayCZ.COFinal
import AxayCZ.CGMain
import AxayCZ.Upper

/-!
# `a x + a y = c z` for every `c ≥ 2`: two-sided bounds of the same order

For every `c ≥ 2`, every `a ≥ 2¹⁸ c²` coprime to `c` and every `n`,
  `(1 − 1600 c²/a) · c³ n² / (8 a⁶) − 14 n ≤ M_{a,c}(n)
      ≤ s (2c − s) c³ n² / (8 a⁶) + c³ n / a³ + c (c + 1)`      (`s = 2` for even `c`, `1` for odd `c`),
and for even `c` the lower constant improves to `c³/2`.
So `M_{a,c}(n) = Θ(c³ n² / a⁶)`, with constants within a factor `2c − 1` (odd `c`)
or `c − 1` (even `c`; exact for `c = 2`).
-/

namespace AxayAll

open AxayCZ

theorem MminC_two_sided {a c : ℕ} (hc : 2 ≤ c) (hac : Nat.Coprime a c)
    (ha : 262144 * c ^ 2 ≤ a) (n : ℕ) :
    (1 - 1600 * (c:ℝ) ^ 2 / a) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - 14 * n
        ≤ (MminC a c n : ℝ) ∧
      (MminC a c n : ℝ) ≤ (sC c : ℝ) * (2 * c - sC c) * c ^ 3 * n ^ 2 / (8 * a ^ 6)
        + (c : ℝ) ^ 3 * n / a ^ 3 + c * (c + 1) := by
  refine ⟨AxayCO.MminC_lower_gen hc ha n, ?_⟩
  have ha1 : 1 ≤ a := by nlinarith
  exact MminC_upper ha1 (by omega) hac n

theorem MminC_lower_even_coprime {a c : ℕ} (hc : Even c) (hc2 : 2 ≤ c) (hac : Nat.Coprime a c)
    (ha : 262144 * c ^ 2 ≤ a) (n : ℕ) :
    (1 - 1600 * (c:ℝ) ^ 2 / a) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (2 * (a:ℝ) ^ 6) - 14 * n
      ≤ (MminC a c n : ℝ) := by
  have hao : Odd a := by
    rcases Nat.even_or_odd a with he | ho
    · exfalso
      have h2 : 2 ∣ Nat.gcd a c := Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp hc)
      rw [hac] at h2; omega
    · exact ho
  exact AxayCG.MminC_lower_even hc hc2 hao ha n

end AxayAll
