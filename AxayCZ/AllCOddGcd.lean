/-
  AxayCZ.AllCOddGcd — the sharp odd-c asymptotic without the coprimality condition:
  with `d = gcd(a, c)`, `a' = a/d`, `c' = c/d`, if `c'` is odd, `c' ≥ 3` and `a' ≥ 2²⁶ c'⁵`, then
  `M_{a,c}(n) = (2c' − 1) c'³ n² / (8 a'⁶) · (1 + O(c'⁵/a')) + O(c'(n + c'))`.
-/
import AxayCZ.AllCGcd
import AxayCZ.AllCOddDisc

namespace AxayAll

open AxayCZ

theorem MminC_sharp_odd_gcd {a c : ℕ} (hc0 : 0 < c) (hodd : Odd (c / Nat.gcd a c))
    (hc3 : 3 ≤ c / Nat.gcd a c) (ha : 2 ^ 26 * (c / Nat.gcd a c) ^ 5 ≤ a / Nat.gcd a c) (n : ℕ) :
    let a' : ℝ := ((a / Nat.gcd a c : ℕ) : ℝ); let c' : ℝ := ((c / Nat.gcd a c : ℕ) : ℝ)
    (1 - 12 * (2 ^ 22 * c' ^ 5 / a')) * ((2 * c' - 1) * c' ^ 3) * (n:ℝ) ^ 2 / (8 * a' ^ 6)
        - (9 + 7 * c') * n ≤ (MminC a c n : ℝ)
      ∧ (MminC a c n : ℝ) ≤ ((2 * c' - 1) * c' ^ 3) * (n:ℝ) ^ 2 / (8 * a' ^ 6)
        + c' ^ 3 * n / a' ^ 3 + c' * (c' + 1) := by
  intro a' c'
  set d := Nat.gcd a c with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    rw [hd]; exact Nat.gcd_ne_zero_right (by omega))
  have hcop : Nat.Coprime (a / d) (c / d) := Nat.coprime_div_gcd_div_gcd (by omega)
  have ea : a = d * (a / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)).symm
  have ec : c = d * (c / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)).symm
  have hM : MminC a c n = MminC (a / d) (c / d) n := by
    conv_lhs => rw [ea, ec]
    exact MminC_scale hd1 _ _ n
  rw [hM]
  exact AxayCO.MminC_sharp_odd hcop hodd hc3 ha n

end AxayAll
