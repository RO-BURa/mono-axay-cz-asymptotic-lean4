import AxayCZ.UpperT

namespace AxayCZ

variable {a c : ℕ}

/-- **Second-order upper bound, optimised θ.** With `s = gcd(2,c)`,
  `base = s(2c-s)c³n²/(8a⁶)` and `k = 2(a(2c-s)+s²)/(s c (2c-s))`:
  `Mmin ≤ base · k/(1+k) + (c³n/a³ + 14c²n/a² + c² + 2c + ac + 2a + 22)`,
  where `k/(1+k) = 1 - s c/(2a) + O(c²/a²)`. -/
theorem MminC_upper_opt (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a) (hac : Nat.Coprime a c)
    (n : ℕ) :
    (MminC a c n : ℝ) ≤
      (sC c : ℝ) * (2 * c - sC c) * c ^ 3 * n ^ 2 / (8 * a ^ 6)
        * ((2 * ((a : ℝ) * (2 * c - sC c) + (sC c : ℝ) ^ 2) / (sC c * c * (2 * c - sC c)))
          / (1 + 2 * ((a : ℝ) * (2 * c - sC c) + (sC c : ℝ) ^ 2) / (sC c * c * (2 * c - sC c))))
      + ((c : ℝ) ^ 3 * n / a ^ 3 + 14 * (c : ℝ) ^ 2 * n / a ^ 2 + (c : ℝ) ^ 2 + 2 * c + a * c
        + 2 * a + 22) := by
  have hs1 : (1 : ℝ) ≤ sC c := by
    have : 1 ≤ sC c := by unfold sC; split_ifs <;> omega
    exact_mod_cast this
  have hs2 : (sC c : ℝ) ≤ 2 := by
    have : sC c ≤ 2 := by unfold sC; split_ifs <;> omega
    exact_mod_cast this
  have hcs : (sC c : ℝ) ≤ c := by
    have : sC c ≤ c := by unfold sC; split_ifs with h <;> omega
    exact_mod_cast this
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set s : ℝ := (sC c : ℝ) with hs
  have h2cs : 0 < 2 * (c : ℝ) - s := by linarith
  set k : ℝ := 2 * ((a : ℝ) * (2 * c - s) + s ^ 2) / (s * c * (2 * c - s)) with hk
  have hk0 : 0 ≤ k := by positivity
  set θ : ℝ := k / (1 + k) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
  have h := MminC_upper_theta ha hc hca hac n θ hθ0 hθ1
  have key : s * (2 * c - s) * c ^ 3 * n ^ 2 / (8 * a ^ 6) * θ ^ 2
      + ((a : ℝ) * (2 * c - s) + s ^ 2) * c ^ 2 * n ^ 2 * (1 - θ) ^ 2 / (4 * a ^ 6)
      = s * (2 * c - s) * c ^ 3 * n ^ 2 / (8 * a ^ 6) * (k / (1 + k)) := by
    have hB : ((a : ℝ) * (2 * c - s) + s ^ 2) * c ^ 2 * n ^ 2 / (4 * a ^ 6)
        = k * (s * (2 * c - s) * c ^ 3 * n ^ 2 / (8 * a ^ 6)) := by
      rw [hk]; field_simp; ring
    have e : ((a : ℝ) * (2 * c - s) + s ^ 2) * c ^ 2 * n ^ 2 * (1 - θ) ^ 2 / (4 * a ^ 6)
        = (((a : ℝ) * (2 * c - s) + s ^ 2) * c ^ 2 * n ^ 2 / (4 * a ^ 6)) * (1 - θ) ^ 2 := by ring
    rw [e, hB, hθ]
    have h1k : (1 : ℝ) + k ≠ 0 := by linarith
    field_simp
    ring
  linarith

end AxayCZ
