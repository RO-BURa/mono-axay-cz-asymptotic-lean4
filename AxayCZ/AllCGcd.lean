import AxayCZ.AllC

/-!
# Removing the coprimality condition

`d x + … `: with `d = gcd(a, c)`, `a = d a'`, `c = d c'`, the equations `a x + a y = c z` and
`a' x + a' y = c' z` have the same solutions, so `M_{a,c} = M_{a',c'}`.
-/

namespace AxayAll

open AxayCZ

lemma monoC_scale {d : ℕ} (hd : 1 ≤ d) (a c n : ℕ) (col : ℕ → Bool) :
    monoC (d * a) (d * c) n col = monoC a c n col := by
  unfold monoC
  congr 1
  apply Finset.filter_congr
  intro t _
  have e : d * a * t.1 + d * a * t.2.1 = d * c * t.2.2 ↔ a * t.1 + a * t.2.1 = c * t.2.2 := by
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
      calc d * (a * t.1 + a * t.2.1) = d * a * t.1 + d * a * t.2.1 := by ring
        _ = d * c * t.2.2 := h
        _ = d * (c * t.2.2) := by ring
    · intro h
      calc d * a * t.1 + d * a * t.2.1 = d * (a * t.1 + a * t.2.1) := by ring
        _ = d * (c * t.2.2) := by rw [h]
        _ = d * c * t.2.2 := by ring
  rw [e]

lemma MminC_scale {d : ℕ} (hd : 1 ≤ d) (a c n : ℕ) :
    MminC (d * a) (d * c) n = MminC a c n := by
  unfold MminC
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, monoC_scale hd]

/-- **every `a, c`**: with `d = gcd(a, c)`, `a' = a/d`, `c' = c/d`, if `c' ≥ 2` and
    `a' ≥ 2¹⁸ c'²` then `M_{a,c}(n)` lies between the bounds of `MminC_two_sided` for `(a', c')`. -/
theorem MminC_two_sided_gcd {a c : ℕ} (hc0 : 0 < c) (hc : 2 ≤ c / Nat.gcd a c)
    (ha : 262144 * (c / Nat.gcd a c) ^ 2 ≤ a / Nat.gcd a c) (n : ℕ) :
    (1 - 1600 * ((c / Nat.gcd a c : ℕ) : ℝ) ^ 2 / ((a / Nat.gcd a c : ℕ) : ℝ))
        * ((c / Nat.gcd a c : ℕ) : ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * ((a / Nat.gcd a c : ℕ) : ℝ) ^ 6) - 14 * n
        ≤ (MminC a c n : ℝ) ∧
      (MminC a c n : ℝ) ≤ (sC (c / Nat.gcd a c) : ℝ) * (2 * ((c / Nat.gcd a c : ℕ) : ℝ)
          - sC (c / Nat.gcd a c)) * ((c / Nat.gcd a c : ℕ) : ℝ) ^ 3 * n ^ 2
          / (8 * ((a / Nat.gcd a c : ℕ) : ℝ) ^ 6)
        + ((c / Nat.gcd a c : ℕ) : ℝ) ^ 3 * n / ((a / Nat.gcd a c : ℕ) : ℝ) ^ 3
        + ((c / Nat.gcd a c : ℕ) : ℝ) * (((c / Nat.gcd a c : ℕ) : ℝ) + 1) := by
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
  exact MminC_two_sided hc hcop ha n

end AxayAll
