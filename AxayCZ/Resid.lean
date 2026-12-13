import Mathlib

namespace AxayCZ

lemma mod_small_zero {c m : ℕ} (_hc : 1 ≤ c) (hm : m < 2 * c) : m % c = 0 ↔ m = 0 ∨ m = c := by
  constructor
  · intro h
    by_cases h1 : m < c
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : m % c = (m - c) % c := Nat.mod_eq_sub_mod (by omega)
      rw [this, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rintro (h | h)
    · simp [h]
    · simp [h]

/-- `c ∣ 2x` in terms of the residue `r = x % c` -/
lemma dvd_two_mul_iff {c x : ℕ} (hc : 1 ≤ c) : c ∣ 2 * x ↔ x % c = 0 ∨ 2 * (x % c) = c := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
  have hr : x % c < c := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_ge c 3 with h | h
  · interval_cases c
    · simp [Nat.mod_one]
    · have : x % 2 < 2 := hr
      interval_cases hx : x % 2 <;> simp
  · rw [Nat.mod_eq_of_lt (show 2 < c by omega)]
    rw [mod_small_zero hc (by omega)]
    omega

/-- residues of `x, y` when `c ∣ x + y` -/
lemma resid_sum {c x y : ℕ} (hc : 1 ≤ c) (h : c ∣ x + y) :
    x % c + y % c = 0 ∨ x % c + y % c = c := by
  have h1 : (x % c + y % c) % c = 0 := by
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h
  have hx : x % c < c := Nat.mod_lt _ (by omega)
  have hy : y % c < c := Nat.mod_lt _ (by omega)
  exact (mod_small_zero hc (by omega)).mp h1

end AxayCZ
