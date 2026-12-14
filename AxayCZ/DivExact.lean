/-
  AxayCZ.DivExact — **exact constants when `c' = c/gcd(a, c)` is 1 or 2**.

  With `d = gcd(a, c)`, `a' = a/d`, `c' = c/d`, `M_{a,c} = M_{a',c'}` (`MminC_scale`).

  * `c' = 1` (that is, `c ∣ a`): `M_{a,c} = M_{a',1}`, the count of `a'x + a'y = z`, whose exact
    constant is certified in the `Asym` development (`Mmin_lower_exact_64`, `Mmin_upper_exact`):
        n²/(a'³D₁) − 4n ≤ M_{a,c}(n) ≤ n²/(a'³D₁) + 7n,   D₁ = 8a'³ + 4a'² − 2a' + 1   (a' ≥ 64).
  * `c' = 2` (so `a'` is odd): the exact upper constant of `C2Upper`,
        M_{a,c}(n) ≤ 4n²/(a'³D₂) + 20n + 4a' + 30,   D₂ = a'³ + 2a'² − a' + 2   (odd a' ≥ 5).
-/
import AxayCZ.C2Upper
import AxayCZ.SOAllFinal3
import Asym.Bal24

open AxayCZ

noncomputable section

namespace AxayAll

/-- `a = gcd(a, c) · (a / gcd(a, c))` and the same for `c` -/
lemma gcd_split (a c : ℕ) : a = Nat.gcd a c * (a / Nat.gcd a c) ∧ c = Nat.gcd a c * (c / Nat.gcd a c) :=
  ⟨(Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)).symm, (Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)).symm⟩

/-- `M_{a,c} = M_{a', c'}` with `a' = a/gcd(a, c)`, `c' = c/gcd(a, c)` -/
lemma MminC_reduce {a c : ℕ} (hc : 0 < c) (n : ℕ) :
    MminC a c n = MminC (a / Nat.gcd a c) (c / Nat.gcd a c) n := by
  have hd : 1 ≤ Nat.gcd a c := Nat.gcd_pos_of_pos_right a hc
  obtain ⟨ha, hc'⟩ := gcd_split a c
  have h := MminC_scale hd (a / Nat.gcd a c) (c / Nat.gcd a c) n
  rw [← ha, ← hc'] at h
  exact h

/-- **exact constant when `c ∣ a`** (`a' = a/c ≥ 64`, every `n`) -/
theorem MminC_exact_dvd {a c : ℕ} (hc : 0 < c) (hca : c ∣ a) (h64 : 64 ≤ a / c) (n : ℕ) :
    (n:ℝ) ^ 2 / (((a / c : ℕ):ℝ) ^ 3 * Asym.Dst ((a / c : ℕ):ℝ)) - 4 * n ≤ (MminC a c n : ℝ)
    ∧ (MminC a c n : ℝ) ≤ (n:ℝ) ^ 2 / (((a / c : ℕ):ℝ) ^ 3 * Asym.Dst ((a / c : ℕ):ℝ)) + 7 * n := by
  have e : MminC a c n = Asym.Mmin (a / c) n := by
    obtain ⟨k, rfl⟩ := hca
    have hk : c * k / c = k := Nat.mul_div_cancel_left k hc
    rw [hk]
    have : MminC (c * k) (c * 1) n = MminC k 1 n := MminC_scale (by omega) k 1 n
    rw [mul_one] at this
    rw [this, AxayCO.MminC_one]
  rw [e]
  exact ⟨Asym.Mmin_lower_exact_64 h64 n, Asym.Mmin_upper_exact (by omega) n⟩

/-- **exact upper constant when `c' = 2`** (`a' = a/gcd(a, c)` odd `≥ 5`, every `n`) -/
theorem MminC_upper_exact_c2' {a c : ℕ} (hc : 0 < c) (hc2 : c / Nat.gcd a c = 2)
    (ha5 : 5 ≤ a / Nat.gcd a c) (n : ℕ) :
    (MminC a c n : ℝ) ≤ 4 * (n:ℝ) ^ 2 / (((a / Nat.gcd a c : ℕ):ℝ) ^ 3 * AxayC2.D2 ((a / Nat.gcd a c : ℕ):ℝ))
      + 20 * n + 4 * ((a / Nat.gcd a c : ℕ):ℝ) + 30 := by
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
  exact AxayC2.MminC_upper_c2_exact hodd ha5 n

end AxayAll
