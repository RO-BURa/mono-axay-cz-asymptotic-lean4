/-
  AxayCZ.SOAllFinal3 — **second order for every c ≥ 1**: `c = 1` is the equation `ax + ay = z`,
  whose count `M_{a,1}` is the `Asym.Mmin` of the c = 1 development (`MminC_one`); its second-order
  lower bound `Asym.Mmin_lower_second` (a ≥ 32768) is put in the common form.
  The gcd form then covers every `a ≥ 1`, `c ≥ 1` with `a' ≥ 2³⁴c'⁷` (`a' = a/d`, `c' = c/d`).
-/
import AxayCZ.SOAllFinal2
import Asym.Bal7

open AxayCZ

noncomputable section

namespace AxayCO

lemma monoC_one (a n : ℕ) (col : ℕ → Bool) : monoC a 1 n col = Asym.monoTriples a n col := by
  unfold monoC Asym.monoTriples; simp only [one_mul]

lemma MminC_one (a n : ℕ) : MminC a 1 n = Asym.Mmin a n := by
  unfold MminC Asym.Mmin; simp only [monoC_one]

lemma sC_one : sC 1 = 1 := by unfold sC; simp

/-- **second-order lower bound, every c ≥ 1** -/
theorem MminC_second_order_lower3 {a c : ℕ} (hco : Nat.Coprime a c) (hc1 : 1 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) :
    (2 * (a:ℝ) / (2 * a + (sC c : ℝ) * c) - 150 * (c:ℝ) ^ 4 / (a:ℝ) ^ 2)
        * ((sC c : ℝ) * (2 * c - sC c) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6))
        - (9 + 7 * (c:ℝ)) * n
      ≤ (MminC a c n : ℝ) := by
  rcases Nat.lt_or_ge c 2 with h1 | h2
  · have hc : c = 1 := by omega
    subst hc
    have ha : 32768 ≤ a := by norm_num at ha34; omega
    have hL := Asym.Mmin_lower_second ha n
    rw [MminC_one, sC_one]
    push_cast
    have har : (32768:ℝ) ≤ a := by exact_mod_cast ha
    have ha0 : (0:ℝ) < a := by linarith
    have hB : 0 ≤ (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by positivity
    have k1 : 1 / (2 * (a:ℝ)) ≤ 1 / (2 * a + 1) + 1 / (a:ℝ) ^ 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    have k2 : 1 / (a:ℝ) ^ 3 ≤ 1 / (a:ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (a:ℝ) ^ 2 * 1 ≤ (a:ℝ) ^ 2 * a := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have e1 : 2 * (a:ℝ) / (2 * a + 1 * 1) = 1 - 1 / (2 * a + 1) := by
      field_simp; ring
    have e2 : 150 * (1:ℝ) ^ 4 / (a:ℝ) ^ 2 = 150 * (1 / (a:ℝ) ^ 2) := by ring
    have hp : 0 ≤ 1 / (a:ℝ) ^ 2 := by positivity
    have key : 2 * (a:ℝ) / (2 * a + 1 * 1) - 150 * (1:ℝ) ^ 4 / (a:ℝ) ^ 2
        ≤ 1 - 1 / (2 * (a:ℝ)) - 1 / (a:ℝ) ^ 3 := by
      rw [e1, e2]; linarith
    have k := mul_le_mul_of_nonneg_right key hB
    have e3 : (1:ℝ) * (2 * 1 - 1) * 1 ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        = (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by ring
    rw [e3]
    have e4 : (1 - 1 / (2 * (a:ℝ)) - 1 / (a:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        = (1 - 1 / (2 * (a:ℝ)) - 1 / (a:ℝ) ^ 3) * ((n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)) := by ring
    rw [e4] at hL
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith
  · exact MminC_second_order_lower2 hco h2 ha34 n

/-- **two-sided second order, every c ≥ 1, gcd(a, c) = 1** -/
theorem MminC_second_order_two_sided3 {a c : ℕ} (hco : Nat.Coprime a c) (hc1 : 1 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) :
    (2 * (a:ℝ) / (2 * a + (sC c : ℝ) * c) - 150 * (c:ℝ) ^ 4 / (a:ℝ) ^ 2)
        * ((sC c : ℝ) * (2 * c - sC c) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6))
        - (9 + 7 * (c:ℝ)) * n
      ≤ (MminC a c n : ℝ)
    ∧ (MminC a c n : ℝ) ≤
      (sC c : ℝ) * (2 * c - sC c) * c ^ 3 * n ^ 2 / (8 * a ^ 6)
        * ((2 * ((a : ℝ) * (2 * c - sC c) + (sC c : ℝ) ^ 2) / (sC c * c * (2 * c - sC c)))
          / (1 + 2 * ((a : ℝ) * (2 * c - sC c) + (sC c : ℝ) ^ 2) / (sC c * c * (2 * c - sC c))))
      + ((c : ℝ) ^ 3 * n / a ^ 3 + 14 * (c : ℝ) ^ 2 * n / a ^ 2 + (c : ℝ) ^ 2 + 2 * c + a * c
        + 2 * a + 22) := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  exact ⟨MminC_second_order_lower3 hco hc1 ha34 n,
    MminC_upper_opt (by omega) hc1 hca hco n⟩

end AxayCO

namespace AxayAll

/-- **every a, c ≥ 1** (gcd form): with `d = gcd(a, c)`, `a' = a/d`, `c' = c/d`, `a' ≥ 2³⁴c'⁷` -/
theorem MminC_second_order_gcd3 {a c : ℕ} (hc0 : 0 < c)
    (ha34 : 2 ^ 34 * (c / Nat.gcd a c) ^ 7 ≤ a / Nat.gcd a c) (n : ℕ) :
    let a' := a / Nat.gcd a c; let c' := c / Nat.gcd a c
    (2 * (a':ℝ) / (2 * a' + (sC c' : ℝ) * c') - 150 * (c':ℝ) ^ 4 / (a':ℝ) ^ 2)
        * ((sC c' : ℝ) * (2 * c' - sC c') * (c':ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a':ℝ) ^ 6))
        - (9 + 7 * (c':ℝ)) * n
      ≤ (MminC a c n : ℝ)
    ∧ (MminC a c n : ℝ) ≤
      (sC c' : ℝ) * (2 * c' - sC c') * (c':ℝ) ^ 3 * n ^ 2 / (8 * (a':ℝ) ^ 6)
        * ((2 * ((a' : ℝ) * (2 * c' - sC c') + (sC c' : ℝ) ^ 2) / (sC c' * c' * (2 * c' - sC c')))
          / (1 + 2 * ((a' : ℝ) * (2 * c' - sC c') + (sC c' : ℝ) ^ 2) / (sC c' * c' * (2 * c' - sC c'))))
      + ((c' : ℝ) ^ 3 * n / (a':ℝ) ^ 3 + 14 * (c' : ℝ) ^ 2 * n / (a':ℝ) ^ 2 + (c' : ℝ) ^ 2 + 2 * c'
        + a' * c' + 2 * a' + 22) := by
  intro a' c'
  set d := Nat.gcd a c with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    rw [hd]; exact Nat.gcd_ne_zero_right (by omega))
  have hcop : Nat.Coprime (a / d) (c / d) := Nat.coprime_div_gcd_div_gcd (by omega)
  have ea : a = d * (a / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)).symm
  have ec : c = d * (c / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)).symm
  have hc1 : 1 ≤ c / d := by
    rcases Nat.eq_zero_or_pos (c / d) with h | h
    · rw [h, mul_zero] at ec; omega
    · exact h
  have hM : MminC a c n = MminC (a / d) (c / d) n := by
    conv_lhs => rw [ea, ec]
    exact MminC_scale hd1 _ _ n
  rw [hM]
  exact AxayCO.MminC_second_order_two_sided3 hcop hc1 ha34 n

end AxayAll
