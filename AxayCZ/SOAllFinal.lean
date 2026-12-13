/-
  AxayCZ.SOAllFinal — **second order for every c ≥ 3** (odd and even together).
  With `s = gcd(2, c)` (`sC c`), `base = s(2c − s)c³n²/(8a⁶)`, gcd(a, c) = 1, a ≥ 2³⁴c⁷:
    (2a/(2a + sc) − 40c⁴/a²)·base − (9 + 7c)n ≤ M_{a,c}(n) ≤ base·k/(1 + k) + (lower order),
  `k/(1 + k) = 1 − sc/(2a) + O(c²/a²)` (`MminC_upper_opt`). So the minimal number of
  monochromatic solutions is `base·(1 − sc/(2a) + O(c⁴/a²)) + O(c n + a c)`.
  The gcd form reduces to `a/d`, `c/d` (`MminC_scale`).
-/
import AxayCZ.SOEvenFinal
import AxayCZ.UpperTOpt
import AxayCZ.AllCGcd

open AxayCZ

noncomputable section

namespace AxayCO

/-- the odd and even error terms are both at most `40c⁴/a²` -/
lemma eta_odd_le {a c : ℝ} (hc : 3 ≤ c) (ha : 0 < a) :
    (4 * c ^ 5 + 552 * c ^ 3) / (a ^ 2 * (2 * c - 1)) ≤ 40 * c ^ 4 / a ^ 2 := by
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have hc2 : 9 ≤ c ^ 2 := by nlinarith
  have hc3 : 0 < c ^ 3 := by positivity
  have q : 0 ≤ 76 * c ^ 2 - 40 * c - 552 := by nlinarith
  have h1 : (4 * c ^ 5 + 552 * c ^ 3) ≤ 40 * c ^ 4 * (2 * c - 1) := by
    nlinarith [mul_nonneg hc3.le q]
  have hA : 0 < a ^ 2 := by positivity
  nlinarith

lemma eta_even_le {a c : ℝ} (hc : 4 ≤ c) (ha : 0 < a) :
    (c ^ 4 + 290 * c ^ 3) / (a ^ 2 * (c - 1)) ≤ 40 * c ^ 4 / a ^ 2 := by
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have hc3 : 0 < c ^ 3 := by positivity
  have q : 0 ≤ 40 * c ^ 2 - 41 * c - 290 := by nlinarith
  have h1 : (c ^ 4 + 290 * c ^ 3) ≤ 40 * c ^ 4 * (c - 1) := by
    nlinarith [mul_nonneg hc3.le q]
  have hA : 0 < a ^ 2 := by positivity
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **second-order lower bound, every c ≥ 3** -/
theorem MminC_second_order_lower {a c : ℕ} (hco : Nat.Coprime a c) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) :
    (2 * (a:ℝ) / (2 * a + (sC c : ℝ) * c) - 40 * (c:ℝ) ^ 4 / (a:ℝ) ^ 2)
        * ((sC c : ℝ) * (2 * c - sC c) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6))
        - (9 + 7 * (c:ℝ)) * n
      ≤ (MminC a c n : ℝ) := by
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have ha1 : 1 ≤ a := by
    have : 1 ≤ 2 ^ 34 * c ^ 7 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  rcases Nat.even_or_odd c with hev | hodd
  · have hs : sC c = 2 := by
      have := Nat.even_iff.mp hev; unfold sC; simp [this]
    have hc4 : 4 ≤ c := by obtain ⟨k, hk⟩ := hev; omega
    have hc4r : (4:ℝ) ≤ c := by exact_mod_cast hc4
    have hL := MminC_second_order_even hco hev hc4 ha34 n
    rw [hs]; push_cast
    have hη := eta_even_le hc4r ha0
    have hθ : 2 * (a:ℝ) / (2 * a + 2 * c) = (a:ℝ) / (a + c) := by
      have : (0:ℝ) < a + c := by linarith
      field_simp
    rw [hθ]
    have hB : 0 ≤ (4 * (c:ℝ) - 4) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by
      have : (0:ℝ) ≤ 4 * c - 4 := by linarith
      positivity
    have e : 2 * (2 * (c:ℝ) - 2) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        = (4 * (c:ℝ) - 4) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by ring
    rw [e]
    have k := mul_le_mul_of_nonneg_right
      (show (a:ℝ) / (a + c) - 40 * (c:ℝ) ^ 4 / (a:ℝ) ^ 2
          ≤ (a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)) by linarith)
      hB
    have e2 : ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * (c:ℝ) - 4) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6))
        = ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
          * ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by ring
    linarith
  · have hs : sC c = 1 := by
      have := Nat.odd_iff.mp hodd; unfold sC; simp [this]
    have hL := MminC_second_order_odd hco hodd hc3 ha34 n
    rw [hs]; push_cast
    have hη := eta_odd_le hcr ha0
    have hB : 0 ≤ (2 * (c:ℝ) - 1) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by
      have : (0:ℝ) ≤ 2 * c - 1 := by linarith
      positivity
    have e : 1 * (2 * (c:ℝ) - 1) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        = (2 * (c:ℝ) - 1) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by ring
    have e1 : 2 * (a:ℝ) / (2 * a + 1 * c) = 2 * (a:ℝ) / (2 * a + c) := by ring_nf
    rw [e, e1]
    have k := mul_le_mul_of_nonneg_right
      (show 2 * (a:ℝ) / (2 * a + c) - 40 * (c:ℝ) ^ 4 / (a:ℝ) ^ 2
          ≤ 2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1))
          by linarith)
      hB
    have e2 : (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
        * ((2 * (c:ℝ) - 1) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6))
        = (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
          * ((2 * c - 1) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by ring
    linarith

/-- **two-sided second order, every c ≥ 3, gcd(a, c) = 1** -/
theorem MminC_second_order_two_sided {a c : ℕ} (hco : Nat.Coprime a c) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) :
    (2 * (a:ℝ) / (2 * a + (sC c : ℝ) * c) - 40 * (c:ℝ) ^ 4 / (a:ℝ) ^ 2)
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
  exact ⟨MminC_second_order_lower hco hc3 ha34 n,
    MminC_upper_opt (by omega) (by omega) hca hco n⟩

end AxayCO

namespace AxayAll

/-- **the gcd form**: with `d = gcd(a, c)`, `a' = a/d`, `c' = c/d ≥ 3`, `a' ≥ 2³⁴c'⁷` -/
theorem MminC_second_order_gcd {a c : ℕ} (hc0 : 0 < c) (hc3 : 3 ≤ c / Nat.gcd a c)
    (ha34 : 2 ^ 34 * (c / Nat.gcd a c) ^ 7 ≤ a / Nat.gcd a c) (n : ℕ) :
    let a' := a / Nat.gcd a c; let c' := c / Nat.gcd a c
    (2 * (a':ℝ) / (2 * a' + (sC c' : ℝ) * c') - 40 * (c':ℝ) ^ 4 / (a':ℝ) ^ 2)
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
  have hM : MminC a c n = MminC (a / d) (c / d) n := by
    conv_lhs => rw [ea, ec]
    exact MminC_scale hd1 _ _ n
  rw [hM]
  exact AxayCO.MminC_second_order_two_sided hcop hc3 ha34 n

end AxayAll
