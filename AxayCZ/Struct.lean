import AxayCZ.Defs

open Finset

namespace AxayCZ

variable {a c n P1 P2 P3 : ℕ}

lemma sol_sum_le (ha : 1 ≤ a) {x y z P : ℕ} (h : a * x + a * y = c * z) (hz : z ≤ P) :
    x + y ≤ c * P / a := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have e : (x + y) * a = c * z := by rw [← h]; ring
  rw [e]; exact Nat.mul_le_mul_left c hz

/-- structure of a monochromatic solution for the pairing colouring -/
lemma mono_struct (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c)
    (hP3 : P3 = c * n / a) (hP2 : P2 = c * P3 / a) (hP1 : P1 = P2 / 2)
    {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz1 : 1 ≤ z) (hz : z ≤ n)
    (h : a * x + a * y = c * z) (h1 : colU a c P1 P2 P3 x = colU a c P1 P2 P3 y)
    (h2 : colU a c P1 P2 P3 y = colU a c P1 P2 P3 z) :
    c ∣ 2 * x ∧ ∃ t, 1 ≤ t ∧ z = a * t ∧ c * t = x + y ∧
      ((c ∣ 2 * (a * t) ∧ a * t ≤ P1) ∨
        (¬ c ∣ 2 * (a * t) ∧ 2 * ((a * t) % c) < c ∧ a * t ≤ P2)) := by
  have hsum : x + y ≤ P3 := hP3 ▸ sol_sum_le ha h hz
  have hcxy : c ∣ x + y := by
    have : c ∣ a * (x + y) := ⟨z, by rw [mul_add]; exact h⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hac.symm this
  have hres := resid_sum hc hcxy
  have hrx : x % c < c := Nat.mod_lt _ (by omega)
  have hry : y % c < c := Nat.mod_lt _ (by omega)
  have haz : a ∣ z := by
    have : a ∣ c * z := ⟨x + y, by rw [← h]; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hac this
  obtain ⟨t, rfl⟩ := haz
  have hct : c * t = x + y := by
    have : a * (c * t) = a * (x + y) := by rw [mul_add, h]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp at hz1
    · exact h0
  have hP12 : 2 * P1 ≤ P2 := by omega
  -- the colour of `z`
  cases hcol : colU a c P1 P2 P3 (a * t) with
  | false =>
    exfalso
    have hzc := colU_false hc hcol
    have hxy2 : x + y ≤ P2 := hP2 ▸ sol_sum_le ha h hzc.1
    have hxc := colU_false hc (by rw [h1, h2, hcol])
    have hyc := colU_false hc (by rw [h2, hcol])
    rcases hres with hr | hr
    · have := hxc.2.1 (by omega); have := hyc.2.1 (by omega); omega
    · by_cases hs : x % c = 0 ∨ 2 * (x % c) = c
      · have := hxc.2.1 hs; have := hyc.2.1 (by omega); omega
      · by_cases hj : 2 * (x % c) < c
        · have := hxc.2.2 hs hj; omega
        · have := hyc.2.2 (by omega) (by omega); omega
  | true =>
    have hxt := colU_true (P1 := P1) (P2 := P2) (P3 := P3) (a := a) hc (by rw [h1, h2, hcol]) (by omega)
    have hyt := colU_true (P1 := P1) (P2 := P2) (P3 := P3) (a := a) hc (by rw [h2, hcol]) (by omega)
    -- x and y are self-paired
    have hxs : x % c = 0 ∨ 2 * (x % c) = c := by
      by_contra hs
      by_cases hj : 2 * (x % c) < c
      · exact hyt.2.2 (by omega) (by omega)
      · exact hxt.2.2 hs hj
    have hys : y % c = 0 ∨ 2 * (y % c) = c := by omega
    have hxP := hxt.1 hxs
    have hyP := hyt.1 hys
    -- z ≤ P3
    have hzP3 : a * t ≤ P3 := by
      have e1 : c * (a * t) = a * (x + y) := by rw [mul_add, h]
      have e2 : a * (x + y) ≤ a * P2 := Nat.mul_le_mul_left a (by omega)
      have e3 : a * P2 ≤ c * P3 := by
        rw [hP2]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
      exact Nat.le_of_mul_le_mul_left (by rw [e1]; omega) (by omega : 0 < c)
    have hzt := colU_true (P1 := P1) (P2 := P2) (P3 := P3) (a := a) hc hcol hzP3
    refine ⟨(dvd_two_mul_iff hc).mpr hxs, t, ht1, rfl, hct, ?_⟩
    rw [dvd_two_mul_iff hc]
    by_cases hs : (a * t) % c = 0 ∨ 2 * ((a * t) % c) = c
    · exact Or.inl ⟨hs, hzt.1 hs⟩
    · by_cases hj : 2 * ((a * t) % c) < c
      · exact Or.inr ⟨hs, hj, hzt.2.1 hs hj (dvd_mul_right a t)⟩
      · exact (hzt.2.2 hs hj).elim

end AxayCZ
