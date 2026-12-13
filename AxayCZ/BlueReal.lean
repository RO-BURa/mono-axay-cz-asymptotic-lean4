import Mathlib

namespace AxayCZ

set_option maxHeartbeats 4000000 in
/-- the blue count, pure real algebra -/
lemma blue_real {W k1 kB kC k2 S1 S2 d1 d2 v Y a c s m J : ℝ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hsm : s * m = c) (hm : m ≤ c)
    (hJ0 : 0 ≤ J) (hJc : 2 * J ≤ c) (hsJ : s + 4 * J = 2 * c - s)
    (hk10 : 0 ≤ k1) (hS10 : 0 ≤ S1) (hS20 : 0 ≤ S2) (hk20 : 0 ≤ k2)
    (hd10 : 0 ≤ d1) (hd20 : 0 ≤ d2) (hv0 : 0 ≤ v) (hvY : v ≤ Y)
    (hd1 : d1 ≤ v + 1) (hd2 : d2 ≤ 2 * v + 1)
    (hk1 : a * m * k1 ≤ d1 + a * m)
    (hS1 : 2 * (a * m) * S1 ≤ d1 ^ 2 + 2 * (a * m) * d1 + 2 * (a * m) ^ 2)
    (hB : c * kB ≤ S1 + c * k1)
    (hk2 : a * c * k2 ≤ J * (d2 + a * c))
    (hS2 : 2 * (a * c) * S2 ≤ J * (d2 ^ 2 + 2 * (a * c) * d2 + 2 * (a * c) ^ 2))
    (hC : c * kC ≤ S2 + c * k2)
    (hW : W ≤ k1 ^ 2 + 2 * kB + 2 * kC) :
    a ^ 2 * c ^ 2 * W ≤ v ^ 2 * (a * (2 * c - s) + s ^ 2)
      + a ^ 2 * c ^ 2 * (28 * Y + 22 + 2 * a + a * c + c) := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hac0 : 0 < a * c := by positivity
  -- clear the `m`s
  have hk1' : a * c * k1 ≤ s * d1 + a * c := by
    have := mul_le_mul_of_nonneg_left hk1 (by linarith : (0:ℝ) ≤ s)
    have e1 : s * (a * m * k1) = a * c * k1 := by rw [← hsm]; ring
    have e2 : s * (d1 + a * m) = s * d1 + a * c := by rw [← hsm]; ring
    linarith
  have hS1' : 2 * a ^ 2 * c * S1 ≤ a * s * d1 ^ 2 + 2 * a ^ 2 * c * d1 + 2 * a ^ 3 * c * m := by
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0:ℝ) ≤ a * s)
    have e1 : a * s * (2 * (a * m) * S1) = 2 * a ^ 2 * c * S1 := by rw [← hsm]; ring
    have e2 : a * s * (d1 ^ 2 + 2 * (a * m) * d1 + 2 * (a * m) ^ 2)
        = a * s * d1 ^ 2 + 2 * a ^ 2 * c * d1 + 2 * a ^ 3 * c * m := by rw [← hsm]; ring
    linarith
  have hk1sq : (a * c * k1) ^ 2 ≤ (s * d1 + a * c) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hk1'
  have hS2' : 2 * a ^ 2 * c * S2 ≤ a * J * (d2 ^ 2 + 2 * (a * c) * d2 + 2 * (a * c) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hS2 ha0.le
    nlinarith
  -- step 1
  have step1 : a ^ 2 * c ^ 2 * W ≤ (s * d1 + a * c) ^ 2
      + (a * s * d1 ^ 2 + 2 * a ^ 2 * c * d1 + 2 * a ^ 3 * c * m)
      + 2 * a * c * (s * d1 + a * c)
      + a * J * (d2 ^ 2 + 2 * (a * c) * d2 + 2 * (a * c) ^ 2)
      + 2 * a * c * J * (d2 + a * c) := by
    have h1 : a ^ 2 * c ^ 2 * W ≤ (a * c * k1) ^ 2 + 2 * a ^ 2 * c * (c * kB)
        + 2 * a ^ 2 * c * (c * kC) := by nlinarith
    have h2 : 2 * a ^ 2 * c * (c * kB) ≤ 2 * a ^ 2 * c * S1 + 2 * a * c * (a * c * k1) := by
      have := mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 2 * a ^ 2 * c)
      nlinarith
    have h3 : 2 * a ^ 2 * c * (c * kC) ≤ 2 * a ^ 2 * c * S2 + 2 * a * c * (a * c * k2) := by
      have := mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ 2 * a ^ 2 * c)
      nlinarith
    have h4 : 2 * a * c * (a * c * k1) ≤ 2 * a * c * (s * d1 + a * c) :=
      mul_le_mul_of_nonneg_left hk1' (by positivity)
    have h5 : 2 * a * c * (a * c * k2) ≤ 2 * a * c * (J * (d2 + a * c)) :=
      mul_le_mul_of_nonneg_left hk2 (by positivity)
    nlinarith
  -- step 2: substitute d1 ≤ v + 1, d2 ≤ 2v + 1
  have hs0 : 0 ≤ s := by linarith
  have hm0 : 0 ≤ m := by
    by_contra h; push_neg at h; nlinarith
  have step2 : (s * d1 + a * c) ^ 2
      + (a * s * d1 ^ 2 + 2 * a ^ 2 * c * d1 + 2 * a ^ 3 * c * m)
      + 2 * a * c * (s * d1 + a * c)
      + a * J * (d2 ^ 2 + 2 * (a * c) * d2 + 2 * (a * c) ^ 2)
      + 2 * a * c * J * (d2 + a * c)
      ≤ (s * (v + 1) + a * c) ^ 2
      + (a * s * (v + 1) ^ 2 + 2 * a ^ 2 * c * (v + 1) + 2 * a ^ 3 * c * m)
      + 2 * a * c * (s * (v + 1) + a * c)
      + a * J * ((2 * v + 1) ^ 2 + 2 * (a * c) * (2 * v + 1) + 2 * (a * c) ^ 2)
      + 2 * a * c * J * ((2 * v + 1) + a * c) := by
    gcongr
  -- step 3: the polynomial
  have hac1 : 1 ≤ a * c := by nlinarith
  set Q := a ^ 2 * c ^ 2 with hQ
  have hQac : a * c ≤ Q := by
    calc a * c ≤ (a * c) * (a * c) := le_mul_of_one_le_right hac0.le hac1
      _ = Q := by rw [hQ]; ring
  have hQ1 : 1 ≤ Q := le_trans hac1 hQac
  have haac : a ≤ a * c := le_mul_of_one_le_right ha0.le hc
  have hQa2c : a ^ 2 * c ≤ Q := by
    calc a ^ 2 * c ≤ a ^ 2 * c * c := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ a ^ 2 * c) hc
      _ = Q := by rw [hQ]; ring
  have hQac2 : a * c ^ 2 ≤ Q := by
    calc a * c ^ 2 ≤ a * c ^ 2 * a := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ a * c ^ 2) ha
      _ = Q := by rw [hQ]; ring
  have t1 : s ^ 2 ≤ 4 := by nlinarith
  have t2 : a * c * s ≤ 2 * (a * c) := by
    calc a * c * s ≤ a * c * 2 := mul_le_mul_of_nonneg_left hs2 hac0.le
      _ = 2 * (a * c) := by ring
  have t3 : a * s ≤ 2 * a := by
    calc a * s ≤ a * 2 := mul_le_mul_of_nonneg_left hs2 ha0.le
      _ = 2 * a := by ring
  have t4 : 2 * (a * J) ≤ a * c := by
    calc 2 * (a * J) = a * (2 * J) := by ring
      _ ≤ a * c := mul_le_mul_of_nonneg_left hJc ha0.le
  have t5 : 2 * (a ^ 2 * c * J) ≤ Q := by
    calc 2 * (a ^ 2 * c * J) = a ^ 2 * c * (2 * J) := by ring
      _ ≤ a ^ 2 * c * c := mul_le_mul_of_nonneg_left hJc (by positivity : (0:ℝ) ≤ a ^ 2 * c)
      _ = Q := by rw [hQ]; ring
  have t6 : 2 * (a * c * J) ≤ a * c ^ 2 := by
    calc 2 * (a * c * J) = a * c * (2 * J) := by ring
      _ ≤ a * c * c := mul_le_mul_of_nonneg_left hJc (by positivity : (0:ℝ) ≤ a * c)
      _ = a * c ^ 2 := by ring
  have t7 : a ^ 3 * c * m ≤ a ^ 3 * c ^ 2 := by
    calc a ^ 3 * c * m ≤ a ^ 3 * c * c := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ a ^ 3 * c)
      _ = a ^ 3 * c ^ 2 := by ring
  have t8 : 2 * (a ^ 3 * c ^ 2 * J) ≤ a ^ 3 * c ^ 3 := by
    calc 2 * (a ^ 3 * c ^ 2 * J) = a ^ 3 * c ^ 2 * (2 * J) := by ring
      _ ≤ a ^ 3 * c ^ 2 * c := mul_le_mul_of_nonneg_left hJc (by positivity : (0:ℝ) ≤ a ^ 3 * c ^ 2)
      _ = a ^ 3 * c ^ 3 := by ring
  have t9 : 2 * (Q * J) ≤ a ^ 2 * c ^ 3 := by
    calc 2 * (Q * J) = Q * (2 * J) := by ring
      _ ≤ Q * c := mul_le_mul_of_nonneg_left hJc (by linarith : (0:ℝ) ≤ Q)
      _ = a ^ 2 * c ^ 3 := by rw [hQ]; ring
  have t10 : a * J ≤ Q := by linarith
  have lin : 2 * s ^ 2 + 2 * a * c * s + 2 * a * s + 2 * a ^ 2 * c + 2 * a * c * s + 4 * a * J
      + 4 * a ^ 2 * c * J + 4 * a * c * J ≤ 28 * Q := by
    have e : 2 * s ^ 2 + 2 * a * c * s + 2 * a * s + 2 * a ^ 2 * c + 2 * a * c * s + 4 * a * J
      + 4 * a ^ 2 * c * J + 4 * a * c * J = 2 * s ^ 2 + 4 * (a * c * s) + 2 * (a * s)
        + 2 * (a ^ 2 * c) + 2 * (2 * (a * J)) + 2 * (2 * (a ^ 2 * c * J))
        + 2 * (2 * (a * c * J)) := by ring
    rw [e]; linarith
  have con : s ^ 2 + 2 * a * c * s + a ^ 2 * c ^ 2 + a * s + 2 * a ^ 2 * c + 2 * a ^ 3 * c * m
      + 2 * a * c * s + 2 * a ^ 2 * c ^ 2 + a * J + 2 * a ^ 2 * c * J + 2 * a ^ 3 * c ^ 2 * J
      + 2 * a * c * J + 2 * a ^ 2 * c ^ 2 * J
      ≤ Q * (22 + 2 * a + a * c + c) := by
    have e : s ^ 2 + 2 * a * c * s + a ^ 2 * c ^ 2 + a * s + 2 * a ^ 2 * c + 2 * a ^ 3 * c * m
      + 2 * a * c * s + 2 * a ^ 2 * c ^ 2 + a * J + 2 * a ^ 2 * c * J + 2 * a ^ 3 * c ^ 2 * J
      + 2 * a * c * J + 2 * a ^ 2 * c ^ 2 * J
      = s ^ 2 + 4 * (a * c * s) + 3 * Q + a * s + 2 * (a ^ 2 * c) + 2 * (a ^ 3 * c * m)
        + a * J + 2 * (a ^ 2 * c * J) + 2 * (a ^ 3 * c ^ 2 * J) + 2 * (a * c * J)
        + 2 * (Q * J) := by rw [hQ]; ring
    have e2 : Q * (22 + 2 * a + a * c + c) = 22 * Q + 2 * (a ^ 3 * c ^ 2) + a ^ 3 * c ^ 3
        + a ^ 2 * c ^ 3 := by rw [hQ]; ring
    rw [e, e2]; linarith
  have expand : (s * (v + 1) + a * c) ^ 2
      + (a * s * (v + 1) ^ 2 + 2 * a ^ 2 * c * (v + 1) + 2 * a ^ 3 * c * m)
      + 2 * a * c * (s * (v + 1) + a * c)
      + a * J * ((2 * v + 1) ^ 2 + 2 * (a * c) * (2 * v + 1) + 2 * (a * c) ^ 2)
      + 2 * a * c * J * ((2 * v + 1) + a * c)
      = v ^ 2 * (s ^ 2 + a * (s + 4 * J))
      + v * (2 * s ^ 2 + 2 * a * c * s + 2 * a * s + 2 * a ^ 2 * c + 2 * a * c * s + 4 * a * J
        + 4 * a ^ 2 * c * J + 4 * a * c * J)
      + (s ^ 2 + 2 * a * c * s + a ^ 2 * c ^ 2 + a * s + 2 * a ^ 2 * c + 2 * a ^ 3 * c * m
        + 2 * a * c * s + 2 * a ^ 2 * c ^ 2 + a * J + 2 * a ^ 2 * c * J + 2 * a ^ 3 * c ^ 2 * J
        + 2 * a * c * J + 2 * a ^ 2 * c ^ 2 * J) := by ring
  have hlinv : v * (2 * s ^ 2 + 2 * a * c * s + 2 * a * s + 2 * a ^ 2 * c + 2 * a * c * s + 4 * a * J
        + 4 * a ^ 2 * c * J + 4 * a * c * J) ≤ 28 * Q * Y := by
    calc _ ≤ v * (28 * Q) := mul_le_mul_of_nonneg_left lin hv0
      _ ≤ Y * (28 * Q) := mul_le_mul_of_nonneg_right hvY (by linarith : (0:ℝ) ≤ 28 * Q)
      _ = _ := by ring
  rw [hsJ] at expand
  have fin : v ^ 2 * (s ^ 2 + (a * (2 * c - s))) = v ^ 2 * (a * (2 * c - s) + s ^ 2) := by ring
  have e3 : Q * (28 * Y + 22 + 2 * a + a * c + c) = 28 * Q * Y + Q * (22 + 2 * a + a * c + c) := by
    ring
  rw [e3]
  linarith

end AxayCZ
