/-
  AxayCZ.U6Gen — the six-threshold colouring at `n = a² D`: the monochromatic count is at most
  an explicit quadratic form `MQ` in `D` and the five thresholds, plus `150 a² c² (D + 1)`.
-/
import AxayCZ.U6Red

open Finset Asym

noncomputable section

namespace AxayU6

variable {a c D kB kA0 kA1 kT1 kT0 : ℕ}

/-- the quadratic form of the six-threshold colouring -/
def MQ (a c D kB kA0 kA1 kT1 kT0 : ℕ) : ℝ :=
  sSv c * (((a:ℝ) - 1) ^ 2 * ((D:ℝ) - 2 * kB) ^ 2 / 2
      + ((a:ℝ) - 1) * ((D:ℝ) - kB - kA0) ^ 2 + ((D:ℝ) - 2 * kA0) ^ 2 / 2)
    + (sPv c + sMv c) * (a:ℝ) * (((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2
    + sSv c / c * Iq 0 (c * kA0) ((c:ℝ) - 2 * α1 a c / a) (2 * 0)
    + sPv c / c * Iq 0 (c * kA1) ((c:ℝ) - 2 * α1 a c / a) (2 * 0)
    + sPv c / c * Iq (c * kT1) (c * kT0) ((c:ℝ) - 2 * α3 a c / a) (2 * β3 a c kB kA0 kA1)
    + Iq (c * kT0) (a * kT1) ((c:ℝ) - 2 * α3 a c / a) (2 * β3 a c kB kA0 kA1)
    + Iq (a * kT1) (a * kT0) ((c:ℝ) - 2 * α4b a c / a) (2 * β4b a c kB kA0 kA1 kT1)
    + Iq (a * kT0) (a * D) ((c:ℝ) - 2 * α4c a c / a) (2 * β4c a c kB kA0 kA1 kT1 kT0)

set_option maxHeartbeats 1000000 in
/-- **the six-threshold upper bound** -/
theorem mono_le_MQ (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a)
    (hD : 1 ≤ D) (hB : 2 * kB ≤ D) (hBA : kB + kA0 ≤ D) (hA0 : 2 * kA0 ≤ D)
    (hA0T0 : kA0 ≤ kT0) (hA1T1 : kA1 ≤ kT1) (hT : kT1 ≤ kT0) (hT0 : kT0 ≤ D)
    (hT1p : 1 ≤ kT1) (hAT : D + 1 ≤ kA0 + kT0) (hTT : D + 1 ≤ kT1 + kT0)
    (hcA : c * kA1 ≤ a * kA0) (hcT : c * kT0 ≤ a * kT1) :
    (AxayCZ.monoC a c (a * a * D) (col6 a c D kB kA0 kA1 kT1 kT0) : ℝ)
      ≤ MQ a c D kB kA0 kA1 kT1 kT0 + 150 * (a:ℝ) ^ 2 * c ^ 2 * (D + 1) := by
  have h1 := monoC_le_sum ha hca hac (a * a * D) (col6 a c D kB kA0 kA1 kT1 kT0)
  have hn : a * a * D / a = a * D := by
    rw [Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
  rw [hn] at h1
  have h2 := blue_le (D := D) (kB := kB) (kA0 := kA0) (kA1 := kA1) (kT1 := kT1) (kT0 := kT0)
    hac ha hc
  have h3 := blue_main (c := c) ha hD hB hBA hA0 hA0T0 hA1T1 (hT.trans hT0) hT0 hT1p hAT hTT
  have h4 := red_le (kB := kB) hac ha hc hca (by omega) hA0T0 hA1T1 hT hT0 hcA hcT
  have e : ∑ t ∈ Icc 1 (a * D), fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * t)
        * (2 * ∑ x ∈ Icc 1 (c * t - 1), fr (col6 a c D kB kA0 kA1 kT1 kT0) x
          - ((c * t - 1 : ℕ) : ℝ))
      = ∑ t ∈ Icc 1 (a * D), fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * t)
        * Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t := rfl
  rw [e] at h1
  -- the blue `O(D)` term
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have sT : sSv c + sPv c + sMv c = c := s_total
  have sS0 : 0 ≤ sSv c := sS_nn c
  have sP0 : 0 ≤ sPv c := sP_nn c
  have sM0 : 0 ≤ sMv c := sM_nn c
  have hb : 2 * ((D:ℝ) + 1) * (sSv c * (a:ℝ) ^ 2 + (sPv c + sMv c) * a)
      ≤ 2 * ((D:ℝ) + 1) * (c * (a:ℝ) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have haa : (a:ℝ) ≤ (a:ℝ) ^ 2 := by nlinarith
    have : (sPv c + sMv c) * (a:ℝ) ≤ (sPv c + sMv c) * a ^ 2 :=
      mul_le_mul_of_nonneg_left haa (by positivity)
    have e2 : sSv c * (a:ℝ) ^ 2 + (sPv c + sMv c) * a ^ 2 = c * a ^ 2 := by rw [← sT]; ring
    linarith
  have hK : 2 * ((D:ℝ) + 1) * (c * (a:ℝ) ^ 2) + (6 * (24 * (a:ℝ) ^ 2 * c ^ 2 * (D + 1))
      + 4 * c * a * (D + 1)) ≤ 150 * (a:ℝ) ^ 2 * c ^ 2 * (D + 1) := by
    have u1 : (c:ℝ) * a ^ 2 ≤ a ^ 2 * c ^ 2 := by
      have := mul_le_mul_of_nonneg_right hc1 (by positivity : (0:ℝ) ≤ c * a ^ 2)
      linarith [show (c:ℝ) * (c * a ^ 2) = a ^ 2 * c ^ 2 by ring]
    have u2 : (c:ℝ) * a ≤ a ^ 2 * c ^ 2 := by
      have hu : (1:ℝ) ≤ c * a := by nlinarith
      have := mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ c * a)
      linarith [show (c:ℝ) * a * (c * a) = a ^ 2 * c ^ 2 by ring]
    have hD1 : (0:ℝ) ≤ D + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right u1 hD1, mul_le_mul_of_nonneg_right u2 hD1]
  unfold MQ
  unfold sSv sPv sMv at *
  linarith

end AxayU6
