import AxayCZ.SumsT
import AxayCZ.Upper

open Finset

namespace AxayCZ

variable {a c n P1 P2 P3 Q1 Q2 : ℕ}

theorem two_c_monoR_le (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a) (hac : Nat.Coprime a c)
    (hP3 : P3 = c * n / a) (hP2 : P2 = c * P3 / a) (hP1 : P1 = P2 / 2)
    (hQ1 : Q1 ≤ P1) (hQ2 : Q2 ≤ P2) :
    2 * c * monoR a c n (colT a c P1 P2 P3 Q1 Q2) ≤
      sC c ^ 2 * ((Q1 / a) ^ 2 + 2 * mC c * (Q1 / a) + 2 * mC c ^ 2)
      + sC c * ((c - 1) / 2) * ((Q2 / a) ^ 2 + 2 * c * (Q2 / a) + 2 * c ^ 2) := by
  have h1 := monoR_colT_le ha hc hca hac hP3 hP2 hP1 hQ1 hQ2
  rw [sum_union (disj_T Q1 Q2)] at h1
  simp only [card_Xs c _ hc] at h1
  rw [← mul_sum, ← mul_sum] at h1
  have hS := sum_Tself hc hac Q1
  have hJ := sum_TJ hc hac (a := a) Q2
  have hsm := sC_mul_mC c
  set s := sC c
  set m := mC c
  set A := ∑ t ∈ Tself a c Q1, t
  set B := ∑ t ∈ TJ a c Q2, t
  set M := monoR a c n (colT a c P1 P2 P3 Q1 Q2)
  calc 2 * c * M ≤ 2 * c * (s * A + s * B) := Nat.mul_le_mul_left _ h1
    _ = s * s * (2 * m * A) + s * (2 * c * B) := by rw [← hsm]; ring
    _ ≤ _ := by
      apply Nat.add_le_add
      · rw [sq]; exact Nat.mul_le_mul_left _ hS
      · calc s * (2 * c * B) ≤ s * (((c - 1) / 2) * ((Q2 / a) ^ 2 + 2 * c * (Q2 / a) + 2 * c ^ 2)) :=
              Nat.mul_le_mul_left _ hJ
          _ = _ := by ring

/-- the red count in reals -/
lemma red_real (hc : 1 ≤ c) {M R1 R2 : ℕ} {θ τ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hτ0 : 0 ≤ τ)
    (hR1 : (R1 : ℝ) ≤ θ * τ) (hR2 : (R2 : ℝ) ≤ 2 * θ * τ)
    (hN : 2 * c * M ≤ sC c ^ 2 * (R1 ^ 2 + 2 * mC c * R1 + 2 * mC c ^ 2)
      + sC c * ((c - 1) / 2) * (R2 ^ 2 + 2 * c * R2 + 2 * c ^ 2)) :
    2 * (c : ℝ) * M ≤ sC c * (2 * c - sC c) * θ ^ 2 * τ ^ 2 + 4 * c ^ 2 * τ + 2 * c ^ 2 * (1 + c) := by
  obtain ⟨f1, f2, f3⟩ := sC_facts hc
  have hsm := sC_mul_mC c
  set s := sC c
  set m := mC c
  set J := (c - 1) / 2
  have hNr : 2 * (c : ℝ) * M ≤ (s : ℝ) ^ 2 * ((R1 : ℝ) ^ 2 + 2 * m * R1 + 2 * m ^ 2)
      + s * J * ((R2 : ℝ) ^ 2 + 2 * c * R2 + 2 * c ^ 2) := by exact_mod_cast hN
  have f1r : (s : ℝ) * s + 4 * s * J + s * s = 2 * c * s := by exact_mod_cast f1
  have f2r : (s : ℝ) * (1 + 2 * J) ≤ 2 * c := by exact_mod_cast f2
  have f3r : (s : ℝ) * J ≤ c := by exact_mod_cast f3
  have hsmr : (s : ℝ) * m = c := by exact_mod_cast hsm
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hR10 : (0 : ℝ) ≤ R1 := Nat.cast_nonneg _
  have hR20 : (0 : ℝ) ≤ R2 := Nat.cast_nonneg _
  have hθτ : θ * τ ≤ τ := by nlinarith
  have hA : (s : ℝ) ^ 2 * ((R1 : ℝ) ^ 2 + 2 * m * R1 + 2 * m ^ 2)
      ≤ (s : ℝ) ^ 2 * ((θ * τ) ^ 2 + 2 * m * τ + 2 * m ^ 2) := by
    gcongr; linarith
  have hB : (s : ℝ) * J * ((R2 : ℝ) ^ 2 + 2 * c * R2 + 2 * c ^ 2)
      ≤ (s : ℝ) * J * ((2 * θ * τ) ^ 2 + 2 * c * (2 * τ) + 2 * c ^ 2) := by
    gcongr; linarith
  have hsq : (s : ℝ) ^ 2 + 4 * s * J = s * (2 * c - s) := by nlinarith
  have e : (s : ℝ) ^ 2 * ((θ * τ) ^ 2 + 2 * m * τ + 2 * m ^ 2)
      + s * J * ((2 * θ * τ) ^ 2 + 2 * c * (2 * τ) + 2 * c ^ 2)
      = (s ^ 2 + 4 * s * J) * θ ^ 2 * τ ^ 2 + 2 * c * (s * (1 + 2 * J)) * τ
        + 2 * c ^ 2 * (1 + s * J) := by
    have : (s : ℝ) ^ 2 * m ^ 2 = c ^ 2 := by rw [← hsmr]; ring
    have h2 : (s : ℝ) ^ 2 * m = s * c := by rw [← hsmr]; ring
    linear_combination 2 * this + 2 * τ * h2
  have hlin : 2 * (c : ℝ) * (s * (1 + 2 * J)) * τ ≤ 2 * c * (2 * c) * τ := by gcongr
  have hcon : 2 * (c : ℝ) ^ 2 * (1 + s * J) ≤ 2 * c ^ 2 * (1 + c) := by gcongr
  rw [hsq] at e
  nlinarith

end AxayCZ
