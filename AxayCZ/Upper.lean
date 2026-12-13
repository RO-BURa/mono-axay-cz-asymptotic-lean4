import AxayCZ.Sums

open Finset

namespace AxayCZ

variable {a c : ℕ}

/-- the counting inequality in `ℕ` for the pairing colouring -/
theorem two_c_monoC_le (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c) (n : ℕ) :
    2 * c * monoC a c n (colU a c ((c * (c * n / a) / a) / 2) (c * (c * n / a) / a) (c * n / a)) ≤
      sC c ^ 2 * ((((c * (c * n / a) / a) / 2) / a) ^ 2
          + 2 * mC c * (((c * (c * n / a) / a) / 2) / a) + 2 * mC c ^ 2)
      + sC c * ((c - 1) / 2) * (((c * (c * n / a) / a) / a) ^ 2
          + 2 * c * ((c * (c * n / a) / a) / a) + 2 * c ^ 2) := by
  set P3 := c * n / a with hP3
  set P2 := c * P3 / a with hP2
  set P1 := P2 / 2 with hP1
  have h1 := monoC_colU_le ha hc hac hP3 hP2 hP1
  rw [sum_union (disj_T P1 P2)] at h1
  simp only [card_Xs c _ hc] at h1
  rw [← mul_sum, ← mul_sum] at h1
  have hS := sum_Tself hc hac P1
  have hJ := sum_TJ hc hac (a := a) P2
  have hsm := sC_mul_mC c
  set s := sC c
  set m := mC c
  set A := ∑ t ∈ Tself a c P1, t
  set B := ∑ t ∈ TJ a c P2, t
  set M := monoC a c n (colU a c P1 P2 P3)
  calc 2 * c * M ≤ 2 * c * (s * A + s * B) := Nat.mul_le_mul_left _ h1
    _ = s * s * (2 * m * A) + s * (2 * c * B) := by rw [← hsm]; ring
    _ ≤ _ := by
      apply Nat.add_le_add
      · rw [sq]; exact Nat.mul_le_mul_left _ hS
      · calc s * (2 * c * B) ≤ s * (((c - 1) / 2) * ((P2 / a) ^ 2 + 2 * c * (P2 / a) + 2 * c ^ 2)) :=
              Nat.mul_le_mul_left _ hJ
          _ = _ := by ring

lemma sC_facts (hc : 1 ≤ c) :
    sC c * sC c + 4 * sC c * ((c - 1) / 2) + sC c * sC c = 2 * c * sC c ∧
    sC c * (1 + 2 * ((c - 1) / 2)) ≤ 2 * c ∧ sC c * ((c - 1) / 2) ≤ c := by
  unfold sC; split_ifs with h <;> omega

/-- **Upper bound for `a x + a y = c z`** (all `a, c ≥ 1`, `gcd(a,c) = 1`, all `n`):
  `Mmin ≤ s(2c-s) c³ n² / (8 a⁶) + c³ n / a³ + c (c + 1)`, `s = gcd(2,c)`. -/
theorem MminC_upper (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c) (n : ℕ) :
    (MminC a c n : ℝ) ≤ (sC c : ℝ) * (2 * c - sC c) * c ^ 3 * n ^ 2 / (8 * a ^ 6)
        + (c : ℝ) ^ 3 * n / a ^ 3 + c * (c + 1) := by
  have hN := two_c_monoC_le ha hc hac n
  have hle := MminC_le a c n (colU a c ((c * (c * n / a) / a) / 2) (c * (c * n / a) / a) (c * n / a))
  obtain ⟨f1, f2, f3⟩ := sC_facts hc
  have hsm := sC_mul_mC c
  set P3 := c * n / a
  set P2 := c * P3 / a
  set T1 := (P2 / 2) / a
  set T2 := P2 / a
  set s := sC c
  set m := mC c
  set J := (c - 1) / 2
  set M := monoC a c n (colU a c (P2 / 2) P2 P3)
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set τ : ℝ := (c : ℝ) ^ 2 * n / (2 * a ^ 3) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  -- real bounds on the thresholds
  have hP3 : (P3 : ℝ) ≤ c * n / a := by
    calc (P3 : ℝ) ≤ ((c * n : ℕ) : ℝ) / a := Nat.cast_div_le
      _ = c * n / a := by push_cast; ring
  have hP2 : (P2 : ℝ) ≤ c * (c * n / a) / a := by
    calc (P2 : ℝ) ≤ ((c * P3 : ℕ) : ℝ) / a := Nat.cast_div_le
      _ = c * P3 / a := by push_cast; ring
      _ ≤ c * (c * n / a) / a := by gcongr
  have hT2 : (T2 : ℝ) ≤ 2 * τ := by
    calc (T2 : ℝ) ≤ (P2 : ℝ) / a := Nat.cast_div_le
      _ ≤ c * (c * n / a) / a / a := by gcongr
      _ = 2 * τ := by rw [hτ]; field_simp
  have hT1 : (T1 : ℝ) ≤ τ := by
    calc (T1 : ℝ) ≤ ((P2 / 2 : ℕ) : ℝ) / a := Nat.cast_div_le
      _ ≤ ((P2 : ℝ) / 2) / a := by gcongr; exact Nat.cast_div_le
      _ ≤ (c * (c * n / a) / a / 2) / a := by gcongr
      _ = τ := by rw [hτ]; field_simp
  have hT10 : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
  have hT20 : (0 : ℝ) ≤ T2 := Nat.cast_nonneg _
  -- cast the ℕ inequality
  have hNr : 2 * (c : ℝ) * M ≤ (s : ℝ) ^ 2 * ((T1 : ℝ) ^ 2 + 2 * m * T1 + 2 * m ^ 2)
      + s * J * ((T2 : ℝ) ^ 2 + 2 * c * T2 + 2 * c ^ 2) := by exact_mod_cast hN
  have f1r : (s : ℝ) * s + 4 * s * J + s * s = 2 * c * s := by exact_mod_cast f1
  have f2r : (s : ℝ) * (1 + 2 * J) ≤ 2 * c := by exact_mod_cast f2
  have f3r : (s : ℝ) * J ≤ c := by exact_mod_cast f3
  have hsmr : (s : ℝ) * m = c := by exact_mod_cast hsm
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hA : (s : ℝ) ^ 2 * ((T1 : ℝ) ^ 2 + 2 * m * T1 + 2 * m ^ 2)
      ≤ (s : ℝ) ^ 2 * (τ ^ 2 + 2 * m * τ + 2 * m ^ 2) := by gcongr
  have hB : (s : ℝ) * J * ((T2 : ℝ) ^ 2 + 2 * c * T2 + 2 * c ^ 2)
      ≤ (s : ℝ) * J * ((2 * τ) ^ 2 + 2 * c * (2 * τ) + 2 * c ^ 2) := by gcongr
  have hsq : (s : ℝ) ^ 2 + 4 * s * J = s * (2 * c - s) := by nlinarith
  have hC : (s : ℝ) ^ 2 * (τ ^ 2 + 2 * m * τ + 2 * m ^ 2)
      + s * J * ((2 * τ) ^ 2 + 2 * c * (2 * τ) + 2 * c ^ 2)
      ≤ s * (2 * c - s) * τ ^ 2 + 4 * c ^ 2 * τ + 2 * c ^ 2 * (1 + c) := by
    have e : (s : ℝ) ^ 2 * (τ ^ 2 + 2 * m * τ + 2 * m ^ 2)
        + s * J * ((2 * τ) ^ 2 + 2 * c * (2 * τ) + 2 * c ^ 2)
        = (s ^ 2 + 4 * s * J) * τ ^ 2 + 2 * c * (s * (1 + 2 * J)) * τ
          + 2 * c ^ 2 * (1 + s * J) := by
      have : (s : ℝ) ^ 2 * m ^ 2 = c ^ 2 := by rw [← hsmr]; ring
      have h2 : (s : ℝ) ^ 2 * m = s * c := by rw [← hsmr]; ring
      linear_combination 2 * this + 2 * τ * h2
    rw [e, hsq]
    have : 2 * (c : ℝ) * (s * (1 + 2 * J)) * τ ≤ 2 * c * (2 * c) * τ := by gcongr
    nlinarith
  have hfin : 2 * (c : ℝ) * M ≤ 2 * c * ((s : ℝ) * (2 * c - s) * c ^ 3 * n ^ 2 / (8 * a ^ 6)
        + (c : ℝ) ^ 3 * n / a ^ 3 + c * (c + 1)) := by
    have e : 2 * (c : ℝ) * ((s : ℝ) * (2 * c - s) * c ^ 3 * n ^ 2 / (8 * a ^ 6)
        + (c : ℝ) ^ 3 * n / a ^ 3 + c * (c + 1))
        = s * (2 * c - s) * τ ^ 2 + 4 * c ^ 2 * τ + 2 * c ^ 2 * (1 + c) := by
      rw [hτ]; field_simp; ring
    rw [e]; linarith
  have hM : (M : ℝ) ≤ (s : ℝ) * (2 * c - s) * c ^ 3 * n ^ 2 / (8 * a ^ 6)
        + (c : ℝ) ^ 3 * n / a ^ 3 + c * (c + 1) :=
    le_of_mul_le_mul_left hfin (by positivity)
  calc (MminC a c n : ℝ) ≤ M := by exact_mod_cast hle
    _ ≤ _ := hM

end AxayCZ
