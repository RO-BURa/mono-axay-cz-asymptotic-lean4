import AxayCZ.RedT
import AxayCZ.BlueReal

open Finset

namespace AxayCZ

variable {a c : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Second-order upper bound for `a x + a y = c z`** (`1 ≤ c ≤ a`, `gcd(a,c) = 1`, any
  `θ ∈ [0,1]`, all `n`), from the θ-pairing colouring. -/
theorem MminC_upper_theta (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a) (hac : Nat.Coprime a c)
    (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (MminC a c n : ℝ) ≤
      (sC c : ℝ) * (2 * c - sC c) * c ^ 3 * n ^ 2 / (8 * a ^ 6) * θ ^ 2
      + ((a : ℝ) * (2 * c - sC c) + (sC c : ℝ) ^ 2) * c ^ 2 * n ^ 2 * (1 - θ) ^ 2 / (4 * a ^ 6)
      + ((c : ℝ) ^ 3 * n / a ^ 3 + 14 * (c : ℝ) ^ 2 * n / a ^ 2 + (c : ℝ) ^ 2 + 2 * c + a * c
        + 2 * a + 22) := by
  -- thresholds
  set P3 := c * n / a with hP3
  set P2 := c * P3 / a with hP2
  set P1 := P2 / 2 with hP1
  set Q1 := ⌊θ * (P1 : ℝ)⌋₊ with hQ1d
  set Q2 := ⌊θ * (P2 : ℝ)⌋₊ with hQ2d
  have hP10 : (0 : ℝ) ≤ P1 := Nat.cast_nonneg _
  have hP20 : (0 : ℝ) ≤ P2 := Nat.cast_nonneg _
  have hQ1 : Q1 ≤ P1 := Nat.floor_le_of_le (by nlinarith)
  have hQ2 : Q2 ≤ P2 := Nat.floor_le_of_le (by nlinarith)
  have hQ1le : (Q1 : ℝ) ≤ θ * P1 := Nat.floor_le (by positivity)
  have hQ2le : (Q2 : ℝ) ≤ θ * P2 := Nat.floor_le (by positivity)
  have hQ1gt : θ * P1 < Q1 + 1 := Nat.lt_floor_add_one _
  have hQ2gt : θ * P2 < Q2 + 1 := Nat.lt_floor_add_one _
  have hP12 : P2 ≤ 2 * P1 + 1 := by omega
  set col := colT a c P1 P2 P3 Q1 Q2
  -- real setup
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set τ : ℝ := (c : ℝ) ^ 2 * n / (2 * a ^ 3) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hP3r : (P3 : ℝ) ≤ c * n / a := by
    calc (P3 : ℝ) ≤ ((c * n : ℕ) : ℝ) / a := Nat.cast_div_le
      _ = c * n / a := by push_cast; ring
  have hP2r : (P2 : ℝ) ≤ 2 * (a * τ) := by
    calc (P2 : ℝ) ≤ ((c * P3 : ℕ) : ℝ) / a := Nat.cast_div_le
      _ = c * P3 / a := by push_cast; ring
      _ ≤ c * (c * n / a) / a := by gcongr
      _ = 2 * (a * τ) := by rw [hτ]; field_simp; try ring
  have hP1r : (P1 : ℝ) ≤ a * τ := by
    calc (P1 : ℝ) ≤ (P2 : ℝ) / 2 := Nat.cast_div_le
      _ ≤ 2 * (a * τ) / 2 := by gcongr
      _ = a * τ := by ring
  -- red part
  have hNR := two_c_monoR_le ha hc hca hac hP3 hP2 hP1 hQ1 hQ2
  have hR1 : ((Q1 / a : ℕ) : ℝ) ≤ θ * τ := by
    calc ((Q1 / a : ℕ) : ℝ) ≤ (Q1 : ℝ) / a := Nat.cast_div_le
      _ ≤ θ * P1 / a := by gcongr
      _ ≤ θ * (a * τ) / a := by gcongr
      _ = θ * τ := by field_simp
  have hR2 : ((Q2 / a : ℕ) : ℝ) ≤ 2 * θ * τ := by
    calc ((Q2 / a : ℕ) : ℝ) ≤ (Q2 : ℝ) / a := Nat.cast_div_le
      _ ≤ θ * P2 / a := by gcongr
      _ ≤ θ * (2 * (a * τ)) / a := by gcongr
      _ = 2 * θ * τ := by field_simp
  have hRed := red_real hc hθ0 hθ1 hτ0 hR1 hR2 hNR
  -- blue part: the ℕ facts
  have hWB := monoB_colT_le (n := n) (Q1 := Q1) (Q2 := Q2) ha hc hac hP2 hP1
  obtain ⟨hk1N, hS1N⟩ := M1s_bounds (P1 := P1) (Q1 := Q1) ha hc hac
  have hBN := Bset_bound (a := a) (Q1 := Q1) hc hP12
  obtain ⟨hk2N, hS2N⟩ := M2s_bounds (P2 := P2) (Q2 := Q2) ha hc hac
  have hCN := Cset_bound (a := a) (P2 := P2) (Q2 := Q2) hc
  have hk1N' : a * mC c * (M1s a c P1 Q1).card ≤ (P1 - Q1) + a * mC c := by
    generalize a * mC c * (M1s a c P1 Q1).card = k at *
    omega
  have hk2N' : a * c * (M2s a c P2 Q2).card ≤ ((c - 1) / 2) * ((P2 - Q2) + a * c) := by
    refine le_trans hk2N (Nat.mul_le_mul_left _ ?_)
    generalize a * c = q
    omega
  obtain ⟨f1, f2, f3⟩ := sC_facts hc
  have hsm := sC_mul_mC c
  -- casts
  set s := sC c
  set m := mC c
  set J := (c - 1) / 2
  set k1 := (M1s a c P1 Q1).card
  set k2 := (M2s a c P2 Q2).card
  set kB := (Bset a c P1 P2 Q1).card
  set kC := (Cset a c P2 Q2).card
  set S1 := ∑ x ∈ M1s a c P1 Q1, (P1 - x)
  set S2 := ∑ x ∈ M2s a c P2 Q2, (P2 - x)
  set W := monoB a c n col
  have hsr1 : (1 : ℝ) ≤ s := by
    have : 1 ≤ s := by simp only [s, sC]; split_ifs <;> omega
    exact_mod_cast this
  have hsr2 : (s : ℝ) ≤ 2 := by
    have : s ≤ 2 := by simp only [s, sC]; split_ifs <;> omega
    exact_mod_cast this
  have hsmr : (s : ℝ) * m = c := by exact_mod_cast hsm
  have hmc : (m : ℝ) ≤ c := by
    have : m ≤ c := by rw [← hsm]; exact Nat.le_mul_of_pos_left m (by simp only [s, sC]; split_ifs <;> omega)
    exact_mod_cast this
  have hJc : 2 * (J : ℝ) ≤ c := by
    have : 2 * J ≤ c := by omega
    exact_mod_cast this
  have hsJ : (s : ℝ) + 4 * J = 2 * c - s := by
    have h' : s + 4 * J + s = 2 * c := by
      simp only [s, J, sC]; split_ifs <;> omega
    have : (s : ℝ) + 4 * J + s = 2 * c := by exact_mod_cast h'
    linarith
  set d1 : ℝ := ((P1 - Q1 : ℕ) : ℝ) with hd1
  set d2 : ℝ := ((P2 - Q2 : ℕ) : ℝ) with hd2
  set Y : ℝ := a * τ with hY
  set v : ℝ := (1 - θ) * Y with hv
  have hd1c : d1 = (P1 : ℝ) - Q1 := by rw [hd1, Nat.cast_sub hQ1]
  have hd2c : d2 = (P2 : ℝ) - Q2 := by rw [hd2, Nat.cast_sub hQ2]
  have hY0 : 0 ≤ Y := by positivity
  have hv0 : 0 ≤ v := by rw [hv]; exact mul_nonneg (by linarith) hY0
  have hvY : v ≤ Y := by rw [hv]; nlinarith
  have hdd1 : d1 ≤ v + 1 := by
    rw [hd1c, hv]
    have : (1 - θ) * (P1 : ℝ) ≤ (1 - θ) * Y := mul_le_mul_of_nonneg_left hP1r (by linarith)
    nlinarith
  have hdd2 : d2 ≤ 2 * v + 1 := by
    rw [hd2c, hv]
    have : (1 - θ) * (P2 : ℝ) ≤ (1 - θ) * (2 * Y) := mul_le_mul_of_nonneg_left hP2r (by linarith)
    nlinarith
  have hBlue := blue_real (W := W) (k1 := k1) (kB := kB) (kC := kC) (k2 := k2) (S1 := S1)
    (S2 := S2) (d1 := d1) (d2 := d2) (v := v) (Y := Y) (a := a) (c := c) (s := s) (m := m)
    (J := J) (by exact_mod_cast ha) (by exact_mod_cast hc) hsr1 hsr2 hsmr hmc
    (Nat.cast_nonneg _) hJc hsJ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hv0 hvY hdd1 hdd2
    (by rw [hd1]; exact_mod_cast hk1N') (by rw [hd1]; exact_mod_cast hS1N) (by exact_mod_cast hBN)
    (by rw [hd2]; exact_mod_cast hk2N') (by rw [hd2]; exact_mod_cast hS2N) (by exact_mod_cast hCN)
    (by exact_mod_cast hWB)
  -- combine
  have hmono : (MminC a c n : ℝ) ≤ (monoR a c n col : ℝ) + W := by
    have h1 := MminC_le a c n col
    have h2 := monoC_le_R_B a c n col
    exact_mod_cast le_trans h1 h2
  have hRed' : (monoR a c n col : ℝ) ≤ (s : ℝ) * (2 * c - s) * θ ^ 2 * τ ^ 2 / (2 * c)
      + 2 * c * τ + c * (1 + c) := by
    rw [div_add' _ _ _ (by positivity), div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have hBlue' : W ≤ v ^ 2 * (a * (2 * c - s) + s ^ 2) / (a ^ 2 * c ^ 2)
      + (28 * Y + 22 + 2 * a + a * c + c) := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have e1 : (s : ℝ) * (2 * c - s) * θ ^ 2 * τ ^ 2 / (2 * c)
      = (s : ℝ) * (2 * c - s) * c ^ 3 * n ^ 2 / (8 * a ^ 6) * θ ^ 2 := by
    rw [hτ]; field_simp; try ring
  have e2 : v ^ 2 * (a * (2 * c - s) + s ^ 2) / (a ^ 2 * c ^ 2)
      = ((a : ℝ) * (2 * c - s) + (s : ℝ) ^ 2) * c ^ 2 * n ^ 2 * (1 - θ) ^ 2 / (4 * a ^ 6) := by
    rw [hv, hY, hτ]; field_simp; try ring
  have e3 : 2 * c * τ = (c : ℝ) ^ 3 * n / a ^ 3 := by rw [hτ]; field_simp; try ring
  have e4 : 28 * Y = 14 * (c : ℝ) ^ 2 * n / a ^ 2 := by rw [hY, hτ]; field_simp; try ring
  rw [e1] at hRed'; rw [e2, e4] at hBlue'; rw [e3] at hRed'
  linarith

end AxayCZ
