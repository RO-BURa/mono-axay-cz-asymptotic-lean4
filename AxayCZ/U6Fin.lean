/-
  AxayCZ.U6Fin — the upper bound `M_{a,c}(n) ≤ base · ratio* · n² + O_{a,c}(n)` for every
  `c ≥ 2`, `gcd(a, c) = 1`, `a ≥ 2c + 1`, from the six-threshold colouring.
-/
import AxayCZ.U6Odd
import AxayCZ.U6Even
import AxayCZ.C2DiscMain
import AxayCZ.Sums

open Finset Asym

noncomputable section

namespace AxayU6

lemma MQ_eq_MQr (a c D kB kA0 kA1 kT1 kT0 : ℕ) :
    MQ a c D kB kA0 kA1 kT1 kT0
      = MQrO (a:ℝ) (c:ℝ) (D:ℝ) (kB:ℝ) (kA0:ℝ) (kA1:ℝ) (kT1:ℝ) (kT0:ℝ) (sSv c) (sPv c) (sMv c) := by
  unfold MQ MQrO α1 α3 β3 α4b β4b α4c β4c Iq
  push_cast
  ring

lemma s_odd (g : ℕ) : sSv (2 * g + 1) = 1 ∧ sPv (2 * g + 1) = (((2 * g + 1 : ℕ) : ℝ) - 1) / 2
    ∧ sMv (2 * g + 1) = (((2 * g + 1 : ℕ) : ℝ) - 1) / 2 := by
  have h : (2 * g + 1 - 1) / 2 = g := by omega
  unfold sSv sPv sMv
  rw [cntS, cntP, cntM, h]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

lemma s_even (g : ℕ) : sSv (2 * g + 2) = 2 ∧ sPv (2 * g + 2) = (((2 * g + 2 : ℕ) : ℝ) - 2) / 2
    ∧ sMv (2 * g + 2) = (((2 * g + 2 : ℕ) : ℝ) - 2) / 2 := by
  have h : (2 * g + 2 - 1) / 2 = g := by omega
  unfold sSv sPv sMv
  rw [cntS, cntP, cntM, h]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

/-- **odd `c`, exact thresholds**: at `n = a² D`, `D = a · Den · m` -/
theorem upper_exact_odd (e g m : ℕ) (hm : 1 ≤ m)
    (hac : Nat.Coprime (4 * g + 3 + e) (2 * g + 1)) :
    ∀ n' ≤ (4 * g + 3 + e) * (4 * g + 3 + e) * ((4 * g + 3 + e) * DenOn e g * m), (AxayCZ.MminC (4 * g + 3 + e) (2 * g + 1) n' : ℝ)
      ≤ (1 * (2 * ((2 * g + 1 : ℕ) : ℝ) - 1) * ((2 * g + 1 : ℕ) : ℝ) ^ 3)
          * (((4 * g + 3 + e) * (4 * g + 3 + e) * ((4 * g + 3 + e) * DenOn e g * m) : ℕ) : ℝ) ^ 2
          / (8 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 6)
          * (4 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 3 * (((2 * g + 1 : ℕ) : ℝ) + 1)
              * (((4 * g + 3 + e : ℕ) : ℝ) + ((2 * g + 1 : ℕ) : ℝ) - 1)
              * QO ((4 * g + 3 + e : ℕ) : ℝ) ((2 * g + 1 : ℕ) : ℝ)
              / ((2 * ((2 * g + 1 : ℕ) : ℝ) - 1) * DenO ((4 * g + 3 + e : ℕ) : ℝ) ((2 * g + 1 : ℕ) : ℝ)))
        + 150 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 1 : ℕ) : ℝ) ^ 2
            * ((((4 * g + 3 + e) * DenOn e g * m : ℕ) : ℝ) + 1) := by
  intro n' hn'
  set a := 4 * g + 3 + e with ha_def
  set c := 2 * g + 1 with hc_def
  set D := a * DenOn e g * m with hD_def
  set kB := c * m * NBOn e g
  set kA0 := c * m * NA0On e g
  set kA1 := c * m * NA1On e g
  set kT1 := m * LT1On e g
  set kT0 := m * LT0On e g
  have F1 := F1O e g; have F2 := F2O e g; have F3 := F3O e g; have F4 := F4O e g
  have F5 := F5O e g; have F6 := F6O e g; have F7 := F7O e g; have F8 := F8O e g
  have F9 := F9O e g; have F10 := F10O e g; have F11 := F11O e g; have F12 := F12O e g
  have F13 := F13O e g
  simp only [← ha_def, ← hc_def] at F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13
  have hD : 1 ≤ D := by
    have := Nat.mul_le_mul F1 hm; rw [hD_def]; simpa using this
  have hB : 2 * kB ≤ D := by
    have := Nat.mul_le_mul_right m F2
    calc 2 * kB = 2 * c * NBOn e g * m := by ring
      _ ≤ a * DenOn e g * m := this
  have hBA : kB + kA0 ≤ D := by
    have := Nat.mul_le_mul_right m F3
    calc kB + kA0 = (c * NBOn e g + c * NA0On e g) * m := by ring
      _ ≤ a * DenOn e g * m := this
  have hA0 : 2 * kA0 ≤ D := by
    have := Nat.mul_le_mul_right m F4
    calc 2 * kA0 = 2 * c * NA0On e g * m := by ring
      _ ≤ a * DenOn e g * m := this
  have hA0T0 : kA0 ≤ kT0 := by
    have := Nat.mul_le_mul_right m F5
    calc kA0 = c * NA0On e g * m := by ring
      _ ≤ LT0On e g * m := this
      _ = kT0 := by ring
  have hA1T1 : kA1 ≤ kT1 := by
    have := Nat.mul_le_mul_right m F6
    calc kA1 = c * NA1On e g * m := by ring
      _ ≤ LT1On e g * m := this
      _ = kT1 := by ring
  have hT : kT1 ≤ kT0 := Nat.mul_le_mul_left m F7
  have hT0 : kT0 ≤ D := by
    have := Nat.mul_le_mul_right m F8
    calc kT0 = LT0On e g * m := by ring
      _ ≤ a * DenOn e g * m := this
  have hT1p : 1 ≤ kT1 := by
    have := Nat.mul_le_mul hm F9; simpa [kT1] using this
  have hAT : D + 1 ≤ kA0 + kT0 := by
    have := Nat.mul_le_mul_right m F10
    have e1 : (a * DenOn e g + 1) * m = D + m := by rw [hD_def]; ring
    have e2 : (c * NA0On e g + LT0On e g) * m = kA0 + kT0 := by ring
    omega
  have hTT : D + 1 ≤ kT1 + kT0 := by
    have := Nat.mul_le_mul_right m F11
    have e1 : (a * DenOn e g + 1) * m = D + m := by rw [hD_def]; ring
    have e2 : (LT1On e g + LT0On e g) * m = kT1 + kT0 := by ring
    omega
  have hcA : c * kA1 ≤ a * kA0 := by
    have := Nat.mul_le_mul_right m F12
    calc c * kA1 = c * (c * NA1On e g) * m := by ring
      _ ≤ a * (c * NA0On e g) * m := this
      _ = a * kA0 := by ring
  have hcT : c * kT0 ≤ a * kT1 := by
    have := Nat.mul_le_mul_right m F13
    calc c * kT0 = c * LT0On e g * m := by ring
      _ ≤ a * LT1On e g * m := this
      _ = a * kT1 := by ring
  have hmain := mono_le_MQ (kB := kB) (kA0 := kA0) (kA1 := kA1) (kT1 := kT1) (kT0 := kT0)
    hac (by omega) (by omega) (by omega) hD hB hBA hA0 hA0T0 hA1T1 hT hT0 hT1p hAT hTT hcA hcT
  have hle : (AxayCZ.MminC a c n' : ℝ)
      ≤ AxayCZ.monoC a c (a * a * D) (col6 a c D kB kA0 kA1 kT1 kT0) := by
    have h1 := AxayCZ.MminC_le a c n' (col6 a c D kB kA0 kA1 kT1 kT0)
    have h2 := AxayC2.monoC_mono a c hn' (col6 a c D kB kA0 kA1 kT1 kT0)
    exact_mod_cast h1.trans h2
  refine hle.trans (hmain.trans (le_of_eq ?_))
  congr 1
  rw [MQ_eq_MQr]
  obtain ⟨s1, s2, s3⟩ := s_odd g
  rw [← hc_def] at s1 s2 s3
  rw [s1, s2, s3]
  have cD : (D:ℝ) = (a:ℝ) * DenO (a:ℝ) (c:ℝ) * m := by
    rw [hD_def]; push_cast; rw [DenOn_cast]
  have cB : (kB:ℝ) = (c:ℝ) * m * NBO (a:ℝ) (c:ℝ) := by
    simp only [kB]; push_cast; rw [NBOn_cast]
  have cA0 : (kA0:ℝ) = (c:ℝ) * m * NA0O (a:ℝ) (c:ℝ) := by
    simp only [kA0]; push_cast; rw [NA0On_cast]
  have cA1 : (kA1:ℝ) = (c:ℝ) * m * NA1O (a:ℝ) (c:ℝ) := by
    simp only [kA1]; push_cast; rw [NA1On_cast]
  have cT1 : (kT1:ℝ) = (m:ℝ) * ((a:ℝ) * DenO (a:ℝ) (c:ℝ) - (c:ℝ) * NT1O (a:ℝ) (c:ℝ)) := by
    simp only [kT1]; push_cast; rw [LT1On_cast]
  have cT0 : (kT0:ℝ) = (m:ℝ) * ((a:ℝ) * DenO (a:ℝ) (c:ℝ) - (c:ℝ) * NT0O (a:ℝ) (c:ℝ)) := by
    simp only [kT0]; push_cast; rw [LT0On_cast]
  have cn : (((a * a * D : ℕ)) : ℝ) = (a:ℝ) * a * ((a:ℝ) * DenO (a:ℝ) (c:ℝ) * m) := by
    push_cast; rw [cD]
  rw [cD, cB, cA0, cA1, cT1, cT0, cn]
  have ha0 : (a:ℝ) ≠ 0 := by positivity
  have hc0 : (c:ℝ) ≠ 0 := by positivity
  have hDen : DenO (a:ℝ) (c:ℝ) ≠ 0 := by
    rw [← DenOn_cast]
    have : 1 ≤ DenOn e g := by
      rcases Nat.eq_zero_or_pos (DenOn e g) with h | h
      · rw [h] at F1; simp at F1
      · exact h
    positivity
  have h2c : (2 * (c:ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    linarith
  exact MQ_idO (a:ℝ) (c:ℝ) (m:ℝ) ha0 hc0 hDen h2c

lemma MQ_eq_MQrE (a c D kB kA0 kA1 kT1 kT0 : ℕ) :
    MQ a c D kB kA0 kA1 kT1 kT0
      = MQrE (a:ℝ) (c:ℝ) (D:ℝ) (kB:ℝ) (kA0:ℝ) (kA1:ℝ) (kT1:ℝ) (kT0:ℝ) (sSv c) (sPv c) (sMv c) := by
  unfold MQ MQrE α1 α3 β3 α4b β4b α4c β4c Iq
  push_cast
  ring

/-- **even `c`, exact thresholds**: at `n = a² D`, `D = a · Den · m` -/
theorem upper_exact_even (e g m : ℕ) (hm : 1 ≤ m)
    (hac : Nat.Coprime (4 * g + 5 + e) (2 * g + 2)) :
    ∀ n' ≤ (4 * g + 5 + e) * (4 * g + 5 + e) * ((4 * g + 5 + e) * DenEn e g * m), (AxayCZ.MminC (4 * g + 5 + e) (2 * g + 2) n' : ℝ)
      ≤ (2 * (2 * ((2 * g + 2 : ℕ) : ℝ) - 2) * ((2 * g + 2 : ℕ) : ℝ) ^ 3)
          * (((4 * g + 5 + e) * (4 * g + 5 + e) * ((4 * g + 5 + e) * DenEn e g * m) : ℕ) : ℝ) ^ 2
          / (8 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 6)
          * (((4 * g + 5 + e : ℕ) : ℝ) ^ 3 * (((2 * g + 2 : ℕ) : ℝ) + 2)
              * (2 * ((4 * g + 5 + e : ℕ) : ℝ) + ((2 * g + 2 : ℕ) : ℝ) - 2)
              * QE ((4 * g + 5 + e : ℕ) : ℝ) ((2 * g + 2 : ℕ) : ℝ)
              / ((((2 * g + 2 : ℕ) : ℝ) - 1) * DenE ((4 * g + 5 + e : ℕ) : ℝ) ((2 * g + 2 : ℕ) : ℝ)))
        + 150 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 2 : ℕ) : ℝ) ^ 2
            * ((((4 * g + 5 + e) * DenEn e g * m : ℕ) : ℝ) + 1) := by
  intro n' hn'
  set a := 4 * g + 5 + e with ha_def
  set c := 2 * g + 2 with hc_def
  set D := a * DenEn e g * m with hD_def
  set kB := c * m * NBEn e g
  set kA0 := c * m * NA0En e g
  set kA1 := c * m * NA1En e g
  set kT1 := m * LT1En e g
  set kT0 := m * LT0En e g
  have F1 := F1E e g; have F2 := F2E e g; have F3 := F3E e g; have F4 := F4E e g
  have F5 := F5E e g; have F6 := F6E e g; have F7 := F7E e g; have F8 := F8E e g
  have F9 := F9E e g; have F10 := F10E e g; have F11 := F11E e g; have F12 := F12E e g
  have F13 := F13E e g
  simp only [← ha_def, ← hc_def] at F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13
  have hD : 1 ≤ D := by
    have := Nat.mul_le_mul F1 hm; rw [hD_def]; simpa using this
  have hB : 2 * kB ≤ D := by
    have := Nat.mul_le_mul_right m F2
    calc 2 * kB = 2 * c * NBEn e g * m := by ring
      _ ≤ a * DenEn e g * m := this
  have hBA : kB + kA0 ≤ D := by
    have := Nat.mul_le_mul_right m F3
    calc kB + kA0 = (c * NBEn e g + c * NA0En e g) * m := by ring
      _ ≤ a * DenEn e g * m := this
  have hA0 : 2 * kA0 ≤ D := by
    have := Nat.mul_le_mul_right m F4
    calc 2 * kA0 = 2 * c * NA0En e g * m := by ring
      _ ≤ a * DenEn e g * m := this
  have hA0T0 : kA0 ≤ kT0 := by
    have := Nat.mul_le_mul_right m F5
    calc kA0 = c * NA0En e g * m := by ring
      _ ≤ LT0En e g * m := this
      _ = kT0 := by ring
  have hA1T1 : kA1 ≤ kT1 := by
    have := Nat.mul_le_mul_right m F6
    calc kA1 = c * NA1En e g * m := by ring
      _ ≤ LT1En e g * m := this
      _ = kT1 := by ring
  have hT : kT1 ≤ kT0 := Nat.mul_le_mul_left m F7
  have hT0 : kT0 ≤ D := by
    have := Nat.mul_le_mul_right m F8
    calc kT0 = LT0En e g * m := by ring
      _ ≤ a * DenEn e g * m := this
  have hT1p : 1 ≤ kT1 := by
    have := Nat.mul_le_mul hm F9; simpa [kT1] using this
  have hAT : D + 1 ≤ kA0 + kT0 := by
    have := Nat.mul_le_mul_right m F10
    have e1 : (a * DenEn e g + 1) * m = D + m := by rw [hD_def]; ring
    have e2 : (c * NA0En e g + LT0En e g) * m = kA0 + kT0 := by ring
    omega
  have hTT : D + 1 ≤ kT1 + kT0 := by
    have := Nat.mul_le_mul_right m F11
    have e1 : (a * DenEn e g + 1) * m = D + m := by rw [hD_def]; ring
    have e2 : (LT1En e g + LT0En e g) * m = kT1 + kT0 := by ring
    omega
  have hcA : c * kA1 ≤ a * kA0 := by
    have := Nat.mul_le_mul_right m F12
    calc c * kA1 = c * (c * NA1En e g) * m := by ring
      _ ≤ a * (c * NA0En e g) * m := this
      _ = a * kA0 := by ring
  have hcT : c * kT0 ≤ a * kT1 := by
    have := Nat.mul_le_mul_right m F13
    calc c * kT0 = c * LT0En e g * m := by ring
      _ ≤ a * LT1En e g * m := this
      _ = a * kT1 := by ring
  have hmain := mono_le_MQ (kB := kB) (kA0 := kA0) (kA1 := kA1) (kT1 := kT1) (kT0 := kT0)
    hac (by omega) (by omega) (by omega) hD hB hBA hA0 hA0T0 hA1T1 hT hT0 hT1p hAT hTT hcA hcT
  have hle : (AxayCZ.MminC a c n' : ℝ)
      ≤ AxayCZ.monoC a c (a * a * D) (col6 a c D kB kA0 kA1 kT1 kT0) := by
    have h1 := AxayCZ.MminC_le a c n' (col6 a c D kB kA0 kA1 kT1 kT0)
    have h2 := AxayC2.monoC_mono a c hn' (col6 a c D kB kA0 kA1 kT1 kT0)
    exact_mod_cast h1.trans h2
  refine hle.trans (hmain.trans (le_of_eq ?_))
  congr 1
  rw [MQ_eq_MQrE]
  obtain ⟨s1, s2, s3⟩ := s_even g
  rw [← hc_def] at s1 s2 s3
  rw [s1, s2, s3]
  have cD : (D:ℝ) = (a:ℝ) * DenE (a:ℝ) (c:ℝ) * m := by
    rw [hD_def]; push_cast; rw [DenEn_cast]
  have cB : (kB:ℝ) = (c:ℝ) * m * NBE (a:ℝ) (c:ℝ) := by
    simp only [kB]; push_cast; rw [NBEn_cast]
  have cA0 : (kA0:ℝ) = (c:ℝ) * m * NA0E (a:ℝ) (c:ℝ) := by
    simp only [kA0]; push_cast; rw [NA0En_cast]
  have cA1 : (kA1:ℝ) = (c:ℝ) * m * NA1E (a:ℝ) (c:ℝ) := by
    simp only [kA1]; push_cast; rw [NA1En_cast]
  have cT1 : (kT1:ℝ) = (m:ℝ) * ((a:ℝ) * DenE (a:ℝ) (c:ℝ) - (c:ℝ) * NT1E (a:ℝ) (c:ℝ)) := by
    simp only [kT1]; push_cast; rw [LT1En_cast]
  have cT0 : (kT0:ℝ) = (m:ℝ) * ((a:ℝ) * DenE (a:ℝ) (c:ℝ) - (c:ℝ) * NT0E (a:ℝ) (c:ℝ)) := by
    simp only [kT0]; push_cast; rw [LT0En_cast]
  have cn : (((a * a * D : ℕ)) : ℝ) = (a:ℝ) * a * ((a:ℝ) * DenE (a:ℝ) (c:ℝ) * m) := by
    push_cast; rw [cD]
  rw [cD, cB, cA0, cA1, cT1, cT0, cn]
  have ha0 : (a:ℝ) ≠ 0 := by positivity
  have hc0 : (c:ℝ) ≠ 0 := by positivity
  have hDen : DenE (a:ℝ) (c:ℝ) ≠ 0 := by
    rw [← DenEn_cast]
    have : 1 ≤ DenEn e g := by
      rcases Nat.eq_zero_or_pos (DenEn e g) with h | h
      · rw [h] at F1; simp at F1
      · exact h
    positivity
  have h2c : ((c:ℝ) - 1) ≠ 0 := by
    have : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
    linarith
  exact MQ_idE (a:ℝ) (c:ℝ) (m:ℝ) ha0 hc0 hDen h2c

/-- from the exact sizes `N = q m` to every `n` -/
lemma extend_all (f : ℕ → ℝ) (K0 L : ℝ) (hL : 0 ≤ L) (q : ℕ) (hq : 1 ≤ q)
    (hf : ∀ m, 1 ≤ m → ∀ n' ≤ q * m, f n' ≤ K0 * ((q * m : ℕ) : ℝ) ^ 2 + L * (((q * m : ℕ) : ℝ) + 1))
    (n : ℕ) :
    f n ≤ K0 * (n:ℝ) ^ 2 + (|K0| * (2 * q + (q:ℝ) ^ 2) + L * (q + 1)) * ((n:ℝ) + 1) := by
  set m := n / q + 1 with hm
  have hqm : q * m = q * (n / q) + q := by rw [hm]; ring
  have hd := Nat.div_add_mod n q
  have hmod := Nat.mod_lt n (show 0 < q by omega)
  generalize q * (n / q) = X at hqm hd
  have hN1 : n ≤ q * m := by omega
  have hN2 : q * m ≤ n + q := by omega
  have h := hf m (Nat.le_add_left 1 _) n hN1
  set N : ℝ := ((q * m : ℕ) : ℝ) with hNdef
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have a1 : (n:ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN1
  have a2 : N ≤ n + q := by rw [hNdef]; exact_mod_cast hN2
  have d1 : K0 * N ^ 2 - K0 * (n:ℝ) ^ 2 ≤ |K0| * (N ^ 2 - (n:ℝ) ^ 2) := by
    have : 0 ≤ N ^ 2 - (n:ℝ) ^ 2 := by nlinarith
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_right (le_abs_self K0) this
  have d2 : N ^ 2 - (n:ℝ) ^ 2 ≤ (2 * q + (q:ℝ) ^ 2) * ((n:ℝ) + 1) := by nlinarith
  have d3 : |K0| * (N ^ 2 - (n:ℝ) ^ 2) ≤ |K0| * ((2 * q + (q:ℝ) ^ 2) * ((n:ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left d2 (abs_nonneg _)
  have d4 : L * (N + 1) ≤ L * ((q + 1) * ((n:ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hL
  nlinarith

/-- the optimal value ratio of the six-threshold family -/
def ratioStar (a c : ℕ) : ℝ :=
  if c % 2 = 1 then
    4 * (a:ℝ) ^ 3 * ((c:ℝ) + 1) * ((a:ℝ) + c - 1) * QO a c / ((2 * (c:ℝ) - 1) * DenO a c)
  else
    (a:ℝ) ^ 3 * ((c:ℝ) + 2) * (2 * (a:ℝ) + c - 2) * QE a c / (((c:ℝ) - 1) * DenE a c)

/-- **the upper bound for every `c`**: for `gcd(a, c) = 1` and `a ≥ 2c + 1`,
  `M_{a,c}(n) ≤ s(2c - s) c³ / (8 a⁶) · ratio* · n² + O_{a,c}(n)`. -/
theorem MminC_upper_all {a c : ℕ} (hac : Nat.Coprime a c) (hc : 1 ≤ c) (ha : 2 * c + 1 ≤ a) :
    ∃ C : ℝ, ∀ n : ℕ, (AxayCZ.MminC a c n : ℝ)
      ≤ ((AxayCZ.sC c : ℝ) * (2 * c - AxayCZ.sC c) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
          * ratioStar a c + C * ((n:ℝ) + 1) := by
  have hL : (0:ℝ) ≤ 150 * (a:ℝ) ^ 2 * (c:ℝ) ^ 2 := by positivity
  rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨g, hg⟩
  · -- even `c = 2 g + 2`
    obtain ⟨g, rfl⟩ : ∃ g, c = 2 * g + 2 := ⟨k - 1, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, a = 4 * g + 5 + e := ⟨a - (4 * g + 5), by omega⟩
    have hs : AxayCZ.sC (2 * g + 2) = 2 := by unfold AxayCZ.sC; simp
    have hr : ratioStar (4 * g + 5 + e) (2 * g + 2)
        = ((4 * g + 5 + e : ℕ) : ℝ) ^ 3 * (((2 * g + 2 : ℕ) : ℝ) + 2)
            * (2 * ((4 * g + 5 + e : ℕ) : ℝ) + ((2 * g + 2 : ℕ) : ℝ) - 2)
            * QE ((4 * g + 5 + e : ℕ) : ℝ) ((2 * g + 2 : ℕ) : ℝ)
            / ((((2 * g + 2 : ℕ) : ℝ) - 1) * DenE ((4 * g + 5 + e : ℕ) : ℝ) ((2 * g + 2 : ℕ) : ℝ)) := by
      unfold ratioStar; rw [if_neg (by omega)]
    set K0 : ℝ := (2 * (2 * ((2 * g + 2 : ℕ) : ℝ) - 2) * ((2 * g + 2 : ℕ) : ℝ) ^ 3)
        / (8 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 6) * ratioStar (4 * g + 5 + e) (2 * g + 2) with hK0
    set q := (4 * g + 5 + e) * (4 * g + 5 + e) * ((4 * g + 5 + e) * DenEn e g) with hq
    have hDen : 1 ≤ DenEn e g := by
      have := F1E e g
      rcases Nat.eq_zero_or_pos (DenEn e g) with h | h
      · rw [h] at this; simp at this
      · exact h
    have hq1 : 1 ≤ q := by
      rw [hq]; have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 * g + 5 + e by omega)
        (show 1 ≤ 4 * g + 5 + e by omega)) (Nat.mul_le_mul (show 1 ≤ 4 * g + 5 + e by omega) hDen)
      simpa using this
    refine ⟨|K0| * (2 * q + (q:ℝ) ^ 2) + 150 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 2 : ℕ) : ℝ) ^ 2 * (q + 1), ?_⟩
    intro n
    have hmain := extend_all (fun n => (AxayCZ.MminC (4 * g + 5 + e) (2 * g + 2) n : ℝ)) K0
      (150 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 2 : ℕ) : ℝ) ^ 2) hL q hq1 ?_ n
    · rw [hs]; push_cast at hmain ⊢
      have : ((2:ℝ) * (2 * (2 * (g:ℝ) + 2) - 2) * (2 * (g:ℝ) + 2) ^ 3) * (n:ℝ) ^ 2
          / (8 * (4 * (g:ℝ) + 5 + e) ^ 6) * ratioStar (4 * g + 5 + e) (2 * g + 2)
          = K0 * (n:ℝ) ^ 2 := by rw [hK0]; push_cast; ring
      rw [this]; exact hmain
    · intro m hm n' hn'
      have hx := upper_exact_even e g m hm (by simpa using hac) n'
        (by rw [hq] at hn'; convert hn' using 1; ring)
      rw [← hr] at hx
      have hqm : (((4 * g + 5 + e) * (4 * g + 5 + e) * ((4 * g + 5 + e) * DenEn e g * m) : ℕ) : ℝ)
          = ((q * m : ℕ) : ℝ) := by rw [hq]; push_cast; ring
      rw [hqm] at hx
      have hD : ((((4 * g + 5 + e) * DenEn e g * m : ℕ)) : ℝ) ≤ ((q * m : ℕ) : ℝ) := by
        have : (4 * g + 5 + e) * DenEn e g * m ≤ q * m := by
          rw [hq]
          have h1 : 1 ≤ (4 * g + 5 + e) * (4 * g + 5 + e) := by
            have := Nat.mul_le_mul (show 1 ≤ 4 * g + 5 + e by omega) (show 1 ≤ 4 * g + 5 + e by omega)
            simpa using this
          calc (4 * g + 5 + e) * DenEn e g * m = 1 * ((4 * g + 5 + e) * DenEn e g * m) := by ring
            _ ≤ (4 * g + 5 + e) * (4 * g + 5 + e) * ((4 * g + 5 + e) * DenEn e g * m) :=
                Nat.mul_le_mul_right _ h1
            _ = _ := by ring
        exact_mod_cast this
      have : 150 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 2 : ℕ) : ℝ) ^ 2
            * ((((4 * g + 5 + e) * DenEn e g * m : ℕ) : ℝ) + 1)
          ≤ 150 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 2 : ℕ) : ℝ) ^ 2
            * (((q * m : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hL
      have e2 : (2 * (2 * ((2 * g + 2 : ℕ) : ℝ) - 2) * ((2 * g + 2 : ℕ) : ℝ) ^ 3)
          * ((q * m : ℕ) : ℝ) ^ 2 / (8 * ((4 * g + 5 + e : ℕ) : ℝ) ^ 6)
          * ratioStar (4 * g + 5 + e) (2 * g + 2) = K0 * ((q * m : ℕ) : ℝ) ^ 2 := by
        rw [hK0]; ring
      linarith
  · -- odd `c = 2 g + 1`
    subst hg
    obtain ⟨e, rfl⟩ : ∃ e, a = 4 * g + 3 + e := ⟨a - (4 * g + 3), by omega⟩
    have hs : AxayCZ.sC (2 * g + 1) = 1 := by unfold AxayCZ.sC; simp
    have hr : ratioStar (4 * g + 3 + e) (2 * g + 1)
        = 4 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 3 * (((2 * g + 1 : ℕ) : ℝ) + 1)
            * (((4 * g + 3 + e : ℕ) : ℝ) + ((2 * g + 1 : ℕ) : ℝ) - 1)
            * QO ((4 * g + 3 + e : ℕ) : ℝ) ((2 * g + 1 : ℕ) : ℝ)
            / ((2 * ((2 * g + 1 : ℕ) : ℝ) - 1) * DenO ((4 * g + 3 + e : ℕ) : ℝ) ((2 * g + 1 : ℕ) : ℝ)) := by
      unfold ratioStar; rw [if_pos (by omega)]
    set K0 : ℝ := (1 * (2 * ((2 * g + 1 : ℕ) : ℝ) - 1) * ((2 * g + 1 : ℕ) : ℝ) ^ 3)
        / (8 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 6) * ratioStar (4 * g + 3 + e) (2 * g + 1) with hK0
    set q := (4 * g + 3 + e) * (4 * g + 3 + e) * ((4 * g + 3 + e) * DenOn e g) with hq
    have hDen : 1 ≤ DenOn e g := by
      have := F1O e g
      rcases Nat.eq_zero_or_pos (DenOn e g) with h | h
      · rw [h] at this; simp at this
      · exact h
    have hq1 : 1 ≤ q := by
      rw [hq]; have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 * g + 3 + e by omega)
        (show 1 ≤ 4 * g + 3 + e by omega)) (Nat.mul_le_mul (show 1 ≤ 4 * g + 3 + e by omega) hDen)
      simpa using this
    refine ⟨|K0| * (2 * q + (q:ℝ) ^ 2) + 150 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 1 : ℕ) : ℝ) ^ 2 * (q + 1), ?_⟩
    intro n
    have hmain := extend_all (fun n => (AxayCZ.MminC (4 * g + 3 + e) (2 * g + 1) n : ℝ)) K0
      (150 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 1 : ℕ) : ℝ) ^ 2) hL q hq1 ?_ n
    · rw [hs]; push_cast at hmain ⊢
      have : ((1:ℝ) * (2 * (2 * (g:ℝ) + 1) - 1) * (2 * (g:ℝ) + 1) ^ 3) * (n:ℝ) ^ 2
          / (8 * (4 * (g:ℝ) + 3 + e) ^ 6) * ratioStar (4 * g + 3 + e) (2 * g + 1)
          = K0 * (n:ℝ) ^ 2 := by rw [hK0]; push_cast; ring
      rw [this]; exact hmain
    · intro m hm n' hn'
      have hx := upper_exact_odd e g m hm (by simpa using hac) n'
        (by rw [hq] at hn'; convert hn' using 1; ring)
      rw [← hr] at hx
      have hqm : (((4 * g + 3 + e) * (4 * g + 3 + e) * ((4 * g + 3 + e) * DenOn e g * m) : ℕ) : ℝ)
          = ((q * m : ℕ) : ℝ) := by rw [hq]; push_cast; ring
      rw [hqm] at hx
      have hD : ((((4 * g + 3 + e) * DenOn e g * m : ℕ)) : ℝ) ≤ ((q * m : ℕ) : ℝ) := by
        have : (4 * g + 3 + e) * DenOn e g * m ≤ q * m := by
          rw [hq]
          have h1 : 1 ≤ (4 * g + 3 + e) * (4 * g + 3 + e) := by
            have := Nat.mul_le_mul (show 1 ≤ 4 * g + 3 + e by omega) (show 1 ≤ 4 * g + 3 + e by omega)
            simpa using this
          calc (4 * g + 3 + e) * DenOn e g * m = 1 * ((4 * g + 3 + e) * DenOn e g * m) := by ring
            _ ≤ (4 * g + 3 + e) * (4 * g + 3 + e) * ((4 * g + 3 + e) * DenOn e g * m) :=
                Nat.mul_le_mul_right _ h1
            _ = _ := by ring
        exact_mod_cast this
      have : 150 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 1 : ℕ) : ℝ) ^ 2
            * ((((4 * g + 3 + e) * DenOn e g * m : ℕ) : ℝ) + 1)
          ≤ 150 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 2 * ((2 * g + 1 : ℕ) : ℝ) ^ 2
            * (((q * m : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hL
      have e2 : (1 * (2 * ((2 * g + 1 : ℕ) : ℝ) - 1) * ((2 * g + 1 : ℕ) : ℝ) ^ 3)
          * ((q * m : ℕ) : ℝ) ^ 2 / (8 * ((4 * g + 3 + e : ℕ) : ℝ) ^ 6)
          * ratioStar (4 * g + 3 + e) (2 * g + 1) = K0 * ((q * m : ℕ) : ℝ) ^ 2 := by
        rw [hK0]; ring
      linarith


end AxayU6
