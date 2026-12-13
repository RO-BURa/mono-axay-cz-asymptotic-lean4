/-
  AxayCZ.COFinal — **the lower bound for a x + a y = c z, every c ≥ 2, every a ≥ 2¹⁸ c²**:
      (1 − 1600 c²/a) · c³ n² / (8 a⁶) − 14 n ≤ #mono(n)     for every n and every 2-colouring.
-/
import AxayCZ.COMain

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c m : ℕ}

/-- the lower bound at `n = a² m`, with `τ = 1600 c²/a` -/
theorem disc_lower_gen_block (hc : 2 ≤ c) (ha : 262144 * c ^ 2 ≤ a) (hm : 1 ≤ m)
    (col : ℕ → Bool) :
    (1 - 1600 * (c:ℝ) ^ 2 / a) * (c:ℝ) ^ 3 * (m:ℝ) ^ 2 / (8 * (a:ℝ) ^ 2) - 8 * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a c (a * a * m) col : ℝ) := by
  have hc1 : 1 ≤ c := by omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have har : (262144:ℝ) * (c:ℝ) ^ 2 ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by nlinarith
  have hca : c ≤ a := by nlinarith
  have ha1 : 1 ≤ a := by omega
  set τ : ℝ := 1600 * (c:ℝ) ^ 2 / a with hτ
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 / 10 := by
    rw [hτ, div_lt_iff₀ ha0]; nlinarith
  have hΛ0 : 0 < Λ := by positivity
  have hΛc : (a:ℝ) = c * Λ := by rw [hΛ]; field_simp
  have hΛa : 2 * Λ ≤ a := by
    rw [hΛc]; nlinarith
  have hτΛ : τ * Λ ^ 2 = 1600 * a := by
    rw [hτ, hΛ]; field_simp
  have hΛτ : 4 * (a:ℝ) ≤ τ * Λ ^ 2 := by rw [hτΛ]; linarith
  have hΛbig : 262144 * (c:ℝ) ≤ Λ := by
    rw [hΛ, le_div_iff₀ hc0]; nlinarith
  have hΛ4 : 2048 * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    rw [hΛc]
    have e : 2048 * ((c:ℝ) * Λ) ^ 2 = 2048 * (c:ℝ) ^ 2 * Λ ^ 2 := by ring
    rw [e]
    have hL2 : (262144 * (c:ℝ)) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by positivity) hΛbig 2
    have : 2048 * (c:ℝ) ^ 2 ≤ Λ ^ 2 := by nlinarith
    have e2 : Λ ^ 4 = Λ ^ 2 * Λ ^ 2 := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hΛε : 4 / min (τ / 400) (1 / 65536) ≤ Λ := by
    rcases min_cases (τ / 400) (1 / 65536 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · rw [div_le_iff₀ (by positivity)]
      have : Λ * (τ / 400) = 4 * (c:ℝ) := by
        rw [hτ, hΛ]; field_simp; ring
      rw [this]; linarith
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
  set X := colT c col
  have hJK := AxayCK.asymptotic_lower_c2K hτ0 hτ1 hΛε hΛa hΛτ hΛ4
    (col_muS a (c * m) (colE X)) (col_qS a (c * m) (colE X))
    (col_muS a (c * m) (colE X)) (col_qS a (c * m) (colE X))
    (col_ccG a c m col)
  have hJn := Jnu_geX hc1 ha1 hm col
  have hR := disc_reductionX hc1 hca hm col X
  have hE := EX_le a c (a * m) col
  have hle := cntO_le hc1 hca (a * a * m) col
  have hN : a * a * m / a = a * m := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left (a * m) (by omega)
  rw [hN] at hle
  have hler : (cntO a c (a * m) col : ℝ) ≤ AxayCZ.monoC a c (a * a * m) col := by
    exact_mod_cast hle
  set JKv := AxayCK.JK (a:ℝ) Λ (muS a (c * m) (colE X)) (qS a (c * m) (colE X))
    (muS a (c * m) (colE X)) (qS a (c * m) (colE X)) (ccG a c m col)
  have hM2 : ((c * m : ℕ) : ℝ) ^ 2 = (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hR
  have hpos : (0:ℝ) ≤ 2 * ((c:ℝ) ^ 2 * (m:ℝ) ^ 2) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hJn hpos
  have k2 : (1 - τ) / (8 * Λ ^ 2) * (2 * ((c:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (c:ℝ)))
      ≤ JKv * (2 * ((c:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (c:ℝ))) :=
    mul_le_mul_of_nonneg_right hJK (by positivity)
  have e : (1 - τ) / (8 * Λ ^ 2) * (2 * ((c:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (c:ℝ)))
      = 2 * ((1 - τ) * (c:ℝ) ^ 3 * (m:ℝ) ^ 2 / (8 * (a:ℝ) ^ 2)) := by
    rw [hΛ]; field_simp
  rw [e] at k2
  have e2 : 2 * ((c:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (c:ℝ) * JKv)
      = JKv * (2 * ((c:ℝ) ^ 2 * (m:ℝ) ^ 2) * (1 / (c:ℝ))) := by ring
  rw [e2] at k1
  have ham : ((a * m : ℕ) : ℝ) ≤ (a:ℝ) ^ 2 * m := by
    push_cast
    have : (1:ℝ) ≤ a := by exact_mod_cast ha1
    have hm1 : (0:ℝ) ≤ m := by positivity
    have h2 : (a:ℝ) ≤ (a:ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 hm1
    linarith
  linarith

/-- **the discrete lower bound for a x + a y = c z, every c ≥ 2**: for every `a ≥ 2¹⁸ c²`
    and every `n`, `(1 − 1600 c²/a) · c³ n² / (8 a⁶) − 14 n ≤ #mono(n)` for every 2-colouring. -/
theorem disc_lower_gen (hc : 2 ≤ c) (ha : 262144 * c ^ 2 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (1 - 1600 * (c:ℝ) ^ 2 / a) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - 14 * n
      ≤ (AxayCZ.monoC a c n col : ℝ) := by
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc
  have har : (262144:ℝ) * (c:ℝ) ^ 2 ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by nlinarith
  have ha1 : (1:ℝ) ≤ a := by nlinarith
  have hca : (c:ℝ) ≤ a := by nlinarith
  set τ : ℝ := 1600 * (c:ℝ) ^ 2 / a with hτ
  have hτ1 : 1 - τ ≤ 1 := by
    have : 0 ≤ τ := by positivity
    linarith
  have hτ0 : 0 ≤ 1 - τ := by
    have : τ ≤ 1 := by rw [hτ, div_le_one ha0]; nlinarith
    linarith
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hA6 : (0:ℝ) < (a:ℝ) ^ 6 := by positivity
  have hc3 : (c:ℝ) ^ 3 ≤ (a:ℝ) ^ 4 := by
    have : (c:ℝ) ^ 3 ≤ (a:ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hca 3
    have : (a:ℝ) ^ 3 ≤ (a:ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
    linarith
  have ha1n : 1 ≤ a := by exact_mod_cast ha1
  set m := n / (a * a) with hmdef
  have hdm : a * a * m + n % (a * a) = n := by rw [hmdef]; exact Nat.div_add_mod n (a * a)
  have hmod := Nat.mod_lt n (show 0 < a * a from Nat.mul_pos (by omega) (by omega))
  have hle : a * a * m ≤ n := Nat.le.intro hdm
  have hle2 : n ≤ a * a * m + a * a := by linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hn : (n:ℝ) < (a:ℝ) ^ 2 := by
      have : n < a * a := by rw [hm, mul_zero, zero_add] at hdm; rw [← hdm]; exact hmod
      have : (n:ℝ) < ((a * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; nlinarith
    have h1 : (1 - τ) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) ≤ 14 * n := by
      rw [div_le_iff₀ (by positivity)]
      have hA : (1 - τ) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 ≤ (c:ℝ) ^ 3 * (n:ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hτ1 (show (0:ℝ) ≤ (c:ℝ) ^ 3 * (n:ℝ) ^ 2 by positivity)
        linarith
      have hB : (c:ℝ) ^ 3 * (n:ℝ) ^ 2 ≤ (c:ℝ) ^ 3 * n * (a:ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hn.le (show (0:ℝ) ≤ (c:ℝ) ^ 3 * n by positivity)
        nlinarith
      have hC : (c:ℝ) ^ 3 * n * (a:ℝ) ^ 2 ≤ n * (a:ℝ) ^ 6 := by
        have : (a:ℝ) ^ 6 = (a:ℝ) ^ 4 * (a:ℝ) ^ 2 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right hc3 (show (0:ℝ) ≤ n * (a:ℝ) ^ 2 by positivity)
        nlinarith
      nlinarith
    have := (AxayCZ.monoC a c n col).cast_nonneg (α := ℝ)
    linarith
  · have hblock := disc_lower_gen_block hc ha hm col
    have hmono := monoC_mono a c hle col
    have hmonor : (AxayCZ.monoC a c (a * a * m) col : ℝ) ≤ AxayCZ.monoC a c n col := by
      exact_mod_cast hmono
    set x : ℝ := (a:ℝ) ^ 2 * m with hx
    have hxn : x ≤ n := by
      have : ((a * a * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
      push_cast at this; rw [hx]; nlinarith
    have hxn2 : (n:ℝ) - (a:ℝ) ^ 2 ≤ x := by
      have : (n:ℝ) ≤ ((a * a * m + a * a : ℕ) : ℝ) := by exact_mod_cast hle2
      push_cast at this; rw [hx]; nlinarith
    have hx0 : 0 ≤ x := by positivity
    have e : (1 - τ) * (c:ℝ) ^ 3 * (m:ℝ) ^ 2 / (8 * (a:ℝ) ^ 2)
        = (1 - τ) * (c:ℝ) ^ 3 * x ^ 2 / (8 * (a:ℝ) ^ 6) := by
      rw [hx]; field_simp
    rw [e] at hblock
    have key : (1 - τ) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (1 - τ) * (c:ℝ) ^ 3 * x ^ 2 / (8 * (a:ℝ) ^ 6) ≤ n := by
      rw [← sub_div, div_le_iff₀ (by positivity)]
      have hd : (n:ℝ) ^ 2 - x ^ 2 ≤ 2 * (a:ℝ) ^ 2 * n := by nlinarith
      have hd0 : 0 ≤ (n:ℝ) ^ 2 - x ^ 2 := by nlinarith
      have hD0 : (0:ℝ) ≤ (c:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2) := mul_nonneg (by positivity) hd0
      have h1 : (1 - τ) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 - (1 - τ) * (c:ℝ) ^ 3 * x ^ 2
          ≤ (c:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2) := by
        have := mul_le_mul_of_nonneg_right hτ1 hD0
        have e : (1 - τ) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 - (1 - τ) * (c:ℝ) ^ 3 * x ^ 2
            = (1 - τ) * ((c:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2)) := by ring
        rw [e]; linarith
      have h2 : (c:ℝ) ^ 3 * ((n:ℝ) ^ 2 - x ^ 2) ≤ 2 * (c:ℝ) ^ 3 * (a:ℝ) ^ 2 * n := by
        have := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ (c:ℝ) ^ 3 by positivity)
        have e : (c:ℝ) ^ 3 * (2 * (a:ℝ) ^ 2 * n) = 2 * (c:ℝ) ^ 3 * (a:ℝ) ^ 2 * n := by ring
        linarith
      have h3 : 2 * (c:ℝ) ^ 3 * (a:ℝ) ^ 2 * n ≤ n * (8 * (a:ℝ) ^ 6) := by
        have := mul_le_mul_of_nonneg_right hc3 (show (0:ℝ) ≤ n * (a:ℝ) ^ 2 by positivity)
        have e1 : (c:ℝ) ^ 3 * (n * (a:ℝ) ^ 2) = (c:ℝ) ^ 3 * (a:ℝ) ^ 2 * n := by ring
        have e2 : (a:ℝ) ^ 4 * (n * (a:ℝ) ^ 2) = n * (a:ℝ) ^ 6 := by ring
        have hp : (0:ℝ) ≤ n * (a:ℝ) ^ 6 := by positivity
        nlinarith
      linarith
    have h8 : 8 * x ≤ 8 * n := by linarith
    rw [hx] at h8
    linarith

/-- the same bound for the minimum over colourings -/
theorem MminC_lower_gen (hc : 2 ≤ c) (ha : 262144 * c ^ 2 ≤ a) (n : ℕ) :
    (1 - 1600 * (c:ℝ) ^ 2 / a) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - 14 * n
      ≤ (AxayCZ.MminC a c n : ℝ) := by
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = AxayCZ.MminC a c n :=
    Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = k}) ⟨_, fun _ => true, rfl⟩
  rw [← hcol]
  exact disc_lower_gen hc ha n col

end AxayCO
