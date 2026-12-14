/-
  AxayCZ.C2X10 — **the exact constant for a x + a y = 2 z** (a odd), discrete form.

      MminC_lower_c2_exact :  4n²/(a³D₂) − 8n ≤ M_{a,2}(n)              (odd a ≥ 262144, every n)
      MminC_c2_exact       :  together with `MminC_upper_c2_exact`,
                              M_{a,2}(n) = 4n²/(a³D₂) + O(n + a),   D₂ = a³ + 2a² − a + 2.

  The continuum bound `J2_exact` replaces `asymptotic_rate_c2` in the block argument of
  `C2DiscMain`.
-/
import AxayCZ.C2X9
import AxayCZ.C2DiscMain
import AxayCZ.C2Upper

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {a m : ℕ} {col : ℕ → Bool}

lemma D2_ge_cube {x : ℝ} (hx : 1 ≤ x) : x ^ 3 ≤ D2 x := by
  unfold D2; nlinarith

/-- the block bound at `n = a²m` with the exact constant -/
theorem disc_lower_c2_exact_block (hao : Odd a) (ha : 262144 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    4 * ((a:ℝ) ^ 2 * m) ^ 2 / ((a:ℝ) ^ 3 * D2 a) - 7 * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a 2 (a * a * m) col : ℝ) := by
  have har : (262144:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  have hD := D2_pos (a := (a:ℝ)) (by linarith)
  have hJ := J2_exact (a := (a:ℝ)) (col_muO a (2 * m) col)
    (col_qO (a := a) (by omega) (2 * m) col) (col_muS a (2 * m) (colE col)) (col_qS a (2 * m) (colE col))
    (col_rhoS a (2 * m) col) har
  have hR := disc_reduction2 hao (by omega) hm col
  have hm2 : (0:ℝ) ≤ 8 * (m:ℝ) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left hJ hm2
  have e : 8 * (m:ℝ) ^ 2 * ((a:ℝ) / (2 * D2 a))
      = 4 * ((a:ℝ) ^ 2 * m) ^ 2 / ((a:ℝ) ^ 3 * D2 a) := by
    field_simp; ring
  linarith

/-- **the exact discrete lower bound for a x + a y = 2 z**: odd `a ≥ 2¹⁸`, every `n`,
    every colouring: `4n²/(a³D₂) − 8n ≤ #mono(n)` -/
theorem disc_lower_c2_exact (hao : Odd a) (ha : 262144 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    4 * (n:ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) - 8 * n ≤ (AxayCZ.monoC a 2 n col : ℝ) := by
  have har : (262144:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hD := D2_pos (a := (a:ℝ)) ha1
  have hD3 := D2_ge_cube ha1
  set K : ℝ := (a:ℝ) ^ 3 * D2 a with hK
  have hK0 : 0 < K := by positivity
  have hA6 : (a:ℝ) ^ 6 ≤ K := by
    rw [hK]; have : (a:ℝ) ^ 6 = (a:ℝ) ^ 3 * (a:ℝ) ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hD3 (by positivity)
  have hn0 : (0:ℝ) ≤ n := by positivity
  have ha4 : (8:ℝ) ≤ (a:ℝ) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) har 4]
  set m := n / (a * a) with hmdef
  have hdm : a * a * m + n % (a * a) = n := by rw [hmdef]; exact Nat.div_add_mod n (a * a)
  have hmod := Nat.mod_lt n (show 0 < a * a by positivity)
  have hle : a * a * m ≤ n := Nat.le.intro hdm
  have hle2 : n ≤ a * a * m + a * a := by linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hn : (n:ℝ) < (a:ℝ) ^ 2 := by
      have : n < a * a := by rw [hm, mul_zero, zero_add] at hdm; rw [← hdm]; exact hmod
      have : (n:ℝ) < ((a * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; nlinarith
    have h1 : 4 * (n:ℝ) ^ 2 / K ≤ 8 * n := by
      rw [div_le_iff₀ hK0]
      have h2 : 4 * (n:ℝ) ^ 2 ≤ 4 * (n:ℝ) * (a:ℝ) ^ 2 := by nlinarith
      have h3 : (a:ℝ) ^ 2 ≤ (a:ℝ) ^ 6 :=
        pow_le_pow_right₀ ha1 (by norm_num)
      nlinarith
    have := (AxayCZ.monoC a 2 n col).cast_nonneg (α := ℝ)
    linarith
  · have hblock := disc_lower_c2_exact_block hao ha hm col
    have hmono := monoC_mono a 2 hle col
    have hmonor : (AxayCZ.monoC a 2 (a * a * m) col : ℝ) ≤ AxayCZ.monoC a 2 n col := by
      exact_mod_cast hmono
    set x : ℝ := (a:ℝ) ^ 2 * m with hx
    have hxn : x ≤ n := by
      have : ((a * a * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
      push_cast at this; rw [hx]; nlinarith
    have hxn2 : (n:ℝ) - (a:ℝ) ^ 2 ≤ x := by
      have : (n:ℝ) ≤ ((a * a * m + a * a : ℕ) : ℝ) := by exact_mod_cast hle2
      push_cast at this; rw [hx]; nlinarith
    have hx0 : 0 ≤ x := by positivity
    have key : 4 * (n:ℝ) ^ 2 / K - 4 * x ^ 2 / K ≤ n := by
      rw [← sub_div, div_le_iff₀ hK0]
      have hd : (n:ℝ) ^ 2 - x ^ 2 ≤ 2 * (a:ℝ) ^ 2 * n := by nlinarith
      have h2 : 8 * (a:ℝ) ^ 2 * n ≤ n * (a:ℝ) ^ 6 := by
        have : (a:ℝ) ^ 6 = (a:ℝ) ^ 4 * (a:ℝ) ^ 2 := by ring
        rw [this]
        have h := mul_le_mul_of_nonneg_left ha4 (show (0:ℝ) ≤ (n:ℝ) * (a:ℝ) ^ 2 by positivity)
        linarith [h]
      have h3 : n * (a:ℝ) ^ 6 ≤ n * K := mul_le_mul_of_nonneg_left hA6 hn0
      nlinarith
    have h7 : 7 * x ≤ 7 * n := by linarith
    linarith

/-- the same bound for the minimum over colourings -/
theorem MminC_lower_c2_exact (hao : Odd a) (ha : 262144 ≤ a) (n : ℕ) :
    4 * (n:ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) - 8 * n ≤ (AxayCZ.MminC a 2 n : ℝ) := by
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a 2 n col = AxayCZ.MminC a 2 n :=
    Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a 2 n col = k}) ⟨_, fun _ => true, rfl⟩
  rw [← hcol]
  exact disc_lower_c2_exact hao ha n col

/-- **exact constant, two-sided**: for odd `a ≥ 2¹⁸` and every `n`,
    `4n²/(a³D₂) − 8n ≤ M_{a,2}(n) ≤ 4n²/(a³D₂) + 20n + 4a + 30` -/
theorem MminC_c2_exact (hao : Odd a) (ha : 262144 ≤ a) (n : ℕ) :
    4 * (n:ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) - 8 * n ≤ (AxayCZ.MminC a 2 n : ℝ) ∧
    (AxayCZ.MminC a 2 n : ℝ) ≤ 4 * (n:ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) + 20 * n + 4 * a + 30 :=
  ⟨MminC_lower_c2_exact hao ha n, MminC_upper_c2_exact hao (by omega) n⟩

end AxayC2
