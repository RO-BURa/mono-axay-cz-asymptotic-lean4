/-
  AxayCZ.PairAll — **every residue class at once** (n = a² m, M = c m, 1 ≤ c ≤ a):
    M² · ( Jν(class 0) + Σ_{1 ≤ j < c} JP_j ) ≤ #mono(a² m) + (8 + 7 c) a² m.
  Class 0 is the multiples of c (AxayCZ.COMain); JP_j is the continuum cost of the residue pair
  (j, c − j) with two colour densities (AxayCZ.PairDisc).  The same cell-average z-colour ccG
  appears in every term.
-/
import AxayCZ.PairDisc

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

theorem disc_all {a c m : ℕ} (hc : 1 ≤ c) (ha : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    ((c * m : ℕ) : ℝ) ^ 2
        * (JnuX a c m col (colT c col) + ∑ j ∈ Finset.Ico 1 c, JnuP a c m j col)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) + (8 + 7 * (c:ℝ)) * ((a:ℝ) ^ 2 * m) := by
  have ha1 : 1 ≤ a := by omega
  have hN : a ^ 2 * m / a = a * m := by
    rw [show a ^ 2 * m = a * (a * m) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hall := cnt_all_le hc ha (a ^ 2 * m) col
  rw [hN] at hall
  have hallR : (cntO a c (a * m) col : ℝ) + ∑ j ∈ Finset.Ico 1 c, (cntP a c j (a * m) col : ℝ)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) := by exact_mod_cast hall
  have h0 := disc_reductionX hc ha hm col (colT c col)
  have hE := EX_le a c (a * m) col
  have hP : ∀ j ∈ Finset.Ico 1 c, ((c * m : ℕ) : ℝ) ^ 2 * JnuP a c m j col
      ≤ (cntP a c j (a * m) col : ℝ) + 7 * ((a:ℝ) ^ 2 * m) :=
    fun j _ => pair_reduction hc ha hm col
  have hPs := Finset.sum_le_sum hP
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul] at hPs
  have hc1 : ((c - 1 : ℕ) : ℝ) ≤ c := by
    have : c - 1 ≤ c := Nat.sub_le c 1
    exact_mod_cast this
  have ham : ((a * m : ℕ) : ℝ) ≤ (a:ℝ) ^ 2 * m := by
    have h1a : (1:ℝ) ≤ a := by exact_mod_cast ha1
    have := mul_le_mul_of_nonneg_right h1a (show (0:ℝ) ≤ a * m by positivity)
    push_cast; nlinarith
  have hpos : (0:ℝ) ≤ (a:ℝ) ^ 2 * m := by positivity
  have h7 : ((c - 1 : ℕ) : ℝ) * (7 * ((a:ℝ) ^ 2 * m)) ≤ (c:ℝ) * (7 * ((a:ℝ) ^ 2 * m)) :=
    mul_le_mul_of_nonneg_right hc1 (by positivity)
  rw [mul_add]
  nlinarith

end AxayCO
