/-
  AxayCZ.U6Tri — lattice points of the triangle `i + j ≤ D` and the blue main term.
  `#{(i, j) : i ≥ p, j ≥ p', i + j ≤ D} = Tri(D + 1 − p − p')`, `Tri k = k (k + 1)/2`, so a
  rectangle `[p, q) × [p', q')` meets the triangle in `C(p+p') − C(q+p') − C(p+q') + C(q+q')`.
-/
import AxayCZ.U6Blue

open Finset Asym

noncomputable section

namespace AxayU6

def TriN (k : ℕ) : ℝ := (k:ℝ) * (k + 1) / 2

lemma TriN_nonneg (k : ℕ) : 0 ≤ TriN k := by unfold TriN; positivity

lemma sum_ind_lt (g : ℕ → ℝ) {N M : ℕ} (h : N ≤ M) :
    ∑ k ∈ range M, ind (k < N) * g k = ∑ k ∈ range N, g k := by
  obtain ⟨d, rfl⟩ : ∃ d, M = N + d := ⟨M - N, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ k ∈ range N, ind (k < N) * g k = ∑ k ∈ range N, g k := by
    apply Finset.sum_congr rfl; intro k hk; simp only [mem_range] at hk
    rw [ind_true hk, one_mul]
  have h2 : ∑ k ∈ range d, ind (N + k < N) * g (N + k) = 0 := by
    apply Finset.sum_eq_zero; intro k _; rw [ind_false (by omega), zero_mul]
  rw [h1, h2, add_zero]

lemma tri_sum (p' : ℕ) : ∀ N, ∑ k ∈ range N, (((k + 1 - p' : ℕ)) : ℝ) = TriN (N - p') := by
  intro N
  induction N with
  | zero => simp [TriN]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold TriN
    rcases Nat.lt_or_ge N p' with h | h
    · rw [show N - p' = 0 by omega, show N + 1 - p' = 0 by omega]; simp
    · rw [show N + 1 - p' = (N - p') + 1 by omega]; push_cast; ring

lemma corner (D p p' : ℕ) :
    ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), ind (i + j ≤ D) * (ind (p ≤ i) * ind (p' ≤ j))
      = TriN (D + 1 - (p + p')) := by
  have hin : ∀ i ∈ range (D + 1), ∑ j ∈ range (D + 1), ind (i + j ≤ D) * (ind (p ≤ i) * ind (p' ≤ j))
      = ind (p ≤ i) * (((D + 1 - i - p' : ℕ)) : ℝ) := by
    intro i hi; simp only [mem_range] at hi
    have e : ∀ j, ind (i + j ≤ D) * (ind (p ≤ i) * ind (p' ≤ j))
        = ind (p ≤ i) * ind (p' ≤ j ∧ i + j ≤ D) := by
      intro j; rw [ind_and]; ring
    simp_rw [e]; rw [← Finset.mul_sum, sum_ind_eq_card]
    congr 2
    have : (range (D + 1)).filter (fun j => p' ≤ j ∧ i + j ≤ D) = Ico p' (D + 1 - i) := by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]
  rw [Finset.sum_congr rfl hin]
  rw [← Finset.sum_range_reflect]
  have e2 : ∀ k ∈ range (D + 1), ind (p ≤ D + 1 - 1 - k) * (((D + 1 - (D + 1 - 1 - k) - p' : ℕ)) : ℝ)
      = ind (k < D + 1 - p) * (((k + 1 - p' : ℕ)) : ℝ) := by
    intro k hk; simp only [mem_range] at hk
    rw [ind_congr (show p ≤ D + 1 - 1 - k ↔ k < D + 1 - p by omega)]
    congr 3; omega
  rw [Finset.sum_congr rfl e2, sum_ind_lt _ (by omega), tri_sum, Nat.sub_sub]

/-- the triangle count of a rectangle -/
def Wr (D p q p' q' : ℕ) : ℝ :=
  ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), ind (i + j ≤ D) * (ind (p ≤ i ∧ i < q) * ind (p' ≤ j ∧ j < q'))

def Cr (D x : ℕ) : ℝ := TriN (D + 1 - x)

lemma Wr_eq (D : ℕ) {p q p' q' : ℕ} (hpq : p ≤ q) (hpq' : p' ≤ q') :
    Wr D p q p' q' = Cr D (p + p') - Cr D (q + p') - Cr D (p + q') + Cr D (q + q') := by
  have e : ∀ i j, ind (i + j ≤ D) * (ind (p ≤ i ∧ i < q) * ind (p' ≤ j ∧ j < q'))
      = ind (i + j ≤ D) * (ind (p ≤ i) * ind (p' ≤ j)) - ind (i + j ≤ D) * (ind (q ≤ i) * ind (p' ≤ j))
        - ind (i + j ≤ D) * (ind (p ≤ i) * ind (q' ≤ j))
        + ind (i + j ≤ D) * (ind (q ≤ i) * ind (q' ≤ j)) := by
    intro i j
    have h1 : ind (p ≤ i ∧ i < q) = ind (p ≤ i) - ind (q ≤ i) := by
      unfold ind; by_cases a1 : p ≤ i <;> by_cases a2 : q ≤ i <;> simp [a1, a2] <;> omega
    have h2 : ind (p' ≤ j ∧ j < q') = ind (p' ≤ j) - ind (q' ≤ j) := by
      unfold ind; by_cases a1 : p' ≤ j <;> by_cases a2 : q' ≤ j <;> simp [a1, a2] <;> omega
    rw [h1, h2]; ring
  unfold Wr Cr
  simp_rw [e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [corner, corner, corner, corner]

lemma Cr_zero {D x : ℕ} (h : D + 1 ≤ x) : Cr D x = 0 := by
  unfold Cr TriN; rw [show D + 1 - x = 0 by omega]; simp

lemma Cr_nonneg (D x : ℕ) : 0 ≤ Cr D x := TriN_nonneg _

lemma Cr_le {D x : ℕ} (h : x ≤ D) : Cr D x ≤ ((D:ℝ) - x) ^ 2 / 2 + 2 * (D + 1) := by
  unfold Cr TriN
  rw [show D + 1 - x = (D - x) + 1 by omega]
  push_cast [Nat.cast_sub h]
  have hx : (x:ℝ) ≤ D := by exact_mod_cast h
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg x
  nlinarith

lemma Cr_ge {D x : ℕ} (h : x ≤ D) : ((D:ℝ) - x) ^ 2 / 2 ≤ Cr D x := by
  unfold Cr TriN
  rw [show D + 1 - x = (D - x) + 1 by omega]
  push_cast [Nat.cast_sub h]
  have hx : (x:ℝ) ≤ D := by exact_mod_cast h
  nlinarith

variable {a c D kB kA0 kA1 kT1 kT0 : ℕ}

/-- the block sum as rectangle counts -/
lemma tri_kappa (hT1 : kT1 ≤ D) (hT0 : kT0 ≤ D) :
    ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), ind (i + j ≤ D) * κ a c D kB kA0 kA1 kT1 kT0 i j
      = ((∑ r ∈ range c, ind (Sr c r)) * ((a:ℝ) - 1) ^ 2) * Wr D kB D kB D
        + ((∑ r ∈ range c, ind (Sr c r)) * ((a:ℝ) - 1)) * Wr D kB D kA0 kT0
        + ((∑ r ∈ range c, ind (Sr c r)) * ((a:ℝ) - 1)) * Wr D kA0 kT0 kB D
        + (∑ r ∈ range c, ind (Sr c r)) * Wr D kA0 kT0 kA0 kT0
        + ((∑ r ∈ range c, ind (Pr c r)) * ((a:ℝ) - 1)) * Wr D kA1 kT1 0 D
        + (∑ r ∈ range c, ind (Pr c r)) * Wr D kA1 kT1 0 kT0
        + ((∑ r ∈ range c, ind (Mr c r)) * ((a:ℝ) - 1)) * Wr D 0 D kA1 kT1
        + (∑ r ∈ range c, ind (Mr c r)) * Wr D 0 kT0 kA1 kT1 := by
  set sS := ∑ r ∈ range c, ind (Sr c r)
  set sP := ∑ r ∈ range c, ind (Pr c r)
  set sM := ∑ r ∈ range c, ind (Mr c r)
  have hσm : ∀ i, σm D kA0 kT0 i = ind (kA0 ≤ i ∧ i < kT0) := fun i => ind_congr (by omega)
  have hπm : ∀ i, πm D kA1 kT1 i = ind (kA1 ≤ i ∧ i < kT1) := fun i => ind_congr (by omega)
  have hμn : ∀ i, μn D i = ind (0 ≤ i ∧ i < D) := fun i => ind_congr (by omega)
  have hμm : ∀ i, μm D kT0 i = ind (0 ≤ i ∧ i < kT0) := fun i => ind_congr (by omega)
  have hσn : ∀ i, σn D kB i = ind (kB ≤ i ∧ i < D) := fun i => rfl
  have pw : ∀ i j, ind (i + j ≤ D) * κ a c D kB kA0 kA1 kT1 kT0 i j
      = (sS * ((a:ℝ) - 1) ^ 2) * (ind (i + j ≤ D) * (ind (kB ≤ i ∧ i < D) * ind (kB ≤ j ∧ j < D)))
        + (sS * ((a:ℝ) - 1)) * (ind (i + j ≤ D) * (ind (kB ≤ i ∧ i < D) * ind (kA0 ≤ j ∧ j < kT0)))
        + (sS * ((a:ℝ) - 1)) * (ind (i + j ≤ D) * (ind (kA0 ≤ i ∧ i < kT0) * ind (kB ≤ j ∧ j < D)))
        + sS * (ind (i + j ≤ D) * (ind (kA0 ≤ i ∧ i < kT0) * ind (kA0 ≤ j ∧ j < kT0)))
        + (sP * ((a:ℝ) - 1)) * (ind (i + j ≤ D) * (ind (kA1 ≤ i ∧ i < kT1) * ind (0 ≤ j ∧ j < D)))
        + sP * (ind (i + j ≤ D) * (ind (kA1 ≤ i ∧ i < kT1) * ind (0 ≤ j ∧ j < kT0)))
        + (sM * ((a:ℝ) - 1)) * (ind (i + j ≤ D) * (ind (0 ≤ i ∧ i < D) * ind (kA1 ≤ j ∧ j < kT1)))
        + sM * (ind (i + j ≤ D) * (ind (0 ≤ i ∧ i < kT0) * ind (kA1 ≤ j ∧ j < kT1))) := by
    intro i j
    unfold κ νS νM
    rw [hσm, hσm, hπm, hπm, hμn, hμn, hμm, hμm, hσn, hσn]
    ring
  simp_rw [pw]
  unfold Wr
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- **the blue main term**: the block sum is at most the quadratic form plus `O(D)` -/
theorem blue_main (ha : 1 ≤ a) (hD : 1 ≤ D) (hB : 2 * kB ≤ D) (hBA : kB + kA0 ≤ D)
    (hA0 : 2 * kA0 ≤ D) (hA0T0 : kA0 ≤ kT0) (hA1T1 : kA1 ≤ kT1) (hT1 : kT1 ≤ D) (hT0 : kT0 ≤ D)
    (hT1p : 1 ≤ kT1) (hAT : D + 1 ≤ kA0 + kT0) (hTT : D + 1 ≤ kT1 + kT0) :
    ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1), ind (i + j ≤ D) * κ a c D kB kA0 kA1 kT1 kT0 i j
      ≤ (∑ r ∈ range c, ind (Sr c r)) * (((a:ℝ) - 1) ^ 2 * ((D:ℝ) - 2 * kB) ^ 2 / 2
            + ((a:ℝ) - 1) * ((D:ℝ) - kB - kA0) ^ 2 + ((D:ℝ) - 2 * kA0) ^ 2 / 2)
        + ((∑ r ∈ range c, ind (Pr c r)) + ∑ r ∈ range c, ind (Mr c r)) * (a:ℝ)
            * (((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2
        + 2 * ((D:ℝ) + 1) * ((∑ r ∈ range c, ind (Sr c r)) * (a:ℝ) ^ 2
            + ((∑ r ∈ range c, ind (Pr c r)) + ∑ r ∈ range c, ind (Mr c r)) * a) := by
  rw [tri_kappa hT1 hT0]
  set sS := ∑ r ∈ range c, ind (Sr c r)
  set sP := ∑ r ∈ range c, ind (Pr c r)
  set sM := ∑ r ∈ range c, ind (Mr c r)
  have hsS : 0 ≤ sS := Finset.sum_nonneg (fun _ _ => ind_nonneg _)
  have hsP : 0 ≤ sP := Finset.sum_nonneg (fun _ _ => ind_nonneg _)
  have hsM : 0 ≤ sM := Finset.sum_nonneg (fun _ _ => ind_nonneg _)
  have ha1' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha1 : (0:ℝ) ≤ (a:ℝ) - 1 := by linarith
  have hBD : kB ≤ D := by omega
  -- the rectangles
  have W1 : Wr D kB D kB D ≤ ((D:ℝ) - 2 * kB) ^ 2 / 2 + 2 * (D + 1) := by
    rw [Wr_eq D hBD hBD, Cr_zero (show D + 1 ≤ D + D by omega)]
    have := Cr_le (D := D) (x := kB + kB) (by omega)
    have := Cr_nonneg D (D + kB); have := Cr_nonneg D (kB + D)
    push_cast at *; nlinarith
  have W2 : Wr D kB D kA0 kT0 ≤ ((D:ℝ) - kB - kA0) ^ 2 / 2 + 2 * (D + 1) := by
    rw [Wr_eq D hBD hA0T0, Cr_zero (show D + 1 ≤ D + kT0 by omega)]
    have := Cr_le (D := D) (x := kB + kA0) hBA
    have := Cr_nonneg D (D + kA0); have := Cr_nonneg D (kB + kT0)
    push_cast at *; nlinarith
  have W3 : Wr D kA0 kT0 kB D ≤ ((D:ℝ) - kB - kA0) ^ 2 / 2 + 2 * (D + 1) := by
    rw [Wr_eq D hA0T0 hBD, Cr_zero (show D + 1 ≤ kT0 + D by omega)]
    have := Cr_le (D := D) (x := kA0 + kB) (by omega)
    have := Cr_nonneg D (kT0 + kB); have := Cr_nonneg D (kA0 + D)
    push_cast at *; nlinarith
  have W4 : Wr D kA0 kT0 kA0 kT0 ≤ ((D:ℝ) - 2 * kA0) ^ 2 / 2 + 2 * (D + 1) := by
    rw [Wr_eq D hA0T0 hA0T0, Cr_zero (show D + 1 ≤ kT0 + kT0 by omega)]
    have := Cr_le (D := D) (x := kA0 + kA0) (by omega)
    have := Cr_nonneg D (kT0 + kA0); have := Cr_nonneg D (kA0 + kT0)
    push_cast at *; nlinarith
  have hA1D : kA1 ≤ D := le_trans hA1T1 hT1
  have W5 : Wr D kA1 kT1 0 D ≤ (((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1) := by
    rw [Wr_eq D hA1T1 (Nat.zero_le D), Cr_zero (show D + 1 ≤ kT1 + D by omega)]
    have := Cr_le (D := D) (x := kA1 + 0) (by omega)
    have := Cr_ge (D := D) (x := kT1 + 0) (by omega)
    have := Cr_nonneg D (kA1 + D)
    push_cast at *; nlinarith
  have W6 : Wr D kA1 kT1 0 kT0 ≤ (((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1) := by
    rw [Wr_eq D hA1T1 (Nat.zero_le kT0), Cr_zero (show D + 1 ≤ kT1 + kT0 by omega)]
    have := Cr_le (D := D) (x := kA1 + 0) (by omega)
    have := Cr_ge (D := D) (x := kT1 + 0) (by omega)
    have := Cr_nonneg D (kA1 + kT0)
    push_cast at *; nlinarith
  have W7 : Wr D 0 D kA1 kT1 ≤ (((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1) := by
    rw [Wr_eq D (Nat.zero_le D) hA1T1, Cr_zero (show D + 1 ≤ D + kT1 by omega)]
    have := Cr_le (D := D) (x := 0 + kA1) (by omega)
    have := Cr_ge (D := D) (x := 0 + kT1) (by omega)
    have := Cr_nonneg D (D + kA1)
    push_cast at *; nlinarith
  have W8 : Wr D 0 kT0 kA1 kT1 ≤ (((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1) := by
    rw [Wr_eq D (Nat.zero_le kT0) hA1T1, Cr_zero (show D + 1 ≤ kT0 + kT1 by omega)]
    have := Cr_le (D := D) (x := 0 + kA1) (by omega)
    have := Cr_ge (D := D) (x := 0 + kT1) (by omega)
    have := Cr_nonneg D (kT0 + kA1)
    push_cast at *; nlinarith
  have m1 := mul_le_mul_of_nonneg_left W1 (mul_nonneg hsS (pow_nonneg ha1 2))
  have m2 := mul_le_mul_of_nonneg_left W2 (mul_nonneg hsS ha1)
  have m3 := mul_le_mul_of_nonneg_left W3 (mul_nonneg hsS ha1)
  have m4 := mul_le_mul_of_nonneg_left W4 hsS
  have m5 := mul_le_mul_of_nonneg_left W5 (mul_nonneg hsP ha1)
  have m6 := mul_le_mul_of_nonneg_left W6 hsP
  have m7 := mul_le_mul_of_nonneg_left W7 (mul_nonneg hsM ha1)
  have m8 := mul_le_mul_of_nonneg_left W8 hsM
  have e : sS * (((a:ℝ) - 1) ^ 2 * ((D:ℝ) - 2 * kB) ^ 2 / 2
            + ((a:ℝ) - 1) * ((D:ℝ) - kB - kA0) ^ 2 + ((D:ℝ) - 2 * kA0) ^ 2 / 2)
        + (sP + sM) * (a:ℝ) * (((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2
        + 2 * ((D:ℝ) + 1) * (sS * (a:ℝ) ^ 2 + (sP + sM) * a)
      = sS * ((a:ℝ) - 1) ^ 2 * (((D:ℝ) - 2 * kB) ^ 2 / 2 + 2 * (D + 1))
        + sS * ((a:ℝ) - 1) * (((D:ℝ) - kB - kA0) ^ 2 / 2 + 2 * (D + 1))
        + sS * ((a:ℝ) - 1) * (((D:ℝ) - kB - kA0) ^ 2 / 2 + 2 * (D + 1))
        + sS * (((D:ℝ) - 2 * kA0) ^ 2 / 2 + 2 * (D + 1))
        + sP * ((a:ℝ) - 1) * ((((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1))
        + sP * ((((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1))
        + sM * ((a:ℝ) - 1) * ((((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1))
        + sM * ((((D:ℝ) - kA1) ^ 2 - ((D:ℝ) - kT1) ^ 2) / 2 + 2 * (D + 1)) := by ring
  rw [e]
  linarith

end AxayU6
