/-
  AxayCZ.PairCount — every residue class of x for a x + a y = c z.
  For 1 ≤ j < c the pairs x = c u + j, y = c (t − 1 − u) + (c − j), z = a t (u < t ≤ N = ⌊n/a⌋)
  solve a x + a y = c z.  Splitting the monochromatic count by x mod c:
        #mono ≥ cntO + Σ_{1 ≤ j < c} cntP_j,
        cntP_j = Σ_t BP_j(t) + Σ_t f(a t) (F_j(t) + F_{c−j}(t) − t).
-/
import AxayCZ.COCount

open Finset Asym AxayC2

noncomputable section

namespace AxayCO

/-- the residue class `j` of `x`, indexed from `0`: `u ↦ col (c u + j)` -/
def colJ (c j : ℕ) (col : ℕ → Bool) (u : ℕ) : Bool := col (c * u + j)

/-- pairs `(t, u)` with `u < t ≤ N` -/
def TP (N : ℕ) : Finset (ℕ × ℕ) := (Icc 1 N ×ˢ range N).filter (fun p => p.2 < p.1)

/-- monochromatic triples `(c u + j, c (t − 1 − u) + (c − j), a t)` -/
def cntP (a c j N : ℕ) (col : ℕ → Bool) : ℕ :=
  ((TP N).filter (fun p => colJ c j col p.2 = colJ c (c - j) col (p.1 - 1 - p.2)
      ∧ colJ c (c - j) col (p.1 - 1 - p.2) = col (a * p.1))).card

/-- the solutions whose `x` is in the residue class `r` -/
def monoR (a c n r : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => (a * t.1 + a * t.2.1 = c * t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)
      ∧ t.1 % c = r)).card

theorem monoC_split {a c : ℕ} (hc : 1 ≤ c) (n : ℕ) (col : ℕ → Bool) :
    AxayCZ.monoC a c n col = ∑ r ∈ range c, monoR a c n r col := by
  unfold AxayCZ.monoC monoR
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.1 % c) (t := range c)]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.filter_filter]
  · intro t _
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ (by omega)

theorem cntO_le_R {a c : ℕ} (hc : 1 ≤ c) (hca : c ≤ a) (n : ℕ) (col : ℕ → Bool) :
    cntO a c (n / a) col ≤ monoR a c n 0 col := by
  unfold cntO monoR
  apply Finset.card_le_card_of_injOn (fun p => (c * p.2, c * (p.1 - p.2), a * p.1))
  · intro p hp
    simp only [Finset.mem_coe, TT, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨t1, t2⟩, ⟨u1, u2⟩⟩, hu⟩, c1, c2⟩ := hp
    have hdiv : a * (n / a) ≤ n := Nat.mul_div_le n a
    have hat : a * p.1 ≤ n := le_trans (Nat.mul_le_mul_left a t2) hdiv
    have hct : c * p.1 ≤ a * p.1 := Nat.mul_le_mul_right _ hca
    have hx' : c * p.2 ≤ n := by
      have : c * p.2 ≤ c * p.1 := Nat.mul_le_mul_left c (by omega)
      omega
    have hy' : c * (p.1 - p.2) ≤ n := by
      have : c * (p.1 - p.2) ≤ c * p.1 := Nat.mul_le_mul_left c (by omega)
      omega
    have hz1 : 1 ≤ a * p.1 := Nat.mul_pos (by omega) (by omega)
    refine ⟨⟨⟨Nat.mul_pos (by omega) (by omega), hx'⟩,
      ⟨Nat.mul_pos (by omega) (by omega), hy'⟩, hz1, hat⟩, ⟨?_, c1, c2⟩, Nat.mul_mod_right _ _⟩
    calc a * (c * p.2) + a * (c * (p.1 - p.2)) = a * c * (p.2 + (p.1 - p.2)) := by ring
      _ = a * c * p.1 := by rw [Nat.add_sub_cancel' (by omega)]
      _ = c * (a * p.1) := by ring
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, TT, mem_filter, mem_product, mem_Icc] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨e1, -, e3⟩ := hpq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) e3)
      (Nat.eq_of_mul_eq_mul_left (by omega) e1)

theorem cntP_le_R {a c j : ℕ} (hj : 1 ≤ j) (hjc : j < c) (hca : c ≤ a) (n : ℕ)
    (col : ℕ → Bool) : cntP a c j (n / a) col ≤ monoR a c n j col := by
  unfold cntP monoR
  apply Finset.card_le_card_of_injOn
    (fun p => (c * p.2 + j, c * (p.1 - 1 - p.2) + (c - j), a * p.1))
  · intro p hp
    simp only [Finset.mem_coe, TP, mem_filter, mem_product, mem_Icc, mem_range] at hp ⊢
    obtain ⟨⟨⟨⟨t1, t2⟩, u2⟩, hu⟩, c1, c2⟩ := hp
    unfold colJ at c1 c2
    have hdiv : a * (n / a) ≤ n := Nat.mul_div_le n a
    have hat : a * p.1 ≤ n := le_trans (Nat.mul_le_mul_left a t2) hdiv
    have hct : c * p.1 ≤ a * p.1 := Nat.mul_le_mul_right _ hca
    have hsum : c * p.2 + j + (c * (p.1 - 1 - p.2) + (c - j)) = c * p.1 := by
      have e : p.1 = p.2 + (p.1 - 1 - p.2) + 1 := by omega
      conv_rhs => rw [e]
      have : c - j + j = c := Nat.sub_add_cancel (by omega)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have hz1 : 1 ≤ a * p.1 := Nat.mul_pos (by omega) (by omega)
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hz1, hat⟩, ⟨?_, c1, c2⟩, ?_⟩
    · calc a * (c * p.2 + j) + a * (c * (p.1 - 1 - p.2) + (c - j))
            = a * (c * p.2 + j + (c * (p.1 - 1 - p.2) + (c - j))) := by ring
        _ = a * (c * p.1) := by rw [hsum]
        _ = c * (a * p.1) := by ring
    · rw [Nat.mul_comm, Nat.mul_add_mod_of_lt hjc]
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, TP, mem_filter, mem_product, mem_Icc, mem_range] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨e1, -, e3⟩ := hpq
    have ha : 0 < a := by omega
    have hc : 0 < c := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left ha e3)
      (Nat.eq_of_mul_eq_mul_left hc (by omega))

/-- **all residue classes** -/
theorem cnt_all_le {a c : ℕ} (hc : 1 ≤ c) (hca : c ≤ a) (n : ℕ) (col : ℕ → Bool) :
    cntO a c (n / a) col + ∑ j ∈ Ico 1 c, cntP a c j (n / a) col ≤ AxayCZ.monoC a c n col := by
  rw [monoC_split hc, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < c)]
  exact Nat.add_le_add (cntO_le_R hc hca n col)
    (Finset.sum_le_sum (fun j hj => by
      simp only [Finset.mem_Ico] at hj
      exact cntP_le_R hj.1 hj.2 hca n col))

lemma sum_TP (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ p ∈ TP N, φ p.1 p.2 = ∑ t ∈ Icc 1 N, ∑ u ∈ range t, φ t u := by
  unfold TP
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [mem_Icc] at ht
  rw [← Finset.sum_filter]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp only [mem_filter, mem_range]; omega

/-- the blue pairs of the classes `j`, `c − j` with `u + v = s − 1` -/
def BP (c j : ℕ) (col : ℕ → Bool) (s : ℕ) : ℝ :=
  ∑ i ∈ range s, (1 - fr (colJ c j col) i) * (1 - fr (colJ c (c - j) col) (s - 1 - i))

/-- the red count of the class `j` among its first `t` members -/
def FJ (c j : ℕ) (col : ℕ → Bool) (t : ℕ) : ℝ := ∑ i ∈ range t, fr (colJ c j col) i

/-- **the pair count** -/
theorem cntP_decomp (a c j N : ℕ) (col : ℕ → Bool) :
    (cntP a c j N col : ℝ)
      = ∑ t ∈ range N, BP c j col (t + 1)
        + ∑ t ∈ range N, fr col (a * (t + 1))
            * (FJ c j col (t + 1) + FJ c (c - j) col (t + 1) - (t + 1)) := by
  unfold cntP
  rw [← Finset.sum_boole]
  set Y := colJ c j col with hY
  set Z := colJ c (c - j) col with hZ
  have e1 : ∀ p : ℕ × ℕ,
      (if Y p.2 = Z (p.1 - 1 - p.2) ∧ Z (p.1 - 1 - p.2) = col (a * p.1) then (1:ℝ) else 0)
      = (1 - fr Y p.2) * (1 - fr Z (p.1 - 1 - p.2))
        + fr col (a * p.1) * (fr Y p.2 + fr Z (p.1 - 1 - p.2) - 1) := by
    intro p; unfold fr; exact mono_ind _ _ _
  simp_rw [e1, Finset.sum_add_distrib]
  rw [sum_TP N (fun t u => (1 - fr Y u) * (1 - fr Z (t - 1 - u))),
    sum_TP N (fun t u => fr col (a * t) * (fr Y u + fr Z (t - 1 - u) - 1)),
    sum_Icc_range, sum_Icc_range]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hr : ∑ u ∈ range (t + 1), fr Z (t + 1 - 1 - u) = ∑ u ∈ range (t + 1), fr Z u := by
    have := Finset.sum_range_reflect (fun u => fr Z u) (t + 1)
    simpa using this
  rw [hr]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  unfold FJ; push_cast; ring

end AxayCO
