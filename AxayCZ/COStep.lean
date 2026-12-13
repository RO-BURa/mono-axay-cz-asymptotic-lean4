/-
  AxayCZ.COStep — the z-term for a general colouring X of the c = 2 shape and a cell length c
  (scale M = c m, n = a² m): the same grouping as AxayCZ.CGStep with colS replaced by X.
-/
import AxayCZ.COCount
import AxayCZ.CGStep

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c m : ℕ} {col X : ℕ → Bool}

/-- the sum-cell integral (`M = c m`) -/
def IcX (a c m : ℕ) (col X : ℕ → Bool) (s : ℕ) : ℝ :=
  ∫ ω in ((s:ℝ) / ((c * m : ℕ) : ℝ))..(((s:ℝ) + 1) / ((c * m : ℕ) : ℝ)),
    ccG a c m col ω
      * (Q (rO a (c * m) (X)) ω + Q (rE a (c * m) (X)) ω - ω)

/-- the discrete z-term of `t = s + 1` -/
def DtX (a : ℕ) (col X : ℕ → Bool) (s : ℕ) : ℝ :=
  fr col (a * (s + 1)) * (2 * Fs (X) (2 * s + 1) - (2 * s + 1))

lemma free_cellX (ha : 1 ≤ a) (hM : 1 ≤ c * m) {s : ℕ} (hs : c * m ≤ s) :
    2 * ((c * m : ℕ) : ℝ) ^ 2 * IcX a c m col X s ≤ DtX a col X s + (4 * a + 1) := by
  set M := c * m with hMd
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hle : (s:ℝ) / M ≤ ((s:ℝ) + 1) / M := by gcongr; linarith
  unfold IcX
  rw [cell_const hle (fr col (a * (s + 1))) (fun ω h1 h2 => ccG_free hM hs h1 h2)]
  have hI := cellQ (A := a) (m := M) ha hM (colO (X)) (colE (X)) s
  rw [← rO, ← rE] at hI
  have hsp := Fs_split (X) s
  have hmo := Fs_mono (colO (X)) (show s ≤ s + 1 by omega)
  have hf0 := fr_nonneg col (a * (s + 1))
  have hf1 := fr_le_one col (a * (s + 1))
  set f := fr col (a * (s + 1))
  set I := ∫ ω in ((s:ℝ) / M)..(((s:ℝ) + 1) / M),
    (Q (rO a M (X)) ω + Q (rE a M (X)) ω - ω)
  have hB : 2 * ((M:ℝ) ^ 2 * I) ≤ (2 * Fs (X) (2 * s + 1) - (2 * s + 1)) + (4 * a + 1) := by
    rw [hsp]; linarith
  unfold DtX
  have h1 := mul_le_mul_of_nonneg_left hB hf0
  have h2 : f * (4 * (a:ℝ) + 1) ≤ 4 * a + 1 := by
    have : (0:ℝ) ≤ 4 * a + 1 := by positivity
    nlinarith
  nlinarith


lemma group_cellsX (ha : 1 ≤ a) (hc : 1 ≤ c) (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    ∑ j ∈ range c, 2 * ((c * m : ℕ) : ℝ) ^ 2 * IcX a c m col X (c * k + j)
      ≤ ∑ j ∈ range c, DtX a col X (c * k + j)
        + (c:ℝ) * (4 * a + 6 * (c:ℝ) + 1) := by
  set M := c * m with hMd
  have hc1 : 1 ≤ c := by omega
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc1
  have hMr : ((M:ℕ):ℝ) = (c:ℝ) * m := by rw [hMd]; push_cast; ring
  set g : ℕ → ℝ := fun i => fr col (a * (c * k + i + 1)) with hg
  set ν := nuG a c col k with hν
  have hνg : ν = (∑ i ∈ range c, g i) / c := rfl
  set J : ℕ → ℝ := fun j => ∫ ω in (((c * k + j : ℕ) : ℝ) / M)..((((c * k + j : ℕ) : ℝ) + 1) / M),
    (Q (rO a M (X)) ω + Q (rE a M (X)) ω - ω) with hJd
  -- the cell integrals
  have hIc : ∀ j ∈ range c, IcX a c m col X (c * k + j) = ν * J j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have hle : (((c * k + j : ℕ) : ℝ)) / M ≤ ((((c * k + j : ℕ) : ℝ)) + 1) / M := by
      gcongr; linarith
    unfold IcX
    apply cell_const hle ν
    intro ω h1 h2
    apply ccG_cell hm hk
    · have : (k:ℝ) / m ≤ (((c * k + j : ℕ) : ℝ)) / M := by
        rw [hMr, div_le_div_iff₀ hm0 (by positivity)]; push_cast; nlinarith
      linarith
    · have : ((((c * k + j : ℕ) : ℝ)) + 1) / M ≤ ((k:ℝ) + 1) / m := by
        rw [hMr, div_le_div_iff₀ (by positivity) hm0]
        have : (j:ℝ) + 1 ≤ c := by
          have : j + 1 ≤ c := hj
          exact_mod_cast this
        push_cast; nlinarith
      linarith
  -- the cell bounds
  have hB : ∀ i ∈ range c, ∀ j ∈ range c, ((M:ℕ):ℝ) ^ 2 * J j
      ≤ Fs (colO (X)) (c * k + i + 1) + Fs (colE (X)) (c * k + i)
        + 2 * a + 3 * c - ((c * k + i : ℕ) : ℝ) := by
    intro i hi j hj
    simp only [Finset.mem_range] at hi hj
    have hQ := cellQ (A := a) (m := M) ha hM (colO (X)) (colE (X)) (c * k + j)
    rw [← rO, ← rE] at hQ
    have o1 := Fs_mono (colO (X)) (show c * k + j ≤ c * k + c by omega)
    have o2 := Fs_le_add (colO (X)) (show c * k + i + 1 ≤ c * k + c by omega)
    have e1 : (((c * k + c) - (c * k + i + 1) : ℕ) : ℝ) ≤ c := by
      have : (c * k + c) - (c * k + i + 1) ≤ c := by omega
      exact_mod_cast this
    have p1 := Fs_mono (colE (X)) (show c * k + j ≤ c * k + c by omega)
    have p2 := Fs_le_add (colE (X)) (show c * k + i ≤ c * k + c by omega)
    have e2 : (((c * k + c) - (c * k + i) : ℕ) : ℝ) ≤ c := by
      have : (c * k + c) - (c * k + i) ≤ c := by omega
      exact_mod_cast this
    have e3 : ((c * k + i : ℕ) : ℝ) ≤ ((c * k + j : ℕ) : ℝ) + c := by
      have : c * k + i ≤ c * k + j + c := by omega
      exact_mod_cast this
    have hJ : ((M:ℕ):ℝ) ^ 2 * J j ≤ Fs (colO (X)) (c * k + j)
        + Fs (colE (X)) (c * k + j) + 2 * a - ((c * k + j : ℕ) : ℝ) := by
      have := hQ
      simp only [hJd]
      convert this using 2
    linarith
  set S := ∑ j ∈ range c, ((M:ℕ):ℝ) ^ 2 * J j with hS
  have hSi : ∀ i ∈ range c, 2 * S / c
      ≤ 2 * (Fs (colO (X)) (c * k + i + 1) + Fs (colE (X)) (c * k + i))
        - (2 * ((c * k + i : ℕ) : ℝ) + 1) + (4 * a + 6 * c + 1) := by
    intro i hi
    have h1 : S ≤ ∑ j ∈ range c, (Fs (colO (X)) (c * k + i + 1)
        + Fs (colE (X)) (c * k + i) + 2 * a + 3 * c - ((c * k + i : ℕ) : ℝ)) :=
      Finset.sum_le_sum (fun j hj => hB i hi j hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rw [div_le_iff₀ hc0]
    nlinarith
  -- assemble
  have hL : ∑ j ∈ range c, 2 * ((M:ℕ):ℝ) ^ 2 * IcX a c m col X (c * k + j)
      = ∑ i ∈ range c, g i * (2 * S / c) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hIc j hj]), ← Finset.sum_mul]
    have e : ∑ j ∈ range c, 2 * ((M:ℕ):ℝ) ^ 2 * (ν * J j) = ν * (2 * S) := by
      rw [hS, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [e, hνg]; field_simp
  rw [hL]
  have hR : ∀ i ∈ range c, g i * (2 * S / c)
      ≤ DtX a col X (c * k + i) + (4 * a + 6 * c + 1) := by
    intro i hi
    have hD : DtX a col X (c * k + i) = g i * (2 * (Fs (colO (X)) (c * k + i + 1)
        + Fs (colE (X)) (c * k + i)) - (2 * ((c * k + i : ℕ) : ℝ) + 1)) := by
      unfold DtX; rw [Fs_split (X) (c * k + i)]
    rw [hD]
    have g0 : 0 ≤ g i := fr_nonneg _ _
    have g1 : g i ≤ 1 := fr_le_one _ _
    have := mul_le_mul_of_nonneg_left (hSi i hi) g0
    have hE : (0:ℝ) ≤ 4 * a + 6 * c + 1 := by positivity
    nlinarith
  have := Finset.sum_le_sum hR
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this


/-- **term 2 for even c** -/
theorem term2X (ha : c ≤ a) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    2 * ((c * m : ℕ) : ℝ) ^ 2 * ∑ s ∈ range (a * m), IcX a c m col X s
      ≤ ∑ s ∈ range (a * m), DtX a col X s + 11 * (a:ℝ) * ((a:ℝ) * m) := by
  obtain ⟨R, hR⟩ : ∃ R, a * m = c * m + R := ⟨a * m - c * m, by
    have : c * m ≤ a * m := Nat.mul_le_mul_right m ha
    omega⟩
  have hRr : (R:ℝ) = (a:ℝ) * m - c * m := by
    have : ((a * m : ℕ) : ℝ) = ((c * m + R : ℕ) : ℝ) := by rw [hR]
    push_cast at this ⊢; linarith
  rw [Finset.mul_sum, hR, Finset.sum_range_add, Finset.sum_range_add,
    sum_range_blocks c m, sum_range_blocks c m]
  have hP : ∑ k ∈ range m, ∑ j ∈ range c,
        2 * ((c * m : ℕ) : ℝ) ^ 2 * IcX a c m col X (c * k + j)
      ≤ ∑ k ∈ range m, (∑ j ∈ range c, DtX a col X (c * k + j)
        + (c:ℝ) * (4 * a + 6 * (c:ℝ) + 1)) :=
    Finset.sum_le_sum (fun k hk =>
      group_cellsX (by omega) hc hm (Finset.mem_range.mp hk))
  have hF : ∑ i ∈ range R, 2 * ((c * m : ℕ) : ℝ) ^ 2 * IcX a c m col X (c * m + i)
      ≤ ∑ i ∈ range R, (DtX a col X (c * m + i) + (4 * a + 1)) :=
    Finset.sum_le_sum (fun i _ => free_cellX (by omega)
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) (by omega))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hP hF
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha2 : (c:ℝ) ≤ a := by exact_mod_cast ha
  have hc1 : (0:ℝ) ≤ (c:ℝ) := by positivity
  have hfin : (m:ℝ) * ((c:ℝ) * (4 * a + 6 * (c:ℝ) + 1))
      + (R:ℝ) * (4 * a + 1) ≤ 11 * (a:ℝ) * ((a:ℝ) * m) := by
    have hR0 : (0:ℝ) ≤ R := by positivity
    have ha1 : (1:ℝ) ≤ a := le_trans (by exact_mod_cast (show 1 ≤ c by omega)) ha2
    have hcc : (c:ℝ) * (c:ℝ) * m ≤ (a:ℝ) * a * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul ha2 ha2 hc1 (by linarith)) (by linarith)
    have ham : (a:ℝ) * m ≤ (a:ℝ) * a * m := by
      have := mul_le_mul_of_nonneg_right ha1 (show (0:ℝ) ≤ a * m by positivity)
      linarith
    rw [hRr]; nlinarith
  linarith

end AxayCO
