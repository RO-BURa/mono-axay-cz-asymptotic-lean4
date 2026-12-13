/-
  AxayCZ.CGStep — the z-term for even c = 2h.  Scale M = c m (n = a² m), cells of width 1/M
  hold one t each; an m-cell k holds the c values t = c k + 1, …, c k + c.
  The continuum z-colour is the average ν of the c colours col (a t) of the m-cell (ω ≤ 1),
  and col (a t) itself beyond (ω > 1).
-/
import AxayCZ.CGCount
import AxayCZ.C2DiscMain

open MeasureTheory Set Finset Asym AxayC2

noncomputable section

namespace AxayCG

variable {a h m : ℕ} {col : ℕ → Bool}

/-- average z-colour of the m-cell `k` -/
def nuG (a c : ℕ) (col : ℕ → Bool) (k : ℕ) : ℝ :=
  (∑ j ∈ range c, fr col (a * (c * k + j + 1))) / c

/-- the continuum z-colour -/
def ccG (a c m : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then nuG a c col (⌈(m:ℝ) * ω⌉₊ - 1) else rhoS a (c * m) col ω

lemma nuG_nonneg (a c : ℕ) (col : ℕ → Bool) (k : ℕ) : 0 ≤ nuG a c col k :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => fr_nonneg _ _)) (Nat.cast_nonneg _)

lemma nuG_le_one (a c : ℕ) (col : ℕ → Bool) (k : ℕ) : nuG a c col k ≤ 1 := by
  unfold nuG
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  have := Finset.sum_le_sum (fun j (_ : j ∈ range c) => fr_le_one col (a * (c * k + j + 1)))
  simpa using this

lemma col_ccG (a c m : ℕ) (col : ℕ → Bool) : Col (ccG a c m col) := by
  refine ⟨?_, fun ω => ?_, fun ω => ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      ((measurable_from_nat (f := fun k => nuG a c col (k - 1))).comp
        ((measurable_const.mul measurable_id).nat_ceil))
      (col_rhoS a (c * m) col).meas
  · unfold ccG; split_ifs
    · exact nuG_nonneg _ _ _ _
    · exact (col_rhoS a (c * m) col).nonneg ω
  · unfold ccG; split_ifs
    · exact nuG_le_one _ _ _ _
    · exact (col_rhoS a (c * m) col).le_one ω

lemma ccG_cell (hm : 1 ≤ m) {c k : ℕ} (hk : k < m) {ω : ℝ} (h1 : (k:ℝ) / m < ω)
    (h2 : ω ≤ ((k:ℝ) + 1) / m) : ccG a c m col ω = nuG a c col k := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hω : ω ≤ 1 := by
    have : ((k:ℝ) + 1) / m ≤ 1 := by
      rw [div_le_one hm0]; have : k + 1 ≤ m := hk
      exact_mod_cast this
    linarith
  have hc : ⌈(m:ℝ) * ω⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
    constructor
    · rw [div_lt_iff₀ hm0] at h1; linarith
    · rw [le_div_iff₀ hm0] at h2; push_cast; linarith
  simp only [ccG, if_pos hω, hc, Nat.add_sub_cancel]

lemma ccG_free {c : ℕ} (hM : 1 ≤ c * m) {s : ℕ} (hs : c * m ≤ s) {ω : ℝ}
    (h1 : (s:ℝ) / ((c * m : ℕ) : ℝ) < ω) (h2 : ω ≤ ((s:ℝ) + 1) / ((c * m : ℕ) : ℝ)) :
    ccG a c m col ω = fr col (a * (s + 1)) := by
  have hM0 : (0:ℝ) < ((c * m : ℕ) : ℝ) := by exact_mod_cast hM
  have hω : ¬ ω ≤ 1 := by
    have : (1:ℝ) ≤ s / ((c * m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hM0]; have : ((c * m : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    linarith
  simp only [ccG, if_neg hω]
  exact cS_on_cell hM h1 h2

/-- the sum-cell integral (`M = 2 h m`) -/
def IcG (a h m : ℕ) (col : ℕ → Bool) (s : ℕ) : ℝ :=
  ∫ ω in ((s:ℝ) / ((2 * h * m : ℕ) : ℝ))..(((s:ℝ) + 1) / ((2 * h * m : ℕ) : ℝ)),
    ccG a (2 * h) m col ω
      * (Q (rO a (2 * h * m) (colS h col)) ω + Q (rE a (2 * h * m) (colS h col)) ω - ω)

/-- the discrete z-term of `t = s + 1` -/
def DtG (a h : ℕ) (col : ℕ → Bool) (s : ℕ) : ℝ :=
  fr col (a * (s + 1)) * (2 * Fs (colS h col) (2 * s + 1) - (2 * s + 1))

lemma free_cellG (ha : 1 ≤ a) (hM : 1 ≤ 2 * h * m) {s : ℕ} (hs : 2 * h * m ≤ s) :
    2 * ((2 * h * m : ℕ) : ℝ) ^ 2 * IcG a h m col s ≤ DtG a h col s + (4 * a + 1) := by
  set M := 2 * h * m with hMd
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hle : (s:ℝ) / M ≤ ((s:ℝ) + 1) / M := by gcongr; linarith
  unfold IcG
  rw [cell_const hle (fr col (a * (s + 1))) (fun ω h1 h2 => ccG_free hM hs h1 h2)]
  have hI := cellQ (A := a) (m := M) ha hM (colO (colS h col)) (colE (colS h col)) s
  rw [← rO, ← rE] at hI
  have hsp := Fs_split (colS h col) s
  have hmo := Fs_mono (colO (colS h col)) (show s ≤ s + 1 by omega)
  have hf0 := fr_nonneg col (a * (s + 1))
  have hf1 := fr_le_one col (a * (s + 1))
  set f := fr col (a * (s + 1))
  set I := ∫ ω in ((s:ℝ) / M)..(((s:ℝ) + 1) / M),
    (Q (rO a M (colS h col)) ω + Q (rE a M (colS h col)) ω - ω)
  have hB : 2 * ((M:ℝ) ^ 2 * I) ≤ (2 * Fs (colS h col) (2 * s + 1) - (2 * s + 1)) + (4 * a + 1) := by
    rw [hsp]; linarith
  unfold DtG
  have h1 := mul_le_mul_of_nonneg_left hB hf0
  have h2 : f * (4 * (a:ℝ) + 1) ≤ 4 * a + 1 := by
    have : (0:ℝ) ≤ 4 * a + 1 := by positivity
    nlinarith
  nlinarith


lemma group_cellsG (ha : 1 ≤ a) (hh : 1 ≤ h) (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    ∑ j ∈ range (2 * h), 2 * ((2 * h * m : ℕ) : ℝ) ^ 2 * IcG a h m col (2 * h * k + j)
      ≤ ∑ j ∈ range (2 * h), DtG a h col (2 * h * k + j)
        + ((2 * h : ℕ) : ℝ) * (4 * a + 6 * ((2 * h : ℕ) : ℝ) + 1) := by
  set c := 2 * h with hcd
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
    (Q (rO a M (colS h col)) ω + Q (rE a M (colS h col)) ω - ω) with hJd
  -- the cell integrals
  have hIc : ∀ j ∈ range c, IcG a h m col (c * k + j) = ν * J j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have hle : (((c * k + j : ℕ) : ℝ)) / M ≤ ((((c * k + j : ℕ) : ℝ)) + 1) / M := by
      gcongr; linarith
    unfold IcG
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
      ≤ Fs (colO (colS h col)) (c * k + i + 1) + Fs (colE (colS h col)) (c * k + i)
        + 2 * a + 3 * c - ((c * k + i : ℕ) : ℝ) := by
    intro i hi j hj
    simp only [Finset.mem_range] at hi hj
    have hQ := cellQ (A := a) (m := M) ha hM (colO (colS h col)) (colE (colS h col)) (c * k + j)
    rw [← rO, ← rE] at hQ
    have o1 := Fs_mono (colO (colS h col)) (show c * k + j ≤ c * k + c by omega)
    have o2 := Fs_le_add (colO (colS h col)) (show c * k + i + 1 ≤ c * k + c by omega)
    have e1 : (((c * k + c) - (c * k + i + 1) : ℕ) : ℝ) ≤ c := by
      have : (c * k + c) - (c * k + i + 1) ≤ c := by omega
      exact_mod_cast this
    have p1 := Fs_mono (colE (colS h col)) (show c * k + j ≤ c * k + c by omega)
    have p2 := Fs_le_add (colE (colS h col)) (show c * k + i ≤ c * k + c by omega)
    have e2 : (((c * k + c) - (c * k + i) : ℕ) : ℝ) ≤ c := by
      have : (c * k + c) - (c * k + i) ≤ c := by omega
      exact_mod_cast this
    have e3 : ((c * k + i : ℕ) : ℝ) ≤ ((c * k + j : ℕ) : ℝ) + c := by
      have : c * k + i ≤ c * k + j + c := by omega
      exact_mod_cast this
    have hJ : ((M:ℕ):ℝ) ^ 2 * J j ≤ Fs (colO (colS h col)) (c * k + j)
        + Fs (colE (colS h col)) (c * k + j) + 2 * a - ((c * k + j : ℕ) : ℝ) := by
      have := hQ
      simp only [hJd]
      convert this using 2
    linarith
  set S := ∑ j ∈ range c, ((M:ℕ):ℝ) ^ 2 * J j with hS
  have hSi : ∀ i ∈ range c, 2 * S / c
      ≤ 2 * (Fs (colO (colS h col)) (c * k + i + 1) + Fs (colE (colS h col)) (c * k + i))
        - (2 * ((c * k + i : ℕ) : ℝ) + 1) + (4 * a + 6 * c + 1) := by
    intro i hi
    have h1 : S ≤ ∑ j ∈ range c, (Fs (colO (colS h col)) (c * k + i + 1)
        + Fs (colE (colS h col)) (c * k + i) + 2 * a + 3 * c - ((c * k + i : ℕ) : ℝ)) :=
      Finset.sum_le_sum (fun j hj => hB i hi j hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rw [div_le_iff₀ hc0]
    nlinarith
  -- assemble
  have hL : ∑ j ∈ range c, 2 * ((M:ℕ):ℝ) ^ 2 * IcG a h m col (c * k + j)
      = ∑ i ∈ range c, g i * (2 * S / c) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hIc j hj]), ← Finset.sum_mul]
    have e : ∑ j ∈ range c, 2 * ((M:ℕ):ℝ) ^ 2 * (ν * J j) = ν * (2 * S) := by
      rw [hS, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [e, hνg]; field_simp
  rw [hL]
  have hR : ∀ i ∈ range c, g i * (2 * S / c)
      ≤ DtG a h col (c * k + i) + (4 * a + 6 * c + 1) := by
    intro i hi
    have hD : DtG a h col (c * k + i) = g i * (2 * (Fs (colO (colS h col)) (c * k + i + 1)
        + Fs (colE (colS h col)) (c * k + i)) - (2 * ((c * k + i : ℕ) : ℝ) + 1)) := by
      unfold DtG; rw [Fs_split (colS h col) (c * k + i)]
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
theorem term2G (ha : 2 * h ≤ a) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    2 * ((2 * h * m : ℕ) : ℝ) ^ 2 * ∑ s ∈ range (a * m), IcG a h m col s
      ≤ ∑ s ∈ range (a * m), DtG a h col s + 11 * (a:ℝ) * ((a:ℝ) * m) := by
  obtain ⟨R, hR⟩ : ∃ R, a * m = 2 * h * m + R := ⟨a * m - 2 * h * m, by
    have : 2 * h * m ≤ a * m := Nat.mul_le_mul_right m ha
    omega⟩
  have hRr : (R:ℝ) = (a:ℝ) * m - (2 * h : ℕ) * m := by
    have : ((a * m : ℕ) : ℝ) = ((2 * h * m + R : ℕ) : ℝ) := by rw [hR]
    push_cast at this ⊢; linarith
  rw [Finset.mul_sum, hR, Finset.sum_range_add, Finset.sum_range_add,
    sum_range_blocks (2 * h) m, sum_range_blocks (2 * h) m]
  have hP : ∑ k ∈ range m, ∑ j ∈ range (2 * h),
        2 * ((2 * h * m : ℕ) : ℝ) ^ 2 * IcG a h m col (2 * h * k + j)
      ≤ ∑ k ∈ range m, (∑ j ∈ range (2 * h), DtG a h col (2 * h * k + j)
        + ((2 * h : ℕ) : ℝ) * (4 * a + 6 * ((2 * h : ℕ) : ℝ) + 1)) :=
    Finset.sum_le_sum (fun k hk =>
      group_cellsG (by omega) hh hm (Finset.mem_range.mp hk))
  have hF : ∑ i ∈ range R, 2 * ((2 * h * m : ℕ) : ℝ) ^ 2 * IcG a h m col (2 * h * m + i)
      ≤ ∑ i ∈ range R, (DtG a h col (2 * h * m + i) + (4 * a + 1)) :=
    Finset.sum_le_sum (fun i _ => free_cellG (by omega)
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) (by omega))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hP hF
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha2 : ((2 * h : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
  have hc1 : (0:ℝ) ≤ ((2 * h : ℕ) : ℝ) := by positivity
  have hfin : (m:ℝ) * (((2 * h : ℕ) : ℝ) * (4 * a + 6 * ((2 * h : ℕ) : ℝ) + 1))
      + (R:ℝ) * (4 * a + 1) ≤ 11 * (a:ℝ) * ((a:ℝ) * m) := by
    have hR0 : (0:ℝ) ≤ R := by positivity
    have ha1 : (1:ℝ) ≤ a := le_trans (by exact_mod_cast (show 1 ≤ 2 * h by omega)) ha2
    have hcc : ((2 * h : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ) * m ≤ (a:ℝ) * a * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul ha2 ha2 hc1 (by linarith)) (by linarith)
    have ham : (a:ℝ) * m ≤ (a:ℝ) * a * m := by
      have := mul_le_mul_of_nonneg_right ha1 (show (0:ℝ) ≤ a * m by positivity)
      linarith
    rw [hRr]; nlinarith
  linarith

end AxayCG
