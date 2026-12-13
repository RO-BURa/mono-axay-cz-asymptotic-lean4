/-
  AxayCZ.COCount — a x + a y = c z for every c ≥ 1 through the multiples of c.
  Pairs (x, y) = (c u, c (t − u)), 1 ≤ u < t ≤ N = ⌊n/a⌋, with z = a t solve a x + a y = c z
  (as long as c ≤ a).  With Y u = col (c u) their monochromatic count is
        Σ_t B(t) + Σ_t f(a t) (2 F_Y(t − 1) − (t − 1)),     B(t) = Σ_{u+v=t} (1 − Y u)(1 − Y v).
  The doubled colouring X w = Y ⌈w/2⌉ has both classes equal to Y, and its c = 2-shaped
  expression is at most twice this count plus 2N.
-/
import AxayCZ.CGCount
import AxayCZ.C2DiscStep

open Finset Asym AxayC2

noncomputable section

namespace AxayCO

/-- the multiples of `c` -/
def colY (c : ℕ) (col : ℕ → Bool) (u : ℕ) : Bool := col (c * u)

/-- the doubled colouring `w ↦ Y ⌈w/2⌉` -/
def colT (c : ℕ) (col : ℕ → Bool) (w : ℕ) : Bool := col (c * ((w + 1) / 2))

lemma colO_T (c : ℕ) (col : ℕ → Bool) : colO (colT c col) = colY c col := by
  funext u; unfold colO colT colY
  congr 2; omega

lemma colE_T (c : ℕ) (col : ℕ → Bool) : colE (colT c col) = colY c col := by
  funext u; unfold colE colT colY
  congr 2; omega

/-- pairs `(t, u)` with `1 ≤ u < t ≤ N` -/
def TT (N : ℕ) : Finset (ℕ × ℕ) := (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.2 < p.1)

lemma sum_TT (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ p ∈ TT N, φ p.1 p.2 = ∑ t ∈ Icc 1 N, ∑ u ∈ Icc 1 (t - 1), φ t u := by
  unfold TT
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [mem_Icc] at ht
  rw [← Finset.sum_filter]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp only [mem_filter, mem_Icc]; omega

/-- monochromatic triples `(c u, c (t − u), a t)` -/
def cntO (a c N : ℕ) (col : ℕ → Bool) : ℕ :=
  ((TT N).filter (fun p => colY c col p.2 = colY c col (p.1 - p.2)
      ∧ colY c col (p.1 - p.2) = col (a * p.1))).card

theorem cntO_le {a c : ℕ} (hc : 1 ≤ c) (hca : c ≤ a) (n : ℕ) (col : ℕ → Bool) :
    cntO a c (n / a) col ≤ AxayCZ.monoC a c n col := by
  unfold cntO AxayCZ.monoC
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
      ⟨Nat.mul_pos (by omega) (by omega), hy'⟩, ⟨hz1, hat⟩⟩, ?_, c1, c2⟩
    calc a * (c * p.2) + a * (c * (p.1 - p.2)) = a * c * (p.2 + (p.1 - p.2)) := by ring
      _ = a * c * p.1 := by rw [Nat.add_sub_cancel' (by omega)]
      _ = c * (a * p.1) := by ring
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, TT, mem_filter, mem_product, mem_Icc] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨e1, -, e3⟩ := hpq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) e3)
      (Nat.eq_of_mul_eq_mul_left (by omega) e1)

/-- the blue pairs with sum `s` -/
def Bo (c : ℕ) (col : ℕ → Bool) (s : ℕ) : ℝ :=
  ∑ i ∈ range (s - 1), (1 - fr (colY c col) (i + 1)) * (1 - fr (colY c col) (s - 1 - i))

lemma Bo_nonneg (c : ℕ) (col : ℕ → Bool) (s : ℕ) : 0 ≤ Bo c col s :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [fr_le_one (colY c col) (i + 1)])
    (by linarith [fr_le_one (colY c col) (s - 1 - i)]))

lemma Bo_le (c : ℕ) (col : ℕ → Bool) (s : ℕ) : Bo c col s ≤ ((s - 1 : ℕ) : ℝ) := by
  unfold Bo
  have : ∀ i ∈ range (s - 1),
      (1 - fr (colY c col) (i + 1)) * (1 - fr (colY c col) (s - 1 - i)) ≤ 1 := by
    intro i _
    have a0 := fr_nonneg (colY c col) (i + 1); have a1 := fr_le_one (colY c col) (i + 1)
    have b0 := fr_nonneg (colY c col) (s - 1 - i); have b1 := fr_le_one (colY c col) (s - 1 - i)
    nlinarith
  have := Finset.sum_le_sum this
  simpa using this

/-- **the count** -/
theorem cntO_decomp (a c N : ℕ) (col : ℕ → Bool) :
    (cntO a c N col : ℝ)
      = ∑ t ∈ range N, Bo c col (t + 1)
        + ∑ t ∈ range N, fr col (a * (t + 1)) * (2 * Fs (colY c col) t - t) := by
  unfold cntO
  rw [← Finset.sum_boole]
  set Y := colY c col with hY
  have e1 : ∀ p : ℕ × ℕ,
      (if Y p.2 = Y (p.1 - p.2) ∧ Y (p.1 - p.2) = col (a * p.1) then (1:ℝ) else 0)
      = (1 - fr Y p.2) * (1 - fr Y (p.1 - p.2))
        + fr col (a * p.1) * (fr Y p.2 + fr Y (p.1 - p.2) - 1) := by
    intro p; unfold fr; exact mono_ind _ _ _
  simp_rw [e1, Finset.sum_add_distrib]
  rw [sum_TT N (fun t u => (1 - fr Y u) * (1 - fr Y (t - u))),
    sum_TT N (fun t u => fr col (a * t) * (fr Y u + fr Y (t - u) - 1)),
    sum_Icc_range, sum_Icc_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [sum_Icc_range]
    unfold Bo
    apply Finset.sum_congr (by simp)
    intro i hi
    simp only [Finset.mem_range] at hi
    have e : t + 1 - (i + 1) = t + 1 - 1 - i := by omega
    rw [e]
  · apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hr := sum_reflect (t + 1) (fun x => fr Y x)
    rw [hr, sum_Icc_range]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    unfold Fs; ring

/-- sums over `[0, 2t)` split by parity -/
lemma sum_range_two_mul (t : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (2 * t), g i = ∑ i ∈ range t, (g (2 * i) + g (2 * i + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

lemma fr_T (c : ℕ) (col : ℕ → Bool) {w u : ℕ} (h : (w + 1) / 2 = u) :
    fr (colT c col) w = fr (colY c col) u := by
  unfold fr colT colY; rw [h]

/-- one row of the doubled colouring: the pairs with sum `t + 1` and with sum `t` -/
lemma row_T (c : ℕ) (col : ℕ → Bool) {t : ℕ} (ht : 1 ≤ t) :
    ∑ x ∈ Icc 1 (2 * t - 1), (1 - fr (colT c col) x) * (1 - fr (colT c col) (2 * t - x))
      = Bo c col (t + 1) + Bo c col t := by
  set X := colT c col
  set g : ℕ → ℝ := fun x => (1 - fr X x) * (1 - fr X (2 * t - x)) with hg
  have hs : ∑ x ∈ Icc 1 (2 * t - 1), g x + g (2 * t) = ∑ i ∈ range (2 * t), g (i + 1) := by
    rw [sum_Icc_range]
    conv_rhs => rw [show 2 * t = 2 * t - 1 + 1 by omega, Finset.sum_range_succ]
    rw [show 2 * t - 1 + 1 = 2 * t by omega]
  rw [sum_range_two_mul t (fun i => g (i + 1)), Finset.sum_add_distrib] at hs
  have hodd : ∑ i ∈ range t, g (2 * i + 1) = Bo c col (t + 1) := by
    unfold Bo
    rw [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [hg]
    rw [fr_T c col (show (2 * i + 1 + 1) / 2 = i + 1 by omega),
      fr_T c col (show (2 * t - (2 * i + 1) + 1) / 2 = t - i by omega)]
  have hev : ∑ i ∈ range t, g (2 * i + 1 + 1) = Bo c col t + g (2 * t) := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [Finset.sum_range_succ]
    congr 1
    · unfold Bo
      rw [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      simp only [hg]
      rw [fr_T c col (show (2 * i + 1 + 1 + 1) / 2 = i + 1 by omega),
        fr_T c col (show (2 * (t' + 1) - (2 * i + 1 + 1) + 1) / 2 = t' - i by omega)]
  have hs' : ∑ x ∈ Icc 1 (2 * t - 1), g x + g (2 * t)
      = ∑ i ∈ range t, g (2 * i + 1) + ∑ i ∈ range t, g (2 * i + 1 + 1) := by
    rw [hs]
  rw [hodd, hev] at hs'
  show ∑ x ∈ Icc 1 (2 * t - 1), g x = _
  linarith

/-- the c = 2-shaped expression of the doubled colouring -/
def EX (a N : ℕ) (col X : ℕ → Bool) : ℝ :=
  ∑ p ∈ S2 N, (1 - fr X p.2) * (1 - fr X (2 * p.1 - p.2))
    + ∑ t ∈ range N, fr col (a * (t + 1)) * (2 * Fs X (2 * t + 1) - (2 * t + 1))

/-- **the comparison**: the doubled expression is at most twice the count plus `2N` -/
theorem EX_le (a c N : ℕ) (col : ℕ → Bool) :
    EX a N col (colT c col) ≤ 2 * (cntO a c N col : ℝ) + 2 * N := by
  rw [cntO_decomp]
  set X := colT c col
  set Y := colY c col
  -- the blue part
  have hB : ∑ p ∈ S2 N, (1 - fr X p.2) * (1 - fr X (2 * p.1 - p.2))
      = ∑ t ∈ range N, (Bo c col (t + 2) + Bo c col (t + 1)) := by
    rw [sum_S2 N (fun t x => (1 - fr X x) * (1 - fr X (2 * t - x))), sum_Icc_range]
    apply Finset.sum_congr rfl
    intro t _
    rw [row_T c col (by omega)]
  have hshift : ∑ t ∈ range N, Bo c col (t + 2) ≤ ∑ t ∈ range N, Bo c col (t + 1) + N := by
    have h1 := Finset.sum_range_succ' (fun t => Bo c col (t + 1)) N
    have h2 := Finset.sum_range_succ (fun t => Bo c col (t + 1)) N
    have hB1 : Bo c col (0 + 1) = 0 := by simp [Bo]
    have hBN := Bo_le c col (N + 1)
    rw [Nat.add_sub_cancel] at hBN
    simp only [hB1, add_zero] at h1
    have e : ∀ t, t + 1 + 1 = t + 2 := fun _ => rfl
    simp only [e] at h1
    linarith
  -- the z part
  have hZ : ∀ t ∈ range N, fr col (a * (t + 1)) * (2 * Fs X (2 * t + 1) - (2 * t + 1))
      ≤ 2 * (fr col (a * (t + 1)) * (2 * Fs Y t - t)) + 1 := by
    intro t _
    have hsp := Fs_split X t
    rw [colO_T, colE_T] at hsp
    have hsucc : Fs Y (t + 1) = Fs Y t + fr Y (t + 1) := by
      unfold Fs; rw [Finset.sum_range_succ]
    have f0 := fr_nonneg col (a * (t + 1)); have f1 := fr_le_one col (a * (t + 1))
    have y0 := fr_nonneg Y (t + 1); have y1 := fr_le_one Y (t + 1)
    rw [hsp, hsucc]
    nlinarith
  have hZs := Finset.sum_le_sum hZ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hZs
  unfold EX
  rw [hB, Finset.sum_add_distrib]
  linarith

end AxayCO
