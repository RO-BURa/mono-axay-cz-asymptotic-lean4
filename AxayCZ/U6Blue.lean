/-
  AxayCZ.U6Blue — the six-threshold colouring and its blue pairs.
  `L = a c`; the integers `L i ≤ x < L (i + 1)` form block `i`.  Every `x` in a block `i ≥ D` is
  red; below `D` the colour depends on the kind of `x mod c` (`Sr`, `Pr`, `Mr`), on `a ∣ x` and on
  the block:
  * `S`: multiples red iff `i < kA0` or `i ≥ kT0`, non-multiples iff `i < kB`;
  * `P`: multiples red iff `i < kA1` or `i ≥ kT1`, non-multiples red;
  * `M`: multiples red iff `i ≥ kT0`, non-multiples blue.
  The blue pairs of block `i` and block `j` with `c ∣ x + y` number
        κ(i, j) = s νS(i) νS(j) + h (πm(i) νM(j) + νM(i) πm(j)),
  `s = #S`, `h = #P = #M`, `νS = (a−1)σn + σm`, `νM = (a−1)μn + μm`.
-/
import AxayCZ.U6Cnt
import Asym.DiscCount
import AxayCZ.U6Iden

open Finset Asym

noncomputable section

namespace AxayU6

/-- the six-threshold colouring (`true` = red) -/
def col6 (a c D kB kA0 kA1 kT1 kT0 : ℕ) (x : ℕ) : Bool :=
  if D ≤ x / (a * c) then true
  else if Sr c (x % c) then
    (if a ∣ x then decide (x / (a * c) < kA0 ∨ kT0 ≤ x / (a * c)) else decide (x / (a * c) < kB))
  else if Pr c (x % c) then
    (if a ∣ x then decide (x / (a * c) < kA1 ∨ kT1 ≤ x / (a * c)) else true)
  else (if a ∣ x then decide (kT0 ≤ x / (a * c)) else false)

variable {a c D kB kA0 kA1 kT1 kT0 : ℕ}

/-- the block weights -/
def σn (D kB i : ℕ) : ℝ := ind (kB ≤ i ∧ i < D)
def σm (D kA0 kT0 i : ℕ) : ℝ := ind (kA0 ≤ i ∧ i < kT0 ∧ i < D)
def πm (D kA1 kT1 i : ℕ) : ℝ := ind (kA1 ≤ i ∧ i < kT1 ∧ i < D)
def μn (D i : ℕ) : ℝ := ind (i < D)
def μm (D kT0 i : ℕ) : ℝ := ind (i < kT0 ∧ i < D)

lemma blk_div (ha : 1 ≤ a) (hc : 1 ≤ c) (i : ℕ) {u : ℕ} (hu : u < a * c) :
    (a * c * i + u) / (a * c) = i := by
  have hL : 0 < a * c := Nat.mul_pos (by omega) (by omega)
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hu, zero_add]

lemma blk_mod (i u : ℕ) : (a * c * i + u) % c = u % c := by
  rw [Nat.add_comm, show a * c * i = c * (a * i) by ring, Nat.add_mul_mod_self_left]

lemma blk_dvd (i u : ℕ) : a ∣ a * c * i + u ↔ a ∣ u := by
  rw [show a * c * i = a * (c * i) by ring]
  exact (Nat.dvd_add_right (dvd_mul_right _ _))

lemma kinds_cases (hc : 1 ≤ c) (u : ℕ) :
    (Sr c (u % c) ∧ ¬ Pr c (u % c) ∧ ¬ Mr c (u % c)) ∨
    (¬ Sr c (u % c) ∧ Pr c (u % c) ∧ ¬ Mr c (u % c)) ∨
    (¬ Sr c (u % c) ∧ ¬ Pr c (u % c) ∧ Mr c (u % c)) := by
  have := Nat.mod_lt u (show 0 < c by omega)
  unfold Sr Pr Mr; omega

/-- **the blue indicator of block `i`** -/
lemma blue_exp (ha : 1 ≤ a) (hc : 1 ≤ c) (i : ℕ) {u : ℕ} (hu : u < a * c) :
    1 - fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * c * i + u)
      = ind (Sr c (u % c)) * (ind (¬ a ∣ u) * σn D kB i + ind (a ∣ u) * σm D kA0 kT0 i)
        + ind (Pr c (u % c)) * ind (a ∣ u) * πm D kA1 kT1 i
        + ind (Mr c (u % c)) * (ind (¬ a ∣ u) * μn D i + ind (a ∣ u) * μm D kT0 i) := by
  unfold fr col6
  rw [blk_div ha hc i hu, blk_mod]
  simp only [blk_dvd i u]
  unfold σn σm πm μn μm
  rcases kinds_cases hc u with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · simp only [ind, h1, h2, h3, if_true, if_false]
    by_cases hD : D ≤ i
    · simp [hD, show ¬ i < D by omega]
    · by_cases hd : a ∣ u
      · by_cases hx : i < kA0 ∨ kT0 ≤ i
        · simp [hD, hd, hx, show ¬ (kA0 ≤ i ∧ i < kT0 ∧ i < D) by omega]
        · simp [hD, hd, hx, show (kA0 ≤ i ∧ i < kT0 ∧ i < D) by omega]
      · by_cases hx : i < kB
        · simp [hD, hd, hx, show ¬ (kB ≤ i ∧ i < D) by omega]
        · simp [hD, hd, hx, show (kB ≤ i ∧ i < D) by omega]
  · simp only [ind, h1, h2, h3, if_true, if_false]
    by_cases hD : D ≤ i
    · simp [hD, show ¬ i < D by omega]
    · by_cases hd : a ∣ u
      · by_cases hx : i < kA1 ∨ kT1 ≤ i
        · simp [hD, hd, hx, show ¬ (kA1 ≤ i ∧ i < kT1 ∧ i < D) by omega]
        · simp [hD, hd, hx, show (kA1 ≤ i ∧ i < kT1 ∧ i < D) by omega]
      · simp [hD, hd]
  · simp only [ind, h1, h2, h3, if_true, if_false]
    by_cases hD : D ≤ i
    · simp [hD, show ¬ i < D by omega]
    · by_cases hd : a ∣ u
      · by_cases hx : kT0 ≤ i
        · simp [hD, hd, hx, show ¬ (i < kT0 ∧ i < D) by omega]
        · simp [hD, hd, hx, show (i < kT0 ∧ i < D) by omega]
      · simp [hD, hd, show i < D by omega]

/-- the blue indicator of position `u` in block `i` -/
def Bx (a c D kB kA0 kA1 kT1 kT0 i u : ℕ) : ℝ :=
  ind (Sr c (u % c)) * (ind (¬ a ∣ u) * σn D kB i + ind (a ∣ u) * σm D kA0 kT0 i)
    + ind (Pr c (u % c)) * ind (a ∣ u) * πm D kA1 kT1 i
    + ind (Mr c (u % c)) * (ind (¬ a ∣ u) * μn D i + ind (a ∣ u) * μm D kT0 i)

def νS (a D kB kA0 kT0 i : ℕ) : ℝ := ((a:ℝ) - 1) * σn D kB i + σm D kA0 kT0 i
def νM (a D kT0 i : ℕ) : ℝ := ((a:ℝ) - 1) * μn D i + μm D kT0 i

lemma inner_key (hc : 1 ≤ c) (u w j : ℕ) :
    ind (cnd c u w) * Bx a c D kB kA0 kA1 kT1 kT0 j w
      = (ind (Sr c (u % c)) * σn D kB j) * ind (¬ a ∣ w ∧ cnd c u w)
        + (ind (Sr c (u % c)) * σm D kA0 kT0 j) * ind (a ∣ w ∧ cnd c u w)
        + (ind (Mr c (u % c)) * πm D kA1 kT1 j) * ind (a ∣ w ∧ cnd c u w)
        + (ind (Pr c (u % c)) * μn D j) * ind (¬ a ∣ w ∧ cnd c u w)
        + (ind (Pr c (u % c)) * μm D kT0 j) * ind (a ∣ w ∧ cnd c u w) := by
  by_cases h : cnd c u w
  · unfold Bx
    rw [ind_and, ind_and, ind_true h]
    simp only [ind_not]
    rw [ind_congr (pair_S hc h), ind_congr (pair_P hc h), ind_congr (pair_M hc h)]
    ring
  · rw [ind_false h, ind_false (show ¬(¬ a ∣ w ∧ cnd c u w) from fun hh => h hh.2),
      ind_false (show ¬(a ∣ w ∧ cnd c u w) from fun hh => h hh.2)]
    ring

lemma inner_sum (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (u j : ℕ) :
    ∑ w ∈ range (a * c), ind (cnd c u w) * Bx a c D kB kA0 kA1 kT1 kT0 j w
      = ind (Sr c (u % c)) * νS a D kB kA0 kT0 j + ind (Pr c (u % c)) * νM a D kT0 j
        + ind (Mr c (u % c)) * πm D kA1 kT1 j := by
  rw [Finset.sum_congr rfl (fun w _ => inner_key (a := a) (D := D) (kB := kB) (kA0 := kA0)
    (kA1 := kA1) (kT1 := kT1) (kT0 := kT0) hc u w j)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [partner_non hac ha hc, partner_mul hac ha hc]
  unfold νS νM; ring

lemma outer_key (hc : 1 ≤ c) (u i : ℕ) (X Y Z : ℝ) :
    Bx a c D kB kA0 kA1 kT1 kT0 i u
        * (ind (Sr c (u % c)) * X + ind (Pr c (u % c)) * Y + ind (Mr c (u % c)) * Z)
      = (X * σn D kB i) * ind (¬ a ∣ u ∧ Sr c (u % c))
        + (X * σm D kA0 kT0 i) * ind (a ∣ u ∧ Sr c (u % c))
        + (Y * πm D kA1 kT1 i) * ind (a ∣ u ∧ Pr c (u % c))
        + (Z * μn D i) * ind (¬ a ∣ u ∧ Mr c (u % c))
        + (Z * μm D kT0 i) * ind (a ∣ u ∧ Mr c (u % c)) := by
  unfold Bx
  simp only [ind_and, ind_not]
  rcases kinds_cases hc u with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [ind_true h1, ind_false h2, ind_false h3]; ring
  · rw [ind_false h1, ind_true h2, ind_false h3]; ring
  · rw [ind_false h1, ind_false h2, ind_true h3]; ring

/-- **the blue pairs of two blocks** -/
lemma kappa (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (i j : ℕ) :
    ∑ u ∈ range (a * c), ∑ w ∈ range (a * c),
        ind (cnd c u w) * (Bx a c D kB kA0 kA1 kT1 kT0 i u * Bx a c D kB kA0 kA1 kT1 kT0 j w)
      = (∑ r ∈ range c, ind (Sr c r)) * νS a D kB kA0 kT0 i * νS a D kB kA0 kT0 j
        + (∑ r ∈ range c, ind (Pr c r)) * πm D kA1 kT1 i * νM a D kT0 j
        + (∑ r ∈ range c, ind (Mr c r)) * νM a D kT0 i * πm D kA1 kT1 j := by
  have e : ∀ u, ∑ w ∈ range (a * c),
      ind (cnd c u w) * (Bx a c D kB kA0 kA1 kT1 kT0 i u * Bx a c D kB kA0 kA1 kT1 kT0 j w)
      = Bx a c D kB kA0 kA1 kT1 kT0 i u * (ind (Sr c (u % c)) * νS a D kB kA0 kT0 j
        + ind (Pr c (u % c)) * νM a D kT0 j + ind (Mr c (u % c)) * πm D kA1 kT1 j) := by
    intro u
    rw [← inner_sum hac ha hc u j, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _; ring
  rw [Finset.sum_congr rfl (fun u _ => e u)]
  rw [Finset.sum_congr rfl (fun u _ => outer_key (a := a) (D := D) (kB := kB) (kA0 := kA0)
    (kA1 := kA1) (kT1 := kT1) (kT0 := kT0) hc u i _ _ _)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cnt_non hac ha hc, cnt_mul hac ha hc, cnt_mul hac ha hc, cnt_non hac ha hc,
    cnt_mul hac ha hc]
  unfold νS νM; ring

lemma split_range (L N : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ range (L * N), g x = ∑ i ∈ range N, ∑ u ∈ range L, g (L * i + u) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma Bx_nonneg (ha : 1 ≤ a) (hc : 1 ≤ c) (i : ℕ) {u : ℕ} (hu : u < a * c) :
    0 ≤ Bx a c D kB kA0 kA1 kT1 kT0 i u := by
  unfold Bx; rw [← blue_exp ha hc i hu]
  linarith [fr_le_one (col6 a c D kB kA0 kA1 kT1 kT0) (a * c * i + u)]

/-- the block weight of the blue pairs -/
def κ (a c D kB kA0 kA1 kT1 kT0 i j : ℕ) : ℝ :=
  (∑ r ∈ range c, ind (Sr c r)) * νS a D kB kA0 kT0 i * νS a D kB kA0 kT0 j
    + (∑ r ∈ range c, ind (Pr c r)) * πm D kA1 kT1 i * νM a D kT0 j
    + (∑ r ∈ range c, ind (Mr c r)) * νM a D kT0 i * πm D kA1 kT1 j

/-- **the blue pairs are at most the block sum over the triangle `i + j ≤ D`** -/
theorem blue_le (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ∑ t ∈ Icc 1 (a * D), ∑ x ∈ Icc 1 (c * t - 1),
        (1 - fr (col6 a c D kB kA0 kA1 kT1 kT0) x)
          * (1 - fr (col6 a c D kB kA0 kA1 kT1 kT0) (c * t - x))
      ≤ ∑ i ∈ range (D + 1), ∑ j ∈ range (D + 1),
          ind (i + j ≤ D) * κ a c D kB kA0 kA1 kT1 kT0 i j := by
  set col := col6 a c D kB kA0 kA1 kT1 kT0 with hcol
  set bl : ℕ → ℝ := fun x => 1 - fr col x with hbl
  have hbl0 : ∀ x, 0 ≤ bl x := fun x => by simp only [hbl]; linarith [fr_le_one col x]
  have hL : 0 < a * c := Nat.mul_pos (by omega) (by omega)
  set N := a * c * D with hN
  set M := a * c * (D + 1) with hM
  have hNM : N + 1 ≤ M := by simp only [hN, hM, Nat.mul_succ]; omega
  rw [AxayU6.sum_swap hc (a * D) (fun x y => bl x * bl y)]
  rw [show c * (a * D) = N by simp only [hN]; ring]
  -- step 1: to the square [0, M)²
  have step1 : ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 (N - x), (if c ∣ x + y then bl x * bl y else 0)
      ≤ ∑ x ∈ range M, ∑ y ∈ range M, ind (x + y ≤ N) * (ind (cnd c x y) * (bl x * bl y)) := by
    have hin : ∀ x ∈ Icc 1 N, ∑ y ∈ Icc 1 (N - x), (if c ∣ x + y then bl x * bl y else 0)
        ≤ ∑ y ∈ range M, ind (x + y ≤ N) * (ind (cnd c x y) * (bl x * bl y)) := by
      intro x hx
      simp only [mem_Icc] at hx
      have e : ∑ y ∈ Icc 1 (N - x), (if c ∣ x + y then bl x * bl y else 0)
          = ∑ y ∈ Icc 1 (N - x), ind (x + y ≤ N) * (ind (cnd c x y) * (bl x * bl y)) := by
        apply Finset.sum_congr rfl; intro y hy
        simp only [mem_Icc] at hy
        rw [ind_true (show x + y ≤ N by omega), one_mul]
        unfold ind
        by_cases hd : c ∣ x + y
        · rw [if_pos hd, if_pos ((dvd_iff_cnd hc x y).mp hd), one_mul]
        · rw [if_neg hd, if_neg (fun h => hd ((dvd_iff_cnd hc x y).mpr h)), zero_mul]
      rw [e]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy; simp only [mem_Icc] at hy; simp only [mem_range]; omega
      · intro y _ _
        exact mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (mul_nonneg (hbl0 x) (hbl0 y)))
    calc _ ≤ ∑ x ∈ Icc 1 N, ∑ y ∈ range M, ind (x + y ≤ N) * (ind (cnd c x y) * (bl x * bl y)) :=
          Finset.sum_le_sum hin
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; simp only [mem_Icc] at hx; simp only [mem_range]; omega
          · intro x _ _
            apply Finset.sum_nonneg; intro y _
            exact mul_nonneg (ind_nonneg _)
              (mul_nonneg (ind_nonneg _) (mul_nonneg (hbl0 x) (hbl0 y)))
  refine le_trans step1 ?_
  -- step 2: blocks
  rw [hM, split_range]
  simp_rw [split_range (a * c) (D + 1)]
  have step2 : ∀ i ∈ range (D + 1), ∀ u ∈ range (a * c),
      ∑ j ∈ range (D + 1), ∑ w ∈ range (a * c),
        ind (a * c * i + u + (a * c * j + w) ≤ N)
          * (ind (cnd c (a * c * i + u) (a * c * j + w))
            * (bl (a * c * i + u) * bl (a * c * j + w)))
      ≤ ∑ j ∈ range (D + 1), ind (i + j ≤ D) * ∑ w ∈ range (a * c),
          ind (cnd c u w) * (Bx a c D kB kA0 kA1 kT1 kT0 i u * Bx a c D kB kA0 kA1 kT1 kT0 j w) := by
    intro i _ u hu
    simp only [mem_range] at hu
    apply Finset.sum_le_sum; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w hw
    simp only [mem_range] at hw
    have e1 : bl (a * c * i + u) = Bx a c D kB kA0 kA1 kT1 kT0 i u := by
      simp only [hbl, hcol]; rw [blue_exp ha hc i hu]; rfl
    have e2 : bl (a * c * j + w) = Bx a c D kB kA0 kA1 kT1 kT0 j w := by
      simp only [hbl, hcol]; rw [blue_exp ha hc j hw]; rfl
    have e3 : ind (cnd c (a * c * i + u) (a * c * j + w)) = ind (cnd c u w) := by
      apply ind_congr; unfold cnd; rw [blk_mod, blk_mod]
    rw [e1, e2, e3]
    have hB : 0 ≤ ind (cnd c u w) * (Bx a c D kB kA0 kA1 kT1 kT0 i u
        * Bx a c D kB kA0 kA1 kT1 kT0 j w) :=
      mul_nonneg (ind_nonneg _) (mul_nonneg (Bx_nonneg ha hc i hu) (Bx_nonneg ha hc j hw))
    have hi : ind (a * c * i + u + (a * c * j + w) ≤ N) ≤ ind (i + j ≤ D) := by
      unfold ind
      by_cases h1 : a * c * i + u + (a * c * j + w) ≤ N
      · rw [if_pos h1, if_pos]
        have : a * c * (i + j) ≤ a * c * D := by
          simp only [hN] at h1; rw [Nat.mul_add]; omega
        exact Nat.le_of_mul_le_mul_left this hL
      · rw [if_neg h1]; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right hi hB
  calc _ ≤ ∑ i ∈ range (D + 1), ∑ u ∈ range (a * c), ∑ j ∈ range (D + 1),
          ind (i + j ≤ D) * ∑ w ∈ range (a * c),
            ind (cnd c u w) * (Bx a c D kB kA0 kA1 kT1 kT0 i u
              * Bx a c D kB kA0 kA1 kT1 kT0 j w) := by
        apply Finset.sum_le_sum; intro i hi
        apply Finset.sum_le_sum; intro u hu
        exact step2 i hi u hu
    _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum, kappa hac ha hc i j]; rfl

end AxayU6
