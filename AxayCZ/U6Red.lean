/-
  AxayCZ.U6Red — the red-`z` term of the six-threshold colouring.
  For `z = a t`: the block of `a t` is `⌊t/c⌋`, so the colour of `a t` is
     [t ≥ c kT0] + [t < c kA0] χS(t) + [t < c kA1] χP(t) + [c kT1 ≤ t < c kT0] χP(t),
  `χS(t) = [a t mod c ∈ S]`, `χP(t) = [a t mod c ∈ P]` (period `c`).  The red count below `c t`
  is `c t` minus the blue count, and the blue count of the first `⌊t/a⌋` blocks is affine in
  `⌊t/a⌋` on each of four ranges.
-/
import AxayCZ.U6Tri
import AxayCZ.U6Per

open Finset Asym

noncomputable section

namespace AxayU6

variable {a c D kB kA0 kA1 kT1 kT0 : ℕ}

def χS (a c t : ℕ) : ℝ := ind (Sr c ((a * t) % c))
def χP (a c t : ℕ) : ℝ := ind (Pr c ((a * t) % c))

/-- **the colour of `z = a t`** -/
lemma fz_exp (ha : 1 ≤ a) (hc : 1 ≤ c) (hA0 : kA0 ≤ kT0) (hA1 : kA1 ≤ kT1) (hT : kT1 ≤ kT0)
    (hT0 : kT0 ≤ D) (t : ℕ) :
    fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * t)
      = ind (c * kT0 ≤ t) + ind (0 ≤ t ∧ t < c * kA0) * χS a c t
        + ind (0 ≤ t ∧ t < c * kA1) * χP a c t + ind (c * kT1 ≤ t ∧ t < c * kT0) * χP a c t := by
  have hc0 : 0 < c := by omega
  have hdiv : a * t / (a * c) = t / c := Nat.mul_div_mul_left t c (by omega)
  have i1 : ∀ k, t / c < k ↔ t < c * k := fun k => by
    rw [Nat.div_lt_iff_lt_mul hc0, Nat.mul_comm]
  have i2 : ∀ k, k ≤ t / c ↔ c * k ≤ t := fun k => by
    rw [Nat.le_div_iff_mul_le hc0, Nat.mul_comm]
  have m1 : c * kT1 ≤ c * kT0 := Nat.mul_le_mul_left c hT
  have m2 : c * kA0 ≤ c * kT0 := Nat.mul_le_mul_left c hA0
  have m3 : c * kA1 ≤ c * kT1 := Nat.mul_le_mul_left c hA1
  have m4 : c * kT0 ≤ c * D := Nat.mul_le_mul_left c hT0
  unfold fr col6 χS χP
  rw [hdiv]
  simp only [dvd_mul_right a t, if_true, i1, i2]
  generalize c * kT0 = CT0 at *
  generalize c * kT1 = CT1 at *
  generalize c * kA0 = CA0 at *
  generalize c * kA1 = CA1 at *
  generalize c * D = CD at *
  rcases kinds_cases hc (a * t) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · simp only [h1, h2, if_true, if_false, ind_true h1, ind_false h2]
    unfold ind
    split_ifs <;> simp only [decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, true_and, and_true] at * <;> first | (exfalso; omega) | (norm_num; done) | (simp_all; done) | contradiction
  · simp only [h1, h2, if_true, if_false, ind_false h1, ind_true h2]
    unfold ind
    split_ifs <;> simp only [decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, true_and, and_true] at * <;> first | (exfalso; omega) | (norm_num; done) | (simp_all; done) | contradiction
  · simp only [h1, h2, if_false, ind_false h1, ind_false h2]
    unfold ind
    split_ifs <;> simp only [decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, true_and, and_true] at * <;> first | (exfalso; omega) | (norm_num; done) | (simp_all; done) | contradiction

/-- the blue mass of one block -/
lemma blue_block (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (i : ℕ) :
    ∑ u ∈ range (a * c), (1 - fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * c * i + u))
      = (∑ r ∈ range c, ind (Sr c r)) * νS a D kB kA0 kT0 i
        + (∑ r ∈ range c, ind (Pr c r)) * πm D kA1 kT1 i
        + (∑ r ∈ range c, ind (Mr c r)) * νM a D kT0 i := by
  have e : ∀ u ∈ range (a * c), 1 - fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * c * i + u)
      = Bx a c D kB kA0 kA1 kT1 kT0 i u
        * (ind (Sr c (u % c)) * 1 + ind (Pr c (u % c)) * 1 + ind (Mr c (u % c)) * 1) := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hk := kinds_one (c := c) (r := u % c) (Nat.mod_lt _ (by omega))
    rw [blue_exp ha hc i hu]
    unfold Bx
    rw [show ind (Sr c (u % c)) * 1 + ind (Pr c (u % c)) * 1 + ind (Mr c (u % c)) * 1 = 1 by
      linarith]
    ring
  rw [Finset.sum_congr rfl e]
  rw [Finset.sum_congr rfl (fun u _ => outer_key (a := a) (D := D) (kB := kB) (kA0 := kA0)
    (kA1 := kA1) (kT1 := kT1) (kT0 := kT0) hc u i _ _ _)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cnt_non hac ha hc, cnt_mul hac ha hc, cnt_mul hac ha hc, cnt_non hac ha hc,
    cnt_mul hac ha hc]
  unfold νS νM; ring

/-- the blue mass below `a c k` -/
lemma blue_blocks (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (k : ℕ) :
    ∑ x ∈ range (a * c * k), (1 - fr (col6 a c D kB kA0 kA1 kT1 kT0) x)
      = ∑ i ∈ range k, ((∑ r ∈ range c, ind (Sr c r)) * νS a D kB kA0 kT0 i
        + (∑ r ∈ range c, ind (Pr c r)) * πm D kA1 kT1 i
        + (∑ r ∈ range c, ind (Mr c r)) * νM a D kT0 i) := by
  rw [split_range]
  exact Finset.sum_congr rfl (fun i _ => blue_block hac ha hc i)

/-- counting an interval of block indices -/
lemma cnt_ico (p q k : ℕ) :
    ∑ i ∈ range k, ind (p ≤ i ∧ i < q) = ((min k q - p : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold ind
    by_cases h : p ≤ k ∧ k < q
    · rw [if_pos h]
      have : min (k + 1) q - p = (min k q - p) + 1 := by omega
      rw [this]; push_cast; ring
    · rw [if_neg h]
      have : min (k + 1) q - p = min k q - p := by omega
      rw [this]; ring

lemma cnt_lb (p q k : ℕ) : (min k q : ℝ) - p ≤ ∑ i ∈ range k, ind (p ≤ i ∧ i < q) := by
  rw [cnt_ico]
  have : ((min k q : ℕ) : ℝ) - p ≤ ((min k q - p : ℕ) : ℝ) := by
    rcases le_or_gt p (min k q) with h | h
    · rw [Nat.cast_sub h]
    · have : ((min k q : ℕ) : ℝ) < p := by exact_mod_cast h
      have : (0:ℝ) ≤ ((min k q - p : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  simpa using this

lemma cnt_nn (p q k : ℕ) : 0 ≤ ∑ i ∈ range k, ind (p ≤ i ∧ i < q) :=
  Finset.sum_nonneg (fun _ _ => ind_nonneg _)


/-- the blue block mass of the first `k` blocks -/
def Bs (a c D kB kA0 kA1 kT1 kT0 k : ℕ) : ℝ :=
  ∑ i ∈ range k, ((∑ r ∈ range c, ind (Sr c r)) * νS a D kB kA0 kT0 i
    + (∑ r ∈ range c, ind (Pr c r)) * πm D kA1 kT1 i
    + (∑ r ∈ range c, ind (Mr c r)) * νM a D kT0 i)

lemma Bs_eq (hk : k ≤ D) (hT1 : kT1 ≤ D) (hT0 : kT0 ≤ D) :
    Bs a c D kB kA0 kA1 kT1 kT0 k
      = (∑ r ∈ range c, ind (Sr c r)) * (((a:ℝ) - 1) * ((min k D - kB : ℕ) : ℝ)
            + ((min k kT0 - kA0 : ℕ) : ℝ))
        + (∑ r ∈ range c, ind (Pr c r)) * ((min k kT1 - kA1 : ℕ) : ℝ)
        + (∑ r ∈ range c, ind (Mr c r)) * (((a:ℝ) - 1) * ((min k D - 0 : ℕ) : ℝ)
            + ((min k kT0 - 0 : ℕ) : ℝ)) := by
  unfold Bs νS νM
  have e1 : ∀ i ∈ range k, σm D kA0 kT0 i = ind (kA0 ≤ i ∧ i < kT0) := by
    intro i _; unfold σm; apply ind_congr; omega
  have e2 : ∀ i ∈ range k, πm D kA1 kT1 i = ind (kA1 ≤ i ∧ i < kT1) := by
    intro i _; unfold πm; apply ind_congr; omega
  have e3 : ∀ i ∈ range k, μn D i = ind (0 ≤ i ∧ i < D) := by
    intro i _; unfold μn; apply ind_congr; omega
  have e4 : ∀ i ∈ range k, μm D kT0 i = ind (0 ≤ i ∧ i < kT0) := by
    intro i _; unfold μm; apply ind_congr; omega
  have e5 : ∀ i ∈ range k, σn D kB i = ind (kB ≤ i ∧ i < D) := by
    intro i _; rfl
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    Finset.sum_congr rfl e4, Finset.sum_congr rfl e5]
  simp only [cnt_ico]

lemma natsub_ge (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_or_gt y x with h | h
  · rw [Nat.cast_sub h]
  · have : (x : ℝ) < y := by exact_mod_cast h
    have : (0:ℝ) ≤ ((x - y : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

lemma sS_nn (c : ℕ) : 0 ≤ ∑ r ∈ range c, ind (Sr c r) := Finset.sum_nonneg (fun _ _ => ind_nonneg _)
lemma sP_nn (c : ℕ) : 0 ≤ ∑ r ∈ range c, ind (Pr c r) := Finset.sum_nonneg (fun _ _ => ind_nonneg _)
lemma sM_nn (c : ℕ) : 0 ≤ ∑ r ∈ range c, ind (Mr c r) := Finset.sum_nonneg (fun _ _ => ind_nonneg _)

/-- regime 1: `k ≤ kT0` -/
lemma Bs_R1 (ha : 1 ≤ a) (hk : k ≤ kT0) (hT1 : kT1 ≤ D) (hT0 : kT0 ≤ D) :
    (∑ r ∈ range c, ind (Mr c r)) * a * k ≤ Bs a c D kB kA0 kA1 kT1 kT0 k := by
  rw [Bs_eq (hk.trans hT0) hT1 hT0]
  have h1 : min k D - 0 = k := by omega
  have h2 : min k kT0 - 0 = k := by omega
  rw [h1, h2]
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0:ℝ) ≤ (a:ℝ) - 1 := by linarith
  have := sS_nn c; have := sP_nn c
  have : 0 ≤ (∑ r ∈ range c, ind (Sr c r)) * (((a:ℝ) - 1) * ((min k D - kB : ℕ) : ℝ)
            + ((min k kT0 - kA0 : ℕ) : ℝ)) := by positivity
  have : 0 ≤ (∑ r ∈ range c, ind (Pr c r)) * ((min k kT1 - kA1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- regime 3: `k ≤ kT1` -/
lemma Bs_R3 (ha : 1 ≤ a) (hk : k ≤ kT1) (hT : kT1 ≤ kT0) (hT1 : kT1 ≤ D) (hT0 : kT0 ≤ D) :
    (∑ r ∈ range c, ind (Sr c r)) * (((a:ℝ) - 1) * ((k:ℝ) - kB) + ((k:ℝ) - kA0))
      + (∑ r ∈ range c, ind (Pr c r)) * ((k:ℝ) - kA1)
      + (∑ r ∈ range c, ind (Mr c r)) * a * k ≤ Bs a c D kB kA0 kA1 kT1 kT0 k := by
  rw [Bs_eq (by omega) hT1 hT0]
  have h1 : min k D = k := by omega
  have h2 : min k kT0 = k := by omega
  have h3 : min k kT1 = k := by omega
  rw [h1, h2, h3, Nat.sub_zero]
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0:ℝ) ≤ (a:ℝ) - 1 := by linarith
  have s1 := sS_nn c; have s2 := sP_nn c
  have g1 := natsub_ge k kB; have g2 := natsub_ge k kA0; have g3 := natsub_ge k kA1
  have q1 : ((a:ℝ) - 1) * ((k:ℝ) - kB) ≤ ((a:ℝ) - 1) * ((k - kB : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left g1 ha'
  have q2 := mul_le_mul_of_nonneg_left (add_le_add q1 g2) s1
  have q3 := mul_le_mul_of_nonneg_left g3 s2
  nlinarith

/-- regime 4b: `kT1 ≤ k ≤ kT0` -/
lemma Bs_R4b (ha : 1 ≤ a) (hk1 : kT1 ≤ k) (hk : k ≤ kT0) (hT1 : kT1 ≤ D) (hT0 : kT0 ≤ D) :
    (∑ r ∈ range c, ind (Sr c r)) * (((a:ℝ) - 1) * ((k:ℝ) - kB) + ((k:ℝ) - kA0))
      + (∑ r ∈ range c, ind (Pr c r)) * ((kT1:ℝ) - kA1)
      + (∑ r ∈ range c, ind (Mr c r)) * a * k ≤ Bs a c D kB kA0 kA1 kT1 kT0 k := by
  rw [Bs_eq (by omega) hT1 hT0]
  have h1 : min k D = k := by omega
  have h2 : min k kT0 = k := by omega
  have h3 : min k kT1 = kT1 := by omega
  rw [h1, h2, h3, Nat.sub_zero]
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0:ℝ) ≤ (a:ℝ) - 1 := by linarith
  have s1 := sS_nn c; have s2 := sP_nn c
  have g1 := natsub_ge k kB; have g2 := natsub_ge k kA0; have g3 := natsub_ge kT1 kA1
  have q1 : ((a:ℝ) - 1) * ((k:ℝ) - kB) ≤ ((a:ℝ) - 1) * ((k - kB : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left g1 ha'
  have q2 := mul_le_mul_of_nonneg_left (add_le_add q1 g2) s1
  have q3 := mul_le_mul_of_nonneg_left g3 s2
  nlinarith

/-- regime 4c: `kT0 ≤ k ≤ D` -/
lemma Bs_R4c (ha : 1 ≤ a) (hk1 : kT0 ≤ k) (hk : k ≤ D) (hT : kT1 ≤ kT0) (hT1 : kT1 ≤ D)
    (hT0 : kT0 ≤ D) :
    (∑ r ∈ range c, ind (Sr c r)) * (((a:ℝ) - 1) * ((k:ℝ) - kB) + ((kT0:ℝ) - kA0))
      + (∑ r ∈ range c, ind (Pr c r)) * ((kT1:ℝ) - kA1)
      + (∑ r ∈ range c, ind (Mr c r)) * (((a:ℝ) - 1) * k + kT0)
      ≤ Bs a c D kB kA0 kA1 kT1 kT0 k := by
  rw [Bs_eq hk hT1 hT0]
  have h1 : min k D = k := by omega
  have h2 : min k kT0 = kT0 := by omega
  have h3 : min k kT1 = kT1 := by omega
  rw [h1, h2, h3, Nat.sub_zero, Nat.sub_zero]
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0:ℝ) ≤ (a:ℝ) - 1 := by linarith
  have s1 := sS_nn c; have s2 := sP_nn c
  have g1 := natsub_ge k kB; have g2 := natsub_ge kT0 kA0; have g3 := natsub_ge kT1 kA1
  have q1 : ((a:ℝ) - 1) * ((k:ℝ) - kB) ≤ ((a:ℝ) - 1) * ((k - kB : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left g1 ha'
  have q2 := mul_le_mul_of_nonneg_left (add_le_add q1 g2) s1
  have q3 := mul_le_mul_of_nonneg_left g3 s2
  nlinarith


/-- the red-minus-blue balance below `c t` -/
def Gz (col : ℕ → Bool) (c t : ℕ) : ℝ :=
  2 * ∑ x ∈ Icc 1 (c * t - 1), fr col x - ((c * t - 1 : ℕ) : ℝ)

lemma Gz_le (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (t : ℕ) :
    Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t
      ≤ (c:ℝ) * t + 2 - 2 * Bs a c D kB kA0 kA1 kT1 kT0 (t / a) := by
  set col := col6 a c D kB kA0 kA1 kT1 kT0
  set bl : ℕ → ℝ := fun x => 1 - fr col x with hbl
  have hbl0 : ∀ x, 0 ≤ bl x := fun x => by simp only [hbl]; linarith [fr_le_one col x]
  have hbl1 : ∀ x, bl x ≤ 1 := fun x => by simp only [hbl]; linarith [fr_nonneg col x]
  -- the red sum over `Icc` is the length minus the blue sum
  have e1 : ∑ x ∈ Icc 1 (c * t - 1), fr col x
      = ((c * t - 1 : ℕ) : ℝ) - ∑ x ∈ Icc 1 (c * t - 1), bl x := by
    simp only [hbl, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      mul_one]
    simp
  -- the blue sum over `range (c t)` exceeds the one over `Icc` by at most `bl 0`
  have e2 : ∑ x ∈ range (c * t), bl x ≤ 1 + ∑ x ∈ Icc 1 (c * t - 1), bl x := by
    rcases Nat.eq_zero_or_pos (c * t) with h0 | h0
    · rw [h0]; simp only [Finset.range_zero, Finset.sum_empty]
      have : 0 ≤ ∑ x ∈ Icc 1 (0 - 1), bl x := Finset.sum_nonneg (fun x _ => hbl0 x)
      linarith
    · obtain ⟨m, hm⟩ : ∃ m, c * t = m + 1 := ⟨c * t - 1, by omega⟩
      rw [hm, Finset.sum_range_succ', show m + 1 - 1 = m by omega, sum_Icc_range]
      linarith [hbl1 0]
  -- the first `t / a` blocks sit inside `[0, c t)`
  have e3 : Bs a c D kB kA0 kA1 kT1 kT0 (t / a) ≤ ∑ x ∈ range (c * t), bl x := by
    unfold Bs
    rw [← blue_blocks hac ha hc (t / a)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_subset_range.mpr
      have : a * (t / a) ≤ t := Nat.mul_div_le t a
      calc a * c * (t / a) = c * (a * (t / a)) := by ring
        _ ≤ c * t := Nat.mul_le_mul_left c this
    · intro x _ _; exact hbl0 x
  have e4 : ((c * t - 1 : ℕ) : ℝ) ≤ (c:ℝ) * t := by
    have : c * t - 1 ≤ c * t := Nat.sub_le _ _
    exact_mod_cast this
  unfold Gz
  rw [e1]
  linarith

/-- an affine lower bound on the blue blocks gives an affine upper bound on the balance -/
lemma Gz_aff (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (t : ℕ) {α β : ℝ}
    (hα : 0 ≤ α) (hB : α * ((t / a : ℕ) : ℝ) - β ≤ Bs a c D kB kA0 kA1 kT1 kT0 (t / a)) :
    Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t
      ≤ ((c:ℝ) - 2 * α / a) * t + 2 * β + (2 + 2 * α) := by
  have h1 := Gz_le (D := D) (kB := kB) (kA0 := kA0) (kA1 := kA1) (kT1 := kT1) (kT0 := kT0)
    hac ha hc t
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  -- `a ⌊t/a⌋ ≥ t - a`
  have hk : (t:ℝ) - a ≤ a * ((t / a : ℕ) : ℝ) := by
    have : t < a * (t / a) + a := by
      have := Nat.lt_div_mul_add (a := t) (show 0 < a by omega)
      linarith [Nat.mul_comm (t / a) a]
    have : (t:ℝ) < a * ((t / a : ℕ) : ℝ) + a := by exact_mod_cast this
    linarith
  have hk' : (t:ℝ) / a - 1 ≤ ((t / a : ℕ) : ℝ) := by
    rw [div_sub_one (ne_of_gt ha0), div_le_iff₀ ha0]; linarith
  have : α * ((t:ℝ) / a - 1) ≤ α * ((t / a : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hk' hα
  have e : ((c:ℝ) - 2 * α / a) * t = (c:ℝ) * t - 2 * (α * ((t:ℝ) / a)) := by ring
  rw [e]
  nlinarith

/-- `Iq p q λ μ = ∫_p^q (λ t + μ) dt` -/
def Iq (p q : ℕ) (l m : ℝ) : ℝ := l * (((q:ℝ)) ^ 2 - (p:ℝ) ^ 2) / 2 + m * ((q:ℝ) - p)

lemma ind_mul_eq (P : Prop) [Decidable P] (x : ℝ) : ind P * x = if P then x else 0 := by
  unfold ind; split_ifs <;> simp

/-- a window of a sum over `range (N + 1)` -/
lemma win_sum (F : ℕ → ℝ) {p q N : ℕ} (hpq : p ≤ q) (hq : q ≤ N + 1) :
    ∑ t ∈ range (N + 1), ind (p ≤ t ∧ t < q) * F t = rs F p (q - p) := by
  simp only [ind_mul_eq]
  rw [← Finset.sum_filter]
  have : (range (N + 1)).filter (fun t => p ≤ t ∧ t < q) = Ico p q := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  rfl


lemma rs_aff_Iq (l m E : ℝ) {p q : ℕ} (hpq : p ≤ q) :
    rs (fun x => l * x + (m + E)) p (q - p) = Iq p q l m + (E - l / 2) * ((q:ℝ) - p) := by
  rw [rs_affine]
  unfold Iq
  rw [Nat.cast_sub hpq]
  ring


lemma err_bound (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ((4 * c * a + c / 2) * (a * D + 1) + c * (a * D + 1) * c
      + 2 * c * (c * (a * D + 1) + 2 * c * a * D + 4 * c * a) : ℝ)
      ≤ 24 * (a:ℝ) ^ 2 * c ^ 2 * (D + 1) := by
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have hA : (a:ℝ) * D + 1 ≤ a * (D + 1) := by nlinarith
  set u : ℝ := c * a with hu
  have hu1 : 1 ≤ u := by nlinarith
  have hcu : (c:ℝ) ≤ u := by nlinarith
  have hau : (a:ℝ) ≤ u := by nlinarith
  have hX : (a:ℝ) ^ 2 * c ^ 2 * (D + 1) = u * u * (D + 1) := by rw [hu]; ring
  rw [show (24:ℝ) * a ^ 2 * c ^ 2 * (D + 1) = 24 * (a ^ 2 * c ^ 2 * (D + 1)) by ring, hX]
  have hD1 : (0:ℝ) ≤ D + 1 := by linarith
  have s1 : (4 * c * a + c / 2 + 3 * c * c : ℝ) * (a * D + 1)
      ≤ (4 * c * a + c / 2 + 3 * c * c) * (a * (D + 1)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have e : (4 * c * a + c / 2 + 3 * c * c : ℝ) * (a * (D + 1))
      = (4 * u * a + u / 2 + 3 * c * u) * (D + 1) := by rw [hu]; ring
  have s2 : (4 * u * a + u / 2 + 3 * c * u : ℝ) ≤ 7.5 * (u * u) := by nlinarith
  have s3 : (4 * u * a + u / 2 + 3 * c * u : ℝ) * (D + 1) ≤ 7.5 * (u * u) * (D + 1) :=
    mul_le_mul_of_nonneg_right s2 hD1
  have s4 : (4 * c * c * a * D + 8 * c * c * a : ℝ) ≤ 12 * (u * u) * (D + 1) := by
    have : (c:ℝ) * c * a ≤ u * u := by rw [hu]; nlinarith
    nlinarith
  nlinarith

/-- **a weighted window**: density `ρ / c`, error `O(D)` -/
lemma win_chi {χ : ℕ → ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hχ : ∀ x, χ (x + c) = χ x)
    (h0 : ∀ x, 0 ≤ χ x) (hρ : rs χ 0 c ≤ c) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ a * D + 1)
    {l m E : ℝ} (hl : |l| ≤ c) (hm : |m| ≤ 2 * c * a * D) (hE0 : 0 ≤ E) (hE : E ≤ 4 * c * a) :
    ∑ t ∈ range (a * D + 1), ind (p ≤ t ∧ t < q) * (χ t * (l * t + m + E))
      ≤ rs χ 0 c / c * Iq p q l m + 24 * (a:ℝ) ^ 2 * c ^ 2 * (D + 1) := by
  rw [win_sum (fun t => χ t * (l * t + m + E)) hpq hq]
  set ρ := rs χ 0 c with hρdef
  have hρ0 : 0 ≤ ρ := rs_nonneg h0 0 c
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have hq' : (q:ℝ) ≤ a * D + 1 := by exact_mod_cast hq
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  set k := q - p with hk
  have hkq : (k:ℝ) = (q:ℝ) - p := by rw [hk, Nat.cast_sub hpq]
  have hB0 : 0 ≤ |l| * q + |m| + E := by positivity
  have lip := rs_lip (p := c) (χ := χ) (h := fun x => l * x + (m + E)) hc hχ h0 (abs_nonneg l)
    hB0 p k
    (by
      intro i j _ _
      push_cast
      rw [show l * ((p:ℝ) + i) + (m + E) - (l * ((p:ℝ) + j) + (m + E)) = l * ((i:ℝ) - j) by ring,
        abs_mul])
    (by
      intro i hi
      have hi' : (p:ℝ) + i ≤ q := by
        have : p + i ≤ q := by omega
        exact_mod_cast this
      push_cast
      calc |l * ((p:ℝ) + i) + (m + E)| ≤ |l * ((p:ℝ) + i)| + |m + E| := abs_add_le _ _
        _ ≤ |l| * q + (|m| + E) := by
            apply add_le_add
            · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ) + i)]
              exact mul_le_mul_of_nonneg_left hi' (abs_nonneg l)
            · calc |m + E| ≤ |m| + |E| := abs_add_le _ _
                _ = |m| + E := by rw [abs_of_nonneg hE0]
        _ = |l| * q + |m| + E := by ring)
  have e1 : rs (fun t => χ t * (l * t + m + E)) p k = rs (fun x => χ x * (l * x + (m + E))) p k := by
    unfold rs; apply Finset.sum_congr rfl; intro i _; ring
  rw [e1]
  have hrs := rs_aff_Iq l m E hpq
  rw [← hk] at hrs
  rw [hrs] at lip
  have hcpos : (0:ℝ) < c := by linarith
  have hr1 : ρ / c ≤ 1 := by rw [div_le_one hcpos]; exact hρ
  have hr0 : 0 ≤ ρ / c := div_nonneg hρ0 hcpos.le
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hkA : (k:ℝ) ≤ a * D + 1 := by linarith
  -- the error pieces
  have t1 : ρ / c * ((E - l / 2) * k) ≤ (E + c / 2) * k := by
    have : (E - l / 2) * k ≤ (E + c / 2) * k := by
      apply mul_le_mul_of_nonneg_right _ hk0
      have := neg_abs_le l; linarith
    have h2 : ρ / c * ((E - l / 2) * k) ≤ ρ / c * ((E + c / 2) * k) :=
      mul_le_mul_of_nonneg_left this hr0
    have h3 : ρ / c * ((E + c / 2) * k) ≤ 1 * ((E + c / 2) * k) :=
      mul_le_mul_of_nonneg_right hr1 (by positivity)
    linarith
  have t2 : |l| * k * ρ ≤ c * (a * D + 1) * c := by
    apply mul_le_mul (mul_le_mul hl hkA hk0 (by positivity)) hρ hρ0 (by positivity)
  have t3 : 2 * ρ * (|l| * q + |m| + E) ≤ 2 * c * (c * (a * D + 1) + 2 * c * a * D + 4 * c * a) := by
    have : |l| * q ≤ c * (a * D + 1) := mul_le_mul hl hq' (Nat.cast_nonneg _) (by positivity)
    have h4 : |l| * q + |m| + E ≤ c * (a * D + 1) + 2 * c * a * D + 4 * c * a := by linarith
    have : 2 * ρ ≤ 2 * c := by linarith
    exact mul_le_mul this h4 hB0 (by positivity)
  have t4 : (E + c / 2) * k ≤ (4 * c * a + c / 2) * (a * D + 1) :=
    mul_le_mul (by linarith) hkA hk0 (by positivity)
  -- compare with `a² c² (D + 1)`
  have hfin := err_bound (a := a) (c := c) (D := D) ha hc
  have hlip := (abs_le.mp lip).2
  rw [← hρdef, ← hkq] at hlip
  have e2 : ρ / c * (Iq p q l m + (E - l / 2) * k) = ρ / c * Iq p q l m + ρ / c * ((E - l / 2) * k) := by ring
  linarith

/-- **an unweighted window** -/
lemma win_one (ha : 1 ≤ a) (hc : 1 ≤ c) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ a * D + 1)
    {l m E : ℝ} (hl : |l| ≤ c) (hE0 : 0 ≤ E) (hE : E ≤ 4 * c * a) :
    ∑ t ∈ range (a * D + 1), ind (p ≤ t ∧ t < q) * (l * t + m + E)
      ≤ Iq p q l m + 24 * (a:ℝ) ^ 2 * c ^ 2 * (D + 1) := by
  rw [win_sum (fun t => l * t + m + E) hpq hq]
  have e1 : rs (fun t => l * t + m + E) p (q - p) = rs (fun x => l * x + (m + E)) p (q - p) := by
    unfold rs; apply Finset.sum_congr rfl; intro i _; ring
  rw [e1, rs_aff_Iq l m E hpq]
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have hq' : (q:ℝ) ≤ a * D + 1 := by exact_mod_cast hq
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have t1 : (E - l / 2) * ((q:ℝ) - p) ≤ (4 * c * a + c / 2) * (a * D + 1) := by
    have := neg_abs_le l
    apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have hfin := err_bound (a := a) (c := c) (D := D) ha hc
  have : 0 ≤ (c:ℝ) * (a * D + 1) * c + 2 * c * (c * (a * D + 1) + 2 * c * a * D + 4 * c * a) := by
    positivity
  linarith


lemma χS_per (a c t : ℕ) : χS a c (t + c) = χS a c t := by
  unfold χS
  rw [show a * (t + c) = a * t + c * a by ring, Nat.add_mul_mod_self_left]

lemma χP_per (a c t : ℕ) : χP a c (t + c) = χP a c t := by
  unfold χP
  rw [show a * (t + c) = a * t + c * a by ring, Nat.add_mul_mod_self_left]

lemma χS_rs (hac : Nat.Coprime a c) (hc : 1 ≤ c) : rs (χS a c) 0 c = ∑ r ∈ range c, ind (Sr c r) := by
  unfold rs χS; simp only [zero_add]
  exact sum_mulmod hac hc (fun r => ind (Sr c r))

lemma χP_rs (hac : Nat.Coprime a c) (hc : 1 ≤ c) : rs (χP a c) 0 c = ∑ r ∈ range c, ind (Pr c r) := by
  unfold rs χP; simp only [zero_add]
  exact sum_mulmod hac hc (fun r => ind (Pr c r))

lemma sum_ind_le (c : ℕ) (R : ℕ → Prop) [DecidablePred R] : ∑ r ∈ range c, ind (R r) ≤ c := by
  calc ∑ r ∈ range c, ind (R r) ≤ ∑ r ∈ range c, (1:ℝ) := Finset.sum_le_sum (fun _ _ => ind_le_one _)
    _ = c := by simp

lemma s_total {c : ℕ} : ∑ r ∈ range c, ind (Sr c r) + ∑ r ∈ range c, ind (Pr c r)
    + ∑ r ∈ range c, ind (Mr c r) = c := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun r hr => kinds_one (Finset.mem_range.mp hr))]
  simp

/-- the window coefficients of a regime are of the right size -/
lemma regime_ok (ha : 1 ≤ a) (hc : 1 ≤ c) {α β : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ c * a)
    (hβ : |β| ≤ c * a * D) :
    |(c:ℝ) - 2 * α / a| ≤ c ∧ |2 * β| ≤ 2 * c * a * D ∧ 0 ≤ 2 + 2 * α ∧ 2 + 2 * α ≤ 4 * c * a := by
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  have h1 : 2 * α / a ≤ 2 * c := by rw [div_le_iff₀ ha0]; linarith
  have h2 : 0 ≤ 2 * α / a := by positivity
  refine ⟨?_, ?_, by linarith, by nlinarith⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith

lemma pick (P : Prop) [Decidable P] (X G B : ℝ) (hX : 0 ≤ X) (h : P → G ≤ B) :
    ind P * X * G ≤ ind P * (X * B) := by
  unfold ind
  split_ifs with hP
  · have := mul_le_mul_of_nonneg_left (h hP) hX; linarith
  · simp


/-! ## The four regimes -/

def sSv (c : ℕ) : ℝ := ∑ r ∈ range c, ind (Sr c r)
def sPv (c : ℕ) : ℝ := ∑ r ∈ range c, ind (Pr c r)
def sMv (c : ℕ) : ℝ := ∑ r ∈ range c, ind (Mr c r)

def α1 (a c : ℕ) : ℝ := sMv c * a
def α3 (a c : ℕ) : ℝ := sSv c * a + sPv c + sMv c * a
def β3 (a c kB kA0 kA1 : ℕ) : ℝ := sSv c * ((a:ℝ) - 1) * kB + sSv c * kA0 + sPv c * kA1
def α4b (a c : ℕ) : ℝ := (sSv c + sMv c) * a
def β4b (a c kB kA0 kA1 kT1 : ℕ) : ℝ :=
  sSv c * ((a:ℝ) - 1) * kB + sSv c * kA0 - sPv c * ((kT1:ℝ) - kA1)
def α4c (a c : ℕ) : ℝ := (sSv c + sMv c) * ((a:ℝ) - 1)
def β4c (a c kB kA0 kA1 kT1 kT0 : ℕ) : ℝ :=
  sSv c * ((a:ℝ) - 1) * kB - sSv c * ((kT0:ℝ) - kA0) - sPv c * ((kT1:ℝ) - kA1) - sMv c * kT0

/-- the regime bound `λ t + 2 β + E` -/
def Rb (a c : ℕ) (α β : ℝ) (t : ℕ) : ℝ := ((c:ℝ) - 2 * α / a) * t + 2 * β + (2 + 2 * α)

lemma GR1 (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (hT1 : kT1 ≤ D) (hT0 : kT0 ≤ D)
    (t : ℕ) (hk : t / a ≤ kT0) :
    Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t ≤ Rb a c (α1 a c) 0 t := by
  unfold Rb
  apply Gz_aff hac ha hc t (by unfold α1 sMv; exact mul_nonneg (sM_nn c) (Nat.cast_nonneg _))
  have := Bs_R1 (c := c) (kB := kB) (kA0 := kA0) (kA1 := kA1) ha hk hT1 hT0
  unfold α1 sMv; linarith

lemma GR3 (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (hT : kT1 ≤ kT0) (hT1 : kT1 ≤ D)
    (hT0 : kT0 ≤ D) (t : ℕ) (hk : t / a ≤ kT1) :
    Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t ≤ Rb a c (α3 a c) (β3 a c kB kA0 kA1) t := by
  unfold Rb
  apply Gz_aff hac ha hc t
    (by unfold α3 sSv sPv sMv
        have := sS_nn c; have := sP_nn c; have := sM_nn c; positivity)
  have := Bs_R3 (c := c) (kB := kB) (kA0 := kA0) (kA1 := kA1) ha hk hT hT1 hT0
  unfold α3 β3 sSv sPv sMv; linarith

lemma GR4b (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (hT1 : kT1 ≤ D)
    (hT0 : kT0 ≤ D) (t : ℕ) (hk1 : kT1 ≤ t / a) (hk : t / a ≤ kT0) :
    Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t ≤ Rb a c (α4b a c) (β4b a c kB kA0 kA1 kT1) t := by
  unfold Rb
  apply Gz_aff hac ha hc t
    (by unfold α4b sSv sMv
        have := sS_nn c; have := sM_nn c; positivity)
  have := Bs_R4b (c := c) (kB := kB) (kA0 := kA0) (kA1 := kA1) ha hk1 hk hT1 hT0
  unfold α4b β4b sSv sPv sMv; linarith

lemma GR4c (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (hT : kT1 ≤ kT0) (hT1 : kT1 ≤ D)
    (hT0 : kT0 ≤ D) (t : ℕ) (hk1 : kT0 ≤ t / a) (hk : t / a ≤ D) :
    Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t ≤ Rb a c (α4c a c) (β4c a c kB kA0 kA1 kT1 kT0) t := by
  unfold Rb
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  apply Gz_aff hac ha hc t
    (by unfold α4c sSv sMv
        have := sS_nn c; have := sM_nn c
        exact mul_nonneg (by linarith) (by linarith))
  have := Bs_R4c (c := c) (kB := kB) (kA0 := kA0) (kA1 := kA1) ha hk1 hk hT hT1 hT0
  unfold α4c β4c sSv sPv sMv; linarith

/-- **the pointwise window bound** -/
lemma point (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a)
    (hA0 : kA0 ≤ kT0) (hA1 : kA1 ≤ kT1) (hT : kT1 ≤ kT0) (hT0 : kT0 ≤ D)
    (hcA : c * kA1 ≤ a * kA0) (hcT : c * kT0 ≤ a * kT1) (t : ℕ) (ht : t ≤ a * D) :
    fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * t) * Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t
      ≤ ind (0 ≤ t ∧ t < c * kA0) * (χS a c t * Rb a c (α1 a c) 0 t)
        + ind (0 ≤ t ∧ t < c * kA1) * (χP a c t * Rb a c (α1 a c) 0 t)
        + ind (c * kT1 ≤ t ∧ t < c * kT0) * (χP a c t * Rb a c (α3 a c) (β3 a c kB kA0 kA1) t)
        + ind (c * kT0 ≤ t ∧ t < a * kT1) * (1 * Rb a c (α3 a c) (β3 a c kB kA0 kA1) t)
        + ind (a * kT1 ≤ t ∧ t < a * kT0) * (1 * Rb a c (α4b a c) (β4b a c kB kA0 kA1 kT1) t)
        + ind (a * kT0 ≤ t ∧ t < a * D + 1)
            * (1 * Rb a c (α4c a c) (β4c a c kB kA0 kA1 kT1 kT0) t) := by
  have hT1 : kT1 ≤ D := hT.trans hT0
  have ha0 : 0 < a := by omega
  rw [fz_exp (kB := kB) ha hc hA0 hA1 hT hT0 t]
  have hsplit : ind (c * kT0 ≤ t) = ind (c * kT0 ≤ t ∧ t < a * kT1)
      + ind (a * kT1 ≤ t ∧ t < a * kT0) + ind (a * kT0 ≤ t ∧ t < a * D + 1) := by
    have : a * kT1 ≤ a * kT0 := Nat.mul_le_mul_left a hT
    have : a * kT0 ≤ a * D := Nat.mul_le_mul_left a hT0
    unfold ind; split_ifs <;> first | (exfalso; omega) | norm_num
  rw [hsplit]
  set G := Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t
  have hχS : 0 ≤ χS a c t := ind_nonneg _
  have hχP : 0 ≤ χP a c t := ind_nonneg _
  have hdiv : ∀ k, t < a * k → t / a < k := fun k h => by
    rw [Nat.div_lt_iff_lt_mul ha0]; linarith [Nat.mul_comm a k]
  have hdiv' : ∀ k, a * k ≤ t → k ≤ t / a := fun k h => by
    rw [Nat.le_div_iff_mul_le ha0]; linarith [Nat.mul_comm a k]
  have p1 := pick (0 ≤ t ∧ t < c * kA0) (χS a c t) G _ hχS (fun h => by
    apply GR1 hac ha hc hT1 hT0 t
    have : c * kA0 ≤ a * kA0 := Nat.mul_le_mul_right _ hca
    have := hdiv kA0 (by omega); omega)
  have p2 := pick (0 ≤ t ∧ t < c * kA1) (χP a c t) G _ hχP (fun h => by
    apply GR1 hac ha hc hT1 hT0 t
    have := hdiv kA0 (by omega); omega)
  have p3 := pick (c * kT1 ≤ t ∧ t < c * kT0) (χP a c t) G _ hχP (fun h => by
    apply GR3 hac ha hc hT hT1 hT0 t
    have := hdiv kT1 (by omega); omega)
  have p4 := pick (c * kT0 ≤ t ∧ t < a * kT1) 1 G _ zero_le_one (fun h => by
    apply GR3 hac ha hc hT hT1 hT0 t
    have := hdiv kT1 h.2; omega)
  have p5 := pick (a * kT1 ≤ t ∧ t < a * kT0) 1 G _ zero_le_one (fun h => by
    apply GR4b hac ha hc hT1 hT0 t (hdiv' kT1 h.1)
    have := hdiv kT0 h.2; omega)
  have p6 := pick (a * kT0 ≤ t ∧ t < a * D + 1) 1 G _ zero_le_one (fun h => by
    apply GR4c hac ha hc hT hT1 hT0 t (hdiv' kT0 h.1)
    have := hdiv (D + 1) (by rw [Nat.mul_succ]; omega); omega)
  nlinarith [p1, p2, p3, p4, p5, p6]


set_option maxHeartbeats 2000000 in
/-- **the red-`z` term** -/
theorem red_le (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a)
    (hB : kB ≤ D) (hA0 : kA0 ≤ kT0) (hA1 : kA1 ≤ kT1) (hT : kT1 ≤ kT0) (hT0 : kT0 ≤ D)
    (hcA : c * kA1 ≤ a * kA0) (hcT : c * kT0 ≤ a * kT1) :
    ∑ t ∈ Icc 1 (a * D), fr (col6 a c D kB kA0 kA1 kT1 kT0) (a * t)
        * Gz (col6 a c D kB kA0 kA1 kT1 kT0) c t
      ≤ sSv c / c * Iq 0 (c * kA0) ((c:ℝ) - 2 * α1 a c / a) (2 * 0)
        + sPv c / c * Iq 0 (c * kA1) ((c:ℝ) - 2 * α1 a c / a) (2 * 0)
        + sPv c / c * Iq (c * kT1) (c * kT0) ((c:ℝ) - 2 * α3 a c / a) (2 * β3 a c kB kA0 kA1)
        + Iq (c * kT0) (a * kT1) ((c:ℝ) - 2 * α3 a c / a) (2 * β3 a c kB kA0 kA1)
        + Iq (a * kT1) (a * kT0) ((c:ℝ) - 2 * α4b a c / a) (2 * β4b a c kB kA0 kA1 kT1)
        + Iq (a * kT0) (a * D) ((c:ℝ) - 2 * α4c a c / a)
            (2 * β4c a c kB kA0 kA1 kT1 kT0)
        + (6 * (24 * (a:ℝ) ^ 2 * c ^ 2 * (D + 1)) + 4 * c * a * (D + 1)) := by
  set col := col6 a c D kB kA0 kA1 kT1 kT0
  have hT1 : kT1 ≤ D := hT.trans hT0
  -- `t = 0` contributes nothing
  have e0 : ∑ t ∈ Icc 1 (a * D), fr col (a * t) * Gz col c t
      = ∑ t ∈ range (a * D + 1), fr col (a * t) * Gz col c t := by
    rw [Finset.sum_range_succ', sum_Icc_range]
    have : Gz col c 0 = 0 := by unfold Gz; simp
    rw [this, mul_zero, add_zero]
  rw [e0]
  refine (Finset.sum_le_sum (fun t ht => point (kB := kB) hac ha hc hca hA0 hA1 hT hT0 hcA hcT t
    (by rw [Finset.mem_range] at ht; omega))).trans ?_
  simp only [Finset.sum_add_distrib, one_mul]
  -- sizes
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have sS0 : 0 ≤ sSv c := sS_nn c
  have sP0 : 0 ≤ sPv c := sP_nn c
  have sM0 : 0 ≤ sMv c := sM_nn c
  have sT : sSv c + sPv c + sMv c = c := s_total
  have hDr : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have hBr : (kB:ℝ) ≤ D := by exact_mod_cast hB
  have hA0r : (kA0:ℝ) ≤ kT0 := by exact_mod_cast hA0
  have hA1r : (kA1:ℝ) ≤ kT1 := by exact_mod_cast hA1
  have hTr : (kT1:ℝ) ≤ kT0 := by exact_mod_cast hT
  have hT0r : (kT0:ℝ) ≤ D := by exact_mod_cast hT0
  have k0 : (0:ℝ) ≤ kB := Nat.cast_nonneg _
  have k1 : (0:ℝ) ≤ kA0 := Nat.cast_nonneg _
  have k2 : (0:ℝ) ≤ kA1 := Nat.cast_nonneg _
  have ha' : (0:ℝ) ≤ (a:ℝ) - 1 := by linarith
  -- the regime coefficients
  have R1 := regime_ok (D := D) ha hc (α := α1 a c) (β := 0)
    (by unfold α1; positivity) (by unfold α1; nlinarith) (by simp; positivity)
  have R3 := regime_ok (D := D) ha hc (α := α3 a c) (β := β3 a c kB kA0 kA1)
    (by unfold α3; positivity) (by unfold α3; nlinarith)
    (by
      unfold β3
      rw [abs_le]; constructor
      · have : 0 ≤ sSv c * ((a:ℝ) - 1) * kB := by positivity
        have : (0:ℝ) ≤ c * a * D := by positivity
        nlinarith
      · have q1 : sSv c * ((a:ℝ) - 1) * kB ≤ sSv c * ((a:ℝ) - 1) * D := by
          apply mul_le_mul_of_nonneg_left hBr; positivity
        have q2 : sSv c * kA0 ≤ sSv c * D := mul_le_mul_of_nonneg_left (by linarith) sS0
        have q3 : sPv c * kA1 ≤ sPv c * D := mul_le_mul_of_nonneg_left (by linarith) sP0
        have q4 : sPv c * D ≤ sPv c * a * D := by
          have := mul_le_mul_of_nonneg_left ha1 sP0
          nlinarith
        have q5 : (c:ℝ) * a * D = (sSv c + sPv c + sMv c) * a * D := by rw [sT]
        have q6 : 0 ≤ sMv c * a * D := by positivity
        nlinarith)
  have R4b := regime_ok (D := D) ha hc (α := α4b a c) (β := β4b a c kB kA0 kA1 kT1)
    (by unfold α4b; positivity) (by unfold α4b; nlinarith)
    (by
      unfold β4b
      have q5 : (c:ℝ) * a * D = (sSv c + sPv c + sMv c) * a * D := by rw [sT]
      have q1 : sSv c * ((a:ℝ) - 1) * kB ≤ sSv c * ((a:ℝ) - 1) * D := by
        apply mul_le_mul_of_nonneg_left hBr; positivity
      have q2 : sSv c * kA0 ≤ sSv c * D := mul_le_mul_of_nonneg_left (by linarith) sS0
      have q3 : sPv c * ((kT1:ℝ) - kA1) ≤ sPv c * D := mul_le_mul_of_nonneg_left (by linarith) sP0
      have q3' : 0 ≤ sPv c * ((kT1:ℝ) - kA1) := mul_nonneg sP0 (by linarith)
      have q4 : sPv c * D ≤ sPv c * a * D := by
        have := mul_le_mul_of_nonneg_left ha1 sP0
        nlinarith
      have q6 : 0 ≤ sMv c * a * D := by positivity
      have q7 : 0 ≤ sSv c * a * D := by positivity
      have q8 : 0 ≤ sSv c * ((a:ℝ) - 1) * kB := by positivity
      have q9 : 0 ≤ sSv c * kA0 := by positivity
      rw [abs_le]; constructor <;> nlinarith)
  have R4c := regime_ok (D := D) ha hc (α := α4c a c) (β := β4c a c kB kA0 kA1 kT1 kT0)
    (by unfold α4c; positivity) (by unfold α4c; nlinarith)
    (by
      unfold β4c
      have q5 : (c:ℝ) * a * D = (sSv c + sPv c + sMv c) * a * D := by rw [sT]
      have q1 : sSv c * ((a:ℝ) - 1) * kB ≤ sSv c * ((a:ℝ) - 1) * D := by
        apply mul_le_mul_of_nonneg_left hBr; positivity
      have q8 : 0 ≤ sSv c * ((a:ℝ) - 1) * kB := by positivity
      have q2 : sSv c * ((kT0:ℝ) - kA0) ≤ sSv c * D := mul_le_mul_of_nonneg_left (by linarith) sS0
      have q2' : 0 ≤ sSv c * ((kT0:ℝ) - kA0) := mul_nonneg sS0 (by linarith)
      have q3 : sPv c * ((kT1:ℝ) - kA1) ≤ sPv c * D := mul_le_mul_of_nonneg_left (by linarith) sP0
      have q3' : 0 ≤ sPv c * ((kT1:ℝ) - kA1) := mul_nonneg sP0 (by linarith)
      have q4 : sMv c * kT0 ≤ sMv c * D := mul_le_mul_of_nonneg_left hT0r sM0
      have q4' : 0 ≤ sMv c * kT0 := by positivity
      have q10 : sSv c * D ≤ sSv c * a * D := by
        have := mul_le_mul_of_nonneg_left ha1 sS0; nlinarith
      have q11 : sPv c * D ≤ sPv c * a * D := by
        have := mul_le_mul_of_nonneg_left ha1 sP0; nlinarith
      have q12 : sMv c * D ≤ sMv c * a * D := by
        have := mul_le_mul_of_nonneg_left ha1 sM0; nlinarith
      rw [abs_le]; constructor <;> nlinarith)
  obtain ⟨l1, m1, E10, E1⟩ := R1
  obtain ⟨l3, m3, E30, E3⟩ := R3
  obtain ⟨l4, m4, E40, E4⟩ := R4b
  obtain ⟨l5, m5, E50, E5⟩ := R4c
  -- the window limits
  have w1 : c * kA0 ≤ a * D + 1 := by
    have := Nat.mul_le_mul hca (hA0.trans hT0); omega
  have w2 : c * kA1 ≤ a * D + 1 := by
    have := Nat.mul_le_mul_left a (hA0.trans hT0); omega
  have w3 : c * kT0 ≤ a * D + 1 := by
    have := Nat.mul_le_mul hca hT0; omega
  have w4 : a * kT1 ≤ a * D + 1 := by
    have := Nat.mul_le_mul_left a hT1; omega
  have w5 : a * kT0 ≤ a * D + 1 := by
    have := Nat.mul_le_mul_left a hT0; omega
  have hρS : rs (χS a c) 0 c ≤ c := by rw [χS_rs hac hc]; exact sum_ind_le c _
  have hρP : rs (χP a c) 0 c ≤ c := by rw [χP_rs hac hc]; exact sum_ind_le c _
  have W1 := win_chi (D := D) ha hc (χS_per a c) (fun _ => ind_nonneg _) hρS (Nat.zero_le _) w1
    l1 m1 E10 E1
  have W2 := win_chi (D := D) ha hc (χP_per a c) (fun _ => ind_nonneg _) hρP (Nat.zero_le _) w2
    l1 m1 E10 E1
  have W3 := win_chi (D := D) ha hc (χP_per a c) (fun _ => ind_nonneg _) hρP
    (Nat.mul_le_mul_left c hT) w3 l3 m3 E30 E3
  have W4 := win_one (D := D) (m := 2 * β3 a c kB kA0 kA1) ha hc hcT w4 l3 E30 E3
  have W5 := win_one (D := D) (m := 2 * β4b a c kB kA0 kA1 kT1) ha hc
    (Nat.mul_le_mul_left a hT) w5 l4 E40 E4
  have W6 := win_one (D := D) (m := 2 * β4c a c kB kA0 kA1 kT1 kT0) (q := a * D + 1) ha hc
    (by have := Nat.mul_le_mul_left a hT0; omega) le_rfl l5 E50 E5
  rw [χS_rs hac hc] at W1
  rw [χP_rs hac hc] at W2 W3
  have W6' : Iq (a * kT0) (a * D + 1) ((c:ℝ) - 2 * α4c a c / a) (2 * β4c a c kB kA0 kA1 kT1 kT0)
      ≤ Iq (a * kT0) (a * D) ((c:ℝ) - 2 * α4c a c / a) (2 * β4c a c kB kA0 kA1 kT1 kT0)
        + 4 * c * a * (D + 1) := by
    unfold Iq
    push_cast
    have e : ((c:ℝ) - 2 * α4c a c / a) * (((a:ℝ) * D + 1) ^ 2 - ((a:ℝ) * kT0) ^ 2) / 2
        + 2 * β4c a c kB kA0 kA1 kT1 kT0 * ((a:ℝ) * D + 1 - a * kT0)
        = (((c:ℝ) - 2 * α4c a c / a) * (((a:ℝ) * D) ^ 2 - ((a:ℝ) * kT0) ^ 2) / 2
          + 2 * β4c a c kB kA0 kA1 kT1 kT0 * ((a:ℝ) * D - a * kT0))
          + (((c:ℝ) - 2 * α4c a c / a) * (2 * a * D + 1) / 2 + 2 * β4c a c kB kA0 kA1 kT1 kT0) := by
      ring
    rw [e]
    have q1 := (abs_le.mp l5).2
    have q1' := (abs_le.mp l5).1
    have q2 := (abs_le.mp m5).2
    have hx : (0:ℝ) ≤ 2 * a * D + 1 := by positivity
    have : ((c:ℝ) - 2 * α4c a c / a) * (2 * a * D + 1) ≤ c * (2 * a * D + 1) :=
      mul_le_mul_of_nonneg_right q1 hx
    have : (c:ℝ) * (2 * a * D + 1) / 2 + 2 * c * a * D ≤ 4 * c * a * (D + 1) := by
      have : (0:ℝ) ≤ c * a * D := by positivity
      nlinarith
    linarith
  unfold Rb
  unfold sSv sPv
  linarith


end AxayU6
