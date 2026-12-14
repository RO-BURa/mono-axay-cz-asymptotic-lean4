/-
  AxayCZ.U6Cnt — residue counts for the six-threshold colouring.
  With `L = a c`, `gcd(a, c) = 1`:
  * a residue class mod `c` meets `[0, L)` in `a` points, exactly one of them a multiple of `a`;
  * `k ↦ a k mod c` and `r ↦ u + r mod c` permute `[0, c)`;
  * the classes `S = {0, c/2}`, `P = (0, c/2)`, `M = (c/2, c)` have `c − 2h`, `h`, `h` members,
    `h = (c − 1)/2`;
  * `cnd c u w` (`u mod c + w mod c ∈ {0, c}`) is `c ∣ u + w`, and it pairs `S` with `S` and
    `P` with `M`.
-/
import Mathlib

open Finset

noncomputable section

namespace AxayU6

/-- the real indicator of a proposition -/
def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_true {p : Prop} [Decidable p] (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_false {p : Prop} [Decidable p] (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_and (p q : Prop) [Decidable p] [Decidable q] : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
lemma ind_not (p : Prop) [Decidable p] : ind (¬ p) = 1 - ind p := by
  unfold ind; by_cases hp : p <;> simp [hp]
lemma ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by
  unfold ind; by_cases hp : p <;> simp [hp, h.mp, h.mpr] <;> simp_all

/-- a self-map of `[0, c)` that is injective is a permutation -/
lemma sum_perm_range {c : ℕ} (i : ℕ → ℕ) (hi : ∀ r < c, i r < c)
    (hinj : ∀ r < c, ∀ r' < c, i r = i r' → r = r') (g : ℕ → ℝ) :
    ∑ r ∈ range c, g (i r) = ∑ r ∈ range c, g r := by
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := range c) (t := range c)
    (fun r _ => i r) (fun r hr => by simp only [mem_range] at hr ⊢; exact hi r hr)
    (fun r r' hr hr' h => by simp only [mem_range] at hr hr'; exact hinj r hr r' hr' h) le_rfl
  apply Finset.sum_nbij i
  · intro r hr; simp only [mem_range] at hr ⊢; exact hi r hr
  · intro r hr r' hr' h
    simp only [coe_range, Set.mem_Iio] at hr hr'
    exact hinj r hr r' hr' h
  · intro b hb
    simp only [coe_range, Set.mem_Iio] at hb
    obtain ⟨r, hr, e⟩ := hsurj b (by simpa using hb)
    exact ⟨r, by simpa using hr, e.symm⟩
  · intro r _; rfl

variable {a c : ℕ}

lemma mul_mod_inj (hac : Nat.Coprime a c) :
    ∀ r < c, ∀ r' < c, (a * r) % c = (a * r') % c → r = r' := by
  intro r hr r' hr' h
  have h2 : r ≡ r' [MOD c] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hac) h
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h2

lemma sum_mulmod (hac : Nat.Coprime a c) (hc : 1 ≤ c) (g : ℕ → ℝ) :
    ∑ k ∈ range c, g ((a * k) % c) = ∑ r ∈ range c, g r :=
  sum_perm_range _ (fun _ _ => Nat.mod_lt _ (by omega)) (mul_mod_inj hac) g

/-- one block of length `c` per period -/
lemma sum_block (c A : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ range (c * A), g (x % c) = A * ∑ r ∈ range c, g r := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∑ x ∈ range c, g ((c * A + x) % c) = ∑ x ∈ range c, g x := by
      apply Finset.sum_congr rfl; intro x hx
      simp only [mem_range] at hx
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    rw [this]; push_cast; ring

/-- the multiples of `a` in `[0, aN)` -/
lemma sum_dvd_block (ha : 1 ≤ a) (g : ℕ → ℝ) (N : ℕ) :
    ∑ u ∈ range (a * N), (if a ∣ u then g u else 0) = ∑ k ∈ range N, g (a * k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hz : ∑ j ∈ range b, (if (b + 1) ∣ (b + 1) * N + (j + 1)
        then g ((b + 1) * N + (j + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      simp only [mem_range] at hj
      rw [if_neg]
      intro hd
      have h2 : (b + 1) ∣ j + 1 := (Nat.dvd_add_right (dvd_mul_right _ N)).mp hd
      have := Nat.le_of_dvd (by omega) h2
      omega
    rw [hz, zero_add, add_zero, if_pos (dvd_mul_right _ N)]

/-- a residue class meets `[0, ac)` in `a` points -/
lemma cnt_all (R : ℕ → Prop) [DecidablePred R] :
    ∑ u ∈ range (a * c), ind (R (u % c)) = a * ∑ r ∈ range c, ind (R r) := by
  rw [Nat.mul_comm]; exact sum_block c a (fun r => ind (R r))

/-- …and in exactly one multiple of `a` -/
lemma cnt_mul (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (R : ℕ → Prop) [DecidablePred R] :
    ∑ u ∈ range (a * c), ind (a ∣ u ∧ R (u % c)) = ∑ r ∈ range c, ind (R r) := by
  have e : ∀ u, ind (a ∣ u ∧ R (u % c)) = if a ∣ u then ind (R (u % c)) else 0 := by
    intro u; unfold ind; by_cases h1 : a ∣ u <;> simp [h1]
  simp_rw [e]
  rw [sum_dvd_block ha (fun u => ind (R (u % c))) c]
  exact sum_mulmod hac hc (fun r => ind (R r))

lemma cnt_non (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (R : ℕ → Prop) [DecidablePred R] :
    ∑ u ∈ range (a * c), ind (¬ a ∣ u ∧ R (u % c)) = (a - 1) * ∑ r ∈ range c, ind (R r) := by
  have e : ∀ u, ind (¬ a ∣ u ∧ R (u % c)) = ind (R (u % c)) - ind (a ∣ u ∧ R (u % c)) := by
    intro u; unfold ind; by_cases h1 : a ∣ u <;> by_cases h2 : R (u % c) <;> simp [h1, h2]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, cnt_all, cnt_mul hac ha hc]; ring

/-! ## The three kinds of residues -/

/-- self-paired residues `r = 0` or `2r = c` -/
def Sr (c r : ℕ) : Prop := r = 0 ∨ 2 * r = c
/-- `0 < r < c/2` -/
def Pr (c r : ℕ) : Prop := 0 < r ∧ 2 * r < c
/-- `c/2 < r` -/
def Mr (c r : ℕ) : Prop := c < 2 * r

instance (c r : ℕ) : Decidable (Sr c r) := by unfold Sr; infer_instance
instance (c r : ℕ) : Decidable (Pr c r) := by unfold Pr; infer_instance
instance (c r : ℕ) : Decidable (Mr c r) := by unfold Mr; infer_instance

lemma sum_ind_eq_card (s : Finset ℕ) (R : ℕ → Prop) [DecidablePred R] :
    ∑ r ∈ s, ind (R r) = ((s.filter R).card : ℝ) := by
  unfold ind; rw [Finset.sum_boole]

lemma cntP (c : ℕ) : ∑ r ∈ range c, ind (Pr c r) = (((c - 1) / 2 : ℕ) : ℝ) := by
  rw [sum_ind_eq_card]
  have : (range c).filter (Pr c) = Icc 1 ((c - 1) / 2) := by
    ext r; simp only [mem_filter, mem_range, mem_Icc, Pr]; omega
  rw [this, Nat.card_Icc]; simp

lemma cntM (c : ℕ) : ∑ r ∈ range c, ind (Mr c r) = (((c - 1) / 2 : ℕ) : ℝ) := by
  rw [sum_ind_eq_card]
  have : (range c).filter (Mr c) = Icc (c / 2 + 1) (c - 1) := by
    ext r; simp only [mem_filter, mem_range, mem_Icc, Mr]; omega
  rw [this, Nat.card_Icc]; congr 1; omega

lemma kinds_one {c r : ℕ} (hr : r < c) : ind (Sr c r) + ind (Pr c r) + ind (Mr c r) = 1 := by
  unfold ind Sr Pr Mr
  by_cases h1 : r = 0 ∨ 2 * r = c
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]; norm_num
  · rw [if_neg h1]
    by_cases h2 : 0 < r ∧ 2 * r < c
    · rw [if_pos h2, if_neg (by omega)]; norm_num
    · rw [if_neg h2, if_pos (by omega)]; norm_num

lemma cntS (c : ℕ) : ∑ r ∈ range c, ind (Sr c r) = (c:ℝ) - 2 * (((c - 1) / 2 : ℕ) : ℝ) := by
  have h : ∑ r ∈ range c, (ind (Sr c r) + ind (Pr c r) + ind (Mr c r)) = c := by
    rw [Finset.sum_congr rfl (fun r hr => kinds_one (mem_range.mp hr))]; simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, cntP, cntM] at h
  linarith

/-! ## Pairs with `c ∣ u + w` -/

/-- `u mod c + w mod c ∈ {0, c}` -/
def cnd (c u w : ℕ) : Prop := u % c + w % c = 0 ∨ u % c + w % c = c

instance (c u w : ℕ) : Decidable (cnd c u w) := by unfold cnd; infer_instance

lemma mod_zero_iff_lt_two {q : ℕ} (hq : q < 2 * c) : q % c = 0 ↔ q = 0 ∨ q = c := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k <;> simp_all
    · exfalso; nlinarith
  · rintro (h | h) <;> simp [h]

lemma dvd_iff_cnd (hc : 1 ≤ c) (x y : ℕ) : c ∣ x + y ↔ cnd c x y := by
  unfold cnd
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  apply mod_zero_iff_lt_two
  have := Nat.mod_lt x (show 0 < c by omega)
  have := Nat.mod_lt y (show 0 < c by omega)
  omega

/-- for fixed `u`, the partners `w` with `c ∣ u + w` form one residue class -/
lemma one_partner (hc : 1 ≤ c) (u : ℕ) :
    ∑ r ∈ range c, ind (u % c + r = 0 ∨ u % c + r = c) = 1 := by
  have hu := Nat.mod_lt u (show 0 < c by omega)
  rcases Nat.eq_zero_or_pos (u % c) with h0 | hpos
  · rw [Finset.sum_eq_single 0]
    · exact ind_true (by omega)
    · intro b hb hb0; simp only [mem_range] at hb; exact ind_false (by omega)
    · intro h; simp at h; omega
  · rw [Finset.sum_eq_single (c - u % c)]
    · exact ind_true (by omega)
    · intro b hb hb0; simp only [mem_range] at hb; exact ind_false (by omega)
    · intro h; simp at h; omega

lemma partner_mul (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (u : ℕ) :
    ∑ w ∈ range (a * c), ind (a ∣ w ∧ cnd c u w) = 1 := by
  have := cnt_mul hac ha hc (fun r => u % c + r = 0 ∨ u % c + r = c)
  rw [one_partner hc u] at this
  rw [← this]; rfl

lemma partner_non (hac : Nat.Coprime a c) (ha : 1 ≤ a) (hc : 1 ≤ c) (u : ℕ) :
    ∑ w ∈ range (a * c), ind (¬ a ∣ w ∧ cnd c u w) = a - 1 := by
  have := cnt_non hac ha hc (fun r => u % c + r = 0 ∨ u % c + r = c)
  rw [one_partner hc u, mul_one] at this
  rw [← this]; rfl

/-- the pairing of the kinds under `c ∣ u + w` -/
lemma pair_S (hc : 1 ≤ c) {u w : ℕ} (h : cnd c u w) : Sr c (w % c) ↔ Sr c (u % c) := by
  have := Nat.mod_lt u (show 0 < c by omega)
  have := Nat.mod_lt w (show 0 < c by omega)
  unfold cnd at h; unfold Sr; omega

lemma pair_P (hc : 1 ≤ c) {u w : ℕ} (h : cnd c u w) : Pr c (w % c) ↔ Mr c (u % c) := by
  have := Nat.mod_lt u (show 0 < c by omega)
  have := Nat.mod_lt w (show 0 < c by omega)
  unfold cnd at h; unfold Pr Mr; omega

lemma pair_M (hc : 1 ≤ c) {u w : ℕ} (h : cnd c u w) : Mr c (w % c) ↔ Pr c (u % c) := by
  have := Nat.mod_lt u (show 0 < c by omega)
  have := Nat.mod_lt w (show 0 < c by omega)
  unfold cnd at h; unfold Pr Mr; omega

end AxayU6
