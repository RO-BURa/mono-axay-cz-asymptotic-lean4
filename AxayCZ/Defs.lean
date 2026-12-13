import AxayCZ.Resid

open Finset

namespace AxayCZ

/-- ordered monochromatic solutions `(x, y, z) ∈ [1, n]³` of `a x + a y = c z` -/
def monoC (a c n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 + a * t.2.1 = c * t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card

/-- the minimum over all 2-colourings -/
noncomputable def MminC (a c n : ℕ) : ℕ := sInf {k | ∃ col : ℕ → Bool, monoC a c n col = k}

lemma MminC_le (a c n : ℕ) (col : ℕ → Bool) : MminC a c n ≤ monoC a c n col :=
  Nat.sInf_le ⟨col, rfl⟩

/-- the pairing colouring: self-paired residues (`c ∣ 2v`) red iff `v ≤ P1` or `v > P3`;
  residues with `0 < 2(v mod c) < c` red except multiples of `a` in `(P2, P3]`;
  the other residues red iff `v > P3`. -/
def colU (a c P1 P2 P3 : ℕ) (v : ℕ) : Bool :=
  if c ∣ 2 * v then decide (v ≤ P1 ∨ P3 < v)
  else if 2 * (v % c) < c then !(decide (a ∣ v ∧ P2 < v ∧ v ≤ P3))
  else decide (P3 < v)

variable {a c P1 P2 P3 : ℕ}

lemma colU_false {v : ℕ} (hc : 1 ≤ c) (h : colU a c P1 P2 P3 v = false) :
    v ≤ P3 ∧ ((v % c = 0 ∨ 2 * (v % c) = c) → P1 < v) ∧
      (¬ (v % c = 0 ∨ 2 * (v % c) = c) → 2 * (v % c) < c → P2 < v) := by
  rw [← dvd_two_mul_iff hc]
  unfold colU at h
  split_ifs at h with h1 h2
  · simp only [decide_eq_false_iff_not, not_or, not_le, not_lt] at h
    exact ⟨h.2, fun _ => h.1, fun h3 => absurd h1 h3⟩
  · simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h
    exact ⟨h.2.2, fun h3 => absurd h3 h1, fun _ _ => h.2.1⟩
  · simp only [decide_eq_false_iff_not, not_lt] at h
    exact ⟨h, fun h3 => absurd h3 h1, fun _ h4 => absurd h4 h2⟩

lemma colU_true {v : ℕ} (hc : 1 ≤ c) (h : colU a c P1 P2 P3 v = true) (hv : v ≤ P3) :
    ((v % c = 0 ∨ 2 * (v % c) = c) → v ≤ P1) ∧
      (¬ (v % c = 0 ∨ 2 * (v % c) = c) → 2 * (v % c) < c → a ∣ v → v ≤ P2) ∧
      (¬ (v % c = 0 ∨ 2 * (v % c) = c) → ¬ 2 * (v % c) < c → False) := by
  rw [← dvd_two_mul_iff hc]
  unfold colU at h
  split_ifs at h with h1 h2
  · simp only [decide_eq_true_eq] at h
    refine ⟨fun _ => ?_, fun h3 => absurd h1 h3, fun h3 => absurd h1 h3⟩
    rcases h with h | h
    · exact h
    · omega
  · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and, not_lt] at h
    refine ⟨fun h3 => absurd h3 h1, fun _ _ ha => ?_, fun _ h4 => absurd h2 h4⟩
    by_contra hc'
    push_neg at hc'
    have := h ha hc'
    omega
  · simp only [decide_eq_true_eq] at h
    omega

end AxayCZ
