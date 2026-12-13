import AxayCZ.Struct

open Finset

namespace AxayCZ

/-- the θ-pairing colouring: like `colU`, but multiples of `a` in a self-paired residue are
  red only up to `Q1`, and multiples of `a` in a "first half" residue only up to `Q2`. -/
def colT (a c P1 P2 P3 Q1 Q2 : ℕ) (v : ℕ) : Bool :=
  if c ∣ 2 * v then
    (if a ∣ v then decide (v ≤ Q1 ∨ P3 < v) else decide (v ≤ P1 ∨ P3 < v))
  else if 2 * (v % c) < c then !(decide (a ∣ v ∧ Q2 < v ∧ v ≤ P3))
  else decide (P3 < v)

variable {a c P1 P2 P3 Q1 Q2 : ℕ}

lemma colT_true_colU (hQ1 : Q1 ≤ P1) (hQ2 : Q2 ≤ P2) {v : ℕ}
    (h : colT a c P1 P2 P3 Q1 Q2 v = true) : colU a c P1 P2 P3 v = true := by
  unfold colT at h; unfold colU
  split_ifs at h ⊢ <;> simp_all <;> omega

lemma colT_false {v : ℕ} (h : colT a c P1 P2 P3 Q1 Q2 v = false) :
    v ≤ P3 ∧ (c ∣ 2 * v → a ∣ v → Q1 < v) ∧ (c ∣ 2 * v → ¬ a ∣ v → P1 < v) ∧
      (¬ c ∣ 2 * v → 2 * (v % c) < c → a ∣ v ∧ Q2 < v) := by
  unfold colT at h
  split_ifs at h with h1 h2 h3 <;> simp_all <;> omega

/-- red monochromatic solutions of `colT` -/
lemma monoT_red_struct (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a) (hac : Nat.Coprime a c) {n : ℕ}
    (hP3 : P3 = c * n / a) (hP2 : P2 = c * P3 / a) (hP1 : P1 = P2 / 2)
    (hQ1 : Q1 ≤ P1) (hQ2 : Q2 ≤ P2)
    {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz1 : 1 ≤ z) (hz : z ≤ n)
    (h : a * x + a * y = c * z) (h1 : colT a c P1 P2 P3 Q1 Q2 x = true)
    (h2 : colT a c P1 P2 P3 Q1 Q2 y = true) (h3 : colT a c P1 P2 P3 Q1 Q2 z = true) :
    c ∣ 2 * x ∧ ∃ t, 1 ≤ t ∧ z = a * t ∧ c * t = x + y ∧
      ((c ∣ 2 * (a * t) ∧ a * t ≤ Q1) ∨
        (¬ c ∣ 2 * (a * t) ∧ 2 * ((a * t) % c) < c ∧ a * t ≤ Q2)) := by
  have u1 := colT_true_colU hQ1 hQ2 h1
  have u2 := colT_true_colU hQ1 hQ2 h2
  have u3 := colT_true_colU hQ1 hQ2 h3
  obtain ⟨hx2, t, ht1, hzt, hct, hcase⟩ :=
    mono_struct ha hc hac hP3 hP2 hP1 hx hy hz1 hz h (u1.trans u2.symm) (u2.trans u3.symm)
  have hP23 : P2 ≤ P3 := by
    rw [hP2, Nat.div_le_iff_le_mul_add_pred (by omega)]
    nlinarith
  have hat : a ∣ a * t := dvd_mul_right a t
  refine ⟨hx2, t, ht1, hzt, hct, ?_⟩
  rw [hzt] at h3
  unfold colT at h3
  rcases hcase with ⟨hd, hle⟩ | ⟨hd, hj, hle⟩
  · left; refine ⟨hd, ?_⟩
    rw [if_pos hd, if_pos hat] at h3
    simp only [decide_eq_true_eq] at h3
    omega
  · right; refine ⟨hd, hj, ?_⟩
    rw [if_neg hd, if_pos hj] at h3
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and,
      not_lt] at h3
    by_contra hc'
    push_neg at hc'
    have := h3 hat hc'
    omega

/-- a "self" blue multiple -/
def inM1 (a c P1 Q1 v : ℕ) : Prop := a ∣ v ∧ c ∣ 2 * v ∧ Q1 < v ∧ v ≤ P1
/-- a "first half" blue multiple -/
def inM2 (a c P2 Q2 v : ℕ) : Prop := a ∣ v ∧ ¬ c ∣ 2 * v ∧ 2 * (v % c) < c ∧ Q2 < v ∧ v ≤ P2

/-- blue monochromatic solutions of `colT` -/
lemma monoT_blue_struct (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c)
    (hP2 : P2 = c * P3 / a) (hP1 : P1 = P2 / 2)
    {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : a * x + a * y = c * z) (h1 : colT a c P1 P2 P3 Q1 Q2 x = false)
    (h2 : colT a c P1 P2 P3 Q1 Q2 y = false) (h3 : colT a c P1 P2 P3 Q1 Q2 z = false) :
    c ∣ x + y ∧ x + y ≤ P2 ∧
      ((inM1 a c P1 Q1 x ∧ inM1 a c P1 Q1 y) ∨ (inM1 a c P1 Q1 x ∧ P1 < y) ∨
        (inM1 a c P1 Q1 y ∧ P1 < x) ∨ inM2 a c P2 Q2 x ∨ inM2 a c P2 Q2 y) := by
  obtain ⟨hz3, -, -, -⟩ := colT_false h3
  have hsum : x + y ≤ P2 := hP2 ▸ sol_sum_le ha h hz3
  have hcxy : c ∣ x + y := by
    have : c ∣ a * (x + y) := ⟨z, by rw [mul_add]; exact h⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hac.symm this
  refine ⟨hcxy, hsum, ?_⟩
  have hres := resid_sum hc hcxy
  have hrx : x % c < c := Nat.mod_lt _ (by omega)
  have hry : y % c < c := Nat.mod_lt _ (by omega)
  obtain ⟨_, fx1, fx2, fx3⟩ := colT_false h1
  obtain ⟨_, fy1, fy2, fy3⟩ := colT_false h2
  have ex := dvd_two_mul_iff (x := x) hc
  have ey := dvd_two_mul_iff (x := y) hc
  by_cases hx2 : c ∣ 2 * x
  · have hy2 : c ∣ 2 * y := by
      rw [ey]; rw [ex] at hx2; omega
    have hP12 : P2 ≤ 2 * P1 + 1 := by omega
    by_cases hax : a ∣ x
    · have hQx := fx1 hx2 hax
      by_cases hxP : x ≤ P1
      · have mx : inM1 a c P1 Q1 x := ⟨hax, hx2, hQx, hxP⟩
        by_cases hay : a ∣ y
        · have hQy := fy1 hy2 hay
          by_cases hyP : y ≤ P1
          · exact Or.inl ⟨mx, ⟨hay, hy2, hQy, hyP⟩⟩
          · exact Or.inr (Or.inl ⟨mx, by omega⟩)
        · exact Or.inr (Or.inl ⟨mx, fy2 hy2 hay⟩)
      · -- x > P1, so y must be a small blue multiple
        have hyP : y ≤ P1 := by omega
        by_cases hay : a ∣ y
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hay, hy2, fy1 hy2 hay, hyP⟩, by omega⟩))
        · have := fy2 hy2 hay; omega
    · have hxP := fx2 hx2 hax
      have hyP : y ≤ P1 := by omega
      by_cases hay : a ∣ y
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hay, hy2, fy1 hy2 hay, hyP⟩, hxP⟩))
      · have := fy2 hy2 hay; omega
  · by_cases hj : 2 * (x % c) < c
    · obtain ⟨hax, hQx⟩ := fx3 hx2 hj
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hax, hx2, hj, hQx, by omega⟩)))
    · have hy2 : ¬ c ∣ 2 * y := by
        rw [ey]; rw [ex] at hx2; omega
      have hjy : 2 * (y % c) < c := by rw [ex] at hx2; omega
      obtain ⟨hay, hQy⟩ := fy3 hy2 hjy
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hay, hy2, hjy, hQy, by omega⟩)))

end AxayCZ
