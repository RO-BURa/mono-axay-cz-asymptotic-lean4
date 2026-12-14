/-
  AxayCZ.U6Per — sums over periodic sets.
  `rs f L k = Σ_{i<k} f (L + i)`.  For a `p`-periodic weight `χ` with `0 ≤ χ ≤ 1` and
  `m = Σ_{i<p} χ i`, every window of length `p` carries `m`, a count over `[L, L + k)` is
  `m k / p` up to `m`, and a Lipschitz `h` gives
    |Σ χ h − (m/p) Σ h| ≤ σ m k + 2 m B.
-/
import Mathlib

open Finset

noncomputable section

namespace AxayU6

/-- `Σ_{i<k} f (L + i)` -/
def rs (f : ℕ → ℝ) (L k : ℕ) : ℝ := ∑ i ∈ range k, f (L + i)

lemma rs_add (f : ℕ → ℝ) (L k l : ℕ) : rs f L (k + l) = rs f L k + rs f (L + k) l := by
  unfold rs; rw [Finset.sum_range_add]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [add_assoc]

lemma rs_zero (f : ℕ → ℝ) (L : ℕ) : rs f L 0 = 0 := by simp [rs]

lemma rs_succ (f : ℕ → ℝ) (L k : ℕ) : rs f L (k + 1) = rs f L k + f (L + k) := by
  unfold rs; rw [Finset.sum_range_succ]

variable {χ : ℕ → ℝ} {p : ℕ}

lemma win_const (hχ : ∀ x, χ (x + p) = χ x) (L : ℕ) : rs χ L p = rs χ 0 p := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [← ih]; unfold rs
    have h1 := Finset.sum_range_succ (fun i => χ (L + i)) p
    have h2 := Finset.sum_range_succ' (fun i => χ (L + i)) p
    have e : χ (L + p) = χ (L + 0) := by rw [add_zero, hχ]
    have e2 : ∑ i ∈ range p, χ (L + 1 + i) = ∑ i ∈ range p, χ (L + (i + 1)) := by
      apply Finset.sum_congr rfl; intro i _; congr 1; ring
    rw [e2]; linarith

lemma rs_mul (hχ : ∀ x, χ (x + p) = χ x) (L q : ℕ) : rs χ L (q * p) = q * rs χ 0 p := by
  induction q with
  | zero => simp [rs]
  | succ q ih =>
    rw [show (q + 1) * p = q * p + p by ring, rs_add, ih, win_const hχ (L + q * p)]; push_cast; ring

lemma rs_nonneg (h0 : ∀ x, 0 ≤ χ x) (L k : ℕ) : 0 ≤ rs χ L k :=
  Finset.sum_nonneg (fun i _ => h0 _)

lemma rs_mono (h0 : ∀ x, 0 ≤ χ x) (L : ℕ) {k l : ℕ} (hkl : k ≤ l) : rs χ L k ≤ rs χ L l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [rs_add]; linarith [rs_nonneg h0 (L + k) d]

/-- **counting over any interval** -/
theorem rs_count (hp : 1 ≤ p) (hχ : ∀ x, χ (x + p) = χ x) (h0 : ∀ x, 0 ≤ χ x) (L k : ℕ) :
    |rs χ L k - rs χ 0 p / p * k| ≤ rs χ 0 p := by
  set m := rs χ 0 p
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hm0 : 0 ≤ m := rs_nonneg h0 0 p
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ k = q * p + r :=
    ⟨k / p, k % p, Nat.mod_lt _ (by omega), by rw [Nat.div_add_mod']⟩
  rw [rs_add, rs_mul hχ]
  have hpart0 : 0 ≤ rs χ (L + q * p) r := rs_nonneg h0 _ _
  have hpart1 : rs χ (L + q * p) r ≤ m := by
    have := rs_mono h0 (L + q * p) hr.le; rwa [win_const hχ] at this
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hrp : (r:ℝ) ≤ p := by exact_mod_cast hr.le
  have e : m / p * ((q * p + r : ℕ) : ℝ) = q * m + m * (r / p) := by
    push_cast; field_simp
  rw [e]
  have hrp1 : (r:ℝ) / p ≤ 1 := by rw [div_le_one hp0]; exact hrp
  have hrp0 : 0 ≤ (r:ℝ) / p := by positivity
  rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left hrp1 hm0]

/-- one window: `|Σ χ h − (m/p) Σ h| ≤ σ p m` -/
lemma win_lip (hp : 1 ≤ p) (hχ : ∀ x, χ (x + p) = χ x) (h0 : ∀ x, 0 ≤ χ x)
    {h : ℕ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (L : ℕ)
    (hl : ∀ i j, i < p → j < p → |h (L + i) - h (L + j)| ≤ σ * p) :
    |rs (fun x => χ x * h x) L p - rs χ 0 p / p * rs h L p| ≤ σ * p * rs χ 0 p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  rw [← win_const hχ L]
  unfold rs
  set A := ∑ i ∈ range p, χ (L + i) * h (L + i)
  set M := ∑ i ∈ range p, χ (L + i)
  set H := ∑ i ∈ range p, h (L + i)
  have key : A - M / p * H
      = (1 / p) * ∑ i ∈ range p, ∑ j ∈ range p, χ (L + i) * (h (L + i) - h (L + j)) := by
    have e1 : ∑ i ∈ range p, ∑ j ∈ range p, χ (L + i) * (h (L + i) - h (L + j))
        = p * A - M * H := by
      calc ∑ i ∈ range p, ∑ j ∈ range p, χ (L + i) * (h (L + i) - h (L + j))
          = ∑ i ∈ range p, ((p:ℝ) * (χ (L + i) * h (L + i)) - χ (L + i) * H) := by
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, H]; ring
        _ = p * A - M * H := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [e1]; field_simp
  rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / p)]
  calc 1 / (p:ℝ) * |∑ i ∈ range p, ∑ j ∈ range p, χ (L + i) * (h (L + i) - h (L + j))|
      ≤ 1 / p * ∑ i ∈ range p, ∑ j ∈ range p, χ (L + i) * (σ * p) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [abs_mul, abs_of_nonneg (h0 _)]
        exact mul_le_mul_of_nonneg_left (hl i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
          (h0 _)
    _ = σ * p * M := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ∀ x ∈ range p, (p:ℝ) * (χ (L + x) * (σ * p)) = (σ * p * p) * χ (L + x) := by
          intro x _; ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; field_simp; rfl

/-- **Lipschitz sums over a periodic set** -/
theorem rs_lip (hp : 1 ≤ p) (hχ : ∀ x, χ (x + p) = χ x) (h0 : ∀ x, 0 ≤ χ x)
    {h : ℕ → ℝ} {σ B : ℝ} (hσ : 0 ≤ σ) (hB0 : 0 ≤ B) (L k : ℕ)
    (hl : ∀ i j, i < k → j < k → |h (L + i) - h (L + j)| ≤ σ * |(i:ℝ) - j|)
    (hB : ∀ i, i < k → |h (L + i)| ≤ B) :
    |rs (fun x => χ x * h x) L k - rs χ 0 p / p * rs h L k| ≤ σ * k * rs χ 0 p + 2 * rs χ 0 p * B := by
  set m := rs χ 0 p
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hm0 : 0 ≤ m := rs_nonneg h0 0 p
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ k = q * p + r :=
    ⟨k / p, k % p, Nat.mod_lt _ (by omega), by rw [Nat.div_add_mod']⟩
  -- full windows
  have hfull : ∀ q', q' ≤ q →
      |rs (fun x => χ x * h x) L (q' * p) - m / p * rs h L (q' * p)| ≤ σ * (q' * p) * m := by
    intro q' hq'
    induction q' with
    | zero => simp [rs]
    | succ q' ih =>
      have ih' := ih (by omega)
      rw [show (q' + 1) * p = q' * p + p by ring, rs_add, rs_add]
      have hw := win_lip hp hχ h0 hσ (L + q' * p) (h := h) (σ := σ) (fun i j hi hj => by
        have := hl (q' * p + i) (q' * p + j) (by nlinarith) (by nlinarith)
        rw [show L + q' * p + i = L + (q' * p + i) by ring,
          show L + q' * p + j = L + (q' * p + j) by ring]
        refine this.trans ?_
        apply mul_le_mul_of_nonneg_left _ hσ
        push_cast
        rw [abs_le]; constructor
        · have : (j:ℝ) < p := by exact_mod_cast hj
          have : (0:ℝ) ≤ i := Nat.cast_nonneg i
          linarith
        · have : (i:ℝ) < p := by exact_mod_cast hi
          have : (0:ℝ) ≤ j := Nat.cast_nonneg j
          linarith)
      have e : rs (fun x => χ x * h x) L (q' * p) + rs (fun x => χ x * h x) (L + q' * p) p
          - m / p * (rs h L (q' * p) + rs h (L + q' * p) p)
          = (rs (fun x => χ x * h x) L (q' * p) - m / p * rs h L (q' * p))
            + (rs (fun x => χ x * h x) (L + q' * p) p - m / p * rs h (L + q' * p) p) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      push_cast
      nlinarith [ih', hw]
  have hf := hfull q le_rfl
  rw [rs_add, rs_add]
  -- partial window
  have hpa : |rs (fun x => χ x * h x) (L + q * p) r| ≤ m * B := by
    unfold rs
    calc |∑ i ∈ range r, χ (L + q * p + i) * h (L + q * p + i)|
        ≤ ∑ i ∈ range r, χ (L + q * p + i) * B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          have hi' := Finset.mem_range.mp hi
          rw [abs_mul, abs_of_nonneg (h0 _)]
          apply mul_le_mul_of_nonneg_left _ (h0 _)
          have := hB (q * p + i) (by omega)
          rwa [show L + (q * p + i) = L + q * p + i by ring] at this
      _ = rs χ (L + q * p) r * B := by unfold rs; rw [Finset.sum_mul]
      _ ≤ m * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          have := rs_mono h0 (L + q * p) hr.le; rwa [win_const hχ] at this
  have hpb : |m / p * rs h (L + q * p) r| ≤ m * B := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hs : |rs h (L + q * p) r| ≤ r * B := by
      unfold rs
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ range r, |h (L + q * p + i)| ≤ B := by
        intro i hi
        have := hB (q * p + i) (by have := Finset.mem_range.mp hi; omega)
        rwa [show L + (q * p + i) = L + q * p + i by ring] at this
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have hrp : (r:ℝ) ≤ p := by exact_mod_cast hr.le
    calc m / p * |rs h (L + q * p) r| ≤ m / p * (r * B) := by gcongr
      _ ≤ m / p * (p * B) := by gcongr
      _ = m * B := by field_simp
  have e : rs (fun x => χ x * h x) L (q * p) + rs (fun x => χ x * h x) (L + q * p) r
      - m / p * (rs h L (q * p) + rs h (L + q * p) r)
      = (rs (fun x => χ x * h x) L (q * p) - m / p * rs h L (q * p))
        + (rs (fun x => χ x * h x) (L + q * p) r - m / p * rs h (L + q * p) r) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h2 := abs_sub _ _ |>.trans (add_le_add hpa hpb)
  have hk : σ * ((q * p : ℕ) : ℝ) * m ≤ σ * ((q * p + r : ℕ) : ℝ) * m := by
    apply mul_le_mul_of_nonneg_right _ hm0
    apply mul_le_mul_of_nonneg_left _ hσ
    exact_mod_cast (by omega : q * p ≤ q * p + r)
  push_cast at hf hk ⊢
  linarith

/-- Gauss sum -/
lemma rs_affine (α β : ℝ) (L k : ℕ) :
    rs (fun x => α * x + β) L k = α * (k * L + k * (k - 1) / 2) + β * k := by
  induction k with
  | zero => simp [rs]
  | succ k ih => rw [rs_succ, ih]; push_cast; ring

end AxayU6
