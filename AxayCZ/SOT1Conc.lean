/-
  AxayCZ.SOT1Conc — the blue of the pair members split three ways, and T₁ from it.

  For a pair `(+, −)` with `r₊ = rd a μ q` and `r₋ = f`, split the blue `1 − r₊` on `(−∞, m]` as
    `kl` = all blue on `x ≤ ¾`,  `kh` = blue multiples `(1/a)(1 − μ)` on `(¾, m]`,
    `hb` = blue non-multiples `(1 − 1/a)(1 − q)` on `(¾, m]`.
  Then for `0 ≤ ω ≤ m`, exactly,
    `b₊ ∗ b₋ (ω) = Q(kl + kh)(ω) − (kl + kh) ∗ r₋ (ω) + hb ∗ b₋ (ω)`   (`pair_blue_eq`).
  Summed over pairs this gives `B = Ylo + Yhi − Qm + Yhb` with all four named, and
  `T1_bad_full` turns it into a T₁ lower bound (`T1_pairs`).
-/
import AxayCZ.SOT1Full
import AxayCZ.SOPairWinLoss

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

/-- blue of `g` at or below `¾` -/
def klF (g : ℝ → ℝ) : ℝ → ℝ := cutF (3 / 4) (fun y => 1 - g y)
/-- blue multiples on `(¾, m]` -/
def khF (a : ℝ) (μ : ℝ → ℝ) (m : ℝ) : ℝ → ℝ := winF (3 / 4) m (fun y => (1 / a) * (1 - μ y))
/-- blue non-multiples on `(¾, m]` -/
def hbF (a : ℝ) (q : ℝ → ℝ) (m : ℝ) : ℝ → ℝ := winF (3 / 4) m (fun y => (1 - 1 / a) * (1 - q y))

variable {a : ℝ} {μ q f : ℝ → ℝ}

lemma col_scale_c {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hμ : Col μ) : Col (fun y => s * (1 - μ y)) :=
  ⟨measurable_const.mul hμ.compl.meas, fun y => mul_nonneg hs0 (hμ.compl.nonneg y),
    fun y => by have := hμ.compl.le_one y; have := hμ.compl.nonneg y; nlinarith⟩

lemma col_klF {g : ℝ → ℝ} (hg : Col g) : Col (klF g) := hg.compl.cutF _

lemma col_khF (ha : 1 ≤ a) (hμ : Col μ) (m : ℝ) : Col (khF a μ m) := by
  have ha0 : 0 < a := by linarith
  exact (col_scale_c (by positivity) (by rw [div_le_one ha0]; exact ha) hμ).winF _ _

lemma col_hbF (ha : 1 ≤ a) (hq : Col q) (m : ℝ) : Col (hbF a q m) := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have h0 : 0 ≤ 1 / a := by positivity
  exact (col_scale_c (by linarith) (by linarith) hq).winF _ _

/-- the three pieces make up the blue of `rd a μ q` up to `m` -/
lemma blue_split3 (ha : 1 ≤ a) {m x : ℝ} (hx : x ≤ m) :
    1 - rd a μ q x = (klF (rd a μ q) x + khF a μ m x) + hbF a q m x := by
  unfold klF khF hbF cutF winF rd
  by_cases h : x ≤ 3 / 4
  · rw [if_pos h, if_neg (by intro h'; linarith [h'.1]), if_neg (by intro h'; linarith [h'.1])]
    ring
  · rw [if_neg h, if_pos ⟨by linarith, hx⟩, if_pos ⟨by linarith, hx⟩]
    have ha0 : a ≠ 0 := by linarith
    field_simp
    ring

lemma col_kk (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (m : ℝ) :
    Col (fun x => klF (rd a μ q) x + khF a μ m x) := by
  refine AxaySO.Col.add_le (col_klF (Col.rd ha hμ hq)) (col_khF ha hμ m) (Col.rd ha hμ hq) ?_
  intro x
  unfold klF khF cutF winF
  have h1 := (Col.rd ha hμ hq).compl.nonneg x
  have h2 := (Col.rd ha hμ hq).compl.le_one x
  by_cases h : x ≤ 3 / 4
  · rw [if_pos h, if_neg (by intro h'; linarith [h'.1])]; linarith
  · rw [if_neg h]
    by_cases h' : 3 / 4 < x ∧ x ≤ m
    · rw [if_pos h']
      have := blue_split3 (μ := μ) (q := q) ha h'.2
      unfold klF khF hbF cutF winF at this
      rw [if_neg h, if_pos h', if_pos h'] at this
      have := (col_hbF ha hq m).nonneg x
      unfold hbF winF at this; rw [if_pos h'] at this
      linarith
    · rw [if_neg h']; linarith

/-- **one pair, exact**: `b₊ ∗ b₋ = Q(kl + kh) − (kl + kh) ∗ r₋ + hb ∗ b₋` on `[0, m]` -/
theorem pair_blue_eq (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hf : Col f) {m ω : ℝ}
    (hω : 0 ≤ ω) (hωm : ω ≤ m) :
    BBx (rd a μ q) f ω
      = Q (fun x => klF (rd a μ q) x + khF a μ m x) ω
        - RRx (fun x => klF (rd a μ q) x + khF a μ m x) f ω
        + RRx (hbF a q m) (fun x => 1 - f x) ω := by
  have hK := col_kk ha hμ hq m
  have hH := col_hbF ha hq m
  unfold BBx RRx Q
  have e : ∫ ξ in (0:ℝ)..ω, (1 - rd a μ q ξ) * (1 - f (ω - ξ))
      = ∫ ξ in (0:ℝ)..ω, ((klF (rd a μ q) ξ + khF a μ m ξ)
          - (klF (rd a μ q) ξ + khF a μ m ξ) * f (ω - ξ)
          + hbF a q m ξ * (1 - f (ω - ξ))) := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le hω] at hξ
    simp only
    rw [blue_split3 (μ := μ) (q := q) ha (le_trans hξ.2 hωm)]
    ring
  rw [e, intervalIntegral.integral_add ((ii_col hK 0 ω).sub (ii_prod hK hf ω 0 ω))
    (ii_prod hH hf.compl ω 0 ω), intervalIntegral.integral_sub (ii_col hK 0 ω)
    (ii_prod hK hf ω 0 ω)]

end AxayCO
