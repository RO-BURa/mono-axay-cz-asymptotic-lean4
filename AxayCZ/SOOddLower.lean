/-
  AxayCZ.SOOddLower — odd c, both branches of the near-optimal structure: the class cost of a
  near-optimal colouring is at least `oddLT γ` (γ < ½) or `oddGE γ` (γ ≥ ½) for a balance point
  `γ ∈ [6/13, 54/100]`. The colour-swapped branch goes through `col ↦ !col`, which leaves
  `JOC + ΣJPC` unchanged (`SOSwapC`).
-/
import AxayCZ.SOOddStruct

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
theorem odd_near_lower (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ γ : ℝ, 6 / 13 ≤ γ ∧ γ ≤ 54 / 100
      ∧ ((γ < 1 / 2 ∧ oddLT a c h γ ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)
        ∨ (1 / 2 ≤ γ ∧ oddGE a c h γ ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)) := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨B, X₁, X₂, hX₁, hX₂, hbr⟩ := odd_near_full hco hch hc3 ha34 hm col hζ0 hζ hζh hN
  rcases hbr with ⟨b, γ, hRF, hbal, hγ1, hγ2, hk1, hk2, hb1, hb2, hCQ⟩
      | ⟨b, γ, hRF, hbal, hγ1, hγ2, hk1, hk2, hb1, hb2, hCQ⟩
  · exact ⟨γ, odd_near_core hco hch hc3 ha34 hm col hX₁ hX₂ hRF hbal hγ1 hγ2 hk1 hk2 hb1 hb2 hCQ⟩
  · set col' : ℕ → Bool := fun n => !col n with hcol'
    have eq : qC a c c (c * m) col' = fun y => 1 - qC a c c (c * m) col y :=
      funext (qC_not ha2 c c (c * m) col)
    have emu : muC a c c (c * m) col' = fun y => 1 - muC a c c (c * m) col y :=
      funext (muC_not a c c (c * m) col)
    have hRF' : RedFirst (qC a c c (c * m) col') ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)) := by
      rw [eq]; exact hRF
    have hbal' : Q (rd a (muC a c c (c * m) col') (qC a c c (c * m) col')) (2 * γ) = γ := by
      rw [eq, emu]; exact hbal
    have hCQ' : ∀ j ∈ Finset.Ico 1 (h + 1),
        CoarseQ ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col') (rC a c (c - j) (c * m) col') := by
      intro j hj
      rw [hcol', rC_not_rd ha2, rC_not_rd ha2]
      exact hCQ j hj
    obtain ⟨g1, g2, hd⟩ := odd_near_core hco hch hc3 ha34 hm col' hX₁ hX₂ hRF' hbal' hγ1 hγ2
      hk1 hk2 hb1 hb2 hCQ'
    have hJ : JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
        = JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
      rw [hcol', JOC_not hco (by omega) hca ha2 col]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      exact JPC_not hco hj.1 hj.2 hca ha2 col
    rw [hJ] at hd
    exact ⟨γ, g1, g2, hd⟩

end AxayCO
