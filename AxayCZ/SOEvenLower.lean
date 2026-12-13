/-
  AxayCZ.SOEvenLower — even c, both branches of the near-optimal structure: a near-optimal
  colouring has class cost at least `evenLow a c`. The colour-swapped branch goes through
  `col ↦ !col`, which leaves `JOC + ΣJPC` unchanged (`SOSwapC`).
-/
import AxayCZ.SOEvenStruct

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
theorem even_near_lower (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh2 : 2 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    evenLow a c ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨B, X₁, X₂, hX₁, hX₂48, hX₂, hbr⟩ :=
    even_near_full hco hch (by omega) ha34 hm col hζ0 hζ hζh hN
  rcases hbr with ⟨b, γ, hRF, hbal, hγ1, hγ2, -, -, hb53, hb48, hCQ⟩
      | ⟨b, γ, hRF, hbal, hγ1, hγ2, -, -, hb53, hb48, hCQ⟩
  · exact even_near_core hco hch hh2 ha34 hm col hX₁ hX₂48 hX₂ hRF hbal hγ1 hγ2 hb53 hb48 hCQ
  · set col' : ℕ → Bool := fun n => !col n with hcol'
    have eqc : qC a c c (c * m) col' = fun y => 1 - qC a c c (c * m) col y :=
      funext (qC_not ha2 c c (c * m) col)
    have eqh : qC a c h (c * m) col' = fun y => 1 - qC a c h (c * m) col y :=
      funext (qC_not ha2 c h (c * m) col)
    have emc : muC a c c (c * m) col' = fun y => 1 - muC a c c (c * m) col y :=
      funext (muC_not a c c (c * m) col)
    have emh : muC a c h (c * m) col' = fun y => 1 - muC a c h (c * m) col y :=
      funext (muC_not a c h (c * m) col)
    have hRF' : RedFirst (AxayC2.avg (qC a c c (c * m) col') (qC a c h (c * m) col'))
        ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)) := by
      rw [eqc, eqh]; exact hRF
    have hbal' : Q (AxayC2.avg (rd a (muC a c c (c * m) col') (qC a c c (c * m) col'))
        (rd a (muC a c h (c * m) col') (qC a c h (c * m) col'))) (2 * γ) = γ := by
      rw [eqc, eqh, emc, emh]; exact hbal
    have hCQ' : ∀ j ∈ Finset.Ico 1 h,
        CoarseQ ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col') (rC a c (c - j) (c * m) col') := by
      intro j hj
      rw [hcol', rC_not ha2, rC_not ha2]
      exact hCQ j hj
    have hd := even_near_core hco hch hh2 ha34 hm col' hX₁ hX₂48 hX₂ hRF' hbal' hγ1 hγ2
      hb53 hb48 hCQ'
    have hJ : JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
        = JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
      rw [hcol', JOC_not hco (by omega) hca ha2 col]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      exact JPC_not hco hj.1 hj.2 hca ha2 col
    rw [hJ] at hd
    exact hd

end AxayCO
