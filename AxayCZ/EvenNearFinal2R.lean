/-
  AxayCZ.EvenNearFinal2 — the near-optimal structure for even c with the numbers the
  second-order chain needs: `a ≥ 2³⁴c⁷`, each pair has `X₂ ≤ 1/48` (`even_numbers48`),
  `X₁ ≤ 1/(128h)`, `h X₂ ≤ 1/12`, and the red-first threshold `b ∈ [48/100, 53/100]`.
-/
import AxayCZ.EvenNearStruct3
import AxayCZ.EvenNearFinalR
import AxayCZ.EvenNum48
/-
Prepared with an AI Assistant.

A copy of `AxayCZ/EvenNearFinal2.lean` in which the lemma `near_numbers` of `AllCOddNum` is named
`near_numbers_oddR`, so that these results can be imported together with `AxayCZ.CleanNear`
(which has its own `near_numbers`). Every mention of that name is changed; nothing else is.
-/


open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

set_option maxHeartbeats 4000000 in
theorem even_near_fullR {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ B X₁ X₂ : ℝ, X₁ ≤ 1 / (128 * h) ∧ X₂ ≤ 1 / 48 ∧ (h:ℝ) * X₂ ≤ 1 / 12
      ∧ ((∃ b γ, RedFirst (AxayC2.avg (qC a c c (c * m) col) (qC a c h (c * m) col))
              ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c))
            ∧ Q (AxayC2.avg (rd a (muC a c c (c * m) col) (qC a c c (c * m) col))
                (rd a (muC a c h (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ b - (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ≤ γ
            ∧ γ ≤ b + (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ∧ b ≤ 53 / 100 ∧ 48 / 100 ≤ b
            ∧ ∀ j ∈ Finset.Ico 1 h,
              CoarseQR ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
        ∨ (∃ b γ, RedFirst (AxayC2.avg (fun y => 1 - qC a c c (c * m) col y)
                (fun y => 1 - qC a c h (c * m) col y)) ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c))
            ∧ Q (AxayC2.avg (rd a (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - qC a c c (c * m) col y))
                (rd a (fun y => 1 - muC a c h (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)))
                (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ b - (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ≤ γ
            ∧ γ ≤ b + (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ∧ b ≤ 53 / 100 ∧ 48 / 100 ≤ b
            ∧ ∀ j ∈ Finset.Ico 1 h,
              CoarseQR ((a:ℝ) / c) B X₁ X₂
                (fun x => 1 - rC a c j (c * m) col x) (fun x => 1 - rC a c (c - j) (c * m) col x))) := by
  have ha30 : 2 ^ 30 * c ^ 7 ≤ a := le_trans (Nat.mul_le_mul_right _ (by norm_num)) ha34
  obtain ⟨B, e, hB5, he0, -, h2B, hBb, h1B, heτ, -, hbr⟩ :=
    even_near_struct3 hco hch hh ha30 hm col hζ0 hζ hN
  have hchr : (c:ℝ) = 2 * (h:ℝ) := by exact_mod_cast hch
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have har' : (2:ℝ) ^ 30 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha30
  have har34 : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  obtain ⟨n1, -, n3⟩ := even_numbers hchr hhr har' hζ0 hζ hζh he0 heτ h1B hB5 hBb
  have n2 := even_numbers48 hchr hhr har34 hζ0 hζ hζh he0 heτ h1B hB5 hBb
  rcases hbr with ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hb53, hb48, hP⟩
      | ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hb53, hb48, hP⟩
  · exact ⟨B, _, _, n1, n2, n3, Or.inl ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hb53, hb48,
      fun j hj => coarsePE_QR (hP j hj) le_rfl le_rfl⟩⟩
  · exact ⟨B, _, _, n1, n2, n3, Or.inr ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hb53, hb48,
      fun j hj => coarsePE_QR (hP j hj) le_rfl le_rfl⟩⟩

end AxayCO
