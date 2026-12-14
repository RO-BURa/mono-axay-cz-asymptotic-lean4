/-
  AxayCZ.EvenNearFinal — **the near-optimal structure for even c with explicit numbers.**
  Same setting as `even_near_struct`, with one more smallness condition
  `h · ζ (c − 1) ≤ 1/30`.  Then (after possibly swapping all colours) the average of the two
  self classes is red-first on `[0, Λ/2]` with a balance point `γ ∈ [2/5, 3/5]` near the
  threshold, and every residue pair has the coarse dichotomy with `X₁ ≤ 1/(128 h)`,
  `X₂ ≤ 45/1000`, `h X₂ ≤ 1/12`.  There are `h − 1` pairs, so `ε* ≤ 1/64`, `(P2′)`, `(P2″)`.
-/
import AxayCZ.EvenNearStruct
import AxayCZ.EvenNum
import AxayCZ.AllCOddNear5R
/-
Prepared with an AI Assistant.

A copy of `AxayCZ/EvenNearFinal.lean` in which the lemma `near_numbers` of `AllCOddNum` is named
`near_numbers_oddR`, so that these results can be imported together with `AxayCZ.CleanNear`
(which has its own `near_numbers`). Every mention of that name is changed; nothing else is.
-/


open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

lemma coarsePE_QR {Λ e B d Pm X₁ X₂ : ℝ} {rj rk : ℝ → ℝ} (hP : CoarsePE Λ e B d Pm rj rk)
    (h1 : 2 * (2 * B / Λ) + 2 * e + 24 * Pm / Λ ≤ X₁)
    (h2 : 2 * d + 4 * e + 5 * (2 * B / Λ) + (5 / 2 + 24 * Pm) / Λ ≤ X₂) :
    CoarseQR Λ B X₁ X₂ rj rk := by
  rcases hP with ⟨p, q, r⟩ | ⟨p, q, r⟩
  · exact Or.inl ⟨p, q.trans h1, r.trans h2⟩
  · exact Or.inr ⟨p, q.trans h1, r.trans h2⟩

set_option maxHeartbeats 4000000 in
theorem even_near_finalR {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha : 2 ^ 30 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ B X₁ X₂ : ℝ, 2 * B ≤ 1 + 1 / 20 ∧ X₁ ≤ 1 / (128 * h) ∧ X₂ ≤ 45 / 1000
      ∧ (h:ℝ) * X₂ ≤ 1 / 12
      ∧ ((∃ b γ, RedFirst (AxayC2.avg (qC a c c (c * m) col) (qC a c h (c * m) col))
              ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c))
            ∧ Q (AxayC2.avg (rd a (muC a c c (c * m) col) (qC a c c (c * m) col))
                (rd a (muC a c h (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ b - (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ≤ γ
            ∧ γ ≤ b + (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a)
            ∧ ∀ j ∈ Finset.Ico 1 h,
              CoarseQR ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
        ∨ (∃ b γ, RedFirst (AxayC2.avg (fun y => 1 - qC a c c (c * m) col y)
                (fun y => 1 - qC a c h (c * m) col y)) ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c))
            ∧ Q (AxayC2.avg (rd a (fun y => 1 - muC a c c (c * m) col y) (fun y => 1 - qC a c c (c * m) col y))
                (rd a (fun y => 1 - muC a c h (c * m) col y) (fun y => 1 - qC a c h (c * m) col y)))
                (2 * γ) = γ
            ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
            ∧ b - (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a) ≤ γ
            ∧ γ ≤ b + (2 * (2 * c / ((a:ℝ) / c)) + 2 * b / a)
            ∧ ∀ j ∈ Finset.Ico 1 h,
              CoarseQR ((a:ℝ) / c) B X₁ X₂
                (fun x => 1 - rC a c j (c * m) col x) (fun x => 1 - rC a c (c - j) (c * m) col x))) := by
  obtain ⟨B, e, hB5, he0, -, h2B, hBb, h1B, heτ, -, hbr⟩ :=
    even_near_struct hco hch hh ha hm col hζ0 hζ hN
  have hchr : (c:ℝ) = 2 * (h:ℝ) := by exact_mod_cast hch
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have har' : (2:ℝ) ^ 30 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha
  obtain ⟨n1, n2, n3⟩ := even_numbers hchr hhr har' hζ0 hζ hζh he0 heτ h1B hB5 hBb
  rcases hbr with ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hP⟩ | ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2, hP⟩
  · exact ⟨B, _, _, h2B, n1, n2, n3, Or.inl ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2,
      fun j hj => coarsePE_QR (hP j hj) le_rfl le_rfl⟩⟩
  · exact ⟨B, _, _, h2B, n1, n2, n3, Or.inr ⟨b, γ, hRF, hγ, hγ1, hγ2, hg1, hg2,
      fun j hj => coarsePE_QR (hP j hj) le_rfl le_rfl⟩⟩

end AxayCO
