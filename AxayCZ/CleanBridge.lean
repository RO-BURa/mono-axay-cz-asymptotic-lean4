import AxayCZ.CleanMultiDisc
import AxayCZ.AllCOddNear6R
import AxayCZ.EvenNearFinal2R

/-!
Prepared with an AI Assistant.

# From the ledger bound to the cleaning of all classes at once

`odd_near_fullR` / `even_near_fullR` (structure of a near-optimal colouring) give the
hypotheses `RedFirst`, the bounds on `b`, and the coarse bracket data `CoarseQR` for every
pair of classes, in a red-first or a blue-first form. `disc_clean_odd_all(B)` /
`disc_clean_even_all(B)` take exactly these data (with `CoarseQc`, which has the same body as
`CoarseQR`) and give the cleaning statement: there is one class per pair such that any
recolouring confined to the top class and those classes, moving only beyond the given
cut-offs, does not raise the cost.

Here the two are joined, so that the cleaning depends only on the ledger bound `hN`
(together with the smallness condition `hζh`).
-/

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

namespace AxayCO

theorem odd_clean_from_near {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    (∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col x = true → col' x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c T, x % c = s % c) →
        (∀ s ∈ insert c T, ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 10 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)
    ∨ (∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col' x = true → col x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c T, x % c = s % c) →
        (∀ s ∈ insert c T, ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 10 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col) := by
  obtain ⟨B, X₁, X₂, hX1, hX2, hcase⟩ :=
    odd_near_fullR hco hch hc3 ha34 hm col hζ0 hζ hζh hN
  rcases hcase with ⟨b, γ, hRF, -, -, -, -, -, hb48, hb53, hCQ⟩ |
      ⟨b, γ, hRF, -, -, -, -, -, hb48, hb53, hCQ⟩
  · left
    exact disc_clean_odd_all (B := fun _ => B) hco hch hc3 ha34 m hm col hζ0 hζ hN hRF hb48 hb53
      hX1 hX2 (fun j hj => hCQ j hj)
  · right
    exact disc_clean_odd_allB (B := fun _ => B) hco hch hc3 ha34 m hm col hζ0 hζ hN hRF hb48 hb53
      hX1 hX2 (fun j hj => hCQ j hj)

theorem even_clean_from_near {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    (∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 h, j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col x = true → col' x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c (insert h T), x % c = s % c) →
        (∀ s ∈ insert c (insert h T), ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (∀ ξ, rC a c c (c * m) col' ξ - rC a c c (c * m) col ξ = rC a c h (c * m) col' ξ - rC a c h (c * m) col ξ) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 20 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)
    ∨ (∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 h, j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col' x = true → col x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c (insert h T), x % c = s % c) →
        (∀ s ∈ insert c (insert h T), ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (∀ ξ, rC a c c (c * m) col ξ - rC a c c (c * m) col' ξ = rC a c h (c * m) col ξ - rC a c h (c * m) col' ξ) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 20 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col) := by
  obtain ⟨B, X₁, X₂, hX1, hX2, -, hcase⟩ :=
    even_near_fullR hco hch hh ha34 hm col hζ0 hζ hζh hN
  rcases hcase with ⟨b, γ, hRF, -, -, -, -, -, hb53, hb48, hCQ⟩ |
      ⟨b, γ, hRF, -, -, -, -, -, hb53, hb48, hCQ⟩
  · left
    exact disc_clean_even_all (B := fun _ => B) hco hch hh ha34 m hm col hζ0 hζ hN hRF hb48 hb53
      hX1 hX2 (fun j hj => hCQ j hj)
  · right
    exact disc_clean_even_allB (B := fun _ => B) hco hch hh ha34 m hm col hζ0 hζ hN hRF hb48 hb53
      hX1 hX2 (fun j hj => hCQ j hj)

/-- Cleaning keeps a colouring near-optimal: if the cleaned colouring costs no more and the
first one costs at most `Φ`, the ledger of the cleaned one is at most `Φ`. -/
theorem near_after_clean_odd {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col col' : ℕ → Bool) {Φ : ℝ}
    (hcost : JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)
    (hΦ : JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col ≤ Φ) :
    (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col') (qC a c c (c * m) col')
          (muC a c c (c * m) col') (qC a c c (c * m) col') (ccG a c m col')
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col')
          (muC a c (c - j) (c * m) col') (ccG a c m col') (rC a c c (c * m) col')
          (rC a c j (c * m) col') (rC a c (c - j) (c * m) col')
        ≤ Φ := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  exact (tot_ge_ledger hco hch hca ha2 hm col').trans (hcost.trans hΦ)

/-- Even `c`: the same with the even ledger. -/
theorem near_after_clean_even {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h)
    (hh : 1 ≤ h) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col col' : ℕ → Bool) {Φ : ℝ}
    (hcost : JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)
    (hΦ : JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col ≤ Φ) :
    (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col') (qC a c c (c * m) col')
          (muC a c h (c * m) col') (qC a c h (c * m) col') (ccG a c m col')
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col')
          (muC a c (c - j) (c * m) col') (ccG a c m col') (rC a c c (c * m) col')
          (rC a c h (c * m) col') (rC a c j (c * m) col') (rC a c (c - j) (c * m) col')
          (muC a c c (c * m) col') (muC a c h (c * m) col')
        ≤ Φ := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  exact (tot_ge_ledgerE2 hco hch hh hca ha2 hm col').trans (hcost.trans hΦ)

end AxayCO
