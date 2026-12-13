/-
  AxayCZ.SOT1Ledger — T₁ of the actual object (odd c) in the pieces the ledgers read.

  With the orientation `σ` of `SOT1Tot` (`+` = `pl j`, `−` = `mn j`), `r₊ = rd a μ₊ q₊`,
  `r₋ = r_{mn j}`, `3/4 ≤ m ≤ 1`, and per pair `1 ≤ u_j ≤ L_j`, `2 ≤ L_j`:
    T₁ ≥ ∫₀^m (Ylo + Yhi) − 2Σ_j [T₂ share_j + rest_j + (1/a)·window loss_j]
         − x₁Yx − 8(ε − (2γ − m)/8)₊² − 8(Yh − (2γ − m)/8)₊² − (4/3)∫_γ^m ρ
         + ∫_γ^m min(2(1 − 1/a)·highBlue(ω), (2γ − ω)/12) − 2Σ_j ∫_γ^m Q₋((ω − ¾)₊).
  The last term is the high blue of `+` against the red of `−` near 0 (`SOT1HB`).
-/
import AxayCZ.SOT1Tot
import AxayCZ.SOT1Win
import AxayCZ.SOT1HB

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- multiple colour of the `+` member -/
def μpC (a c m : ℕ) (col σ : ℕ → Bool) : ℕ → ℝ → ℝ := fun j => muC a c (plC c σ j) (c * m) col
/-- non-multiple part of the `+` member -/
def qpC (a c m : ℕ) (col σ : ℕ → Bool) : ℕ → ℝ → ℝ := fun j => qC a c (plC c σ j) (c * m) col
/-- density of the `−` member -/
def fmC (a c m : ℕ) (col σ : ℕ → Bool) : ℕ → ℝ → ℝ := fun j => rC a c (mnC c σ j) (c * m) col

variable {a c h m : ℕ}

/-- **T₁ in ledger pieces.** -/
theorem T1_ledger (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col σ : ℕ → Bool) {ρ : ℝ → ℝ} {γ mm x₁ ε Yh Yx : ℝ} (u L : ℕ → ℝ)
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ mm) (hm2 : mm ≤ 2 * γ) (hm34 : 3 / 4 ≤ mm)
    (hm1 : mm ≤ 1)
    (h1u : ∀ j ∈ Finset.Ico 1 (h + 1), 1 ≤ u j) (huL : ∀ j ∈ Finset.Ico 1 (h + 1), u j ≤ L j)
    (hL2 : ∀ j ∈ Finset.Ico 1 (h + 1), 2 ≤ L j)
    (iρ : IntervalIntegrable ρ volume γ mm)
    (hYx : ∀ ω ∈ Icc 0 x₁, YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) mm ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) mm ω ≤ Pf (rC a c c (c * m) col) ω)
    (hYlo : ∀ ω ∈ Icc γ mm,
      YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω ≤ ε)
    (hYhi : ∀ ω ∈ Icc γ mm, YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) mm ω ≤ Yh)
    (hP : ∀ ω ∈ Icc γ mm, Pf (rC a c c (c * m) col) ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ mm, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ mm, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..mm,
        (YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω
          + YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) mm ω))
      - 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
          ((∫ ξ in (0:ℝ)..1, fmC a c m col σ j ξ
              * (Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) (L j - ξ)
                - Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) (u j - ξ)))
          + (∫ ξ in (0:ℝ)..1, fmC a c m col σ j ξ
              * min (max (u j - Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) 1 - ξ) 0)
                (Q (klF (rd a (μpC a c m col σ j) (qpC a c m col σ j))) 1))
          + (1 / (a:ℝ)) * ∫ s in (0:ℝ)..(mm - 3 / 4), (1 - μpC a c m col σ j (mm - s))
              * Q (cutF (u j - Q (rd a (μpC a c m col σ j) (qpC a c m col σ j)) 1)
                  (fmC a c m col σ j)) s)
      - x₁ * Yx - 8 * (max (ε - (2 * γ - mm) / 8) 0) ^ 2 - 8 * (max (Yh - (2 * γ - mm) / 8) 0) ^ 2
      - (4 / 3) * (∫ ω in γ..mm, ρ ω)
      + (∫ ω in γ..mm, min (2 * (1 - 1 / (a:ℝ)) * highBlue (Finset.Ico 1 (h + 1))
            (qpC a c m col σ) ω) ((2 * γ - ω) / 12))
      - 2 * ∑ j ∈ Finset.Ico 1 (h + 1), ∫ ω in γ..mm, Q (fmC a c m col σ j) (max (ω - 3 / 4) 0)
      ≤ ∫ ω in (0:ℝ)..1, min (max (RR (rC a c c (c * m) col) ω - BB (rC a c c (c * m) col) ω) 0)
          (∑ j ∈ Finset.Ico 1 (h + 1),
            2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  set S := Finset.Ico 1 (h + 1)
  have hμ : ∀ j ∈ S, Col (μpC a c m col σ j) := fun j _ => col_muC a c _ _ col
  have hq : ∀ j ∈ S, Col (qpC a c m col σ j) := fun j hj =>
    col_qC hco (plC_mem hch σ hj).1 (plC_mem hch σ hj).2 hca ha2 _ col
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_mem hch σ hj).1 (mnC_mem hch σ hj).2 hca ha2 _ col
  have hγ0 : 0 ≤ γ := le_trans hx₁0 hx₁γ
  have T : (∫ ω in (0:ℝ)..mm, (YloC S a (μpC a c m col σ) (qpC a c m col σ) ω
          + YhiC S a (μpC a c m col σ) mm ω))
        - (∫ ω in (0:ℝ)..mm, QmC S a (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) mm ω)
        - x₁ * Yx - 8 * (max (ε - (2 * γ - mm) / 8) 0) ^ 2
        - 8 * (max (Yh - (2 * γ - mm) / 8) 0) ^ 2
        - (4 / 3) * (∫ ω in γ..mm, ρ ω)
        + (∫ ω in γ..mm, min (YhbC S a (qpC a c m col σ) (fmC a c m col σ) mm ω)
            ((2 * γ - ω) / 12))
      ≤ ∫ ω in (0:ℝ)..1, min (max (RR (rC a c c (c * m) col) ω - BB (rC a c c (c * m) col) ω) 0)
          (∑ j ∈ S, 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
    T1_tot (m := m) hco hch hca ha2 col σ hx₁0 hx₁γ hγm hm2 hm1 iρ hYx hlow hYlo hYhi hP
      hρ0 hρD
  have W := QmC_le_win S (μpC a c m col σ) (qpC a c m col σ) (fmC a c m col σ) ha1 hμ hq hf u L
    hm34 hm1 h1u huL hL2
  have H := HB_gain_conc S (qpC a c m col σ) (fmC a c m col σ) ha1 hq hf hγ0 hγm hm2
  linarith

end AxayCO
