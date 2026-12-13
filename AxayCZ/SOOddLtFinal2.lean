/-
  AxayCZ.SOOddLtFinal2 — `odd_total_lt_final` without the hypothesis `E λ r ≤ 1`.
  Original note: odd c, `γ < ½`, final form: for `a ≥ 8c(c + 2)` the count is at least the
  main term plus `δ²/(2c²)`, `δ = ½ − γ`, with no hypothesis on the far J₊ colour.
-/
import AxayCZ.SOSelfSideLtB2
import AxayCZ.SOKeepPos

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
/-- **odd c, γ < ½, final.** -/
theorem odd_total_lt_final2 (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (ha8 : 8 * (c:ℝ) * (c + 2) ≤ a) (col σ : ℕ → Bool) {γ x₁ : ℝ}
    (hγ0 : 2 / 5 ≤ γ) (hγ : γ < 1 / 2) (hδ : 1 / 2 - γ ≤ γ / 12)
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rC a c c (c * m) col) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col s) ≤ γ / 8)
    (hG : Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) ≤ γ + 1)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (2 * γ) ω ≤ Pf (rC a c c (c * m) col) ω)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 (h + 1), (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1
        ≤ -Pf (rC a c c (c * m) col) ω)
    :
    γ ^ 2 / ((a:ℝ) * (2 * ((a:ℝ) / c) + 1))
        + ((c:ℝ) - 1) / 2 * ((c:ℝ) * (2 * γ) ^ 2 / ((a:ℝ) * (2 * a + c)))
        - (h:ℝ) * ((c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * (2 * γ) / (2 * a + c)
            + 64 * h * ((c:ℝ) * (2 * γ) / (2 * a + c)) / c) ^ 2 / 2))
        + (1 / 2 - γ) ^ 2 / (2 * (c:ℝ) ^ 2)
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have T := odd_total_lt_B2 hco hch hca ha2 hm hh ha200 col σ hγ0 hγ hδ hbal hY hβs hg hG
    hx₁0 hx₁ hlow hε hQf hX2
  have hc1N : 1 ≤ c := by omega
  have hcR : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hq0 : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hΛ : 2 * γ ≤ (a:ℝ) / c / 2 := by
    have hc0 : (0:ℝ) < c := by linarith
    rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
  have hg0 : 0 ≤ (1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col s :=
    mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg hΛ (fun s _ => hq0.nonneg s))
  have hA0 : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), max (Q (rC a c j (c * m) col) 1
      + Q (rC a c (c - j) (c * m) col) 1 - 1) 0 := Finset.sum_nonneg (fun j _ => le_max_right _ _)
  have K := keep_pos (a := (a:ℝ)) (c := (c:ℝ)) (h := (h:ℝ)) (γ := γ) (δ := 1 / 2 - γ) hcR hh1 ha8
    (by linarith) hδ hg0 hA0
  linarith

end AxayCO
