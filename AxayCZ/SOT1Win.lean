/-
  AxayCZ.SOT1Win — the T₁ loss `∫₀^m Qm` of `T1_pairs` in the ledger's window form.

  For each pair, `pair_net_win` (with `kl`, `kh` of `SOT1Conc`) and `win_fubini` give
    `∫₀^m (kl + kh) ∗ r₋ ≤ ∫₀^1 r₋(ξ)(Q₊(L − ξ) − Q₊(u − ξ)) + ∫₀^1 r₋(ξ)·min((ξ* − ξ)₊, Q kl(1))
        + (1/a)∫₀^{m−¾} (1 − μ₊(m − s))·Q(cut_{ξ*} r₋)(s) ds`,   `ξ* = u − Q₊(1)`:
  the T₂ share of the pair, the low-blue rest, and the window loss.
  `QmC_le_win` sums this over the pairs.
-/
import AxayCZ.SOT1Pairs

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {a : ℝ} {μ q f : ℝ → ℝ}

lemma kk_le (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (m : ℝ) :
    ∀ x, klF (rd a μ q) x + khF a μ m x ≤ 1 - rd a μ q x := by
  intro x
  unfold klF khF cutF winF
  have h1 := (Col.rd ha hμ hq).compl.nonneg x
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

/-- **one pair**: the kept-blue loss in window form -/
theorem pair_T1_loss (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hf : Col f)
    {m u L : ℝ} (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1) (h1u : 1 ≤ u) (huL : u ≤ L) (hL2 : 2 ≤ L) :
    ∫ ω in (0:ℝ)..m, RRx (fun x => klF (rd a μ q) x + khF a μ m x) f ω
      ≤ (∫ ξ in (0:ℝ)..1, f ξ * (Q (rd a μ q) (L - ξ) - Q (rd a μ q) (u - ξ)))
        + (∫ ξ in (0:ℝ)..1, f ξ * min (max (u - Q (rd a μ q) 1 - ξ) 0) (Q (klF (rd a μ q)) 1))
        + (1 / a) * ∫ s in (0:ℝ)..(m - 3 / 4),
            (1 - μ (m - s)) * Q (cutF (u - Q (rd a μ q) 1) f) s := by
  have hg := Col.rd ha hμ hq
  have hkl := col_klF hg
  have hkh := col_khF ha hμ m
  have hm0 : (0:ℝ) ≤ m := by linarith
  have e : ∫ ω in (0:ℝ)..m, RRx (fun x => klF (rd a μ q) x + khF a μ m x) f ω
      = ∫ ω in (0:ℝ)..m, RRx f (fun x => klF (rd a μ q) x + khF a μ m x) ω := by
    apply intervalIntegral.integral_congr; intro ω _; exact RRx_comm _ _ ω
  rw [e]
  have h := AxaySO.pair_net_win hf hkl hkh hg (kk_le ha hμ hq m) hm0 hm1 h1u huL hL2
  have ha0 : 0 < a := by linarith
  have hw1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hH : Continuous (Q (cutF (u - Q (rd a μ q) 1) f)) := continuous_Q (hf.cutF _)
  have hW := AxaySO.win_fubini (ν := fun y => 1 - μ y) hμ.compl hH (by positivity : (0:ℝ) ≤ 1 / a)
    hw1 hm
  have e2 : ∫ x in (0:ℝ)..m, khF a μ m x * Q (cutF (u - Q (rd a μ q) 1) f) (m - x)
      = ∫ x in (0:ℝ)..m, winF (3 / 4) m (fun y => 1 / a * (fun y => 1 - μ y) y) x
          * Q (cutF (u - Q (rd a μ q) 1) f) (m - x) := rfl
  rw [e2, hW] at h
  exact h

variable {κ : Type*} (S : Finset κ) (μp qp fm : κ → ℝ → ℝ)

/-- **all pairs**: `∫₀^m Qm ≤ 2Σ (T₂ share + rest + window loss)` -/
theorem QmC_le_win (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) (u L : κ → ℝ) {m : ℝ} (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1)
    (h1u : ∀ j ∈ S, 1 ≤ u j) (huL : ∀ j ∈ S, u j ≤ L j) (hL2 : ∀ j ∈ S, 2 ≤ L j) :
    ∫ ω in (0:ℝ)..m, QmC S a μp qp fm m ω
      ≤ 2 * ∑ j ∈ S, ((∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
          + (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1))
          + (1 / a) * ∫ s in (0:ℝ)..(m - 3 / 4),
              (1 - μp j (m - s)) * Q (cutF (u j - Q (rd a (μp j) (qp j)) 1) (fm j)) s) := by
  have hm0 : (0:ℝ) ≤ m := by linarith
  have ii : ∀ j ∈ S, IntervalIntegrable
      (RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j)) volume 0 m :=
    fun j hj => ii_RRx (col_kk ha (hμ j hj) (hq j hj) m) (hf j hj) hm0
  have e : ∫ ω in (0:ℝ)..m, QmC S a μp qp fm m ω
      = 2 * ∑ j ∈ S, ∫ ω in (0:ℝ)..m,
          RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j) ω := by
    unfold QmC
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum ii]
  rw [e]
  have h : ∀ j ∈ S, ∫ ω in (0:ℝ)..m,
      RRx (fun x => klF (rd a (μp j) (qp j)) x + khF a (μp j) m x) (fm j) ω
        ≤ (∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
          + (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1))
          + (1 / a) * ∫ s in (0:ℝ)..(m - 3 / 4),
              (1 - μp j (m - s)) * Q (cutF (u j - Q (rd a (μp j) (qp j)) 1) (fm j)) s :=
    fun j hj => pair_T1_loss ha (hμ j hj) (hq j hj) (hf j hj) hm hm1 (h1u j hj) (huL j hj)
      (hL2 j hj)
  have := Finset.sum_le_sum h
  linarith

end AxayCO
