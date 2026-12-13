/-
  AxayCZ.SOEps2Even — the T₂ ledger conditions for even `c`.

  For even `c` the two self classes enter through their average `r̄ = avg r₀ r_h`, and the
  linear part of T₂ is `B_S − R_S = 2(ω − 2Q̄(ω)) = −2 Pf r̄ ω`.
  * `avg_rd`: the average of two `rd`'s is the `rd` of the averages, so `F_le` and the odd
    lemmas apply to `r̄` directly.
  * `hX_low_even`: `t − 2ε₁ ≤ −2 Pf r̄ (1 + t)` on `[0, 1/6]` (the factor 2 only doubles `ε₁`).
  * `hX_mid_even`: the middle range needs only `ΣQ₋(1) ≤ 1/6 − ε₂` (twice the room of odd `c`).
  * `eps2_small7`: `ε₂ ≤ 7/100` under the near-optimal structure (threshold `b ≤ 53/100`).
  * `hX_mid_near_even`: with `ΣQ₋(1) ≤ 1/12` (`even_numbers`, already certified) the middle
    range condition holds; no strengthening of the structure numbers is needed for even `c`.
  * `slope_edge_even`: the edge case of the ledger with `ε₁` doubled
    (`(2γ − 1)₊ + 2F ≥ 1/48`), paid by the kept far-red term `(γ/2)g` (`a ≥ 384k`).
-/
import AxayCZ.SOEps2
import AxayCZ.SOLedgerEdge

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

theorem avg_rd (a : ℝ) (μ0 q0 μ1 q1 : ℝ → ℝ) :
    AxayC2.avg (rd a μ0 q0) (rd a μ1 q1) = rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1) := by
  funext x; unfold AxayC2.avg rd; ring

theorem eps2_small7 {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) {a Λ b e γ κ : ℝ}
    (ha : 1000 ≤ a) (hΛ : 4 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ) (hb : b ≤ 53 / 100) (hκ : κ ≤ 1 / 1000) (he : e ≤ 1 / 1000) :
    max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) 2 - Q (rd a μ q) (2 * γ)) ≤ 7 / 100 := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  obtain ⟨hb0, hbY, hRe⟩ := hRF
  have hF := F_le hμ hq ha1 (u := 2 * γ) (U := 2) (V := Λ / 2) (by linarith) (by linarith)
  have hQb : Q q b ≤ b := Q_le hq hb0
  have hint : ∫ s in (2 * γ)..(Λ / 2), q s ≤ e := by
    rw [← Q_sub hq]
    have := Q_mono hq hb2γ
    linarith
  have hint0 : 0 ≤ ∫ s in (2 * γ)..(Λ / 2), q s := by
    rw [← Q_sub hq]; linarith [Q_mono hq (show 2 * γ ≤ Λ / 2 by linarith)]
  have hk0 : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  have hk : 1 - 1 / a ≤ 1 := by
    have : 0 ≤ 1 / a := by positivity
    linarith
  have h1 : (1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s ≤ e := by nlinarith
  have h2 : (2 - 2 * γ) / a ≤ 2 / 1000 := by
    rw [div_le_iff₀ ha0]
    have hγ0 : 0 ≤ γ := by linarith
    nlinarith
  have hm : max (2 * γ - 1) 0 ≤ 62 / 1000 := by
    apply max_le <;> linarith
  linarith

theorem hX_low_even {r : ℝ → ℝ} (hr : Col r) {γ : ℝ} (hbal : Q r (2 * γ) = γ) :
    ∀ t ∈ Icc (0:ℝ) (1 / 6),
      t - 2 * (max (2 * γ - 1) 0 + 2 * (Q r (7 / 6) - Q r (2 * γ))) ≤ 2 * -Pf r (1 + t) := by
  intro t ht
  have h := X_tail hr hbal (t := t) (U := 7 / 6) (by linarith [ht.2])
  linarith [ht.1]

theorem hX_mid_even {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) {r : ℝ → ℝ} (hr : Col r)
    {γ : ℝ} (hbal : Q r (2 * γ) = γ)
    (hP : ∑ i ∈ S, Q (fm i) 1 ≤ 1 / 6 - (max (2 * γ - 1) 0 + 2 * (Q r 2 - Q r (2 * γ)))) :
    ∀ ω ∈ Icc (7 / 6 : ℝ) 2, 2 * ∑ i ∈ S, Q (fm i) 1 ≤ 2 * -Pf r ω := by
  intro ω hω
  have h2 := X_tail hr hbal (t := ω - 1) (U := 2) (by linarith [hω.2])
  rw [show 1 + (ω - 1) = ω by ring] at h2
  linarith [hω.1]

theorem hX_mid_near_even {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ)
    {μ0 q0 μ1 q1 : ℝ → ℝ} (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a Λ b e γ κ : ℝ}
    (ha : 1000 ≤ a) (hΛ : 4 ≤ Λ) (hRF : RedFirst (AxayC2.avg q0 q1) (Λ / 2) b e)
    (hbal : Q (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) (2 * γ) = γ) (hγ1 : γ ≤ 3 / 5)
    (hb2γ : b ≤ 2 * γ) (hγb : γ - b ≤ κ) (hb : b ≤ 53 / 100) (hκ : κ ≤ 1 / 1000)
    (he : e ≤ 1 / 1000) (hP : ∑ i ∈ S, Q (fm i) 1 ≤ 1 / 12) :
    ∀ ω ∈ Icc (7 / 6 : ℝ) 2,
      2 * ∑ i ∈ S, Q (fm i) 1 ≤ 2 * -Pf (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) ω := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hμ := AxayC2.Col.avg hμ0 hμ1
  have hq := AxayC2.Col.avg hq0 hq1
  rw [avg_rd] at hbal ⊢
  apply hX_mid_even S fm (Col.rd ha1 hμ hq) hbal
  have := eps2_small7 hμ hq ha hΛ hRF hγ1 hb2γ hγb hb hκ he
  linarith

theorem slope_edge_even {a k n γ F U g : ℝ} (hk : 1 ≤ k) (ha : 384 * k ≤ a)
    (hn0 : 0 ≤ n) (hn : n ≤ k / 4) (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g)
    (hε : 1 / 48 ≤ max (2 * γ - 1) 0 + 2 * F)
    (hF : F ≤ (U - 2 * γ) / a + g) (hU : U - 2 * γ ≤ 1 / 2) :
    slopeR a n γ ≤ γ / 2 * g := by
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have hgγ : 0 ≤ γ / 2 * g := by positivity
  rcases le_or_gt (1 / 96) (max (2 * γ - 1) 0) with h | h
  · have h2n : 2 * n / a ≤ max (2 * γ - 1) 0 / 8 := by
      rw [div_le_iff₀ ha0]
      have : 2 * n ≤ k / 2 := by linarith
      nlinarith
    have : max (2 * n / a - max (2 * γ - 1) 0 / 8) 0 = 0 := max_eq_right (by linarith)
    unfold slopeR; rw [this]; simp; exact hgγ
  · have hF1 : 1 / 192 < F := by linarith
    have hUa : (U - 2 * γ) / a ≤ 1 / 768 := by
      rw [div_le_iff₀ ha0]; nlinarith
    have hg1 : 1 / 256 ≤ g := by linarith
    have hS := slopeR_le (γ := γ) ha0 hn0
    have hn2 : n ^ 2 ≤ k ^ 2 / 16 := by nlinarith
    have hka : 32 * n ^ 2 / a ^ 2 ≤ 1 / 1280 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have : 1 / 1280 ≤ γ / 2 * g := by nlinarith
    linarith

end AxayCO
