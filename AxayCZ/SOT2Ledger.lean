/-
  AxayCZ.SOT2Ledger — the T₂ ledger of §4.14 in one statement.

  The integrand of T₂ on `[1, L]` is split into three disjoint ranges, each paying its own
  charge, so no `ω` is used twice:
  * `[1, 7/6]`: Lemma T with cumulative windows (`lemmaTC_T2`) pays the shell losses of the
    J₋ red, up to the single top-blue term `4n·TB/a`;
  * `[7/6, 2]`: the pair count of §4.8 (`T2_ge_u` with cut `x = 1`, `u = 7/6`, `L = 2`) pays
    the pair term `2Σ∫₀¹ r₋(ξ)(Q₊(2 − ξ) − Q₊(7/6 − ξ))` used by `pair_net`;
  * `[2, L]`: lemmas L5 and L7 (`T2_ge_ext`).
-/
import AxayCZ.SOLemmaTC
import AxayCZ.SODef
import AxayCZ.SOFreeU

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

theorem T2_ledger {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {ξ ε₁ n a k TB p₀ L : ℝ} {J : ℕ} (R : ℕ → ℝ) (ha : 0 < a) (hk : 1 / 4 ≤ k)
    (hn : 0 ≤ n) (hTB0 : 0 ≤ TB) (hξ : 16 * n * k / a ≤ ξ) (hξ0 : 0 ≤ ξ)
    (htop : 2 ^ J * ξ / 2 ≤ 1 / 6) (hε : ε₁ ≤ ξ / 4)
    (hX1 : ∀ t ∈ Icc (0:ℝ) (1 / 6), t - ε₁ ≤ X (1 + t))
    (hR0 : ∀ j < J, 0 ≤ R j) (hRk : ∀ j < J, R j ≤ k * (2 ^ j * ξ))
    (hRw : ∀ j < J, ∀ t ∈ Icc (2 ^ j * ξ / 2) (2 ^ j * ξ),
      ∑ i ∈ Finset.Ico j J, R i ≤ ∑ i ∈ S, (Q (fm i) (t + 1 / 4) - Q (fm i) t))
    (hTB : ∑ i ∈ S, AxaySO.topBlue (fp i) ≤ TB)
    (hX2 : ∀ ω ∈ Icc (7 / 6 : ℝ) 2, 2 * ∑ i ∈ S, Q (fm i) 1 ≤ X ω)
    (hp : 2 ≤ p₀) (hpL : p₀ ≤ L)
    (hX3 : ∀ ω ∈ Icc (2:ℝ) L, 2 * ∑ i ∈ S, Q (fm i) ω ≤ X ω) :
    (∑ j ∈ Finset.range J, 2 * n * R j / a)
      + 2 * (∑ i ∈ S, ∫ ξ in (0:ℝ)..1, fm i ξ * (Q (fp i) (2 - ξ) - Q (fp i) (7 / 6 - ξ)))
      + 2 * (∑ i ∈ S, (Q (fm i) 1 * (Q (fp i) (L - 1) - Q (fp i) 2)
          + ∫ ξ in p₀..L, fm i ξ * Q (fp i) (L - ξ)))
      ≤ (∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp X ω) + 4 * n * TB / a := by
  have hL2 : (2:ℝ) ≤ L := hp.trans hpL
  have h1 := lemmaTC_T2 S fm fp hfm hfp hXm R ha hk hn hTB0 hξ hξ0 htop hε hX1 hR0 hRk hRw hTB
  have h2 := AxaySO.T2_ge_u S fm fp hfm hfp hXm (x := 1) (u := 7 / 6) (L := 2)
    (by norm_num) (by norm_num) (by norm_num) hX2
  have h3 := AxaySO.T2_ge_ext S fm fp hfm hfp hXm hp hpL hX3
  have i1 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 1) (L := 7 / 6) (by norm_num) (by norm_num)
  have i2 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 7 / 6) (L := 2) (by norm_num) (by norm_num)
  have i3 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 2) (L := L) (by norm_num) hL2
  have hsplit : (∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp X ω)
      = (∫ ω in (1:ℝ)..(7 / 6), AxaySO.T2f S fm fp X ω)
        + (∫ ω in (7 / 6 : ℝ)..2, AxaySO.T2f S fm fp X ω)
        + ∫ ω in (2:ℝ)..L, AxaySO.T2f S fm fp X ω := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  have e2 : (∫ ω in (7 / 6 : ℝ)..2, AxaySO.T2f S fm fp X ω)
      = ∫ ω in (7 / 6 : ℝ)..2, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := rfl
  have e3 : (∫ ω in (2:ℝ)..L, AxaySO.T2f S fm fp X ω)
      = ∫ ω in (2:ℝ)..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := rfl
  rw [hsplit, e2, e3]
  linarith

end AxayCO
