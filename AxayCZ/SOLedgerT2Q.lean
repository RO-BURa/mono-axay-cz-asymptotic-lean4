import AxayCZ.SOLedgerT2
import AxayCZ.SOShellLedgerQ
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOLedgerT2 — the window ledger and the T₂ ledger sharing one T₂.

  `lemmaRT_shells` spends `∫₁^{7/6} T2f` on the shells; the pair count of §4.8 spends
  `∫_{7/6}^2 T2f` (`T2_ge_u`) and L5/L7 spend `∫₂^L T2f` (`T2_ge_ext`). The three ranges are
  adjacent, so the slope term and both pair charges are paid together by `∫₁^L T2f` once.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

theorem ledger_T2 {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm fp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hfp : ∀ j, Col (fp j))
    {X : ℝ → ℝ} (hXm : Measurable X)
    {a k t₀ U F g Z TB NA δm HB DEF γ D p₀ L : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g) (hZ : 0 ≤ Z) (hF0 : 0 ≤ F) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hU : U - 2 * γ ≤ 1 / 2) (hF : F ≤ (U - 2 * γ) / a + g)
    (hX : ∀ t ∈ Icc (0:ℝ) (1 / 4), t - (max (2 * γ - 1) 0 + 2 * F) ≤ X (1 + t))
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * F))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a) (4 * (max (2 * γ - 1) 0 + 2 * F)))
    (hTBS : ∑ j ∈ S, AxaySO.topBlue (fp j) ≤ TB)
    (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) 
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ S, Q (fm j) 1 ≤ X ω)
    (hp : 2 ≤ p₀) (hpL : p₀ ≤ L)
    (hX3 : ∀ ω ∈ Icc (2:ℝ) L, 2 * ∑ j ∈ S, Q (fm j) ω ≤ X ω) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (fp j) (2 - ξ) - Q (fp j) (5 / 4 - ξ)))
      + 2 * (∑ j ∈ S, (Q (fm j) 1 * (Q (fp j) (L - 1) - Q (fp j) 2)
          + ∫ ξ in p₀..L, fm j ξ * Q (fp j) (L - ξ)))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp X ω) + γ / 2 * g) + HB / 2 + DEF
        + 32 * (27 * k * (t₀ + 8 * (U - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have hL2 : (2:ℝ) ≤ L := hp.trans hpL
  have h1 := lemmaRT_shells s ν G S fm fp hfm hfp hXm hk ha haJ hcard hcardS hD hν iG h0 h1 hGs
    hγ hg0 hZ hF0 ht₀ hn hnk hU hF hX hGb hTBS hTB hNA hHB hDEF
  have h2 := AxaySO.T2_ge_u S fm fp hfm hfp hXm (x := 1) (u := 5 / 4) (L := 2)
    (by norm_num) (by norm_num) (by norm_num) hX2
  have h3 := AxaySO.T2_ge_ext S fm fp hfm hfp hXm hp hpL hX3
  have i1 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 1) (L := 5 / 4) (by norm_num) (by norm_num)
  have i2 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 5 / 4) (L := 2) (by norm_num) (by norm_num)
  have i3 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 2) (L := L) (by norm_num) hL2
  have hsplit : (∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp X ω)
      = (∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω)
        + (∫ ω in (5 / 4 : ℝ)..2, AxaySO.T2f S fm fp X ω)
        + ∫ ω in (2:ℝ)..L, AxaySO.T2f S fm fp X ω := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  have e2 : (∫ ω in (5 / 4 : ℝ)..2, AxaySO.T2f S fm fp X ω)
      = ∫ ω in (5 / 4 : ℝ)..2, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := rfl
  have e3 : (∫ ω in (2:ℝ)..L, AxaySO.T2f S fm fp X ω)
      = ∫ ω in (2:ℝ)..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := rfl
  rw [hsplit, e2, e3]
  linarith

end AxayCO.QT
