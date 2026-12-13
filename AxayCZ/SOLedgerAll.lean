/-
  AxayCZ.SOLedgerAll — the ledger in both cases of `ε₁`.

  `lemmaRT_selfg` needs the T₂ input `hT` only through the shells, and the shells fit only
  when `4ε₁ < 1/6`. `lemmaRT_edge` covers `4ε₁ ≥ 1/6` with no T₂ input. Here the two are
  joined: the T₂ input is asked for only when `ε₁ < 1/24`, and the bound is the one of
  `lemmaRT_selfg` in both cases (every extra term on its right side is `≥ 0`).
-/
import AxayCZ.SOLedgerEdge

open MeasureTheory Set Finset

noncomputable section

namespace AxayCO

theorem lemmaRT_all {ι : Type*} (s : Finset ι) (ν G Gt : ι → ℝ → ℝ)
    {a k ℓ t₀ U F g Z Rsum T2 TB NA δm HB DEF γ D : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (iGt : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * Gt i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hGtℓ : ∀ i ∈ s, ∀ t ∈ Icc 0 D, Gt i t ≤ ℓ)
    (hGG : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t - Gt i t ≤ Rsum)
    (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g) (hZ : 0 ≤ Z)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hU : U - 2 * γ ≤ 1 / 2)
    (hℓ : ℓ ≤ t₀ + 16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a
      + 4 * (max (2 * γ - 1) 0 + 2 * F))
    (hF : F ≤ (U - 2 * γ) / a + g)
    (hT : max (2 * γ - 1) 0 + 2 * F < 1 / 24 →
      2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * Rsum / a
        ≤ T2 + 4 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * TB / a)
    (hT2 : 0 ≤ T2) (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a + (T2 + γ / 2 * g) + HB / 2 + DEF
        + 32 * (27 * k * (t₀ + 8 * (U - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by nlinarith
  rcases lt_or_ge (max (2 * γ - 1) 0 + 2 * F) (1 / 24) with hs | hs
  · exact lemmaRT_selfg s ν G Gt hk ha haJ hcard hD hν iG iGt h0 h1 hGs hGtℓ hGG hγ hg0 hZ hn hℓ
      hF (hT hs) hT2 hTB hNA hHB hDEF
  · have hn0 : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t := by
      apply Finset.sum_nonneg; intro i hi
      exact intervalIntegral.integral_nonneg hD (fun t ht => h0 i hi t ht)
    have ha192 : 192 * k ≤ a := by nlinarith
    have he := slope_edge hk ha192 hn0 hnk hγ hg0 hs hF hU
    have hW : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t) := by
      apply Finset.sum_nonneg
      intro i hi
      apply intervalIntegral.integral_nonneg hD
      intro t ht
      exact mul_nonneg (h0 i hi t ht) (by linarith [hGs i hi t ht])
    have hW2 : 0 ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a := by positivity
    have hHB0 : 0 ≤ HB := le_trans (by positivity) hHB
    have hDEF0 : 0 ≤ DEF := le_trans (by positivity) hDEF
    have p1 : 0 ≤ 32 * (27 * k * (t₀ + 8 * (U - 2 * γ) / a)) ^ 2 / a ^ 2 := by positivity
    have p2 : 0 ≤ 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by positivity
    linarith

end AxayCO
