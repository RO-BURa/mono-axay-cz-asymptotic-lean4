/-
  AxayCZ.SOEps2 — the middle range of the T₂ ledger closes for near-optimal colourings.

  `hX_mid` needs `2ΣQ₋(1) ≤ 1/6 − ε₂`, `ε₂ = (2γ − 1)₊ + 2(Q r₀ 2 − Q r₀ (2γ))`.
  * `eps2_small`: with the self colour red-first on `[0, Λ/2]` (threshold `b ≤ 53/100`, error
    `e`) and `γ ≤ b + κ`, the red of `r₀ = rd a μ q` in `[2γ, 2]` is
    at most `2/a + e`, so `ε₂ ≤ 1/8` once `κ, e, 1/a` are below `1/1000`.
  * `hX_mid_near`: together with `2ΣQ₋(1) ≤ 1/24` (`near_numbers_P2`: `ΣQ₋(1) ≤ h·X₂ ≤ 1/48`),
    the condition of the middle range holds.
-/
import AxayCZ.SOT2Mid

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

theorem eps2_small {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) {a Λ b e γ κ : ℝ}
    (ha : 1000 ≤ a) (hΛ : 4 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ) (hb : b ≤ 53 / 100) (hκ : κ ≤ 1 / 1000) (he : e ≤ 1 / 1000) :
    max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) 2 - Q (rd a μ q) (2 * γ)) ≤ 1 / 8 := by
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
  have hk : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                linarith
  have hk0 : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  have h1 : (1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s ≤ e := by nlinarith
  have h2 : (2 - 2 * γ) / a ≤ 2 / 1000 := by
    rw [div_le_iff₀ ha0]
    have hγ0 : 0 ≤ γ := by linarith
    nlinarith
  have hm : max (2 * γ - 1) 0 ≤ 61 / 1000 + 2 / 1000 := by
    apply max_le <;> linarith
  linarith

theorem hX_mid_near {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) {μ q : ℝ → ℝ} (hμ : Col μ)
    (hq : Col q) {a Λ b e γ κ : ℝ}
    (ha : 1000 ≤ a) (hΛ : 4 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ) (hb : b ≤ 53 / 100) (hκ : κ ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hP : 2 * ∑ i ∈ S, Q (fm i) 1 ≤ 1 / 24) :
    ∀ ω ∈ Icc (7 / 6 : ℝ) 2, 2 * ∑ i ∈ S, Q (fm i) 1 ≤ -Pf (rd a μ q) ω := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  apply hX_mid S fm (Col.rd ha1 hμ hq) hbal
  have := eps2_small hμ hq ha hΛ hRF hγ1 hb2γ hγb hb hκ he
  linarith

end AxayCO
