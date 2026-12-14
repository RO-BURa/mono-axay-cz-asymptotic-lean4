/-
  AxayCZ.ThetaModel — Proposition 12.8″ with the coupling (`ThetaEta.prop128_self_eta`) applied
  to the self term of the actual continuum cost `TotF`, odd c = 2h + 1 (s = 1).
  Prepared with an AI Assistant.

  On [0, 1] the model's z colour is `ccG = (1/c)μ_c(Λω) + (1 − 1/c)η(Λω)` (`ccG_eq_ccOdd`),
  where `η = etaOdd` is the average multiple colour of the 2h pair classes.  So
  * `selfC_eq_costK`: the self term `∫₀^Λ selfC ccG r_c` is the two-class functional `costK` with
    `r₀ = r₁ = r_c`, `χ = (1/c)μ_c + (1 − 1/c)η`, `ρ = ccG`;
  * `self_model_odd`: under the Case-A conditions on the self class,
      ∫₀^Λ selfC ccG r_c ≥ head + blue + (1 − 1/c)[∫₀^{x₀} η(Λω)ω + ∫_{x₀}^1 η(Λω)P_c(ω)];
  * `TotF_ge_odd`: the same plus every pair term, for the whole cost `TotF`.
-/
import AxayCZ.ThetaEta
import AxayCZ.CleanTotOdd

open MeasureTheory Set Finset Asym AxayC2 AxayCO AxayCG

noncomputable section

namespace AxayTM

/-- the average multiple colour of the pair classes, odd `c = 2h + 1` -/
def etaOdd (a c h M : ℕ) (col : ℕ → Bool) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 (h + 1), (muC a c j M col x + muC a c (c - j) M col x)) / (2 * h)

lemma col_etaOdd {a c h M : ℕ} (hh : 1 ≤ h) (col : ℕ → Bool) : Col (etaOdd a c h M col) := by
  have hh0 : (0:ℝ) < 2 * h := by have : (1:ℝ) ≤ h := by exact_mod_cast hh
                                 linarith
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · unfold etaOdd
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun j _ => (col_muC a c j M col).meas.add (col_muC a c (c - j) M col).meas)
  · unfold etaOdd
    apply div_nonneg _ hh0.le
    exact Finset.sum_nonneg (fun j _ => add_nonneg ((col_muC a c j M col).nonneg x)
      ((col_muC a c (c - j) M col).nonneg x))
  · unfold etaOdd
    rw [div_le_one hh0]
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.Ico 1 (h + 1)) =>
      add_le_add ((col_muC a c j M col).le_one x) ((col_muC a c (c - j) M col).le_one x))
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have e : ((h + 1 - 1 : ℕ) : ℝ) = h := by rw [Nat.add_sub_cancel]
    rw [e] at h1
    linarith

variable {a c h m : ℕ}

/-- the self term of `TotF` is the two-class functional `costK` -/
theorem selfC_eq_costK (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha : 1 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) :
    (∫ ω in (0:ℝ)..((a:ℝ) / c), selfC (ccG a c m col) (rC a c c (c * m) col) ω)
      = ∫ ω in (0:ℝ)..((a:ℝ) / c), AxayCK.costK ((a:ℝ) / c)
          (fun x => 1 / (c:ℝ) * muC a c c (c * m) col x
            + (1 - 1 / (c:ℝ)) * etaOdd a c h (c * m) col x)
          (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω := by
  apply intervalIntegral.integral_congr
  intro ω _
  have hc0 : (0:ℝ) < c := by have : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
                             linarith
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hcR : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  unfold selfC AxayCK.costK RR2 BB2
  split_ifs with hω
  · rw [ccG_eq_ccOdd hco hch ha hm col hω]
    unfold ccOdd etaOdd
    have hne : (2:ℝ) * h ≠ 0 := by positivity
    have e : 1 / (c:ℝ) * muC a c c (c * m) col ((a:ℝ) / c * ω)
        + (1 - 1 / (c:ℝ)) * ((∑ j ∈ Finset.Ico 1 (h + 1),
            (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)))
            / (2 * h))
        = (1 / (c:ℝ)) * (muC a c c (c * m) col ((a:ℝ) / c * ω)
          + ∑ j ∈ Finset.Ico 1 (h + 1),
            (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω))) := by
      rw [hcR]; field_simp; ring
    beta_reduce
    rw [e]; ring
  · ring

set_option maxHeartbeats 4000000 in
/-- **Proposition 12.8″ with the coupling, on the model's self term (odd c)** -/
theorem self_model_odd (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 1 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (rC a c c (c * m) col) γ ≤ 1 * c * γ / (2 * a * (2 + 1)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * ((a:ℝ) / c) * γ) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + 1 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 1 / c))
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
      ≤ ∫ ω in (0:ℝ)..((a:ℝ) / c), selfC (ccG a c m col) (rC a c c (c * m) col) ω := by
  set μ := muC a c c (c * m) col with hμd
  set q := qC a c c (c * m) col with hqd
  have hμ : Col μ := col_muC a c c (c * m) col
  have hq : Col q := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hav : ∀ f : ℝ → ℝ, avg f f = f := fun f => funext (fun x => by unfold avg; ring)
  have hr : rC a c c (c * m) col = rd a μ q := rfl
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have key := prop128_self_eta hμ hq hμ hq (col_etaOdd (a := a) (c := c) (M := c * m) hh col) (col_ccG a c m col)
    (a := (a:ℝ)) (c := (c:ℝ)) (s := 1) hc1 one_pos hc1 ha12 has ha24 hγ hγ2 hδ
    (by rw [hav, hav, ← hr]; exact hbal) (by rw [hav, hav, ← hr]; exact hY)
    (by rw [hav, hav, ← hr]; exact hβA) (by rw [hav]; exact hg)
    (by rw [← hr]; exact hext) hX0 hX0γ
  rw [hav, hav, ← hr] at key
  rw [selfC_eq_costK hco hch hh (by omega) hm col]
  convert key using 3

set_option maxHeartbeats 4000000 in
/-- **the whole continuum cost, odd c**: the self bound with the coupling, plus every pair term -/
theorem TotF_ge_odd (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 1 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (rC a c c (c * m) col) γ ≤ 1 * c * γ / (2 * a * (2 + 1)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * ((a:ℝ) / c) * γ) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + 1 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 1 / c))
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
      + ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..((a:ℝ) / c),
          pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) := fun i hi1 hic =>
    Col.rd (by exact_mod_cast (show 1 ≤ a by omega)) (col_muC a c i (c * m) col)
      (col_qC hco hi1 hic hca ha2 (c * m) col)
  have hΛ : (0:ℝ) ≤ (a:ℝ) / c := by positivity
  rw [TotF_split (col_ccG a c m col) hr (by omega) hΛ]
  have key := self_model_odd hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext
    hX0 hX0γ
  linarith

/-- the same bound for the model's cost `JOC + Σ JPC` -/
theorem cost_ge_odd (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 1 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (rC a c c (c * m) col) γ ≤ 1 * c * γ / (2 * a * (2 + 1)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * ((a:ℝ) / c) * γ) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + 1 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 1 / c))
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
      + ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..((a:ℝ) / c),
          pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  rw [tot_eq_TotF hco (by omega) hca ha2 col]
  exact TotF_ge_odd hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext hX0 hX0γ

end AxayTM
