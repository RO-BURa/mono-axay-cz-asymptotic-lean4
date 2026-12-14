/-
  AxayCZ.ThetaModelE — `ThetaModel` for even c = 2h, h ≥ 2 (s = 2).
  Prepared with an AI Assistant.

  The self part of the cost is the class-c term plus the pair term of the class h (which pairs
  with itself); on [0, 1] the z colour is `ccG = (2/c)·avg(μ_c, μ_h) + (1 − 2/c)η`
  (`ccG_eq_ccEven`), η = `etaEven` the average multiple colour of the 2(h − 1) other classes.
  * `selfE_eq_costK`: `∫ selfC ccG r_c + ∫ pairF_h = 2 ∫ costK(χ, ccG, r_c, r_h)`;
  * `self_model_even`, `TotF_ge_even`, `cost_ge_even`: twice the bound of `prop128_self_eta`
    with s = 2, plus the remaining pair terms.
-/
import AxayCZ.ThetaModel
import AxayCZ.CleanTotEven

open MeasureTheory Set Finset Asym AxayC2 AxayCO AxayCG

noncomputable section

namespace AxayTM

/-- the average multiple colour of the non-self classes, even `c = 2h` -/
def etaEven (a c h M : ℕ) (col : ℕ → Bool) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 h, (muC a c j M col x + muC a c (c - j) M col x)) / (2 * ((h:ℝ) - 1))

lemma col_etaEven {a c h M : ℕ} (hh : 2 ≤ h) (col : ℕ → Bool) : Col (etaEven a c h M col) := by
  have hh0 : (0:ℝ) < 2 * ((h:ℝ) - 1) := by
    have : (2:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · unfold etaEven
    apply Measurable.div_const
    exact Finset.measurable_sum _
      (fun j _ => (col_muC a c j M col).meas.add (col_muC a c (c - j) M col).meas)
  · unfold etaEven
    apply div_nonneg _ hh0.le
    exact Finset.sum_nonneg (fun j _ => add_nonneg ((col_muC a c j M col).nonneg x)
      ((col_muC a c (c - j) M col).nonneg x))
  · unfold etaEven
    rw [div_le_one hh0]
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.Ico 1 h) =>
      add_le_add ((col_muC a c j M col).le_one x) ((col_muC a c (c - j) M col).le_one x))
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have e : ((h - 1 : ℕ) : ℝ) = (h:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e] at h1
    linarith

variable {a c h m : ℕ}

/-- the self part of `TotF` (class c and the self-paired class h) is twice `costK` -/
theorem selfE_eq_costK (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (∫ ω in (0:ℝ)..((a:ℝ) / c), selfC (ccG a c m col) (rC a c c (c * m) col) ω)
      + (∫ ω in (0:ℝ)..((a:ℝ) / c), pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) h ω)
      = 2 * ∫ ω in (0:ℝ)..((a:ℝ) / c), AxayCK.costK ((a:ℝ) / c)
          (fun x => 2 / (c:ℝ) * avg (muC a c c (c * m) col) (muC a c h (c * m) col) x
            + (1 - 2 / (c:ℝ)) * etaEven a c h (c * m) col x)
          (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) ω := by
  have hc1 : 1 ≤ c := by omega
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i hi1 hic =>
    Col.rd (by exact_mod_cast (show 1 ≤ a by omega)) (col_muC a c i (c * m) col)
      (col_qC hco hi1 hic hca ha2 (c * m) col)
  have hΛ : (0:ℝ) ≤ (a:ℝ) / c := by positivity
  have hν := col_ccG a c m col
  have i1 := ii_selfC hν (hr c hc1 le_rfl) hΛ
  have i2 : IntervalIntegrable (pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) h)
      volume 0 ((a:ℝ) / c) :=
    ii_pairF hν (hr h (by omega) (by omega)) (hr (c - h) (by omega) (by omega)) hΛ
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro ω _
  have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh1 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hne : (h:ℝ) - 1 ≠ 0 := by linarith
  have hh0 : (h:ℝ) ≠ 0 := by linarith
  have hch' : c - h = h := by omega
  have hRR : RRx (rC a c h (c * m) col) (rC a c h (c * m) col) ω = RR (rC a c h (c * m) col) ω := rfl
  have hBB : BBx (rC a c h (c * m) col) (rC a c h (c * m) col) ω = BB (rC a c h (c * m) col) ω := rfl
  unfold selfC pairF AxayCK.costK RR2 BB2
  beta_reduce
  rw [hch', hRR, hBB]
  split_ifs with hω
  · rw [ccG_eq_ccEven hco hch (by omega) (by omega) hm col hω]
    unfold ccEven etaEven avg
    have e : 2 / (c:ℝ) * ((muC a c c (c * m) col ((a:ℝ) / c * ω)
          + muC a c h (c * m) col ((a:ℝ) / c * ω)) / 2)
        + (1 - 2 / (c:ℝ)) * ((∑ j ∈ Finset.Ico 1 h,
            (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω)))
            / (2 * ((h:ℝ) - 1)))
        = (1 / (c:ℝ)) * (muC a c c (c * m) col ((a:ℝ) / c * ω) + muC a c h (c * m) col ((a:ℝ) / c * ω)
          + ∑ j ∈ Finset.Ico 1 h,
            (muC a c j (c * m) col ((a:ℝ) / c * ω) + muC a c (c - j) (c * m) col ((a:ℝ) / c * ω))) := by
      rw [hcR]; field_simp
    rw [e]; ring
  · ring

set_option maxHeartbeats 4000000 in
/-- **Proposition 12.8″ with the coupling, on the model's self part (even c, h ≥ 2)** -/
theorem self_model_even (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 2 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c / 2) - γ)
      ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) γ
      ≤ 2 * c * γ / (2 * a * (2 + 2)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2),
      avg (qC a c c (c * m) col) (qC a c h (c * m) col) x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * ((a:ℝ) / c) * γ) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    2 * (2 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 2 * c * (a - 1))
      + 2 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 2 / c))
      + (1 - 2 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaEven a c h (c * m) col ((a:ℝ) / c * ω)
              * Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω))
      ≤ (∫ ω in (0:ℝ)..((a:ℝ) / c), selfC (ccG a c m col) (rC a c c (c * m) col) ω)
        + ∫ ω in (0:ℝ)..((a:ℝ) / c), pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) h ω := by
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hμ0 := col_muC a c c (c * m) col
  have hμ1 := col_muC a c h (c * m) col
  have hq0 := col_qC hco (show 1 ≤ c by omega) le_rfl hca ha2 (c * m) col
  have hq1 := col_qC hco (show 1 ≤ h by omega) (show h ≤ c by omega) hca ha2 (c * m) col
  have hrd : avg (rC a c c (c * m) col) (rC a c h (c * m) col)
      = rd a (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
          (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) := avg_rd _ _ _ _ _
  have hsc : (2:ℝ) ≤ c := by
    have : (4:ℝ) ≤ c := by exact_mod_cast (show 4 ≤ c by omega)
    linarith
  have key := prop128_self_eta hμ0 hq0 hμ1 hq1 (col_etaEven (a := a) (c := c) (M := c * m) hh col)
    (col_ccG a c m col) (a := (a:ℝ)) (c := (c:ℝ)) (s := 2) hc1 two_pos hsc ha12 has ha24 hγ hγ2 hδ
    (by rw [← hrd]; exact hbal) (by rw [← hrd]; exact hY) (by rw [← hrd]; exact hβA) hg
    hext hX0 hX0γ
  have hr0 : rC a c c (c * m) col = rd a (muC a c c (c * m) col) (qC a c c (c * m) col) := rfl
  have hr1 : rC a c h (c * m) col = rd a (muC a c h (c * m) col) (qC a c h (c * m) col) := rfl
  rw [← hrd, ← hr0, ← hr1] at key
  rw [selfE_eq_costK hco hch hh ha2 hca hm col]
  linarith

set_option maxHeartbeats 4000000 in
/-- **the whole continuum cost, even c**: twice the self bound, plus the other pair terms -/
theorem TotF_ge_even (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 2 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c / 2) - γ)
      ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) γ
      ≤ 2 * c * γ / (2 * a * (2 + 2)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2),
      avg (qC a c c (c * m) col) (qC a c h (c * m) col) x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * ((a:ℝ) / c) * γ) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    2 * (2 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 2 * c * (a - 1))
      + 2 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 2 / c))
      + (1 - 2 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaEven a c h (c * m) col ((a:ℝ) / c * ω)
              * Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω))
      + ∑ j ∈ (Finset.Ico 1 c).erase h, ∫ ω in (0:ℝ)..((a:ℝ) / c),
          pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) := fun i hi1 hic =>
    Col.rd (by exact_mod_cast (show 1 ≤ a by omega)) (col_muC a c i (c * m) col)
      (col_qC hco hi1 hic hca ha2 (c * m) col)
  have hΛ : (0:ℝ) ≤ (a:ℝ) / c := by positivity
  rw [TotF_split (col_ccG a c m col) hr (by omega) hΛ]
  have hmem : h ∈ Finset.Ico 1 c := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have key := self_model_even hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg
    hext hX0 hX0γ
  linarith

/-- the same bound for the model's cost `JOC + Σ JPC` -/
theorem cost_ge_even (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 2 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c / 2) - γ)
      ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) γ
      ≤ 2 * c * γ / (2 * a * (2 + 2)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2),
      avg (qC a c c (c * m) col) (qC a c h (c * m) col) x) ≤ γ / 8)
    (hext : ∀ ω ∈ Icc (2 * ((a:ℝ) / c) * γ) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    2 * (2 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 2 * c * (a - 1))
      + 2 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 2 / c))
      + (1 - 2 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaEven a c h (c * m) col ((a:ℝ) / c * ω)
              * Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω))
      + ∑ j ∈ (Finset.Ico 1 c).erase h, ∫ ω in (0:ℝ)..((a:ℝ) / c),
          pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  rw [tot_eq_TotF hco (by omega) hca ha2 col]
  exact TotF_ge_even hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext hX0 hX0γ

end AxayTM
