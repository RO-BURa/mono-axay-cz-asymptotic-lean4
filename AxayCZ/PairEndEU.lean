/-
  AxayCZ.PairEndEU — `PairEndEL` (even c) with the outer-pair charge `extU` of the two self classes.
  Prepared with an AI Assistant.

  `self_model_even_keepU`, `TotF_ge_even_keep0U`, `TotF_ge_even_front_endU`, `cost_ge_even_front_endU`:
  the `PairEndEL` statements with `RRe2 ≤ BBe2` on `[Λu, Λ]` and `extU` added (`PairEndU`).
-/
import AxayCZ.PairEndU
import AxayCZ.PairEndEL

open MeasureTheory Set Finset Asym AxayC2 AxayCO AxayCG

noncomputable section

namespace AxayTM

variable {a c h m : ℕ}

theorem self_model_even_keepU (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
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
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    2 * (2 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 2 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c h (c * m) col)
          (rC a c c (c * m) col) (rC a c h (c * m) col)
      + blueLin ((a:ℝ) / c) (2 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ
          (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      + (1 - 2 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaEven a c h (c * m) col ((a:ℝ) / c * ω)
              * Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω)
      + (1 - 2 / (c:ℝ)) * (∫ ω in (2 * γ)..1, max (-Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω) 0))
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
  have key := prop128_self_eta_keepU hμ0 hq0 hμ1 hq1 (col_etaEven (a := a) (c := c) (M := c * m) hh col)
    (col_ccG a c m col) (a := (a:ℝ)) (c := (c:ℝ)) (s := 2) hc1 two_pos hsc ha12 has ha24 hγ hγ2 hδ
    (by rw [← hrd]; exact hbal) (by rw [← hrd]; exact hY) (by rw [← hrd]; exact hβA) hg
    hu1 hu2 hext hX0 hX0γ
  have hr0 : rC a c c (c * m) col = rd a (muC a c c (c * m) col) (qC a c c (c * m) col) := rfl
  have hr1 : rC a c h (c * m) col = rd a (muC a c h (c * m) col) (qC a c h (c * m) col) := rfl
  rw [← hrd, ← hr0, ← hr1] at key
  rw [selfE_eq_costK hco hch hh ha2 hca hm col]
  linarith

set_option maxHeartbeats 4000000 in
theorem TotF_ge_even_keep0U (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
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
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    2 * (2 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 2 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c h (c * m) col)
          (rC a c c (c * m) col) (rC a c h (c * m) col)
      + blueLin ((a:ℝ) / c) (2 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ
          (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      + (1 - 2 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaEven a c h (c * m) col ((a:ℝ) / c * ω)
              * Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω)
      + (1 - 2 / (c:ℝ)) * (∫ ω in (2 * γ)..1, max (-Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω) 0))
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
  have key := self_model_even_keepU hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg
    hu1 hu2 hext hX0 hX0γ
  linarith

theorem TotF_ge_even_front_endU (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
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
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω)
    {ε : ℝ} (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8)
    (hε : ∀ j ∈ Finset.Ico 1 h, ∀ x ∈ Icc (0:ℝ) 1, rC a c (c - j) (c * m) col x ≤ ε) :
    2 * (2 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 2 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c h (c * m) col)
          (rC a c c (c * m) col) (rC a c h (c * m) col)
      + blueLin ((a:ℝ) / c) (2 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ
          (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      + (1 - 2 / (c:ℝ)) * ((∫ ω in (1 / ((a:ℝ) / c))..(X₀ / ((a:ℝ) / c)),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + (∫ ω in (X₀ / ((a:ℝ) / c))..(2 * γ),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω)
          + ∫ ω in (2 * γ)..1,
            (etaEven a c h (c * m) col ((a:ℝ) / c * ω) * max (Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω) 0
              + (1 - etaEven a c h (c * m) col ((a:ℝ) / c * ω))
                * max (-Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω) 0)))
      + ∑ j ∈ Finset.Ico 1 h,
          (endF c (fun i => rC a c i (c * m) col) j ((a:ℝ) / c)
            + endF c (fun i => rC a c i (c * m) col) (c - j) ((a:ℝ) / c))
      + ∑ j ∈ Finset.Ico 1 h, ∫ x in (0:ℝ)..1,
          min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ccG a c m col ω))
            (2 * (1 - 2 / (c:ℝ)) / (2 * ((h:ℝ) - 1)) * (1 / ((a:ℝ) / c) ^ 2) * x)
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  have hΛ0 : (0:ℝ) < (a:ℝ) / c := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛd
  have hX0 : 0 ≤ X₀ := by linarith
  have key := TotF_ge_even_keep0U hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg
    hu1 hu2 hext hX0 hX0γ
  set η := etaEven a c h (c * m) col with hηd
  have hη : Col η := col_etaEven (a := a) (c := c) (M := c * m) hh col
  have iη : ∀ u v, IntervalIntegrable (fun ω => η (Λ * ω) * ω) volume u v := fun u v =>
    (ii_col (col_comp_mul hη Λ) u v).mul_continuousOn continuous_id.continuousOn
  have hsp : (∫ ω in (0:ℝ)..(X₀ / Λ), η (Λ * ω) * ω)
      = (∫ ω in (0:ℝ)..(1 / Λ), η (Λ * ω) * ω) + ∫ ω in (1 / Λ)..(X₀ / Λ), η (Λ * ω) * ω :=
    (intervalIntegral.integral_add_adjacent_intervals (iη _ _) (iη _ _)).symm
  have hfc := front_coupling hη hΛ0
  have hh0 : (0:ℝ) < 2 * ((h:ℝ) - 1) := by
    have : (2:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have iμ : ∀ j, IntervalIntegrable (fun x => muC a c j (c * m) col x * x) volume 0 1 := fun j =>
    (ii_col (col_muC a c j (c * m) col) 0 1).mul_continuousOn continuous_id.continuousOn
  have hηge : (∑ j ∈ Finset.Ico 1 h, ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x)
        / (2 * ((h:ℝ) - 1))
      ≤ ∫ x in (0:ℝ)..1, η x * x := by
    have isum : IntervalIntegrable
        (fun x => (∑ j ∈ Finset.Ico 1 h, muC a c j (c * m) col x * x) / (2 * ((h:ℝ) - 1)))
        volume 0 1 := by
      have := (IntervalIntegrable.sum (Finset.Ico 1 h) (fun j _ => iμ j)).div_const
        (2 * ((h:ℝ) - 1))
      refine this.congr ?_
      intro x _
      simp [Finset.sum_apply]
    have hint : ∫ x in (0:ℝ)..1,
          (∑ j ∈ Finset.Ico 1 h, muC a c j (c * m) col x * x) / (2 * ((h:ℝ) - 1))
        = (∑ j ∈ Finset.Ico 1 h, ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x)
          / (2 * ((h:ℝ) - 1)) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun j _ => iμ j)]
    rw [← hint]
    apply intervalIntegral.integral_mono_on zero_le_one isum
      ((ii_col hη 0 1).mul_continuousOn continuous_id.continuousOn)
    intro x hx
    rw [hηd]; unfold etaEven
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ hh0.le
    apply Finset.sum_le_sum
    intro j _
    have e : id x = x := rfl
    rw [e]
    nlinarith [(col_muC a c (c - j) (c * m) col).nonneg x, hx.1]
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) := fun i hi1 hic =>
    Col.rd ha1 (col_muC a c i (c * m) col) (col_qC hco hi1 hic hca ha2 (c * m) col)
  set κ : ℝ := 2 * (1 - 2 / (c:ℝ)) / (2 * ((h:ℝ) - 1)) * (1 / Λ ^ 2) with hκd
  have hpf : ∀ j ∈ Finset.Ico 1 h,
      (∫ x in (0:ℝ)..1, min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ccG a c m col ω)) (κ * x))
          + (endF c (fun i => rC a c i (c * m) col) j Λ
            + endF c (fun i => rC a c i (c * m) col) (c - j) Λ)
        ≤ (∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω)
          + (∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) (c - j) ω)
          + κ * ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x := by
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    exact pair_front_end (col_ccG a c m col) (col_muC a c j (c * m) col)
      (col_qC hco hj'.1 (by omega) hca ha2 (c * m) col) ha1 hΛ1 (j := j) (by omega) rfl
      (hr (c - j) (by omega) (by omega)) (hε j hj)
  have hsum := Finset.sum_le_sum hpf
  simp only [Finset.sum_add_distrib] at hsum
  rw [← Finset.mul_sum] at hsum
  have hpairs := sum_erase_pairs hch (by omega) (fun j => ∫ ω in (0:ℝ)..Λ,
      pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω)
  rw [Finset.sum_add_distrib] at hpairs
  have hθ : 0 ≤ 1 - 2 / (c:ℝ) := by
    rw [sub_nonneg, div_le_one hc0]; exact_mod_cast (show 2 ≤ c by omega)
  have hcpl : κ * ∑ j ∈ Finset.Ico 1 h, ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x
      ≤ 2 * ((1 - 2 / (c:ℝ)) * ∫ ω in (0:ℝ)..(1 / Λ), η (Λ * ω) * ω) := by
    rw [hfc, hκd]
    have hΛ2 : 0 < 1 / Λ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hηge (mul_nonneg (mul_nonneg two_pos.le hθ) hΛ2.le)
    have e : 2 * (1 - 2 / (c:ℝ)) / (2 * ((h:ℝ) - 1)) * (1 / Λ ^ 2)
        * ∑ j ∈ Finset.Ico 1 h, ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x
        = 2 * (1 - 2 / (c:ℝ)) * (1 / Λ ^ 2)
          * ((∑ j ∈ Finset.Ico 1 h, ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x)
            / (2 * ((h:ℝ) - 1))) := by
      field_simp
    rw [e]; nlinarith
  rw [hsp] at key
  rw [hpairs] at key
  have hcomb := keep_combine hη (Col.avg
    (Col.rd ha1 (col_muC a c c (c * m) col) (col_qC hco (by omega) le_rfl hca ha2 (c * m) col))
    (Col.rd ha1 (col_muC a c h (c * m) col) (col_qC hco (by omega) (by omega) hca ha2 (c * m) col)))
    (r := avg (rC a c c (c * m) col) (rC a c h (c * m) col)) (L := Λ) (x0 := X₀ / Λ) (v := 2 * γ)
  have hcomb2 := congrArg (fun t => (1 - 2 / (c:ℝ)) * t) hcomb
  have hE : ∑ j ∈ Finset.Ico 1 h,
        (endF c (fun i => rC a c i (c * m) col) j Λ
          + endF c (fun i => rC a c i (c * m) col) (c - j) Λ)
      = (∑ j ∈ Finset.Ico 1 h, endF c (fun i => rC a c i (c * m) col) j Λ)
        + ∑ j ∈ Finset.Ico 1 h, endF c (fun i => rC a c i (c * m) col) (c - j) Λ :=
    Finset.sum_add_distrib
  simp only [hΛd] at key hsum hcpl hcomb2 hE ⊢
  linarith

/-- the same bound for the model's cost `JOC + Σ JPC` -/
theorem cost_ge_even_front_endU (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 2 ≤ h) (ha2 : 2 ≤ a)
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
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c h (c * m) col) ((a:ℝ) / c / 2) ω)
    {ε : ℝ} (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8)
    (hε : ∀ j ∈ Finset.Ico 1 h, ∀ x ∈ Icc (0:ℝ) 1, rC a c (c - j) (c * m) col x ≤ ε) :
    2 * (2 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 2 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c h (c * m) col)
          (rC a c c (c * m) col) (rC a c h (c * m) col)
      + blueLin ((a:ℝ) / c) (2 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ
          (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      + (1 - 2 / (c:ℝ)) * ((∫ ω in (1 / ((a:ℝ) / c))..(X₀ / ((a:ℝ) / c)),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + (∫ ω in (X₀ / ((a:ℝ) / c))..(2 * γ),
            etaEven a c h (c * m) col ((a:ℝ) / c * ω) * Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω)
          + ∫ ω in (2 * γ)..1,
            (etaEven a c h (c * m) col ((a:ℝ) / c * ω) * max (Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω) 0
              + (1 - etaEven a c h (c * m) col ((a:ℝ) / c * ω))
                * max (-Pf (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ω) 0)))
      + ∑ j ∈ Finset.Ico 1 h,
          (endF c (fun i => rC a c i (c * m) col) j ((a:ℝ) / c)
            + endF c (fun i => rC a c i (c * m) col) (c - j) ((a:ℝ) / c))
      + ∑ j ∈ Finset.Ico 1 h, ∫ x in (0:ℝ)..1,
          min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ccG a c m col ω))
            (2 * (1 - 2 / (c:ℝ)) / (2 * ((h:ℝ) - 1)) * (1 / ((a:ℝ) / c) ^ 2) * x)
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  rw [tot_eq_TotF hco (by omega) hca ha2 col]
  exact TotF_ge_even_front_endU hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg
    hu1 hu2 hext hX1 hX0γ hε

end AxayTM
