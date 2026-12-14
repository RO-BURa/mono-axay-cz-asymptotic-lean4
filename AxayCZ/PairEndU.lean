/-
  AxayCZ.PairEndU — `PairEndL` (odd c) with the outer-pair charge `extU` of the self class.
  Prepared with an AI Assistant.

  `self_model_odd_keepU`, `TotF_ge_odd_keep0U`, `TotF_ge_odd_front_endU`, `cost_ge_odd_front_endU`:
  the `PairEndL` statements with `RRe2 ≤ BBe2` on `[Λu, Λ]` and `extU` added (`ThetaKeepU`).
-/
import AxayCZ.ThetaKeepU
import AxayCZ.PairEndL

open MeasureTheory Set Finset Asym AxayC2 AxayCO AxayCG

noncomputable section

namespace AxayTM

variable {a c h m : ℕ}

theorem self_model_odd_keepU (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 1 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (rC a c c (c * m) col) γ ≤ 1 * c * γ / (2 * a * (2 + 1)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col x) ≤ γ / 8)
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c c (c * m) col)
          (rC a c c (c * m) col) (rC a c c (c * m) col)
      + blueLin ((a:ℝ) / c) (1 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ (muC a c c (c * m) col)
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
      + (1 - 1 / (c:ℝ)) * (∫ ω in (2 * γ)..1, max (-Pf (rC a c c (c * m) col) ω) 0)
      ≤ ∫ ω in (0:ℝ)..((a:ℝ) / c), selfC (ccG a c m col) (rC a c c (c * m) col) ω := by
  set μ := muC a c c (c * m) col with hμd
  set q := qC a c c (c * m) col with hqd
  have hμ : Col μ := col_muC a c c (c * m) col
  have hq : Col q := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hav : ∀ f : ℝ → ℝ, avg f f = f := fun f => funext (fun x => by unfold avg; ring)
  have hr : rC a c c (c * m) col = rd a μ q := rfl
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have key := prop128_self_eta_keepU hμ hq hμ hq (col_etaOdd (a := a) (c := c) (M := c * m) hh col) (col_ccG a c m col)
    (a := (a:ℝ)) (c := (c:ℝ)) (s := 1) hc1 one_pos hc1 ha12 has ha24 hγ hγ2 hδ
    (by rw [hav, hav, ← hr]; exact hbal) (by rw [hav, hav, ← hr]; exact hY)
    (by rw [hav, hav, ← hr]; exact hβA) (by rw [hav]; exact hg)
    hu1 hu2 (by rw [← hr]; exact hext) hX0 hX0γ
  rw [hav, hav, ← hr] at key
  rw [selfC_eq_costK hco hch hh (by omega) hm col]
  convert key using 3

set_option maxHeartbeats 4000000 in
theorem TotF_ge_odd_keep0U (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 1 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (rC a c c (c * m) col) γ ≤ 1 * c * γ / (2 * a * (2 + 1)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col x) ≤ γ / 8)
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX0 : 0 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c c (c * m) col)
          (rC a c c (c * m) col) (rC a c c (c * m) col)
      + blueLin ((a:ℝ) / c) (1 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ (muC a c c (c * m) col)
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (0:ℝ)..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
      + (1 - 1 / (c:ℝ)) * (∫ ω in (2 * γ)..1, max (-Pf (rC a c c (c * m) col) ω) 0)
      + ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..((a:ℝ) / c),
          pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) := fun i hi1 hic =>
    Col.rd (by exact_mod_cast (show 1 ≤ a by omega)) (col_muC a c i (c * m) col)
      (col_qC hco hi1 hic hca ha2 (c * m) col)
  have hΛ : (0:ℝ) ≤ (a:ℝ) / c := by positivity
  rw [TotF_split (col_ccG a c m col) hr (by omega) hΛ]
  have key := self_model_odd_keepU hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hu1 hu2 hext
    hX0 hX0γ
  linarith

theorem TotF_ge_odd_front_endU (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ ε : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 1 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (rC a c c (c * m) col) γ ≤ 1 * c * γ / (2 * a * (2 + 1)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col x) ≤ γ / 8)
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8)
    (hε : ∀ j ∈ Finset.Ico 1 (h + 1), ∀ x ∈ Icc (0:ℝ) 1, rC a c (c - j) (c * m) col x ≤ ε) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c c (c * m) col)
          (rC a c c (c * m) col) (rC a c c (c * m) col)
      + blueLin ((a:ℝ) / c) (1 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ (muC a c c (c * m) col)
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (1 / ((a:ℝ) / c))..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + (∫ ω in (X₀ / ((a:ℝ) / c))..(2 * γ),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
          + ∫ ω in (2 * γ)..1,
            (etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * max (Pf (rC a c c (c * m) col) ω) 0
              + (1 - etaOdd a c h (c * m) col ((a:ℝ) / c * ω))
                * max (-Pf (rC a c c (c * m) col) ω) 0))
      + ∑ j ∈ Finset.Ico 1 (h + 1),
          (endF c (fun i => rC a c i (c * m) col) j ((a:ℝ) / c)
            + endF c (fun i => rC a c i (c * m) col) (c - j) ((a:ℝ) / c))
      + ∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1,
          min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ccG a c m col ω))
            ((1 - 1 / (c:ℝ)) / (2 * h) * (1 / ((a:ℝ) / c) ^ 2) * x)
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  have hΛ0 : (0:ℝ) < (a:ℝ) / c := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛd
  have hX0 : 0 ≤ X₀ := by linarith
  have key := TotF_ge_odd_keep0U hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hu1 hu2 hext
    hX0 hX0γ
  -- split the front coupling at 1/Λ
  set η := etaOdd a c h (c * m) col with hηd
  have hη : Col η := col_etaOdd (a := a) (c := c) (M := c * m) hh col
  have iη : ∀ u v, IntervalIntegrable (fun ω => η (Λ * ω) * ω) volume u v := fun u v =>
    (ii_col (col_comp_mul hη Λ) u v).mul_continuousOn continuous_id.continuousOn
  have hsp : (∫ ω in (0:ℝ)..(X₀ / Λ), η (Λ * ω) * ω)
      = (∫ ω in (0:ℝ)..(1 / Λ), η (Λ * ω) * ω) + ∫ ω in (1 / Λ)..(X₀ / Λ), η (Λ * ω) * ω :=
    (intervalIntegral.integral_add_adjacent_intervals (iη _ _) (iη _ _)).symm
  have hfc := front_coupling hη hΛ0
  -- the J₊ part of the front coupling
  have hh0 : (0:ℝ) < 2 * h := by have : (1:ℝ) ≤ h := by exact_mod_cast hh
                                 linarith
  have iμ : ∀ j, IntervalIntegrable (fun x => muC a c j (c * m) col x * x) volume 0 1 := fun j =>
    (ii_col (col_muC a c j (c * m) col) 0 1).mul_continuousOn continuous_id.continuousOn
  have hηge : (∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x) / (2 * h)
      ≤ ∫ x in (0:ℝ)..1, η x * x := by
    have isum : IntervalIntegrable
        (fun x => (∑ j ∈ Finset.Ico 1 (h + 1), muC a c j (c * m) col x * x) / (2 * h)) volume 0 1 := by
      have := (IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (fun j _ => iμ j)).div_const (2 * (h:ℝ))
      refine this.congr ?_
      intro x _
      simp [Finset.sum_apply]
    have hint : ∫ x in (0:ℝ)..1, (∑ j ∈ Finset.Ico 1 (h + 1), muC a c j (c * m) col x * x) / (2 * h)
        = (∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x) / (2 * h) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun j _ => iμ j)]
    rw [← hint]
    apply intervalIntegral.integral_mono_on zero_le_one isum
      ((ii_col hη 0 1).mul_continuousOn continuous_id.continuousOn)
    intro x hx
    rw [hηd]; unfold etaOdd
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ hh0.le
    apply Finset.sum_le_sum
    intro j _
    have e : id x = x := rfl
    rw [e]
    nlinarith [(col_muC a c (c - j) (c * m) col).nonneg x, hx.1]
  -- the pairs
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) := fun i hi1 hic =>
    Col.rd ha1 (col_muC a c i (c * m) col) (col_qC hco hi1 hic hca ha2 (c * m) col)
  set κ : ℝ := (1 - 1 / (c:ℝ)) / (2 * h) * (1 / Λ ^ 2) with hκd
  have hpf : ∀ j ∈ Finset.Ico 1 (h + 1),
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
  have hpairs : ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..Λ,
        pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω
      = ∑ j ∈ Finset.Ico 1 (h + 1),
          ((∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω)
          + ∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) (c - j) ω) := by
    have := sum_pairs h (fun j => ∫ ω in (0:ℝ)..Λ,
      pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω)
    rw [← hch] at this
    exact this
  rw [Finset.sum_add_distrib] at hpairs
  -- κ Σ ∫ μ_j x ≤ (1 − 1/c) ∫₀^{1/Λ} η(Λω) ω
  have hθ : 0 ≤ 1 - 1 / (c:ℝ) := by
    rw [sub_nonneg, div_le_one hc0]; exact_mod_cast (show 1 ≤ c by omega)
  have hcpl : κ * ∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x
      ≤ (1 - 1 / (c:ℝ)) * ∫ ω in (0:ℝ)..(1 / Λ), η (Λ * ω) * ω := by
    rw [hfc, hκd]
    have hΛ2 : 0 < 1 / Λ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hηge (mul_nonneg hθ hΛ2.le)
    have e : (1 - 1 / (c:ℝ)) / (2 * h) * (1 / Λ ^ 2)
        * ∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x
        = (1 - 1 / (c:ℝ)) * (1 / Λ ^ 2)
          * ((∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x)
            / (2 * h)) := by
      field_simp
    rw [e]; nlinarith
  rw [hsp] at key
  rw [hpairs] at key
  have hcomb := keep_combine hη
    (Col.rd ha1 (col_muC a c c (c * m) col) (col_qC hco (by omega) le_rfl hca ha2 (c * m) col))
    (r := rC a c c (c * m) col) (L := Λ) (x0 := X₀ / Λ) (v := 2 * γ)
  have hcomb2 := congrArg (fun t => (1 - 1 / (c:ℝ)) * t) hcomb
  have hE : ∑ j ∈ Finset.Ico 1 (h + 1),
        (endF c (fun i => rC a c i (c * m) col) j Λ
          + endF c (fun i => rC a c i (c * m) col) (c - j) Λ)
      = (∑ j ∈ Finset.Ico 1 (h + 1), endF c (fun i => rC a c i (c * m) col) j Λ)
        + ∑ j ∈ Finset.Ico 1 (h + 1), endF c (fun i => rC a c i (c * m) col) (c - j) Λ :=
    Finset.sum_add_distrib
  simp only [hΛd] at key hsum hcpl hcomb2 hE ⊢
  linarith

/-- the same bound for the model's cost `JOC + Σ JPC` -/
theorem cost_ge_odd_front_endU (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ ε : ℝ}
    (ha12 : 12 * (c:ℝ) ≤ a) (has : 2 * 1 * ((c:ℝ) + 4) ≤ a) (ha24 : 24 ≤ (a:ℝ))
    (hγ : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ c * γ / (4 * a))
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβA : γ - Q (rC a c c (c * m) col) γ ≤ 1 * c * γ / (2 * a * (2 + 1)))
    (hg : (1 - 1 / (a:ℝ)) * (∫ x in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col x) ≤ γ / 8)
    {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2 * γ)
    (hext : ∀ ω ∈ Icc ((a:ℝ) / c * u) (2 * ((a:ℝ) / c / 2)),
      RRe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω
        ≤ BBe2 (rC a c c (c * m) col) (rC a c c (c * m) col) ((a:ℝ) / c / 2) ω)
    (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8)
    (hε : ∀ j ∈ Finset.Ico 1 (h + 1), ∀ x ∈ Icc (0:ℝ) 1, rC a c (c - j) (c * m) col x ≤ ε) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + extU (a:ℝ) ((a:ℝ) / c) u γ (muC a c c (c * m) col) (muC a c c (c * m) col)
          (rC a c c (c * m) col) (rC a c c (c * m) col)
      + blueLin ((a:ℝ) / c) (1 / c) (2 * ((a:ℝ) / c) ^ 2 / a) γ (muC a c c (c * m) col)
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (1 / ((a:ℝ) / c))..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + (∫ ω in (X₀ / ((a:ℝ) / c))..(2 * γ),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
          + ∫ ω in (2 * γ)..1,
            (etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * max (Pf (rC a c c (c * m) col) ω) 0
              + (1 - etaOdd a c h (c * m) col ((a:ℝ) / c * ω))
                * max (-Pf (rC a c c (c * m) col) ω) 0))
      + ∑ j ∈ Finset.Ico 1 (h + 1),
          (endF c (fun i => rC a c i (c * m) col) j ((a:ℝ) / c)
            + endF c (fun i => rC a c i (c * m) col) (c - j) ((a:ℝ) / c))
      + ∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1,
          min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ccG a c m col ω))
            ((1 - 1 / (c:ℝ)) / (2 * h) * (1 / ((a:ℝ) / c) ^ 2) * x)
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  rw [tot_eq_TotF hco (by omega) hca ha2 col]
  exact TotF_ge_odd_front_endU hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hu1 hu2 hext
    hX1 hX0γ hε

end AxayTM
