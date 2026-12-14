/-
  AxayCZ.ThetaPair — the front of the pair classes added to the Case-A bound of the model's cost
  (odd c).
  Prepared with an AI Assistant.

  For odd `c = 2h + 1` the pair terms are `Σ_{j=1}^{h} (pairF_j + pairF_{c−j})`.  If the partner
  `c − j` of each J₊ class `j` is almost blue on `[0, 1]` (`r_{c−j} ≤ ε`), `PairFront.pair_front`
  bounds each pair together with the part of the coupling that the front multiples `x ∈ [0, 1]`
  of class `j` pay: with `Λ = a/c`, `κ = (1 − 1/c)/(2h Λ²)` and `Ŵ(x) = ∫ₓ¹ (1 − ccG)`,
    pairF_j + pairF_{c−j} + κ ∫₀¹ μ_j(x) x dx ≥ ∫₀¹ min(2(1 − ε)/a · Ŵ(x), κ x) dx.
  The front coupling `(1 − 1/c) ∫₀^{1/Λ} η(Λω) ω` is `(1 − 1/c)/Λ² ∫₀¹ η(x) x dx`
  (`front_coupling`), at least `κ Σ_j ∫₀¹ μ_j x` (the J₋ multiples only add).  So
  (`TotF_ge_odd_front`, `cost_ge_odd_front`):
    JOC + Σ JPC ≥ head + blue + (1 − 1/c)[∫_{1/Λ}^{x₀} η(Λω) ω + ∫_{x₀}^1 η(Λω) P(ω)]
                  + Σ_{j=1}^{h} ∫₀¹ min(2(1 − ε)/a · Ŵ(x), κ x) dx,
  for 1 ≤ X₀ ≤ Λγ/8, x₀ = X₀/Λ.  The last sum is the front of the pair classes; on the family it
  is an equality up to the end windows.
-/
import AxayCZ.ThetaModel
import AxayCZ.PairFront

open MeasureTheory Set Finset Asym AxayC2 AxayCO AxayCG

noncomputable section

namespace AxayTM

variable {a c h m : ℕ}

/-- the front coupling, by change of variables -/
lemma front_coupling {η : ℝ → ℝ} (hη : Col η) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ ω in (0:ℝ)..(1 / Λ), η (Λ * ω) * ω = 1 / Λ ^ 2 * ∫ x in (0:ℝ)..1, η x * x := by
  have hΛ0 : Λ ≠ 0 := hΛ.ne'
  have e1 : ∀ ω, η (Λ * ω) * ω = (1 / Λ) * ((fun x => η x * x) (Λ * ω)) := by
    intro ω; simp only; field_simp
  simp_rw [e1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => η x * x) hΛ0,
    mul_zero, smul_eq_mul, show Λ * (1 / Λ) = 1 by field_simp]
  field_simp

lemma col_comp_mul {η : ℝ → ℝ} (hη : Col η) (Λ : ℝ) : Col (fun ω => η (Λ * ω)) :=
  ⟨hη.meas.comp (measurable_const.mul measurable_id), fun _ => hη.nonneg _, fun _ => hη.le_one _⟩

set_option maxHeartbeats 4000000 in
/-- **Case A with the front of the pair classes, odd `c`** -/
theorem TotF_ge_odd_front (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ ε : ℝ}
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
    (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8)
    (hε : ∀ j ∈ Finset.Ico 1 (h + 1), ∀ x ∈ Icc (0:ℝ) 1, rC a c (c - j) (c * m) col x ≤ ε) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + 1 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 1 / c))
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (1 / ((a:ℝ) / c))..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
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
  have key := TotF_ge_odd hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext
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
      ∫ x in (0:ℝ)..1, min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ccG a c m col ω)) (κ * x)
        ≤ (∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω)
          + (∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) (c - j) ω)
          + κ * ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x := by
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    exact pair_front (col_ccG a c m col) (col_muC a c j (c * m) col)
      (col_qC hco hj'.1 (by omega) hca ha2 (c * m) col) ha1 hΛ1 (j := j) (by omega) rfl
      (hr (c - j) (by omega) (by omega)) (hε j hj)
  have hsum := Finset.sum_le_sum hpf
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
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
  simp only [hΛd] at key hsum hcpl ⊢
  linarith

/-- the same bound for the model's cost `JOC + Σ JPC` -/
theorem cost_ge_odd_front (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
    (hca : c ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {γ X₀ ε : ℝ}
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
    (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8)
    (hε : ∀ j ∈ Finset.Ico 1 (h + 1), ∀ x ∈ Icc (0:ℝ) 1, rC a c (c - j) (c * m) col x ≤ ε) :
    1 * c * γ ^ 2 / (2 * (a:ℝ) ^ 2 + 1 * c * (a - 1))
      + 1 / c * (2 * ((a:ℝ) / c) ^ 2 / a) * (1 - 2 * γ) ^ 2
          / (2 * (2 * ((a:ℝ) / c) ^ 2 / a + 1 / c))
      + (1 - 1 / (c:ℝ)) * ((∫ ω in (1 / ((a:ℝ) / c))..(X₀ / ((a:ℝ) / c)),
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * ω)
          + ∫ ω in (X₀ / ((a:ℝ) / c))..1,
            etaOdd a c h (c * m) col ((a:ℝ) / c * ω) * Pf (rC a c c (c * m) col) ω)
      + ∑ j ∈ Finset.Ico 1 (h + 1), ∫ x in (0:ℝ)..1,
          min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ccG a c m col ω))
            ((1 - 1 / (c:ℝ)) / (2 * h) * (1 / ((a:ℝ) / c) ^ 2) * x)
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  rw [tot_eq_TotF hco (by omega) hca ha2 col]
  exact TotF_ge_odd_front hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext
    hX1 hX0γ hε

end AxayTM
