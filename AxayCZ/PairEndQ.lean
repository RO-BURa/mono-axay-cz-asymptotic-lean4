/-
  AxayCZ.PairEndQ — the pair front without the sup bound ε and without the pointwise min.
  Prepared with an AI Assistant.

  `PairFront.BBx_front` bounded the partner by its supremum ε on [0, 1]; then a change of the
  partner on a set of size δ moved the bound by an amount that does not go to 0 with δ.  Here
    BBx(r_j, s)(ω) ≥ (1/a)(∫₀^ω (1 − μ_j) − Q(s)(ω))      (`BBx_frontQ`, `BBx_frontQ'`)
  uses (1 − μ)(1 − s) ≥ (1 − μ) − s instead, and the front sum is kept linear in μ_j
  (no `front_min`):
    frontQ = (2/a) ∫₀¹ (1 − μ_j) Ŵ + κ ∫₀¹ μ_j x − (2/a) ∫₀¹ (1 − ν) Q(r_{c−j}),
  `pair_front_endQ`: frontQ + endF j + endF (c − j) ≤ pairF_j + pairF_{c−j} + κ ∫₀¹ μ_j x.
  `TotF_ge_odd_front_endQ`, `cost_ge_odd_front_endQ`: `PairEndU` with Σ frontQ in place of
  Σ ∫₀¹ min(2(1 − ε)/a · Ŵ, κx), and no hypothesis on the partners.
-/
import AxayCZ.PairEndU

open MeasureTheory Set Finset Asym AxayC2 AxayCO AxayCG

noncomputable section

namespace AxayCO

/-- the linear pair front of class `j` with partner density `s` -/
def frontQ (a κ : ℝ) (ν μ s : ℝ → ℝ) : ℝ :=
  2 / a * (∫ x in (0:ℝ)..1, (1 - μ x) * ∫ ω in x..1, (1 - ν ω))
    + κ * (∫ x in (0:ℝ)..1, μ x * x)
    - 2 / a * ∫ ω in (0:ℝ)..1, (1 - ν ω) * Q s ω

variable {ν μ q s : ℝ → ℝ} {c : ℕ} {r : ℕ → ℝ → ℝ}

lemma rd_compl_ge {a : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (x : ℝ) :
    (1 - μ x) / a ≤ 1 - rd a μ q x := by
  have ha0 : 0 < a := by linarith
  unfold rd
  have := hq.le_one x
  have : 0 ≤ (1 - 1 / a) * (1 - q x) := mul_nonneg (by
    rw [sub_nonneg, div_le_one ha0]; exact ha) (by linarith)
  have e : 1 - (μ x / a + (1 - 1 / a) * q x) = (1 - μ x) / a + (1 - 1 / a) * (1 - q x) := by
    field_simp; ring
  rw [e]; linarith

lemma Q_eq_rev (hs : Col s) (ω : ℝ) : Q s ω = ∫ ξ in (0:ℝ)..ω, s (ω - ξ) := by
  unfold Q
  rw [intervalIntegral.integral_comp_sub_left (fun x => s x) ω]
  simp

/-- the blue product of a pair class and any partner, without a sup bound -/
lemma BBx_frontQ {a : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hs : Col s)
    {ω : ℝ} (hω0 : 0 ≤ ω) :
    ((∫ ξ in (0:ℝ)..ω, (1 - μ ξ)) - Q s ω) / a ≤ BBx (rd a μ q) s ω := by
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  rw [Q_eq_rev hs ω]
  have i1 : IntervalIntegrable (fun ξ => 1 - μ ξ) volume 0 ω := ii_col hμ.compl 0 ω
  have i2 : IntervalIntegrable (fun ξ => s (ω - ξ)) volume 0 ω :=
    ii_of_bound (hs.meas.comp (measurable_const.sub measurable_id))
      (fun ξ => hs.abs_le (ω - ξ)) 0 ω
  rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_div]
  unfold BBx RRx
  apply intervalIntegral.integral_mono_on hω0 ((i1.sub i2).div_const a)
    (ii_of_bound ((hr.compl.meas).mul (hs.compl.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hr.compl.abs_le ξ) (hs.compl.abs_le (ω - ξ))) 0 ω)
  intro ξ _
  have e1 := rd_compl_ge ha hμ hq ξ
  have m0 := hμ.nonneg ξ; have m1 := hμ.le_one ξ
  have s0 := hs.nonneg (ω - ξ); have s1 := hs.le_one (ω - ξ)
  have e0 : 0 ≤ (1 - μ ξ) / a := div_nonneg (by linarith) ha0.le
  have k1 : (1 - μ ξ - s (ω - ξ)) / a ≤ (1 - μ ξ) / a * (1 - s (ω - ξ)) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ha0.le
    nlinarith
  have k2 : (1 - μ ξ) / a * (1 - s (ω - ξ)) ≤ (1 - rd a μ q ξ) * (1 - s (ω - ξ)) :=
    mul_le_mul_of_nonneg_right e1 (by linarith)
  show (1 - μ ξ - s (ω - ξ)) / a ≤ (1 - rd a μ q ξ) * (1 - s (ω - ξ))
  linarith

/-- the mirror term `BBx(s, r_j)` -/
lemma BBx_frontQ' {a : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hs : Col s)
    {ω : ℝ} (hω0 : 0 ≤ ω) :
    ((∫ ξ in (0:ℝ)..ω, (1 - μ ξ)) - Q s ω) / a ≤ BBx s (rd a μ q) ω := by
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hsub : ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) = ∫ ξ in (0:ℝ)..ω, (1 - μ (ω - ξ)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => 1 - μ x) ω]
    simp
  rw [hsub]
  unfold Q
  have i1 : IntervalIntegrable (fun ξ => 1 - μ (ω - ξ)) volume 0 ω :=
    ii_of_bound (measurable_const.sub (hμ.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => hμ.compl.abs_le (ω - ξ)) 0 ω
  have i2 : IntervalIntegrable s volume 0 ω := ii_col hs 0 ω
  rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_div]
  unfold BBx RRx
  apply intervalIntegral.integral_mono_on hω0 ((i1.sub i2).div_const a)
    (ii_of_bound ((hs.compl.meas).mul (hr.compl.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hs.compl.abs_le ξ) (hr.compl.abs_le (ω - ξ))) 0 ω)
  intro ξ _
  have e1 := rd_compl_ge ha hμ hq (ω - ξ)
  have m0 := hμ.nonneg (ω - ξ); have m1 := hμ.le_one (ω - ξ)
  have s0 := hs.nonneg ξ; have s1 := hs.le_one ξ
  have e0 : 0 ≤ (1 - μ (ω - ξ)) / a := div_nonneg (by linarith) ha0.le
  have k1 : (1 - μ (ω - ξ) - s ξ) / a ≤ (1 - μ (ω - ξ)) / a * (1 - s ξ) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ha0.le
    nlinarith
  have k2 : (1 - μ (ω - ξ)) / a * (1 - s ξ) ≤ (1 - rd a μ q (ω - ξ)) * (1 - s ξ) :=
    mul_le_mul_of_nonneg_right e1 (by linarith)
  have k3 : (1 - rd a μ q (ω - ξ)) * (1 - s ξ) = (1 - s ξ) * (1 - rd a μ q (ω - ξ)) := by ring
  show (1 - μ (ω - ξ) - s ξ) / a ≤ (1 - s ξ) * (1 - rd a μ q (ω - ξ))
  linarith

/-- **the linear front and the free part of one pair class and its partner** -/
theorem pair_front_endQ (hν : Col ν) (hμ : Col μ) (hq : Col q) {a Λ κ : ℝ} (ha : 1 ≤ a)
    (hΛ : 1 ≤ Λ) {j : ℕ} (hjc : j ≤ c) (hrj : r j = rd a μ q)
    (hk : Col (r (c - j))) :
    frontQ a κ ν μ (r (c - j)) + (endF c r j Λ + endF c r (c - j) Λ)
      ≤ (∫ ω in (0:ℝ)..Λ, pairF c ν r j ω) + (∫ ω in (0:ℝ)..Λ, pairF c ν r (c - j) ω)
        + κ * ∫ x in (0:ℝ)..1, μ x * x := by
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hcj : c - (c - j) = j := by omega
  set s := r (c - j) with hsd
  have hPc : Continuous (fun ω => ∫ ξ in (0:ℝ)..ω, (1 - μ ξ)) :=
    intervalIntegral.continuous_primitive (fun u v => ii_col hμ.compl u v) 0
  have hQc : Continuous (fun ω => Q s ω) := by
    unfold Q; exact intervalIntegral.continuous_primitive (fun u v => ii_col hk u v) 0
  set G : ℝ → ℝ := fun ω => ((∫ ξ in (0:ℝ)..ω, (1 - μ ξ)) - Q s ω) / a with hGdef
  have hGc : Continuous G := (hPc.sub hQc).div_const a
  have hGi : IntervalIntegrable (fun ω => (1 - ν ω) * G ω) volume 0 1 :=
    (ii_col hν.compl 0 1).mul_continuousOn hGc.continuousOn
  have p1 : (∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω) + endF c r j Λ
      ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
    apply pairF_ge_front_end hν (by rw [hrj]; exact hr) hk hΛ _ hGi
    intro ω hω
    rw [hrj]; exact BBx_frontQ ha hμ hq hk hω.1
  have p2 : (∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω) + endF c r (c - j) Λ
      ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r (c - j) ω := by
    apply pairF_ge_front_end hν hk (by rw [hcj, hrj]; exact hr) hΛ _ hGi
    intro ω hω
    rw [hcj, hrj]; exact BBx_frontQ' ha hμ hq hk hω.1
  have hsw := wswap hν.compl hμ
  have iA : IntervalIntegrable (fun ω => (1 - ν ω) * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ)) volume 0 1 :=
    (ii_col hν.compl 0 1).mul_continuousOn hPc.continuousOn
  have iB : IntervalIntegrable (fun ω => (1 - ν ω) * Q s ω) volume 0 1 :=
    (ii_col hν.compl 0 1).mul_continuousOn hQc.continuousOn
  have e : ∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω
      = ((∫ ω in (0:ℝ)..1, (1 - ν ω) * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ))
          - ∫ ω in (0:ℝ)..1, (1 - ν ω) * Q s ω) / a := by
    rw [← intervalIntegral.integral_sub iA iB, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro ω _
    simp only [hGdef]; ring
  rw [hsw] at e
  have hf : frontQ a κ ν μ s = 2 * (∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω)
      + κ * ∫ x in (0:ℝ)..1, μ x * x := by
    rw [e]; unfold frontQ; field_simp; ring
  rw [hf]
  linarith

end AxayCO

namespace AxayTM

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
theorem TotF_ge_odd_front_endQ (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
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
    (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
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
      + ∑ j ∈ Finset.Ico 1 (h + 1), frontQ (a:ℝ) ((1 - 1 / (c:ℝ)) / (2 * h) * (1 / ((a:ℝ) / c) ^ 2))
          (ccG a c m col) (muC a c j (c * m) col) (rC a c (c - j) (c * m) col)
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
      frontQ (a:ℝ) κ (ccG a c m col) (muC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          + (endF c (fun i => rC a c i (c * m) col) j Λ
            + endF c (fun i => rC a c i (c * m) col) (c - j) Λ)
        ≤ (∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) j ω)
          + (∫ ω in (0:ℝ)..Λ, pairF c (ccG a c m col) (fun i => rC a c i (c * m) col) (c - j) ω)
          + κ * ∫ x in (0:ℝ)..1, muC a c j (c * m) col x * x := by
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    exact pair_front_endQ (c := c) (r := fun i => rC a c i (c * m) col) (col_ccG a c m col) (col_muC a c j (c * m) col)
      (col_qC hco hj'.1 (by omega) hca ha2 (c * m) col) ha1 hΛ1 (j := j) (by omega) rfl
      (hr (c - j) (by omega) (by omega))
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
theorem cost_ge_odd_front_endQ (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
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
    (hX1 : 1 ≤ X₀) (hX0γ : X₀ ≤ (a:ℝ) / c * γ / 8) :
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
      + ∑ j ∈ Finset.Ico 1 (h + 1), frontQ (a:ℝ) ((1 - 1 / (c:ℝ)) / (2 * h) * (1 / ((a:ℝ) / c) ^ 2))
          (ccG a c m col) (muC a c j (c * m) col) (rC a c (c - j) (c * m) col)
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  rw [tot_eq_TotF hco (by omega) hca ha2 col]
  exact TotF_ge_odd_front_endQ hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hu1 hu2 hext
    hX1 hX0γ

end AxayTM
