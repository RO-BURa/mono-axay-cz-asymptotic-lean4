/-
  AxayCZ.PairEnd — the pair terms beyond the front.
  Prepared with an AI Assistant.

  `PairFront.pair_front` uses a pair term only on the z region ω ∈ [0, 1] and drops the rest.
  On ω ∈ [1, Λ] a pair term ν RRx + (1 − ν) BBx is at least min(RRx, BBx) (`pairF_ge_min`), so
    endF j = ∫₁^Λ min(RRx(r_j, r_{c−j}), BBx(r_j, r_{c−j}))
  can be added for the class and for its partner (`pair_front_end`), and
  `cost_ge_odd_front_end` is `ThetaPairK.cost_ge_odd_front_keep` with
    + Σ_{j=1}^{h} (endF j + endF (c − j))
  on the left.  On the fixed family this is the pair share of the free cost, which the end
  window of the J₋ classes would raise.
-/
import AxayCZ.ThetaPairK

open MeasureTheory Set Finset Asym AxayC2 AxayCO AxayCG

noncomputable section

namespace AxayCO

/-- the free (ω ∈ [1, Λ]) lower bound of one pair term -/
def endF (c : ℕ) (r : ℕ → ℝ → ℝ) (j : ℕ) (Λ : ℝ) : ℝ :=
  ∫ ω in (1:ℝ)..Λ, min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω)

variable {ν μ q : ℝ → ℝ} {c : ℕ} {r : ℕ → ℝ → ℝ}

lemma pairF_ge_min (hν : Col ν) {j : ℕ} (ω : ℝ) :
    min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω) ≤ pairF c ν r j ω := by
  unfold pairF
  have k1 := hν.nonneg ω
  have k2 : 0 ≤ 1 - ν ω := by linarith [hν.le_one ω]
  have m1 := mul_le_mul_of_nonneg_left
    (min_le_left (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω)) k1
  have m2 := mul_le_mul_of_nonneg_left
    (min_le_right (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω)) k2
  have e : min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω)
      = ν ω * min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω)
        + (1 - ν ω) * min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω) := by ring
  linarith

/-- a pair term over `[0, Λ]` is at least its blue front over `[0, 1]` plus its free part -/
lemma pairF_ge_front_end (hν : Col ν) {j : ℕ} (hj : Col (r j)) (hk : Col (r (c - j))) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) {B : ℝ → ℝ} (hB : ∀ ω ∈ Icc (0:ℝ) 1, B ω ≤ BBx (r j) (r (c - j)) ω)
    (hBi : IntervalIntegrable (fun ω => (1 - ν ω) * B ω) volume 0 1) :
    (∫ ω in (0:ℝ)..1, (1 - ν ω) * B ω) + endF c r j Λ ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
  have i0 := ii_pairF (c := c) hν hj hk (zero_le_one)
  have iΛ := ii_pairF (c := c) hν hj hk (show (0:ℝ) ≤ Λ by linarith)
  have i1 : IntervalIntegrable (pairF c ν r j) volume 1 Λ :=
    iΛ.mono_set (by
      rw [Set.uIcc_of_le hΛ, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1]
  have hmR : Measurable (RRx (r j) (r (c - j))) := measurable_RRx hj hk
  have hmB : Measurable (BBx (r j) (r (c - j))) := by
    unfold BBx; exact measurable_RRx hj.compl hk.compl
  have hm : Measurable (fun ω => min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω)) :=
    Measurable.min hmR hmB
  have im : IntervalIntegrable
      (fun ω => min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω)) volume 1 Λ :=
    ii_of_bound_on hm hΛ (C := Λ) (fun ω hω => by
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have b1 : 0 ≤ RRx (r j) (r (c - j)) ω := RRx_nonneg hj hk hω0
      have b2 : 0 ≤ BBx (r j) (r (c - j)) ω := RRx_nonneg hj.compl hk.compl hω0
      have b3 : RRx (r j) (r (c - j)) ω ≤ ω := RRx_le hj hk hω0
      have hm0 : 0 ≤ min (RRx (r j) (r (c - j)) ω) (BBx (r j) (r (c - j)) ω) := le_min b1 b2
      rw [abs_of_nonneg hm0]
      exact (min_le_left _ _).trans (b3.trans hω.2))
  have h2 : endF c r j Λ ≤ ∫ ω in (1:ℝ)..Λ, pairF c ν r j ω := by
    unfold endF
    exact intervalIntegral.integral_mono_on hΛ im i1 (fun ω _ => pairF_ge_min (c := c) (r := r) (j := j) hν ω)
  have h1 : ∫ ω in (0:ℝ)..1, (1 - ν ω) * B ω ≤ ∫ ω in (0:ℝ)..1, pairF c ν r j ω := by
    apply intervalIntegral.integral_mono_on zero_le_one hBi i0
    intro ω hω
    unfold pairF
    have := hB ω hω
    have k1 : 0 ≤ ν ω * RRx (r j) (r (c - j)) ω := mul_nonneg (hν.nonneg ω) (RRx_nonneg hj hk hω.1)
    have k2 : (1 - ν ω) * B ω ≤ (1 - ν ω) * BBx (r j) (r (c - j)) ω :=
      mul_le_mul_of_nonneg_left this (by linarith [hν.le_one ω])
    linarith
  linarith

/-- **the front and the free part of one pair class and its partner** -/
theorem pair_front_end (hν : Col ν) (hμ : Col μ) (hq : Col q) {a ε Λ κ : ℝ} (ha : 1 ≤ a)
    (hΛ : 1 ≤ Λ) {j : ℕ} (hjc : j ≤ c) (hrj : r j = rd a μ q)
    (hk : Col (r (c - j))) (hkε : ∀ x ∈ Icc (0:ℝ) 1, r (c - j) x ≤ ε) :
    (∫ x in (0:ℝ)..1, min (2 * (1 - ε) / a * ∫ ω in x..1, (1 - ν ω)) (κ * x))
        + (endF c r j Λ + endF c r (c - j) Λ)
      ≤ (∫ ω in (0:ℝ)..Λ, pairF c ν r j ω) + (∫ ω in (0:ℝ)..Λ, pairF c ν r (c - j) ω)
        + κ * ∫ x in (0:ℝ)..1, μ x * x := by
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hcj : c - (c - j) = j := by omega
  set G : ℝ → ℝ := fun ω => (1 - ε) / a * ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) with hGdef
  have hGc : Continuous G := continuous_const.mul
    (intervalIntegral.continuous_primitive (fun u v => ii_col hμ.compl u v) 0)
  have hGi : IntervalIntegrable (fun ω => (1 - ν ω) * G ω) volume 0 1 :=
    (ii_col hν.compl 0 1).mul_continuousOn hGc.continuousOn
  have p1 : (∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω) + endF c r j Λ
      ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
    apply pairF_ge_front_end hν (by rw [hrj]; exact hr) hk hΛ _ hGi
    intro ω hω
    rw [hrj]; exact BBx_front ha hμ hq hk hkε hω.1 hω.2
  have p2 : (∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω) + endF c r (c - j) Λ
      ≤ ∫ ω in (0:ℝ)..Λ, pairF c ν r (c - j) ω := by
    apply pairF_ge_front_end hν hk (by rw [hcj, hrj]; exact hr) hΛ _ hGi
    intro ω hω
    rw [hcj, hrj]; exact BBx_front' ha hμ hq hk hkε hω.1 hω.2
  have hsw := wswap hν.compl hμ
  have e : ∫ ω in (0:ℝ)..1, (1 - ν ω) * G ω
      = (1 - ε) / a * ∫ x in (0:ℝ)..1, (1 - μ x) * ∫ ω in x..1, (1 - ν ω) := by
    rw [← hsw, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ω _
    simp only [hGdef]; ring
  have hm := front_min hμ (cont_tailW hν.compl) (2 * (1 - ε) / a) κ
  have e2 : 2 * (1 - ε) / a * ∫ x in (0:ℝ)..1, (1 - μ x) * ∫ ω in x..1, (1 - ν ω)
      = 2 * ((1 - ε) / a * ∫ x in (0:ℝ)..1, (1 - μ x) * ∫ ω in x..1, (1 - ν ω)) := by ring
  rw [e2, ← e] at hm
  linarith

end AxayCO

namespace AxayTM

variable {a c h m : ℕ}

theorem TotF_ge_odd_front_end (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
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
  have key := TotF_ge_odd_keep0 hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext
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
theorem cost_ge_odd_front_end (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hh : 1 ≤ h) (ha2 : 2 ≤ a)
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
  exact TotF_ge_odd_front_end hco hch hh ha2 hca hm col ha12 has ha24 hγ hγ2 hδ hbal hY hβA hg hext
    hX1 hX0γ hε

end AxayTM
