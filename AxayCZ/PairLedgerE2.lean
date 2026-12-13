/-
  AxayCZ.PairLedgerE2 — **the strengthened ledger for even `c = 2h`.**
    Tot ≥ (2/h)·JK(μ_c, q_c, μ_h, q_h, ν) + Σ_{j=1}^{h−1} (LPe_j + Ex_j),
    Ex_j = ∫_0^1 (1/c)·[(μ_c + μ_h)(Λω)·2 RRx(r_j, r_{c−j})(ω) + (2 − μ_c − μ_h)(Λω)·2 BBx(r_j, r_{c−j})(ω)] dω.
  `tot_ge_ledgerE` drops, on the coupled sums of the two self z-classes `c, h`, the red-red sums of
  the pairs (red-red for red multiples, blue-blue for blue ones). They vanish near 0 when every pair is oriented (one colour blue near 0), but not when
  both colours of a pair are red near 0; `Ex_j` keeps them, so that the even ledger sees that case.
-/
import AxayCZ.PairLedgerE

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the cross term of a pair on the coupled sums of the self z-classes -/
def exE (Λ c : ℝ) (μ0 μ1 rj rk : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then (1 / c) * ((μ0 (Λ * ω) + μ1 (Λ * ω)) * (2 * RRx rj rk ω)
    + (2 - μ0 (Λ * ω) - μ1 (Λ * ω)) * (2 * BBx rj rk ω)) else 0

/-- the pair ledger with the cross term, even `c` -/
def LPe2 (Λ c : ℝ) (μj μk ν r0 r1 rj rk μ0 μ1 : ℝ → ℝ) : ℝ :=
  ∫ ω in (0:ℝ)..Λ, (costPe Λ c μj μk ν r0 r1 rj rk ω + exE Λ c μ0 μ1 rj rk ω)

section exE

variable {Λ c : ℝ} {μ0 μ1 rj rk : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
lemma measurable_exE (h0 : Col μ0) (h1 : Col μ1) (hj : Col rj) (hk : Col rk) :
    Measurable (exE Λ c μ0 μ1 rj rk) := by
  unfold exE
  have m1 : Measurable (fun ω => μ0 (Λ * ω)) := h0.meas.comp (measurable_const_mul _)
  have m2 : Measurable (fun ω => μ1 (Λ * ω)) := h1.meas.comp (measurable_const_mul _)
  have mX := measurable_RRx hj hk
  have mY : Measurable (BBx rj rk) := measurable_RRx hj.compl hk.compl
  have e1 : Measurable (fun ω => (μ0 (Λ * ω) + μ1 (Λ * ω)) * (2 * RRx rj rk ω)) :=
    (m1.add m2).mul (measurable_const.mul mX)
  have e2 : Measurable (fun ω => (2 - μ0 (Λ * ω) - μ1 (Λ * ω)) * (2 * BBx rj rk ω)) :=
    ((measurable_const.sub m1).sub m2).mul (measurable_const.mul mY)
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.mul (e1.add e2)) measurable_const

lemma exE_nonneg (hc1 : 1 ≤ c) (h0 : Col μ0) (h1 : Col μ1) (hj : Col rj) (hk : Col rk) {ω : ℝ}
    (hω : 0 ≤ ω) : 0 ≤ exE Λ c μ0 μ1 rj rk ω := by
  unfold exE
  have hc0 : 0 < c := by linarith
  have r2 := RRx_nonneg hj hk hω
  have b2 := RRx_nonneg hj.compl hk.compl hω
  have u1 := h0.nonneg (Λ * ω); have u2 := h1.nonneg (Λ * ω)
  have v1 := h0.le_one (Λ * ω); have v2 := h1.le_one (Λ * ω)
  unfold BBx
  split_ifs
  · apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  · exact le_rfl

lemma exE_le (hc1 : 1 ≤ c) (h0 : Col μ0) (h1 : Col μ1) (hj : Col rj) (hk : Col rk) {ω : ℝ}
    (hω : 0 ≤ ω) : exE Λ c μ0 μ1 rj rk ω ≤ 8 * ω := by
  unfold exE
  have hc0 : 0 < c := by linarith
  have r2 := RRx_nonneg hj hk hω; have r2' := RRx_le hj hk hω
  have b2 := RRx_nonneg hj.compl hk.compl hω; have b2' := RRx_le hj.compl hk.compl hω
  have u1 := h0.nonneg (Λ * ω); have u2 := h1.nonneg (Λ * ω)
  have v1 := h0.le_one (Λ * ω); have v2 := h1.le_one (Λ * ω)
  have hic : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  have hic0 : 0 ≤ 1 / c := by positivity
  unfold BBx
  split_ifs
  · have e1 : (μ0 (Λ * ω) + μ1 (Λ * ω)) * (2 * RRx rj rk ω)
        + (2 - μ0 (Λ * ω) - μ1 (Λ * ω)) * (2 * RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω)
        ≤ 8 * ω := by nlinarith
    have e2 : 0 ≤ (μ0 (Λ * ω) + μ1 (Λ * ω)) * (2 * RRx rj rk ω)
        + (2 - μ0 (Λ * ω) - μ1 (Λ * ω)) * (2 * RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω) := by
      apply add_nonneg
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  · linarith

lemma ii_exE (hc1 : 1 ≤ c) (h0 : Col μ0) (h1 : Col μ1) (hj : Col rj) (hk : Col rk) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable (exE Λ c μ0 μ1 rj rk) volume u v :=
  ii_of_bound_on (measurable_exE h0 h1 hj hk) huv (C := 8 * v) (fun ω hω => by
    rw [abs_of_nonneg (exE_nonneg hc1 h0 h1 hj hk (hu.trans hω.1))]
    exact (exE_le hc1 h0 h1 hj hk (hu.trans hω.1)).trans (by linarith [hω.2]))

end exE

variable {a c h m : ℕ}

set_option maxHeartbeats 1000000 in
/-- **the pointwise split, even `c`, with the self-class cross terms** -/
theorem point_ledgerE2 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) :
    (2 / (h:ℝ)) * AxayCK.costK ((a:ℝ) / c) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) ω
      + ∑ j ∈ Finset.Ico 1 h, (costPe ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
          + exE ((a:ℝ) / c) c (muC a c c (c * m) col) (muC a c h (c * m) col)
            (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
      ≤ ccG a c m col ω * RRall a c (c * m) col ω
          + (1 - ccG a c m col ω) * BBall a c (c * m) col ω := by
  have hc : 1 ≤ c := by omega
  have ha : 1 ≤ a := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hcr : (c:ℝ) = 2 * h := by exact_mod_cast hch
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set M := c * m with hM
  set R := RRall a c M col ω with hR
  set B := BBall a c M col ω with hB
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hμ : ∀ i, Col (muC a c i M col) := fun i => col_muC a c i M col
  have hcc := hrc c hc le_rfl
  have hch' := hrc h hh (by omega)
  have hpR : ∀ j ∈ Finset.Ico 1 h, 0 ≤ 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact mul_nonneg (by norm_num) (RRx_nonneg (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) hω)
  have hpB : ∀ j ∈ Finset.Ico 1 h, 0 ≤ 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact mul_nonneg (by norm_num) (RRx_nonneg (hrc j (by omega) (by omega)).compl
      (hrc (c - j) (by omega) (by omega)).compl hω)
  have eR := RRall_pairsE (a := a) hch hh M col ω
  have eB := BBall_pairsE (a := a) hch hh M col ω
  rw [← hR] at eR; rw [← hB] at eB
  unfold AxayCK.costK costPe exE
  unfold RR2 BB2 avg
  split_ifs with hω1
  · -- coupled sums: the z-class split
    rw [integrand_split hco hc ha hm col hω1 R B]
    set T : ℕ → ℝ := fun i => muC a c i M col (Λ * ω) * R + (1 - muC a c i M col (Λ * ω)) * B
      with hT
    have hRc : RR (rC a c c M col) ω + RR (rC a c h M col) ω ≤ R := by
      rw [eR]; linarith [Finset.sum_nonneg hpR]
    have hBc : BB (rC a c c M col) ω + BB (rC a c h M col) ω ≤ B := by
      rw [eB]; linarith [Finset.sum_nonneg hpB]
    have hRj : ∀ j ∈ Finset.Ico 1 h, RR (rC a c c M col) ω + RR (rC a c h M col) ω
        + 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω ≤ R := by
      intro j hj; rw [eR]
      linarith [Finset.single_le_sum hpR hj]
    have hBj : ∀ j ∈ Finset.Ico 1 h, BB (rC a c c M col) ω + BB (rC a c h M col) ω
        + 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω ≤ B := by
      intro j hj; rw [eB]
      linarith [Finset.single_le_sum hpB hj]
    have hsum : ∑ i ∈ Finset.Icc 1 c, T i
        = (T c + T h) + ∑ j ∈ Finset.Ico 1 h, (T j + T (c - j)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hc]
      have := sum_pairs_even hh T
      rw [← hch] at this
      rw [this]; ring
    rw [hsum]
    have u1 := (hμ c).nonneg (Λ * ω); have u2 := (hμ c).le_one (Λ * ω)
    have u3 := (hμ h).nonneg (Λ * ω); have u4 := (hμ h).le_one (Λ * ω)
    have hTc : (muC a c c M col (Λ * ω) + muC a c h M col (Λ * ω))
          * (RR (rC a c c M col) ω + RR (rC a c h M col) ω
            + ∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω)
        + (2 - muC a c c M col (Λ * ω) - muC a c h M col (Λ * ω))
          * (BB (rC a c c M col) ω + BB (rC a c h M col) ω
            + ∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω)
          ≤ T c + T h := by
      simp only [hT]
      rw [← eR, ← eB]
      nlinarith
    have hTj : ∀ j ∈ Finset.Ico 1 h,
        (muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω))
            * (RR (rC a c c M col) ω + RR (rC a c h M col) ω
              + 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω)
          + (2 - muC a c j M col (Λ * ω) - muC a c (c - j) M col (Λ * ω))
            * (BB (rC a c c M col) ω + BB (rC a c h M col) ω
              + 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω)
          ≤ T j + T (c - j) := by
      intro j hj
      have v1 := (hμ j).nonneg (Λ * ω); have v2 := (hμ j).le_one (Λ * ω)
      have v3 := (hμ (c - j)).nonneg (Λ * ω); have v4 := (hμ (c - j)).le_one (Λ * ω)
      have h1 := hRj j hj; have h2 := hBj j hj
      simp only [hT]
      nlinarith
    have hic : (0:ℝ) ≤ 1 / c := by positivity
    have eK : (2 / (h:ℝ)) * ((muC a c c M col (Λ * ω) + muC a c h M col (Λ * ω)) / 2
          * ((RR (rC a c c M col) ω + RR (rC a c h M col) ω) / 2)
        + (1 - (muC a c c M col (Λ * ω) + muC a c h M col (Λ * ω)) / 2)
          * ((BB (rC a c c M col) ω + BB (rC a c h M col) ω) / 2))
        = (1 / (c:ℝ)) * ((muC a c c M col (Λ * ω) + muC a c h M col (Λ * ω))
          * (RR (rC a c c M col) ω + RR (rC a c h M col) ω)
        + (2 - muC a c c M col (Λ * ω) - muC a c h M col (Λ * ω))
          * (BB (rC a c c M col) ω + BB (rC a c h M col) ω)) := by
      rw [hcr]; field_simp; ring
    rw [eK]
    have key := add_le_add (mul_le_mul_of_nonneg_left hTc hic)
        (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hTj j hj) hic)
    refine le_trans (le_of_eq ?_) (le_trans key (le_of_eq ?_))
    · simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
      ring
    · rw [← Finset.mul_sum, ← mul_add]
      ring
  · -- free sums: an exact identity
    rw [eR, eB]
    rw [Finset.sum_add_distrib]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hh1 : ((h - 1 : ℕ) : ℝ) = h - 1 := by rw [Nat.cast_sub hh]; simp
    rw [hh1]
    set ν := ccG a c m col ω
    set X := RR (rC a c c M col) ω + RR (rC a c h M col) ω
    set Y := BB (rC a c c M col) ω + BB (rC a c h M col) ω
    have hw : (2 / (h:ℝ)) * (1 / 2) + ((h:ℝ) - 1) * (2 / c) = 1 := by
      rw [hcr]; field_simp; ring
    have e1 : (2 / (h:ℝ)) * (ν * ((RR (rC a c c M col) ω + RR (rC a c h M col) ω) / 2)
          + (1 - ν) * ((BB (rC a c c M col) ω + BB (rC a c h M col) ω) / 2))
        + ((h:ℝ) - 1) * (ν * (2 / c * X)) + ((h:ℝ) - 1) * ((1 - ν) * (2 / c * Y))
        = ν * X + (1 - ν) * Y := by
      linear_combination (ν * X + (1 - ν) * Y) * hw
    linarith


/-- **the strengthened ledger, even `c = 2h`**: the pair ledgers carry the cross terms -/
theorem tot_ge_ledgerE2 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
        (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
      + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hX0 : (0:ℝ) ≤ (a:ℝ) / c := by positivity
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  have hhh := hrc h hh (by omega)
  have iK : IntervalIntegrable (AxayCK.costK ((a:ℝ) / c) (avg (muC a c c (c * m) col)
      (muC a c h (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col))
      volume 0 ((a:ℝ) / c) :=
    AxayCK.ii_cost2K (Col.avg (hμ c) (hμ h)) hν hcc hhh le_rfl hX0
  have iP : ∀ j ∈ Finset.Ico 1 h, IntervalIntegrable (fun ω => costPe ((a:ℝ) / c) c
      (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
      (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col) ω + exE ((a:ℝ) / c) c (muC a c c (c * m) col)
        (muC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω)
      volume 0 ((a:ℝ) / c) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact (ii_costPe hc1 (hμ j) (hμ (c - j)) hν hcc hhh (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) le_rfl hX0).add
      (ii_exE hc1 (hμ c) (hμ h) (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) le_rfl hX0)
  rw [tot_eq hco hc hca ha2 col]
  unfold AxayCK.JK LPe2
  have erd : rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) = rC a c c (c * m) col := rfl
  have erh : rd (a:ℝ) (muC a c h (c * m) col) (qC a c h (c * m) col) = rC a c h (c * m) col := rfl
  rw [erd, erh]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_finsetSum iP,
    ← intervalIntegral.integral_add (iK.const_mul _)
      (by rw [← Finset.sum_fn] at *; exact IntervalIntegrable.sum _ iP)]
  apply intervalIntegral.integral_mono_on hX0
  · exact (iK.const_mul _).add (by
      have := IntervalIntegrable.sum (Finset.Ico 1 h) iP
      rw [Finset.sum_fn] at this
      exact this)
  · exact ii_tot hco hc hca ha2 m col hX0
  intro ω hω
  exact point_ledgerE2 hco hch hh hca ha2 hm col hω.1

end AxayCO
