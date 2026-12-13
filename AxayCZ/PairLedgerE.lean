/-
  AxayCZ.PairLedgerE — **the ledger split for even `c = 2h`** (gcd(a, c) = 1, so `a` is odd).
    Tot ≥ (2/h)·JK(μ_c, q_c, μ_h, q_h, ν) + Σ_{j=1}^{h−1} LPe_j,
  where the two self-paired classes `c` and `h` play the role of the class-c of the odd case:
  on the coupled sums the z-classes `j, c − j` see RR_c + RR_h + 2 RRx(r_j, r_{c−j}) (resp. BB),
  and on the free sums every pair gets the share `2/c` of RR_c + RR_h.
-/
import AxayCZ.PairLedger

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the ledger cost density of a pair, even `c` (two self-paired classes `r0`, `r1`) -/
def costPe (Λ c : ℝ) (μj μk ν r0 r1 rj rk : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then
    (1 / c) * ((μj (Λ * ω) + μk (Λ * ω)) * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      + (2 - μj (Λ * ω) - μk (Λ * ω)) * (BB r0 ω + BB r1 ω + 2 * BBx rj rk ω))
  else ν ω * (2 / c * (RR r0 ω + RR r1 ω) + 2 * RRx rj rk ω)
    + (1 - ν ω) * (2 / c * (BB r0 ω + BB r1 ω) + 2 * BBx rj rk ω)

/-- the ledger of a pair, even `c` -/
def LPe (Λ c : ℝ) (μj μk ν r0 r1 rj rk : ℝ → ℝ) : ℝ :=
  ∫ ω in (0:ℝ)..Λ, costPe Λ c μj μk ν r0 r1 rj rk ω

section costPe

variable {Λ c : ℝ} {μj μk ν r0 r1 rj rk : ℝ → ℝ}

lemma measurable_costPe (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (h0 : Col r0) (h1 : Col r1)
    (hj : Col rj) (hk : Col rk) : Measurable (costPe Λ c μj μk ν r0 r1 rj rk) := by
  unfold costPe
  have m1 : Measurable (fun ω => μj (Λ * ω)) := hμj.meas.comp (measurable_const_mul _)
  have m2 : Measurable (fun ω => μk (Λ * ω)) := hμk.meas.comp (measurable_const_mul _)
  have mR := (measurable_RR h0).add (measurable_RR h1)
  have mB := (measurable_BB h0).add (measurable_BB h1)
  have mX := measurable_RRx hj hk; have mY := measurable_RRx hj.compl hk.compl
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact measurable_const.mul (((m1.add m2).mul (mR.add (measurable_const.mul mX))).add
      (((measurable_const.sub m1).sub m2).mul (mB.add (measurable_const.mul mY))))
  · exact (hν.meas.mul ((measurable_const.mul mR).add (measurable_const.mul mX))).add
      ((measurable_const.sub hν.meas).mul ((measurable_const.mul mB).add (measurable_const.mul mY)))

lemma costPe_nonneg (hc1 : 1 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (h0 : Col r0)
    (h1 : Col r1) (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ costPe Λ c μj μk ν r0 r1 rj rk ω := by
  unfold costPe
  have r1' := RR_nonneg h0 hω; have b1 := BB_nonneg h0 hω
  have r3 := RR_nonneg h1 hω; have b3 := BB_nonneg h1 hω
  have r2 := RRx_nonneg hj hk hω; have b2 := RRx_nonneg hj.compl hk.compl hω
  have hc0 : 0 < c := by linarith
  have u1 := hμj.nonneg (Λ * ω); have u2 := hμj.le_one (Λ * ω)
  have v1 := hμk.nonneg (Λ * ω); have v2 := hμk.le_one (Λ * ω)
  have n1 := hν.nonneg ω; have n2 := hν.le_one ω
  unfold BBx at *
  split_ifs
  · apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  · apply add_nonneg
    · exact mul_nonneg n1 (by positivity)
    · exact mul_nonneg (by linarith) (by positivity)

lemma costPe_le (hc1 : 1 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (h0 : Col r0)
    (h1 : Col r1) (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) :
    costPe Λ c μj μk ν r0 r1 rj rk ω ≤ 16 * ω := by
  unfold costPe
  have r1' := RR_nonneg h0 hω; have b1 := BB_nonneg h0 hω
  have r3 := RR_nonneg h1 hω; have b3 := BB_nonneg h1 hω
  have r2 := RRx_nonneg hj hk hω; have b2 := RRx_nonneg hj.compl hk.compl hω
  have r1'' := RR_le h0 hω; have b1' := BB_le h0 hω
  have r3' := RR_le h1 hω; have b3' := BB_le h1 hω
  have r2' := RRx_le hj hk hω; have b2' := RRx_le hj.compl hk.compl hω
  have hc0 : 0 < c := by linarith
  have hic : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  have hic0 : 0 ≤ 1 / c := by positivity
  have h2c : 2 / c ≤ 2 := by rw [div_le_iff₀ hc0]; linarith
  have h2c0 : 0 ≤ 2 / c := by positivity
  have u1 := hμj.nonneg (Λ * ω); have u2 := hμj.le_one (Λ * ω)
  have v1 := hμk.nonneg (Λ * ω); have v2 := hμk.le_one (Λ * ω)
  have n1 := hν.nonneg ω; have n2 := hν.le_one ω
  unfold BBx at *
  split_ifs
  · have hin : (μj (Λ * ω) + μk (Λ * ω)) * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
        + (2 - μj (Λ * ω) - μk (Λ * ω))
          * (BB r0 ω + BB r1 ω + 2 * RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω)
          ≤ 16 * ω := by
      nlinarith
    have hin0 : 0 ≤ (μj (Λ * ω) + μk (Λ * ω)) * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
        + (2 - μj (Λ * ω) - μk (Λ * ω))
          * (BB r0 ω + BB r1 ω + 2 * RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω) := by
      apply add_nonneg
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    calc 1 / c * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hic hin0
      _ ≤ 16 * ω := by linarith
  · have e1 : 2 / c * (RR r0 ω + RR r1 ω) ≤ 4 * ω := by nlinarith
    have e2 : 2 / c * (BB r0 ω + BB r1 ω) ≤ 4 * ω := by nlinarith
    have e3 : 0 ≤ 2 / c * (RR r0 ω + RR r1 ω) := by positivity
    have e4 : 0 ≤ 2 / c * (BB r0 ω + BB r1 ω) := by positivity
    nlinarith

lemma ii_costPe (hc1 : 1 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (h0 : Col r0)
    (h1 : Col r1) (hj : Col rj) (hk : Col rk) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (costPe Λ c μj μk ν r0 r1 rj rk) volume u v :=
  ii_of_bound_on (measurable_costPe hμj hμk hν h0 h1 hj hk) huv (C := 16 * v) (fun ω hω => by
    rw [abs_of_nonneg (costPe_nonneg hc1 hμj hμk hν h0 h1 hj hk (hu.trans hω.1))]
    exact (costPe_le hc1 hμj hμk hν h0 h1 hj hk (hu.trans hω.1)).trans (by linarith [hω.2]))

end costPe

/-- the sum over `[1, 2h)` as the middle term plus a sum over pairs `{j, 2h − j}` -/
lemma sum_pairs_even {h : ℕ} (hh : 1 ≤ h) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico 1 (2 * h), f i
      = f h + ∑ j ∈ Finset.Ico 1 h, (f j + f (2 * h - j)) := by
  rw [Finset.sum_add_distrib, Finset.sum_Ico_reflect f 1 (show h ≤ 2 * h + 1 by omega)]
  rw [show 2 * h + 1 - h = h + 1 by omega, show 2 * h + 1 - 1 = 2 * h by omega]
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ h by omega) (show h ≤ 2 * h by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show h < 2 * h by omega)]
  ring

lemma RRx_self (r : ℝ → ℝ) (ω : ℝ) : RRx r r ω = RR r ω := rfl

lemma BBx_self (r : ℝ → ℝ) (ω : ℝ) : BBx r r ω = BB r ω := rfl

variable {a c h m : ℕ}

lemma RRall_pairsE (hch : c = 2 * h) (hh : 1 ≤ h) (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    RRall a c M col ω = RR (rC a c c M col) ω + RR (rC a c h M col) ω
      + ∑ j ∈ Finset.Ico 1 h, 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω := by
  unfold RRall
  subst hch
  rw [sum_pairs_even hh, show 2 * h - h = h by omega, RRx_self, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Ico] at hj
  rw [show 2 * h - (2 * h - j) = j by omega, RRx_comm (rC a _ (2 * h - j) M col)]
  ring

lemma BBall_pairsE (hch : c = 2 * h) (hh : 1 ≤ h) (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    BBall a c M col ω = BB (rC a c c M col) ω + BB (rC a c h M col) ω
      + ∑ j ∈ Finset.Ico 1 h, 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω := by
  unfold BBall
  subst hch
  rw [sum_pairs_even hh, show 2 * h - h = h by omega, BBx_self, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Ico] at hj
  rw [show 2 * h - (2 * h - j) = j by omega, BBx_comm (rC a _ (2 * h - j) M col)]
  ring

set_option maxHeartbeats 1000000 in
/-- **the pointwise split, even `c`** -/
theorem point_ledgerE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) :
    (2 / (h:ℝ)) * AxayCK.costK ((a:ℝ) / c) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) ω
      + ∑ j ∈ Finset.Ico 1 h, costPe ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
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
  unfold AxayCK.costK costPe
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
          * (RR (rC a c c M col) ω + RR (rC a c h M col) ω)
        + (2 - muC a c c M col (Λ * ω) - muC a c h M col (Λ * ω))
          * (BB (rC a c c M col) ω + BB (rC a c h M col) ω) ≤ T c + T h := by
      simp only [hT]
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
    refine le_trans key (le_of_eq ?_)
    rw [← Finset.mul_sum, ← mul_add]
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


/-- **the total cost dominates the coupled self cost and the pair ledgers** (even `c = 2h`) -/
theorem tot_ge_ledgerE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
        (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
      + ∑ j ∈ Finset.Ico 1 h, LPe ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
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
  have iP : ∀ j ∈ Finset.Ico 1 h, IntervalIntegrable (costPe ((a:ℝ) / c) c
      (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
      (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col)) volume 0 ((a:ℝ) / c) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ii_costPe hc1 (hμ j) (hμ (c - j)) hν hcc hhh (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) le_rfl hX0
  rw [tot_eq hco hc hca ha2 col]
  unfold AxayCK.JK LPe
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
  exact point_ledgerE hco hch hh hca ha2 hm col hω.1

end AxayCO
