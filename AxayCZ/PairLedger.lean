/-
  AxayCZ.PairLedger — **splitting the total cost into the class-c cost and one ledger per pair**
  (odd `c = 2h + 1`, gcd(a, c) = 1).
    Tot ≥ (1/c)·JK(μ_c, q_c, ν) + Σ_{j=1}^{h} LP_j,
  LP_j = ∫₀^Λ costP, where on the coupled sums the two z-classes `j, c − j` of the pair see
  RR_c + 2 RRx(r_j, r_{c−j}) (resp. BB) and on the free sums the pair gets the share `2/c` of the
  class-c terms.
-/
import AxayCZ.PairSplit

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {r s : ℝ → ℝ}

lemma RRx_comm (r s : ℝ → ℝ) (ω : ℝ) : RRx r s ω = RRx s r ω := by
  unfold RRx
  have h := intervalIntegral.integral_comp_sub_left (fun ξ => r ξ * s (ω - ξ)) (a := 0) (b := ω) ω
  simp only [sub_self, sub_zero] at h
  calc ∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ)
      = ∫ x in (0:ℝ)..ω, r (ω - x) * s (ω - (ω - x)) := h.symm
    _ = ∫ ξ in (0:ℝ)..ω, s ξ * r (ω - ξ) := by
        congr 1; ext x; rw [sub_sub_cancel]; ring

lemma BBx_comm (r s : ℝ → ℝ) (ω : ℝ) : BBx r s ω = BBx s r ω := RRx_comm _ _ ω

/-- the sum over `[1, 2h+1)` as a sum over pairs `{j, 2h+1−j}` -/
lemma sum_pairs (h : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico 1 (2 * h + 1), f i
      = ∑ j ∈ Finset.Ico 1 (h + 1), (f j + f (2 * h + 1 - j)) := by
  rw [Finset.sum_add_distrib, Finset.sum_Ico_reflect f 1 (show h + 1 ≤ 2 * h + 1 + 1 by omega)]
  rw [show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega, show 2 * h + 1 + 1 - 1 = 2 * h + 1 by omega]
  rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]

/-- the ledger cost density of a pair -/
def costP (Λ c : ℝ) (μj μk ν rc rj rk : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then
    (1 / c) * ((μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω)
      + (2 - μj (Λ * ω) - μk (Λ * ω)) * (BB rc ω + 2 * BBx rj rk ω))
  else ν ω * (2 / c * RR rc ω + 2 * RRx rj rk ω)
    + (1 - ν ω) * (2 / c * BB rc ω + 2 * BBx rj rk ω)

/-- the ledger of a pair -/
def LP (Λ c : ℝ) (μj μk ν rc rj rk : ℝ → ℝ) : ℝ :=
  ∫ ω in (0:ℝ)..Λ, costP Λ c μj μk ν rc rj rk ω

section costP

variable {Λ c : ℝ} {μj μk ν rc rj rk : ℝ → ℝ}

lemma measurable_costP (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hj : Col rj)
    (hk : Col rk) : Measurable (costP Λ c μj μk ν rc rj rk) := by
  unfold costP
  have m1 : Measurable (fun ω => μj (Λ * ω)) := hμj.meas.comp (measurable_const_mul _)
  have m2 : Measurable (fun ω => μk (Λ * ω)) := hμk.meas.comp (measurable_const_mul _)
  have mR := measurable_RR hc; have mB := measurable_BB hc
  have mX := measurable_RRx hj hk; have mY := measurable_RRx hj.compl hk.compl
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact measurable_const.mul (((m1.add m2).mul (mR.add (measurable_const.mul mX))).add
      (((measurable_const.sub m1).sub m2).mul (mB.add (measurable_const.mul mY))))
  · exact (hν.meas.mul ((measurable_const.mul mR).add (measurable_const.mul mX))).add
      ((measurable_const.sub hν.meas).mul ((measurable_const.mul mB).add (measurable_const.mul mY)))

lemma costP_nonneg (hc1 : 1 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ costP Λ c μj μk ν rc rj rk ω := by
  unfold costP
  have r1 := RR_nonneg hc hω; have b1 := BB_nonneg hc hω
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

lemma costP_le (hc1 : 1 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) : costP Λ c μj μk ν rc rj rk ω ≤ 12 * ω := by
  unfold costP
  have r1 := RR_nonneg hc hω; have b1 := BB_nonneg hc hω
  have r2 := RRx_nonneg hj hk hω; have b2 := RRx_nonneg hj.compl hk.compl hω
  have r1' := RR_le hc hω; have b1' := BB_le hc hω
  have r2' := RRx_le hj hk hω; have b2' := RRx_le hj.compl hk.compl hω
  have hc0 : 0 < c := by linarith
  have hic : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  have hic0 : 0 ≤ 1 / c := by positivity
  have h2c : 2 / c ≤ 2 := by rw [div_le_iff₀ hc0]; linarith
  have u1 := hμj.nonneg (Λ * ω); have u2 := hμj.le_one (Λ * ω)
  have v1 := hμk.nonneg (Λ * ω); have v2 := hμk.le_one (Λ * ω)
  have n1 := hν.nonneg ω; have n2 := hν.le_one ω
  unfold BBx at *
  split_ifs
  · have hin : (μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω)
        + (2 - μj (Λ * ω) - μk (Λ * ω))
          * (BB rc ω + 2 * RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω) ≤ 12 * ω := by
      nlinarith
    have hin0 : 0 ≤ (μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω)
        + (2 - μj (Λ * ω) - μk (Λ * ω))
          * (BB rc ω + 2 * RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω) := by
      apply add_nonneg
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    calc 1 / c * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hic hin0
      _ ≤ 12 * ω := by linarith
  · have e1 : 2 / c * RR rc ω ≤ 2 * ω := by nlinarith
    have e2 : 2 / c * BB rc ω ≤ 2 * ω := by nlinarith
    nlinarith

lemma ii_costP (hc1 : 1 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {X : ℝ} (hX : 0 ≤ X) :
    IntervalIntegrable (costP Λ c μj μk ν rc rj rk) volume 0 X :=
  ii_of_bound_on (measurable_costP hμj hμk hν hc hj hk) hX (C := 12 * X) (fun ω hω => by
    rw [abs_of_nonneg (costP_nonneg hc1 hμj hμk hν hc hj hk hω.1)]
    exact (costP_le hc1 hμj hμk hν hc hj hk hω.1).trans (by linarith [hω.2]))

end costP

variable {a c h m : ℕ}

lemma avg_self (f : ℝ → ℝ) (x : ℝ) : avg f f x = f x := by unfold avg; ring

lemma RR2_self (r : ℝ → ℝ) (ω : ℝ) : RR2 r r ω = RR r ω := by unfold RR2; ring

lemma BB2_self (r : ℝ → ℝ) (ω : ℝ) : BB2 r r ω = BB r ω := by unfold BB2; ring

/-- the pair part of the red pairs -/
lemma RRall_pairs (hch : c = 2 * h + 1) (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    RRall a c M col ω = RR (rC a c c M col) ω
      + ∑ j ∈ Finset.Ico 1 (h + 1), 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω := by
  unfold RRall
  congr 1
  subst hch
  rw [sum_pairs h]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Ico] at hj
  rw [show 2 * h + 1 - (2 * h + 1 - j) = j by omega, RRx_comm (rC a _ (2 * h + 1 - j) M col)]
  ring

lemma BBall_pairs (hch : c = 2 * h + 1) (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    BBall a c M col ω = BB (rC a c c M col) ω
      + ∑ j ∈ Finset.Ico 1 (h + 1), 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω := by
  unfold BBall
  congr 1
  subst hch
  rw [sum_pairs h]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Ico] at hj
  rw [show 2 * h + 1 - (2 * h + 1 - j) = j by omega, BBx_comm (rC a _ (2 * h + 1 - j) M col)]
  ring

/-- **the pointwise split** -/
theorem point_ledger (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) :
    (1 / (c:ℝ)) * AxayCK.costK ((a:ℝ) / c) (avg (muC a c c (c * m) col) (muC a c c (c * m) col))
        (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω
      + ∑ j ∈ Finset.Ico 1 (h + 1), costP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
      ≤ ccG a c m col ω * RRall a c (c * m) col ω
          + (1 - ccG a c m col ω) * BBall a c (c * m) col ω := by
  have hc : 1 ≤ c := by omega
  have ha : 1 ≤ a := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set M := c * m with hM
  set R := RRall a c M col ω with hR
  set B := BBall a c M col ω with hB
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hμ : ∀ i, Col (muC a c i M col) := fun i => col_muC a c i M col
  have hcc := hrc c hc le_rfl
  -- pair terms are nonneg and bounded by the totals
  have hpR : ∀ j ∈ Finset.Ico 1 (h + 1), 0 ≤ 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact mul_nonneg (by norm_num) (RRx_nonneg (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) hω)
  have hpB : ∀ j ∈ Finset.Ico 1 (h + 1), 0 ≤ 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact mul_nonneg (by norm_num) (RRx_nonneg (hrc j (by omega) (by omega)).compl
      (hrc (c - j) (by omega) (by omega)).compl hω)
  have eR := RRall_pairs (a := a) hch M col ω
  have eB := BBall_pairs (a := a) hch M col ω
  rw [← hR] at eR; rw [← hB] at eB
  unfold AxayCK.costK costP
  simp only [avg_self, RR2_self, BB2_self]
  split_ifs with hω1
  · -- coupled sums: the z-class split
    rw [integrand_split hco hc ha hm col hω1 R B]
    set T : ℕ → ℝ := fun i => muC a c i M col (Λ * ω) * R + (1 - muC a c i M col (Λ * ω)) * B
      with hT
    have hRc : RR (rC a c c M col) ω ≤ R := by
      rw [eR]; linarith [Finset.sum_nonneg hpR]
    have hBc : BB (rC a c c M col) ω ≤ B := by
      rw [eB]; linarith [Finset.sum_nonneg hpB]
    have hRj : ∀ j ∈ Finset.Ico 1 (h + 1),
        RR (rC a c c M col) ω + 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω ≤ R := by
      intro j hj; rw [eR]
      linarith [Finset.single_le_sum hpR hj]
    have hBj : ∀ j ∈ Finset.Ico 1 (h + 1),
        BB (rC a c c M col) ω + 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω ≤ B := by
      intro j hj; rw [eB]
      linarith [Finset.single_le_sum hpB hj]
    -- the sum over all z-classes
    have hsum : ∑ i ∈ Finset.Icc 1 c, T i
        = T c + ∑ j ∈ Finset.Ico 1 (h + 1), (T j + T (c - j)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hc, add_comm]
      congr 1
      subst hch
      exact sum_pairs h T
    rw [hsum]
    have hTc : muC a c c M col (Λ * ω) * RR (rC a c c M col) ω
        + (1 - muC a c c M col (Λ * ω)) * BB (rC a c c M col) ω ≤ T c := by
      have u1 := (hμ c).nonneg (Λ * ω); have u2 := (hμ c).le_one (Λ * ω)
      simp only [hT]
      nlinarith
    have hTj : ∀ j ∈ Finset.Ico 1 (h + 1),
        (muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω))
            * (RR (rC a c c M col) ω + 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω)
          + (2 - muC a c j M col (Λ * ω) - muC a c (c - j) M col (Λ * ω))
            * (BB (rC a c c M col) ω + 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω)
          ≤ T j + T (c - j) := by
      intro j hj
      have u1 := (hμ j).nonneg (Λ * ω); have u2 := (hμ j).le_one (Λ * ω)
      have v1 := (hμ (c - j)).nonneg (Λ * ω); have v2 := (hμ (c - j)).le_one (Λ * ω)
      have h1 := hRj j hj; have h2 := hBj j hj
      simp only [hT]
      nlinarith
    have hic : (0:ℝ) ≤ 1 / c := by positivity
    have key : (1 / (c:ℝ)) * (muC a c c M col (Λ * ω) * RR (rC a c c M col) ω
          + (1 - muC a c c M col (Λ * ω)) * BB (rC a c c M col) ω)
        + ∑ j ∈ Finset.Ico 1 (h + 1), (1 / (c:ℝ)) *
          ((muC a c j M col (Λ * ω) + muC a c (c - j) M col (Λ * ω))
            * (RR (rC a c c M col) ω + 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω)
          + (2 - muC a c j M col (Λ * ω) - muC a c (c - j) M col (Λ * ω))
            * (BB (rC a c c M col) ω + 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω))
        ≤ (1 / (c:ℝ)) * (T c + ∑ j ∈ Finset.Ico 1 (h + 1), (T j + T (c - j))) := by
      rw [mul_add (1 / (c:ℝ)) (T c), Finset.mul_sum (Finset.Ico 1 (h + 1))]
      exact add_le_add (mul_le_mul_of_nonneg_left hTc hic)
        (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hTj j hj) hic)
    exact le_trans key (le_of_eq (by rw [div_eq_mul_inv]; ring))
  · -- free sums: an exact identity
    rw [eR, eB]
    have hh : (1 / (c:ℝ)) + (h:ℝ) * (2 / c) = 1 := by
      have : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
      rw [this]; field_simp; ring
    rw [Finset.sum_add_distrib]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    set ν := ccG a c m col ω
    set X := RR (rC a c c M col) ω
    set Y := BB (rC a c c M col) ω
    have e1 : (1 / (c:ℝ)) * (ν * X + (1 - ν) * Y) + (h:ℝ) * (ν * (2 / c * X))
        + (h:ℝ) * ((1 - ν) * (2 / c * Y)) = ν * X + (1 - ν) * Y := by
      linear_combination (ν * X + (1 - ν) * Y) * hh
    linarith

end AxayCO

namespace AxayCO

variable {a c h m : ℕ}

lemma ii_tot (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (col : ℕ → Bool) {X : ℝ} (hX : 0 ≤ X) :
    IntervalIntegrable (fun ω => ccG a c m col ω * RRall a c (c * m) col ω
      + (1 - ccG a c m col ω) * BBall a c (c * m) col ω) volume 0 X := by
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hcc := hrc c hc le_rfl
  have mR : Measurable (RRall a c (c * m) col) := by
    unfold RRall
    refine (measurable_RR hcc).add (Finset.measurable_sum _ fun j hj => ?_)
    simp only [Finset.mem_Ico] at hj
    exact measurable_RRx (hrc j hj.1 (by omega)) (hrc (c - j) (by omega) (by omega))
  have mB : Measurable (BBall a c (c * m) col) := by
    unfold BBall
    refine (measurable_BB hcc).add (Finset.measurable_sum _ fun j hj => ?_)
    simp only [Finset.mem_Ico] at hj
    have hj1 := hrc j hj.1 (by omega)
    have hj2 := hrc (c - j) (by omega) (by omega)
    have hm := measurable_RRx hj1.compl hj2.compl
    exact hm
  have bR : ∀ ω, 0 ≤ ω → 0 ≤ RRall a c (c * m) col ω ∧ RRall a c (c * m) col ω ≤ c * ω := by
    intro ω hω
    unfold RRall
    have s0 : 0 ≤ ∑ j ∈ Finset.Ico 1 c, RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω :=
      Finset.sum_nonneg fun j hj => by
        simp only [Finset.mem_Ico] at hj
        exact RRx_nonneg (hrc j hj.1 (by omega)) (hrc (c - j) (by omega) (by omega)) hω
    have s1 : ∑ j ∈ Finset.Ico 1 c, RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
        ≤ ∑ j ∈ Finset.Ico 1 c, ω := Finset.sum_le_sum fun j hj => by
          simp only [Finset.mem_Ico] at hj
          exact RRx_le (hrc j hj.1 (by omega)) (hrc (c - j) (by omega) (by omega)) hω
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at s1
    have hcr : ((c - 1 : ℕ) : ℝ) = c - 1 := by rw [Nat.cast_sub hc]; simp
    rw [hcr] at s1
    exact ⟨add_nonneg (RR_nonneg hcc hω) s0, by linarith [RR_le hcc hω]⟩
  have bB : ∀ ω, 0 ≤ ω → 0 ≤ BBall a c (c * m) col ω ∧ BBall a c (c * m) col ω ≤ c * ω := by
    intro ω hω
    unfold BBall
    have s0 : 0 ≤ ∑ j ∈ Finset.Ico 1 c, BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω :=
      Finset.sum_nonneg fun j hj => by
        simp only [Finset.mem_Ico] at hj
        have hj1 := hrc j hj.1 (by omega)
        have hj2 := hrc (c - j) (by omega) (by omega)
        have hm := RRx_nonneg hj1.compl hj2.compl hω
        exact hm
    have s1 : ∑ j ∈ Finset.Ico 1 c, BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
        ≤ ∑ j ∈ Finset.Ico 1 c, ω := Finset.sum_le_sum fun j hj => by
          simp only [Finset.mem_Ico] at hj
          have hj1 := hrc j hj.1 (by omega)
          have hj2 := hrc (c - j) (by omega) (by omega)
          have hm := RRx_le hj1.compl hj2.compl hω
          exact hm
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at s1
    have hcr : ((c - 1 : ℕ) : ℝ) = c - 1 := by rw [Nat.cast_sub hc]; simp
    rw [hcr] at s1
    exact ⟨add_nonneg (BB_nonneg hcc hω) s0, by linarith [BB_le hcc hω]⟩
  refine ii_of_bound_on ((hν.meas.mul mR).add ((measurable_const.sub hν.meas).mul mB)) hX
    (C := c * X) (fun ω hω => ?_)
  obtain ⟨r0, r1⟩ := bR ω hω.1
  obtain ⟨b0, b1⟩ := bB ω hω.1
  have n0 := hν.nonneg ω; have n1 := hν.le_one ω
  have hc0 : (0:ℝ) ≤ c := by positivity
  have hX' : (c:ℝ) * ω ≤ c * X := mul_le_mul_of_nonneg_left hω.2 hc0
  show |ccG a c m col ω * RRall a c (c * m) col ω
    + (1 - ccG a c m col ω) * BBall a c (c * m) col ω| ≤ c * X
  rw [abs_of_nonneg (add_nonneg (mul_nonneg n0 r0) (mul_nonneg (by linarith) b0))]
  nlinarith

/-- **the total cost dominates the class-c cost and the pair ledgers** (odd `c = 2h+1`) -/
theorem tot_ge_ledger (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
        (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
      + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hX0 : (0:ℝ) ≤ (a:ℝ) / c := by positivity
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  have iK : IntervalIntegrable (AxayCK.costK ((a:ℝ) / c) (avg (muC a c c (c * m) col)
      (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col))
      volume 0 ((a:ℝ) / c) :=
    AxayCK.ii_cost2K (Col.avg (hμ c) (hμ c)) hν hcc hcc le_rfl hX0
  have iP : ∀ j ∈ Finset.Ico 1 (h + 1), IntervalIntegrable (costP ((a:ℝ) / c) c
      (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
      (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) volume 0
      ((a:ℝ) / c) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ii_costP hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) hX0
  rw [tot_eq hco hc hca ha2 col]
  unfold AxayCK.JK LP
  have erd : rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) = rC a c c (c * m) col := rfl
  rw [erd]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_finsetSum iP,
    ← intervalIntegral.integral_add (iK.const_mul _)
      (by rw [← Finset.sum_fn] at *; exact IntervalIntegrable.sum _ iP)]
  apply intervalIntegral.integral_mono_on hX0
  · exact (iK.const_mul _).add (by
      have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) iP
      rw [Finset.sum_fn] at this
      exact this)
  · exact ii_tot hco hc hca ha2 m col hX0
  intro ω hω
  have := point_ledger hco hch hca ha2 hm col hω.1
  exact this

end AxayCO
