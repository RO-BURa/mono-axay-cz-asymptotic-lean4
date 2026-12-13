/-
  AxayCZ.PairSplit — **the total continuum cost as one integral, split by z-class.**
    JOC + Σ_j JPC_j = ∫₀^Λ [ ν RRall + (1 − ν) BBall ],
  RRall = RR(r_c) + Σ_{1 ≤ j < c} RRx(r_j, r_{c−j}),  BBall likewise, ν = ccG, and on the coupled
  sums ω ≤ 1 (gcd(a, c) = 1)
    ν RRall + (1 − ν) BBall = (1/c) Σ_{i=1}^{c} [ μ_i(Λω) RRall + (1 − μ_i(Λω)) BBall ].
-/
import AxayCZ.PairMul

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {r s : ℝ → ℝ}

theorem RRx_sub_BBx (hr : Col r) (hs : Col s) (ω : ℝ) :
    RRx r s ω - BBx r s ω = Q r ω + Q s ω - ω := by
  unfold BBx RRx Q
  have h1 : IntervalIntegrable (fun ξ => r ξ * s (ω - ξ)) volume 0 ω :=
    ii_of_bound (hr.meas.mul (hs.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hr.abs_le ξ) (hs.abs_le (ω - ξ))) 0 ω
  have h2 : IntervalIntegrable (fun ξ => (1 - r ξ) * (1 - s (ω - ξ))) volume 0 ω :=
    ii_of_bound (hr.compl.meas.mul (hs.compl.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hr.compl.abs_le ξ) (hs.compl.abs_le (ω - ξ))) 0 ω
  rw [← intervalIntegral.integral_sub h1 h2]
  have e : ∀ ξ, r ξ * s (ω - ξ) - (1 - r ξ) * (1 - s (ω - ξ)) = (r ξ + s (ω - ξ)) - 1 := by
    intro ξ; ring
  simp_rw [e]
  have hr1 : IntervalIntegrable r volume 0 ω := ii_col hr 0 ω
  have hs2 : IntervalIntegrable (fun ξ => s (ω - ξ)) volume 0 ω := ii_rev hs ω 0 ω
  rw [intervalIntegral.integral_sub (hr1.add hs2) intervalIntegrable_const,
    intervalIntegral.integral_add hr1 hs2, intervalIntegral.integral_comp_sub_left
      (fun x => s x)]
  simp only [sub_self, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]

variable {a c : ℕ}

/-- all red pairs of a z-residue-compatible sum -/
def RRall (a c M : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ :=
  RR (rC a c c M col) ω + ∑ j ∈ Finset.Ico 1 c, RRx (rC a c j M col) (rC a c (c - j) M col) ω

def BBall (a c M : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ :=
  BB (rC a c c M col) ω + ∑ j ∈ Finset.Ico 1 c, BBx (rC a c j M col) (rC a c (c - j) M col) ω

lemma col_rC (hco : Nat.Coprime a c) (hi1 : 1 ≤ i) (hic : i ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (M : ℕ) (col : ℕ → Bool) : Col (rC a c i M col) :=
  Col.rd (by exact_mod_cast (show 1 ≤ a by omega)) (col_muC a c i M col)
    (col_qC hco hi1 hic hca ha2 M col)

lemma ii_bounded {f : ℝ → ℝ} (hf : Measurable f) {C X : ℝ} (hX : 0 ≤ X)
    (hC : ∀ x ∈ Icc 0 X, |f x| ≤ C) : IntervalIntegrable f volume 0 X :=
  ii_of_bound_on hf hX hC

/-- **the total cost as one integral** -/
theorem tot_eq (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) {m : ℕ}
    (col : ℕ → Bool) :
    JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col
      = ∫ ω in (0:ℝ)..((a:ℝ) / c),
          (ccG a c m col ω * RRall a c (c * m) col ω
            + (1 - ccG a c m col ω) * BBall a c (c * m) col ω) := by
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hX0 : (0:ℝ) ≤ a / c := by positivity
  -- integrability of each integrand
  have iP : ∀ j ∈ Finset.Ico 1 c, IntervalIntegrable (fun ω =>
      BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
        + ccG a c m col ω * (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω)) volume 0 ((a:ℝ) / c) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have h1 := hrc j hj.1 (by omega)
    have h2 := hrc (c - j) (by omega) (by omega)
    refine ii_bounded ((measurable_RRx h1.compl h2.compl).add (hν.meas.mul
      ((((continuous_Q h1).add (continuous_Q h2)).sub continuous_id).measurable))) hX0
      (C := 4 * ((a:ℝ) / c)) (fun ω hω => ?_)
    have b1 := RRx_nonneg h1.compl h2.compl hω.1
    have b2 := RRx_le h1.compl h2.compl hω.1
    have q1 := Q_nonneg h1 hω.1; have q1' := Q_le h1 hω.1
    have q2 := Q_nonneg h2 hω.1; have q2' := Q_le h2 hω.1
    have n0 := hν.nonneg ω; have n1 := hν.le_one ω
    have hb : |ccG a c m col ω * (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω)| ≤ 2 * ((a:ℝ) / c) := by
      rw [abs_mul, abs_of_nonneg n0]
      have : |Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω| ≤ 2 * ((a:ℝ) / c) := by
        rw [abs_le]; constructor <;> linarith [hω.2]
      nlinarith [abs_nonneg (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω)]
    have hb2 : |BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω| ≤ ((a:ℝ) / c) := by
      unfold BBx; rw [abs_of_nonneg b1]; linarith [hω.2]
    calc _ ≤ |BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω|
          + |ccG a c m col ω * (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω)| := abs_add_le _ _
      _ ≤ 4 * ((a:ℝ) / c) := by linarith
  unfold JOC JPC
  rw [← intervalIntegral.integral_finsetSum iP]
  have hO := hrc c hc le_rfl
  have iO : IntervalIntegrable (fun ω => BB (rC a c c (c * m) col) ω
      + ccG a c m col ω * (2 * Q (rC a c c (c * m) col) ω - ω)) volume 0 ((a:ℝ) / c) := by
    refine ii_bounded ((measurable_BB hO).add (hν.meas.mul
      (((continuous_const.mul (continuous_Q hO)).sub continuous_id).measurable))) hX0
      (C := 4 * ((a:ℝ) / c)) (fun ω hω => ?_)
    have b1 := BB_nonneg hO hω.1; have b2 := BB_le hO hω.1
    have q1 := Q_nonneg hO hω.1; have q1' := Q_le hO hω.1
    have n0 := hν.nonneg ω; have n1 := hν.le_one ω
    have hb : |ccG a c m col ω * (2 * Q (rC a c c (c * m) col) ω - ω)| ≤ 2 * ((a:ℝ) / c) := by
      rw [abs_mul, abs_of_nonneg n0]
      have : |2 * Q (rC a c c (c * m) col) ω - ω| ≤ 2 * ((a:ℝ) / c) := by
        rw [abs_le]; constructor <;> linarith [hω.2]
      nlinarith [abs_nonneg (2 * Q (rC a c c (c * m) col) ω - ω)]
    calc _ ≤ |BB (rC a c c (c * m) col) ω| + |ccG a c m col ω * (2 * Q (rC a c c (c * m) col) ω - ω)| := abs_add_le _ _
      _ ≤ 4 * ((a:ℝ) / c) := by rw [abs_of_nonneg b1]; linarith [hω.2]
  have iS := IntervalIntegrable.sum (Finset.Ico 1 c) iP
  rw [Finset.sum_fn] at iS
  rw [← intervalIntegral.integral_add iO iS]
  apply intervalIntegral.integral_congr
  intro ω _
  simp only [Finset.sum_apply]
  unfold RRall BBall
  have eO := RR_sub_BB hO ω
  have eP : ∀ j ∈ Finset.Ico 1 c, BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
      + ccG a c m col ω * (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω)
      = ccG a c m col ω * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
        + (1 - ccG a c m col ω) * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have := RRx_sub_BBx (hrc j hj.1 (by omega)) (hrc (c - j) (by omega) (by omega)) ω
    rw [← this]; ring
  rw [Finset.sum_congr rfl eP, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [← eO]; ring

/-- **the z-class split of the coupled integrand** -/
theorem integrand_split (hco : Nat.Coprime a c) (hc : 1 ≤ c) (ha : 1 ≤ a) {m : ℕ} (hm : 1 ≤ m)
    (col : ℕ → Bool) {ω : ℝ} (hω1 : ω ≤ 1) (R B : ℝ) :
    ccG a c m col ω * R + (1 - ccG a c m col ω) * B
      = (∑ i ∈ Finset.Icc 1 c, (muC a c i (c * m) col ((a:ℝ) / c * ω) * R
          + (1 - muC a c i (c * m) col ((a:ℝ) / c * ω)) * B)) / c := by
  have hc0 : (c:ℝ) ≠ 0 := by have : (0:ℝ) < c := by exact_mod_cast hc
                             exact this.ne'
  rw [ccG_split hco hc ha hm col hω1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  field_simp

end AxayCO
