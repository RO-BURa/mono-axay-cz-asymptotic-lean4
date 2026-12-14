/-
  AxayCZ.CleanTot — the cleaning step lowers the total continuum cost.

  The total cost is `∫₀^Λ [ν RRall + (1 − ν) BBall]` (`PairSplit.tot_eq`), with
  `RRall = RR(r_c) + Σ_{1 ≤ j < c} RRx(r_j, r_{c−j})`.  Raising one class density by `e ≥ 0`
  (non-multiples of `a` made red) leaves `ν` and the other classes unchanged, so the cost changes
  only through that class:
  * `clean_tot_self` : the class `c`; bracket `≥ κ₀` on the support, mass `≤ 2κ₀`;
  * `clean_tot_half` : the class `h` when `c = 2h` (it pairs with itself), same hypotheses;
  * `clean_tot_cross` : a class `j₀` with `j₀ ≠ c − j₀`; bracket `≥ 0` on the support (exact:
    the cost changes by `− 2 ∫ e·Brk`, `clean_tot_cross_exact`).
  Prepared with an AI Assistant.
-/
import AxayCZ.CleanVar
import AxayCZ.PairSplit
import AxayCZ.PairLedger

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the integrand of the total cost, for class densities `r i` (`1 ≤ i ≤ c`) -/
def totI (c : ℕ) (ν : ℝ → ℝ) (r : ℕ → ℝ → ℝ) (ω : ℝ) : ℝ :=
  ν ω * (RR (r c) ω + ∑ j ∈ Finset.Ico 1 c, RRx (r j) (r (c - j)) ω)
    + (1 - ν ω) * (BB (r c) ω + ∑ j ∈ Finset.Ico 1 c, BBx (r j) (r (c - j)) ω)

/-- the total cost -/
def TotF (Λ : ℝ) (c : ℕ) (ν : ℝ → ℝ) (r : ℕ → ℝ → ℝ) : ℝ := ∫ ω in (0:ℝ)..Λ, totI c ν r ω

variable {a c : ℕ}

/-- the model's total cost is `TotF` of the class densities -/
theorem tot_eq_TotF (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) {m : ℕ}
    (col : ℕ → Bool) :
    JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col
      = TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  rw [tot_eq hco hc hca ha2 col]; rfl

/-- the self part of the density -/
def selfC (ν s : ℝ → ℝ) (ω : ℝ) : ℝ := ν ω * RR s ω + (1 - ν ω) * BB s ω

/-- one pair term -/
def pairF (c : ℕ) (ν : ℝ → ℝ) (r : ℕ → ℝ → ℝ) (j : ℕ) (ω : ℝ) : ℝ :=
  ν ω * RRx (r j) (r (c - j)) ω + (1 - ν ω) * BBx (r j) (r (c - j)) ω

lemma totI_split (c : ℕ) (ν : ℝ → ℝ) (r : ℕ → ℝ → ℝ) (ω : ℝ) :
    totI c ν r ω = selfC ν (r c) ω + ∑ j ∈ Finset.Ico 1 c, pairF c ν r j ω := by
  unfold totI selfC pairF
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

variable {ν e : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- a convex mix of two quantities in `[0, C]` is integrable -/
lemma ii_mix (hν : Col ν) {A B : ℝ → ℝ} (hA : Measurable A) (hB : Measurable B) {Λ C : ℝ}
    (hΛ : 0 ≤ Λ) (hAb : ∀ ω ∈ Icc 0 Λ, 0 ≤ A ω ∧ A ω ≤ C)
    (hBb : ∀ ω ∈ Icc 0 Λ, 0 ≤ B ω ∧ B ω ≤ C) :
    IntervalIntegrable (fun ω => ν ω * A ω + (1 - ν ω) * B ω) volume 0 Λ := by
  refine ii_of_bound_on ((hν.meas.mul hA).add (hν.compl.meas.mul hB)) hΛ (C := C)
    (fun ω hω => ?_)
  obtain ⟨a1, a2⟩ := hAb ω hω
  obtain ⟨b1, b2⟩ := hBb ω hω
  have k1 := hν.nonneg ω; have k2 := hν.le_one ω
  have c1 : ν ω * A ω ≤ ν ω * C := mul_le_mul_of_nonneg_left a2 k1
  have c2 : (1 - ν ω) * B ω ≤ (1 - ν ω) * C := mul_le_mul_of_nonneg_left b2 (by linarith)
  have c3 : 0 ≤ ν ω * A ω + (1 - ν ω) * B ω :=
    add_nonneg (mul_nonneg k1 a1) (mul_nonneg (by linarith) b1)
  show |ν ω * A ω + (1 - ν ω) * B ω| ≤ C
  rw [abs_of_nonneg c3]
  nlinarith

lemma ii_selfC (hν : Col ν) {s : ℝ → ℝ} (hs : Col s) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    IntervalIntegrable (selfC ν s) volume 0 Λ :=
  ii_mix hν (measurable_RR hs) (measurable_BB hs) hΛ
    (fun ω hω => ⟨RR_nonneg hs hω.1, le_trans (RR_le hs hω.1) hω.2⟩)
    (fun ω hω => ⟨BB_nonneg hs hω.1, le_trans (BB_le hs hω.1) hω.2⟩)

lemma ii_pairF (hν : Col ν) {j : ℕ} (hj : Col (r j)) (hk : Col (r (c - j))) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) : IntervalIntegrable (pairF c ν r j) volume 0 Λ :=
  ii_mix hν (measurable_RRx hj hk) (measurable_RRx hj.compl hk.compl) hΛ
    (fun ω hω => ⟨RRx_nonneg hj hk hω.1, le_trans (RRx_le hj hk hω.1) hω.2⟩)
    (fun ω hω => ⟨RRx_nonneg hj.compl hk.compl hω.1,
      le_trans (RRx_le hj.compl hk.compl hω.1) hω.2⟩)

/-- the total cost, split into the self part and the pair terms -/
lemma TotF_split (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    TotF Λ c ν r = (∫ ω in (0:ℝ)..Λ, selfC ν (r c) ω)
      + ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
  unfold TotF
  have hP : ∀ j ∈ Finset.Ico 1 c, IntervalIntegrable (pairF c ν r j) volume 0 Λ := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ii_pairF hν (hr j hj.1 (by omega)) (hr (c - j) (by omega) (by omega)) hΛ
  have hS : IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 c, pairF c ν r j ω) volume 0 Λ := by
    have := IntervalIntegrable.sum (Finset.Ico 1 c) hP
    convert this using 1
    funext ω
    simp [Finset.sum_apply]
  simp_rw [totI_split]
  rw [intervalIntegral.integral_add (ii_selfC hν (hr c hc le_rfl) hΛ) hS,
    intervalIntegral.integral_finsetSum hP]

lemma upd_ne (r : ℕ → ℝ → ℝ) {i j : ℕ} (v : ℝ → ℝ) (h : j ≠ i) :
    Function.update r i v j = r j := by
  rw [Function.update_apply, if_neg h]

lemma upd_eq (r : ℕ → ℝ → ℝ) (i : ℕ) (v : ℝ → ℝ) : Function.update r i v i = v := by
  rw [Function.update_apply, if_pos rfl]

lemma col_upd (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {i0 : ℕ} {v : ℝ → ℝ} (hv : Col v) :
    ∀ i, 1 ≤ i → i ≤ c → Col (Function.update r i0 v i) := by
  intro i h1 h2
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact hr i h1 h2

/-- **cleaning the self class `c` lowers the total cost** -/
theorem clean_tot_self (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c)
    (he : Col e) (hre : Col (fun x => r c x + e x)) {Λ ℓ κ0 : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x, ℓ < x → e x = 0) (hBr : ∀ x ∈ Icc 0 ℓ, κ0 ≤ AxayBath.Brk ν (r c) Λ x)
    (hm : Q e Λ ≤ 2 * κ0) :
    TotF Λ c ν (Function.update r c (fun x => r c x + e x)) ≤ TotF Λ c ν r := by
  rw [TotF_split hν (col_upd hr hre) hc hΛ, TotF_split hν hr hc hΛ, upd_eq]
  have hp : ∀ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..Λ,
      pairF c ν (Function.update r c (fun x => r c x + e x)) j ω
        = ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    unfold pairF
    rw [upd_ne r _ (show j ≠ c by omega), upd_ne r _ (show c - j ≠ c by omega)]
  rw [Finset.sum_congr rfl hp]
  have := AxayBath.clean_self hν (hr c hc le_rfl) he hre hΛ hsupp hBr hm
  unfold selfC
  linarith

/-- **cleaning the class `h` of `c = 2h` (paired with itself) lowers the total cost** -/
theorem clean_tot_half {h : ℕ} (hch : c = 2 * h) (hh : 1 ≤ h) (hν : Col ν)
    (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i))
    (he : Col e) (hre : Col (fun x => r h x + e x)) {Λ ℓ κ0 : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x, ℓ < x → e x = 0) (hBr : ∀ x ∈ Icc 0 ℓ, κ0 ≤ AxayBath.Brk ν (r h) Λ x)
    (hm : Q e Λ ≤ 2 * κ0) :
    TotF Λ c ν (Function.update r h (fun x => r h x + e x)) ≤ TotF Λ c ν r := by
  have hc : 1 ≤ c := by omega
  set r' := Function.update r h (fun x => r h x + e x) with hr'
  rw [TotF_split hν (col_upd hr hre) hc hΛ, TotF_split hν hr hc hΛ,
    upd_ne r _ (show c ≠ h by omega)]
  have hmem : h ∈ Finset.Ico 1 c := by simp only [Finset.mem_Ico]; omega
  have hsub : ∀ (f : ℕ → ℝ → ℝ), ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..Λ, pairF c ν f j ω
      = (∫ ω in (0:ℝ)..Λ, pairF c ν f h ω)
        + ∑ j ∈ (Finset.Ico 1 c).erase h, ∫ ω in (0:ℝ)..Λ, pairF c ν f j ω :=
    fun f => (Finset.add_sum_erase _ _ hmem).symm
  rw [hsub r', hsub r]
  have hp : ∀ j ∈ (Finset.Ico 1 c).erase h,
      ∫ ω in (0:ℝ)..Λ, pairF c ν r' j ω = ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_Ico] at hj
    unfold pairF
    rw [hr', upd_ne r _ (show j ≠ h by omega), upd_ne r _ (show c - j ≠ h by omega)]
  rw [Finset.sum_congr rfl hp]
  have e1 : ∀ ω, pairF c ν r' h ω
      = ν ω * RR (fun x => r h x + e x) ω + (1 - ν ω) * BB (fun x => r h x + e x) ω := by
    intro ω
    unfold pairF
    rw [show c - h = h by omega, hr', upd_eq]
    rfl
  have e2 : ∀ ω, pairF c ν r h ω = ν ω * RR (r h) ω + (1 - ν ω) * BB (r h) ω := by
    intro ω
    unfold pairF
    rw [show c - h = h by omega]
    rfl
  simp_rw [e1, e2]
  have := AxayBath.clean_self hν (hr h hh (by omega)) he hre hΛ hsupp hBr hm
  linarith

/-- the pair term of `j₀`, read as the cross cost -/
lemma pairF_costX (c : ℕ) (ν : ℝ → ℝ) (r : ℕ → ℝ → ℝ) (j : ℕ) (ω : ℝ) :
    pairF c ν r j ω = AxayBath.costX ν (r j) (r (c - j)) ω := rfl

/-- **exact variation of a cross class in the total cost** -/
theorem clean_tot_cross_exact {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (he : Col e)
    (hre : Col (fun x => r j0 x + e x)) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    TotF Λ c ν (Function.update r j0 (fun x => r j0 x + e x))
      = TotF Λ c ν r - 2 * ∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk ν (r (c - j0)) Λ x := by
  have hc : 1 ≤ c := by omega
  set r' := Function.update r j0 (fun x => r j0 x + e x) with hr'
  set k := c - j0 with hk
  rw [TotF_split hν (col_upd hr hre) hc hΛ, TotF_split hν hr hc hΛ,
    upd_ne r _ (show c ≠ j0 by omega)]
  have hm1 : j0 ∈ Finset.Ico 1 c := by simp only [Finset.mem_Ico]; omega
  have hm2 : k ∈ Finset.Ico 1 c := by simp only [Finset.mem_Ico]; omega
  have hsub : ∀ (f : ℕ → ℝ → ℝ), ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..Λ, pairF c ν f j ω
      = (∫ ω in (0:ℝ)..Λ, pairF c ν f j0 ω) + ((∫ ω in (0:ℝ)..Λ, pairF c ν f k ω)
        + ∑ j ∈ ((Finset.Ico 1 c).erase j0).erase k, ∫ ω in (0:ℝ)..Λ, pairF c ν f j ω) := by
    intro f
    rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨by omega, hm2⟩)]
  rw [hsub r', hsub r]
  have hp : ∀ j ∈ ((Finset.Ico 1 c).erase j0).erase k,
      ∫ ω in (0:ℝ)..Λ, pairF c ν r' j ω = ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_Ico] at hj
    unfold pairF
    rw [hr', upd_ne r _ (show j ≠ j0 by omega), upd_ne r _ (show c - j ≠ j0 by omega)]
  rw [Finset.sum_congr rfl hp]
  have hs : Col (r k) := hr k (by omega) (by omega)
  have hr0 : Col (r j0) := hr j0 hj1 hjc.le
  have hkk : c - k = j0 := by omega
  -- the two changed terms
  have e1 : ∀ ω, pairF c ν r' j0 ω = AxayBath.costX ν (fun x => r j0 x + e x) (r k) ω := by
    intro ω
    rw [pairF_costX, hr', upd_eq, upd_ne r _ (show c - j0 ≠ j0 by omega)]
  have e2 : ∀ ω, pairF c ν r' k ω = AxayBath.costX ν (fun x => r j0 x + e x) (r k) ω := by
    intro ω
    unfold pairF
    rw [hkk, hr', upd_eq, upd_ne r _ (show k ≠ j0 by omega), RRx_comm, BBx_comm]
    rfl
  have e3 : ∀ ω, pairF c ν r j0 ω = AxayBath.costX ν (r j0) (r k) ω := fun ω => rfl
  have e4 : ∀ ω, pairF c ν r k ω = AxayBath.costX ν (r j0) (r k) ω := by
    intro ω
    unfold pairF
    rw [hkk, RRx_comm, BBx_comm]
    rfl
  simp_rw [e1, e2, e3, e4]
  have := AxayBath.clean_cross_exact hν hr0 hs he hre hΛ
  linarith

/-- **cleaning a cross class lowers the total cost** (bracket `≥ 0` on the support) -/
theorem clean_tot_cross {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (he : Col e)
    (hre : Col (fun x => r j0 x + e x)) {Λ ℓ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x, ℓ < x → e x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, 0 ≤ AxayBath.Brk ν (r (c - j0)) Λ x) :
    TotF Λ c ν (Function.update r j0 (fun x => r j0 x + e x)) ≤ TotF Λ c ν r := by
  rw [clean_tot_cross_exact hj1 hjc hjj hν hr he hre hΛ]
  have h1 := AxayBath.lin_bound hν (hr (c - j0) (by omega) (by omega)) he hΛ hsupp hBr
  rw [AxayBath.lin_swap hν (hr (c - j0) (by omega) (by omega)) he hΛ] at h1
  simp only [zero_mul, neg_zero] at h1
  linarith

end AxayCO
