/-
  AxayCZ.CleanS1 — turning part of one cross class blue, multiples of `a` included.
  Prepared with an AI Assistant.

  The total cost is linear in the z-colour `ν`:
  `totI c ν' r = totI c ν r + (ν' − ν)·G` with `G = RRall − BBall` (`totI_nu`).
  Lowering one cross class `j₀` (`j₀ ≠ c − j₀`) by `d ≥ 0` changes the cost by
  `+ 2 ∫ d·Brk(ν', r_{c − j₀})` (`clean_tot_cross_exact`, read backwards).  So:
  * `s1_tot_le` : if the bracket `Brk(ν', r_{c − j₀}, Λ, x) ≤ 0` on the support of `d`, and
    `(ν' − ν)·G ≤ 0` on `[0, Λ]`, the cost does not increase;
  * `disc_s1` : the discrete form, for a recolouring that only turns red into blue inside the
    residue class `j₀` and its first `K` blocks.  The multiples of `a` may change, so the
    z-colour changes from `ccG col` to `ccG col'`; both conditions are stated with them.
  This is the step (S1) of the lower bound document (sections 22 and 25.1): the J₋ front.
-/
import AxayCZ.CleanDisc

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- `RRall − BBall` -/
def GallF (c : ℕ) (r : ℕ → ℝ → ℝ) (ω : ℝ) : ℝ :=
  (RR (r c) ω + ∑ j ∈ Finset.Ico 1 c, RRx (r j) (r (c - j)) ω)
    - (BB (r c) ω + ∑ j ∈ Finset.Ico 1 c, BBx (r j) (r (c - j)) ω)

/-- the integrand is affine in the z-colour -/
lemma totI_nu (c : ℕ) (ν ν' : ℝ → ℝ) (r : ℕ → ℝ → ℝ) (ω : ℝ) :
    totI c ν' r ω = totI c ν r ω + (ν' ω - ν ω) * GallF c r ω := by
  unfold totI GallF; ring

variable {ν ν' : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

lemma ii_totI (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) : IntervalIntegrable (totI c ν r) volume 0 Λ := by
  have hP : ∀ j ∈ Finset.Ico 1 c, IntervalIntegrable (pairF c ν r j) volume 0 Λ := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ii_pairF hν (hr j hj.1 (by omega)) (hr (c - j) (by omega) (by omega)) hΛ
  have hS := IntervalIntegrable.sum (Finset.Ico 1 c) hP
  have := (ii_selfC hν (hr c hc le_rfl) hΛ).add hS
  convert this using 1
  funext ω
  rw [totI_split]
  simp [Finset.sum_apply]

/-- **changing only the z-colour**: `(ν' − ν)·G ≤ 0` on `[0, Λ]` does not raise the cost -/
theorem TotF_nu_le (hν : Col ν) (hν' : Col ν') (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i))
    (hc : 1 ≤ c) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG : ∀ ω ∈ Icc 0 Λ, (ν' ω - ν ω) * GallF c r ω ≤ 0) :
    TotF Λ c ν' r ≤ TotF Λ c ν r := by
  unfold TotF
  apply intervalIntegral.integral_mono_on hΛ (ii_totI hν' hr hc hΛ) (ii_totI hν hr hc hΛ)
  intro ω hω
  rw [totI_nu c ν ν' r ω]
  linarith [hG ω hω]

/-- **exact form**: lowering a cross class by `d` raises the cost by `2 ∫ d·Brk` -/
theorem s1_tot_exact {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν' : Col ν') (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {d : ℝ → ℝ} (hd : Col d)
    (hrd : Col (fun x => r j0 x - d x)) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    TotF Λ c ν' (Function.update r j0 (fun x => r j0 x - d x))
      = TotF Λ c ν' r + 2 * ∫ x in (0:ℝ)..Λ, d x * AxayBath.Brk ν' (r (c - j0)) Λ x := by
  set r' := Function.update r j0 (fun x => r j0 x - d x) with hr'
  have hr'c : ∀ i, 1 ≤ i → i ≤ c → Col (r' i) := col_upd hr hrd
  have hj0 : r' j0 = fun x => r j0 x - d x := upd_eq r j0 _
  have hre : Col (fun x => r' j0 x + d x) := by
    have := hr j0 hj1 hjc.le
    convert this using 1
    funext x; rw [hj0]; ring
  have hback : Function.update r' j0 (fun x => r' j0 x + d x) = r := by
    funext i x
    rcases eq_or_ne i j0 with rfl | hne
    · rw [Function.update_self, hj0]; ring
    · rw [Function.update_of_ne hne, hr', Function.update_of_ne hne]
  have hk : r' (c - j0) = r (c - j0) := upd_ne r _ (by omega)
  have := clean_tot_cross_exact hj1 hjc hjj hν' hr'c hd hre hΛ
  rw [hback, hk] at this
  linarith

/-- **the (S1) step in the continuum model** -/
theorem s1_tot_le {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hν' : Col ν') (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {d : ℝ → ℝ} (hd : Col d)
    (hrd : Col (fun x => r j0 x - d x)) {Λ ℓ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x, ℓ < x → d x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, AxayBath.Brk ν' (r (c - j0)) Λ x ≤ 0)
    (hG : ∀ ω ∈ Icc 0 Λ, (ν' ω - ν ω) * GallF c r ω ≤ 0) :
    TotF Λ c ν' (Function.update r j0 (fun x => r j0 x - d x)) ≤ TotF Λ c ν r := by
  have hc : 1 ≤ c := by omega
  rw [s1_tot_exact hj1 hjc hjj hν' hr hd hrd hΛ]
  have h1 : 0 ≤ ∫ x in (0:ℝ)..Λ, -(d x * AxayBath.Brk ν' (r (c - j0)) Λ x) := by
    apply intervalIntegral.integral_nonneg hΛ
    intro x hx
    rcases le_or_gt x ℓ with h | h
    · have := hBr x ⟨hx.1, h⟩
      have := hd.nonneg x
      nlinarith
    · rw [hsupp x h]; simp
  rw [intervalIntegral.integral_neg] at h1
  have h2 := TotF_nu_le hν hν' hr hc hΛ hG
  linarith

/-- **the (S1) step for colourings**: a recolouring that only turns red into blue, inside
    the residue class `j₀` (a cross class) and its first `K` blocks, multiples included,
    does not raise the model cost when the bracket of the new z-colour is `≤ 0` there and
    `(ccG col' − ccG col)·G ≤ 0`. -/
theorem disc_s1 (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    (hBr : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      AxayBath.Brk (ccG a c m col') (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x ≤ 0)
    (hG : ∀ ω ∈ Icc (0:ℝ) ((a:ℝ) / c),
      (ccG a c m col' ω - ccG a c m col ω) * GallF c (fun i => rC a c i (c * m) col) ω ≤ 0) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [tot_eq_TotF hco hc hca ha2 col', tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hj1 hjc.le hcls (c * m)
    (F := fun x => rC a c j0 (c * m) col x
      - (rC a c j0 (c * m) col x - rC a c j0 (c * m) col' x))
    (fun x => by ring) i h1 h2)]
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) :=
    fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  have hd : Col (fun ξ => rC a c j0 (c * m) col ξ - rC a c j0 (c * m) col' ξ) :=
    col_bump hco hca ha2 hj1 hjc.le hblue (c * m)
  have hrd : Col (fun x => rC a c j0 (c * m) col x
      - (rC a c j0 (c * m) col x - rC a c j0 (c * m) col' x)) := by
    have := col_rC hco hj1 hjc.le hca ha2 (c * m) col'
    convert this using 1; funext x; ring
  have hsupp := bump_supp (c := c) ha2 hcm (K := K) (i := j0) (col := col') (col' := col)
    (fun u hu => (hK u hu).symm)
  exact s1_tot_le (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col)
    (col_ccG a c m col') hr hd hrd (by positivity) hsupp hBr hG

end AxayCO
