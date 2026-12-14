/-
  AxayCZ.CleanJPMult — filling a cross class at the front, multiples of `a` included.
  Prepared with an AI Assistant.

  The mirror of `CleanS1W.disc_s1W`.  Turning blue into red inside a cross class `j` (its first `K`
  blocks, multiples of `a` included) raises the class density by `e ≥ 0` and the z-colour by at
  most `Λ·e(Λω)` on `[0, 1]` (`CleanS1B.ccG_drop`, read with the two colourings swapped; beyond
  `ω = 1` nothing changes, `ccG_far`).  Since `G ≤ c ω` (`GallF_le`), the z-colour part costs at most
  `(c/Λ) ∫ x·e(x) dx`, while the class part gains exactly `2 ∫ e·Brk(ν, r_{c−j})`
  (`clean_tot_cross_exact`).  Hence (`jp_rise_tot`, discrete form `disc_jp_rise`): the change does
  not raise the cost when `(c/Λ)·x ≤ 2·Brk(ν, r_{c−j}, Λ, x)` wherever the class density changes,
  with the bracket of the old z-colour.

  With `CleanJPQuad.brk_ge_front` (`Brk ≥ (1 − x) − τ` on `[y, 1]`) this holds for
  `x ≤ (1 − τ)/(1 + c/(2Λ))`: the partner of an (S1) class can be made red, multiples included, on
  almost all of the front `[0, 1]`, and its remaining blue mass there is `O(c/Λ + τ)`.
-/
import AxayCZ.CleanFarFill

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- `G ≤ c ω` -/
lemma GallF_le {r : ℕ → ℝ → ℝ} (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c) {ω : ℝ}
    (hω : 0 ≤ ω) : GallF c r ω ≤ (c:ℝ) * ω := by
  unfold GallF
  have h1 := RR_le (hr c hc le_rfl) hω
  have h2 : 0 ≤ BB (r c) ω := RR_nonneg (hr c hc le_rfl).compl hω
  have h3 : ∑ j ∈ Finset.Ico 1 c, RRx (r j) (r (c - j)) ω ≤ ∑ j ∈ Finset.Ico 1 c, ω := by
    apply Finset.sum_le_sum
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact RRx_le (hr j hj.1 (by omega)) (hr (c - j) (by omega) (by omega)) hω
  have h4 : 0 ≤ ∑ j ∈ Finset.Ico 1 c, BBx (r j) (r (c - j)) ω := by
    apply Finset.sum_nonneg
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact RRx_nonneg (hr j hj.1 (by omega)).compl (hr (c - j) (by omega) (by omega)).compl hω
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h3
  have : ((c - 1 : ℕ) : ℝ) = (c:ℝ) - 1 := by rw [Nat.cast_sub hc]; simp
  rw [this] at h3
  nlinarith

variable {ν ν' : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **filling a cross class, z-colour included** (continuum) -/
theorem jp_rise_tot {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {e : ℝ → ℝ} (he : Col e)
    (hre : Col (fun x => r j0 x + e x)) {Λ κ : ℝ} (hΛ : 0 ≤ Λ)
    (hz : TotF Λ c ν' (Function.update r j0 (fun x => r j0 x + e x))
      ≤ TotF Λ c ν (Function.update r j0 (fun x => r j0 x + e x)) + κ * ∫ x in (0:ℝ)..Λ, e x * x)
    (hBr : ∀ x ∈ Icc 0 Λ, 0 < e x → κ * x ≤ 2 * AxayBath.Brk ν (r (c - j0)) Λ x) :
    TotF Λ c ν' (Function.update r j0 (fun x => r j0 x + e x)) ≤ TotF Λ c ν r := by
  rw [clean_tot_cross_exact hj1 hjc hjj hν hr he hre hΛ] at hz
  have ieB : IntervalIntegrable (fun x => e x * AxayBath.Brk ν (r (c - j0)) Λ x) volume 0 Λ :=
    (ii_col he 0 Λ).mul_continuousOn
      (brk_cont hν (hr (c - j0) (by omega) (by omega)) Λ).continuousOn
  have iex : IntervalIntegrable (fun x => e x * x) volume 0 Λ :=
    (ii_col he 0 Λ).mul_continuousOn continuous_id.continuousOn
  have hcl : ∫ x in (0:ℝ)..Λ, (κ / 2) * (e x * x)
      ≤ ∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk ν (r (c - j0)) Λ x := by
    apply intervalIntegral.integral_mono_on hΛ (iex.const_mul (κ / 2)) ieB
    intro x hx
    rcases lt_or_eq_of_le (he.nonneg x) with h | h
    · have := hBr x hx h
      nlinarith
    · rw [← h]; simp
  rw [intervalIntegral.integral_const_mul] at hcl
  linarith

/-- **filling a cross class at the front, multiples included** (colourings): `col'` only turns
    blue into red, inside class `j₀` and its first `K ≤ m` blocks.  If `(c/Λ)·x ≤ 2·Brk` (old
    z-colour, old partner density) wherever the class density changes, the cost does not rise. -/
theorem disc_jp_rise (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hred : ∀ x, col x = true → col' x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    (hBr : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x →
      (c:ℝ) / ((a:ℝ) / c) * x
        ≤ 2 * AxayBath.Brk (ccG a c m col) (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  set Λ := (a:ℝ) / c with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef, le_div_iff₀ hc0]; linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  set ℓ := (K:ℝ) * a / (c * m : ℕ) with hℓ
  have hℓΛ : ℓ ≤ Λ := by
    rw [hℓ, hΛdef]; push_cast
    rw [div_le_div_iff₀ (by positivity) hc0]
    have : (K:ℝ) ≤ m := by exact_mod_cast hKm
    have ha0 : (0:ℝ) ≤ a := by positivity
    have := mul_nonneg (mul_nonneg ha0 hc0.le) (sub_nonneg.2 this)
    nlinarith
  have hcls' : ∀ x, col x ≠ col' x → x % c = j0 % c := fun x h => hcls x (Ne.symm h)
  have hK' : ∀ u, a * K < u → col (c * (u - 1) + j0) = col' (c * (u - 1) + j0) :=
    fun u hu => (hK u hu).symm
  rw [tot_eq_TotF hco hc hca ha2 col', tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hj1 hjc.le hcls (c * m)
    (F := fun x => rC a c j0 (c * m) col x + (rC a c j0 (c * m) col' x - rC a c j0 (c * m) col x))
    (fun x => by ring) i h1 h2)]
  set e := fun ξ => rC a c j0 (c * m) col' ξ - rC a c j0 (c * m) col ξ with hedef
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) :=
    fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  have he : Col e := col_bump hco hca ha2 hj1 hjc.le hred (c * m)
  have hre : Col (fun x => rC a c j0 (c * m) col x + e x) := by
    have := col_rC hco hj1 hjc.le hca ha2 (c * m) col'
    convert this using 1; funext x; simp only [hedef]; ring
  have hr' := col_upd (i0 := j0) hr hre
  have hsupp : ∀ x, ℓ < x → e x = 0 := bump_supp (c := c) ha2 hcm (K := K) (i := j0) hK
  -- the z-colour rise, pointwise
  have hpt : ∀ ω ∈ Icc (0:ℝ) Λ, ccG a c m col' ω - ccG a c m col ω ≤ Λ * e (Λ * ω) := by
    intro ω hω
    rcases le_or_gt ω 1 with h1 | h1
    · exact ccG_drop hco hc hca ha2 hm1 hj1 hjc.le hred hcls' h1
    · rw [ccG_far hca hc hm1 hjc hKm hcls hK h1, sub_self]
      exact mul_nonneg hΛ0 (he.nonneg _)
  set r' := Function.update (fun i => rC a c i (c * m) col) j0
    (fun x => rC a c j0 (c * m) col x + e x) with hr'def
  have hz : TotF Λ c (ccG a c m col') r'
      ≤ TotF Λ c (ccG a c m col) r' + (c:ℝ) / Λ * ∫ x in (0:ℝ)..Λ, e x * x := by
    rw [← int_weight he hΛ1 hℓΛ hsupp (c:ℝ)]
    have iw : IntervalIntegrable (fun ω => (c:ℝ) * ω * (Λ * e (Λ * ω))) volume 0 Λ := by
      have h1 : IntervalIntegrable (fun ω => Λ * e (Λ * ω)) volume 0 Λ :=
        ii_of_bound (f := fun ω => Λ * e (Λ * ω))
          ((he.meas.comp (measurable_const_mul Λ)).const_mul Λ)
          (C := Λ) (fun ω => by
            show |Λ * e (Λ * ω)| ≤ Λ
            rw [abs_mul, abs_of_nonneg hΛ0]
            have := he.abs_le (Λ * ω)
            nlinarith) 0 Λ
      exact h1.continuousOn_mul (g := fun ω => (c:ℝ) * ω)
        ((continuous_const.mul continuous_id).continuousOn)
    unfold TotF
    rw [← intervalIntegral.integral_add (ii_totI (col_ccG a c m col) hr' hc hΛ0) iw]
    apply intervalIntegral.integral_mono_on hΛ0 (ii_totI (col_ccG a c m col') hr' hc hΛ0)
      ((ii_totI (col_ccG a c m col) hr' hc hΛ0).add iw)
    intro ω hω
    rw [totI_nu c (ccG a c m col) (ccG a c m col') r' ω]
    have hG := GallF_le (r := r') hr' hc hω.1
    have hmono := ccG_mono (a := a) (c := c) hred m ω
    have hp := hpt ω hω
    have hw0 : 0 ≤ (c:ℝ) * ω := mul_nonneg hc0.le hω.1
    have h0 : 0 ≤ ccG a c m col' ω - ccG a c m col ω := by linarith
    have : (ccG a c m col' ω - ccG a c m col ω) * GallF c r' ω
        ≤ (ccG a c m col' ω - ccG a c m col ω) * ((c:ℝ) * ω) :=
      mul_le_mul_of_nonneg_left hG h0
    have : (ccG a c m col' ω - ccG a c m col ω) * ((c:ℝ) * ω) ≤ (Λ * e (Λ * ω)) * ((c:ℝ) * ω) :=
      mul_le_mul_of_nonneg_right hp hw0
    nlinarith
  refine jp_rise_tot (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col)
    hr he hre hΛ0 hz (fun x hx hex => ?_)
  have hxℓ : x ≤ ℓ := by
    by_contra h
    rw [hsupp x (lt_of_not_ge h)] at hex
    exact lt_irrefl _ hex
  refine hBr x ⟨hx.1, hxℓ⟩ (fun h => ?_)
  simp only [hedef, h, sub_self] at hex
  exact lt_irrefl _ hex

end AxayCO
