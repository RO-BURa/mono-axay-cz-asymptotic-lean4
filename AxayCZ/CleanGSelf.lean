/-
  AxayCZ.CleanGSelf — the (S1) step with a weight function, and the self class in `G`.
  Prepared with an AI Assistant.

  `CleanGPair.disc_s1G` used a linear weight `γ ω`.  Here any continuous `g ≥ 0` with `G ≥ −g` on
  `[0, 1]` (old colouring) will do (`disc_s1Gf`): the z-colour part of the step costs at most
  `∫ d(x) g(x/Λ) dx` (`int_weightF`), so the step is safe where `2·Brk(x) + g(x/Λ) ≤ 0`
  (continuum form `s1_tot_leW`).  For `g` take `σ + Σ β_j` from `GallF_ge_self`: if the self class
  has `2 Q r_c(ω) ≥ ω − σ(ω)` and the pairs lose at most `β_j`, then `G ≥ −σ − Σ β_j`.

  In Case A of section 23 the self class is red on `[0, γ]` up to a mass `β` and `δ = 1/2 − γ` is
  `O(c γ/a)`, so `σ(ω) = min(ω, 2(β + δ))` works on `[0, 1]`: the weight is `O(c/a)` away from
  `ω = 0` (`self_sigma_caseA`).
-/
import AxayCZ.CleanGPair

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- **the self class in `G`** -/
lemma GallF_ge_self {r : ℕ → ℝ → ℝ} (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c)
    {ω σ : ℝ} (β : ℕ → ℝ) (hσ : ω - σ ≤ 2 * Q (r c) ω)
    (hβ : ∀ j ∈ Finset.Ico 1 c, ω - β j ≤ Q (r j) ω + Q (r (c - j)) ω) :
    -σ - ∑ j ∈ Finset.Ico 1 c, β j ≤ GallF c r ω := by
  have hG : GallF c r ω = (RR (r c) ω - BB (r c) ω)
      + ∑ j ∈ Finset.Ico 1 c, (RRx (r j) (r (c - j)) ω - BBx (r j) (r (c - j)) ω) := by
    unfold GallF; rw [Finset.sum_sub_distrib]; ring
  rw [hG, RR_sub_BB (hr c hc le_rfl) ω]
  have hs : -∑ j ∈ Finset.Ico 1 c, β j
      ≤ ∑ j ∈ Finset.Ico 1 c, (RRx (r j) (r (c - j)) ω - BBx (r j) (r (c - j)) ω) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    rw [RRx_sub_BBx (hr j hj'.1 (by omega)) (hr (c - j) (by omega) (by omega)) ω]
    have := hβ j hj
    linarith
  linarith

/-- the self-class loss in Case A: red on `[0, γ]` up to `β`, so `2Q(ω) − ω ≥ −min(ω, 2(β + δ))`
    on `[0, 1]` with `δ = 1/2 − γ` -/
lemma self_sigma_caseA {s : ℝ → ℝ} (hs : Col s) {γ β ω : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ 1) (hβ : ∀ t ∈ Icc 0 γ, t - β ≤ Q s t) :
    ω - min ω (2 * (β + (1 / 2 - γ))) ≤ 2 * Q s ω := by
  have hQ0 : 0 ≤ Q s ω := intervalIntegral.integral_nonneg hω0 (fun ξ _ => hs.nonneg ξ)
  rcases le_total ω γ with h | h
  · have := hβ ω ⟨hω0, h⟩
    have : min ω (2 * (β + (1 / 2 - γ))) ≤ 2 * (β + (1 / 2 - γ)) := min_le_right _ _
    rcases le_total ω (2 * (β + (1 / 2 - γ))) with h2 | h2
    · rw [min_eq_left h2]; linarith
    · rw [min_eq_right h2]; linarith
  · have hm := Q_mono hs h
    have := hβ γ ⟨hγ0, le_rfl⟩
    rcases le_total ω (2 * (β + (1 / 2 - γ))) with h2 | h2
    · rw [min_eq_left h2]; linarith
    · rw [min_eq_right h2]; linarith

/-- change of variables for a weight function -/
lemma int_weightF {d : ℝ → ℝ} (hd : Col d) {Λ ℓ : ℝ} (hΛ : 1 ≤ Λ) (hℓΛ : ℓ ≤ Λ)
    (hsupp : ∀ x, ℓ < x → d x = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω in (0:ℝ)..Λ, g ω * (Λ * d (Λ * ω)) = ∫ x in (0:ℝ)..Λ, d x * g (x / Λ) := by
  have hΛ0 : Λ ≠ 0 := by linarith
  set f : ℝ → ℝ := fun x => d x * g (x / Λ) with hf
  have e1 : ∀ ω, g ω * (Λ * d (Λ * ω)) = Λ * f (Λ * ω) := by
    intro ω; simp only [hf]; rw [mul_div_cancel_left₀ ω hΛ0]; ring
  simp_rw [e1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hΛ0,
    mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hΛ0, one_mul]
  have idx : ∀ u v, IntervalIntegrable f volume u v :=
    fun u v => (ii_col hd u v).mul_continuousOn (hg.comp (continuous_id.div_const Λ)).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (idx 0 Λ) (idx Λ (Λ * Λ))]
  have hz : ∫ x in Λ..(Λ * Λ), f x = 0 := by
    have : ∫ x in Λ..(Λ * Λ), f x = ∫ x in Λ..(Λ * Λ), (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le (by nlinarith)] at hx
      simp only [hf]; rw [hsupp x (lt_of_le_of_lt hℓΛ hx.1)]; ring
    rw [this]; simp
  rw [hz, add_zero]

variable {ν ν' : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- the (S1) step with a weight function (continuum) -/
theorem s1_tot_leW {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν' : Col ν') (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {d : ℝ → ℝ} (hd : Col d)
    (hrd : Col (fun x => r j0 x - d x)) {Λ : ℝ} (hΛ : 0 ≤ Λ) {W : ℝ → ℝ} (hW : Continuous W)
    (hz : TotF Λ c ν' r ≤ TotF Λ c ν r + ∫ x in (0:ℝ)..Λ, d x * W x)
    (hBrW : ∀ x ∈ Icc 0 Λ, 0 < d x → 2 * AxayBath.Brk ν' (r (c - j0)) Λ x + W x ≤ 0) :
    TotF Λ c ν' (Function.update r j0 (fun x => r j0 x - d x)) ≤ TotF Λ c ν r := by
  rw [s1_tot_exact hj1 hjc hjj hν' hr hd hrd hΛ]
  have idB : IntervalIntegrable (fun x => d x * AxayBath.Brk ν' (r (c - j0)) Λ x) volume 0 Λ :=
    (ii_col hd 0 Λ).mul_continuousOn
      (brk_cont hν' (hr (c - j0) (by omega) (by omega)) Λ).continuousOn
  have idW : IntervalIntegrable (fun x => d x * W x) volume 0 Λ :=
    (ii_col hd 0 Λ).mul_continuousOn hW.continuousOn
  have hcl : ∫ x in (0:ℝ)..Λ, d x * AxayBath.Brk ν' (r (c - j0)) Λ x
      ≤ ∫ x in (0:ℝ)..Λ, (-(1 / 2 : ℝ)) * (d x * W x) := by
    apply intervalIntegral.integral_mono_on hΛ idB (idW.const_mul (-(1 / 2 : ℝ)))
    intro x hx
    rcases lt_or_eq_of_le (hd.nonneg x) with h | h
    · have := hBrW x hx h
      nlinarith
    · rw [← h]; simp
  rw [intervalIntegral.integral_const_mul] at hcl
  linarith

/-- **the (S1) step for colourings with a weight function** (`G ≥ −g` on `[0, 1]`, old colouring) -/
theorem disc_s1Gf (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hG : ∀ ω ∈ Icc (0:ℝ) 1, -(g ω) ≤ GallF c (fun i => rC a c i (c * m) col) ω)
    (hBrW : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x →
      2 * AxayBath.Brk (ccG a c m col') (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x
        + g (x / ((a:ℝ) / c)) ≤ 0) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  set Λ := (a:ℝ) / c with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef, le_div_iff₀ hc0]; linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  set ℓ := (K:ℝ) * a / (c * m : ℕ) with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hℓΛ : ℓ ≤ Λ := by
    rw [hℓ, hΛdef]; push_cast
    rw [div_le_div_iff₀ (by positivity) hc0]
    have : (K:ℝ) ≤ m := by exact_mod_cast hKm
    have ha0 : (0:ℝ) ≤ a := by positivity
    have := mul_nonneg (mul_nonneg ha0 hc0.le) (sub_nonneg.2 this)
    nlinarith
  rw [tot_eq_TotF hco hc hca ha2 col', tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hj1 hjc.le hcls (c * m)
    (F := fun x => rC a c j0 (c * m) col x
      - (rC a c j0 (c * m) col x - rC a c j0 (c * m) col' x))
    (fun x => by ring) i h1 h2)]
  set d := fun ξ => rC a c j0 (c * m) col ξ - rC a c j0 (c * m) col' ξ with hddef
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) :=
    fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  have hd : Col d := col_bump hco hca ha2 hj1 hjc.le hblue (c * m)
  have hrd : Col (fun x => rC a c j0 (c * m) col x
      - (rC a c j0 (c * m) col x - rC a c j0 (c * m) col' x)) := by
    have := col_rC hco hj1 hjc.le hca ha2 (c * m) col'
    convert this using 1; funext x; ring
  have hsupp : ∀ x, ℓ < x → d x = 0 := bump_supp (c := c) ha2 hcm (K := K) (i := j0)
    (col := col') (col' := col) (fun u hu => (hK u hu).symm)
  have hpt : ∀ ω ∈ Icc (0:ℝ) Λ, ccG a c m col ω - ccG a c m col' ω ≤ Λ * d (Λ * ω) := by
    intro ω hω
    rcases le_or_gt ω 1 with h1 | h1
    · exact ccG_drop hco hc hca ha2 hm1 hj1 hjc.le hblue hcls h1
    · rw [ccG_far hca hc hm1 hjc hKm hcls hK h1, sub_self]
      exact mul_nonneg hΛ0 (hd.nonneg _)
  -- the z-colour part, weighted by `c·ω`
  have hz : TotF Λ c (ccG a c m col') (fun i => rC a c i (c * m) col)
      ≤ TotF Λ c (ccG a c m col) (fun i => rC a c i (c * m) col)
        + ∫ x in (0:ℝ)..Λ, d x * g (x / Λ) := by
    rw [← int_weightF hd hΛ1 hℓΛ hsupp hgc]
    have iw : IntervalIntegrable (fun ω => g ω * (Λ * d (Λ * ω))) volume 0 Λ := by
      have h1 : IntervalIntegrable (fun ω => Λ * d (Λ * ω)) volume 0 Λ :=
        ii_of_bound (f := fun ω => Λ * d (Λ * ω))
          ((hd.meas.comp (measurable_const_mul Λ)).const_mul Λ)
          (C := Λ) (fun ω => by
            show |Λ * d (Λ * ω)| ≤ Λ
            rw [abs_mul, abs_of_nonneg hΛ0]
            have := hd.abs_le (Λ * ω)
            nlinarith) 0 Λ
      exact h1.continuousOn_mul (g := g) hgc.continuousOn
    unfold TotF
    rw [← intervalIntegral.integral_add (ii_totI (col_ccG a c m col) hr hc hΛ0) iw]
    apply intervalIntegral.integral_mono_on hΛ0 (ii_totI (col_ccG a c m col') hr hc hΛ0)
      ((ii_totI (col_ccG a c m col) hr hc hΛ0).add iw)
    intro ω hω
    rw [totI_nu c (ccG a c m col) (ccG a c m col') (fun i => rC a c i (c * m) col) ω]
    have hmono := ccG_mono (a := a) (c := c) hblue m ω
    have hp := hpt ω hω
    have hw0 : 0 ≤ g ω := hg0 ω
    rcases le_or_gt ω 1 with h1 | h1
    · have hGω := hG ω ⟨hω.1, h1⟩
      have : (ccG a c m col' ω - ccG a c m col ω) * GallF c (fun i => rC a c i (c * m) col) ω
          ≤ (ccG a c m col ω - ccG a c m col' ω) * (g ω) := by nlinarith
      have : (ccG a c m col ω - ccG a c m col' ω) * (g ω) ≤ (Λ * d (Λ * ω)) * (g ω) :=
        mul_le_mul_of_nonneg_right hp hw0
      nlinarith
    · rw [ccG_far hca hc hm1 hjc hKm hcls hK h1, sub_self, zero_mul, add_zero]
      have := mul_nonneg (mul_nonneg hΛ0 (hd.nonneg (Λ * ω))) hw0
      nlinarith
  refine s1_tot_leW (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col')
    hr hd hrd hΛ0 (hgc.comp (continuous_id.div_const Λ)) hz (fun x hx hdx => ?_)
  have hxℓ : x ≤ ℓ := by
    by_contra h
    rw [hsupp x (lt_of_not_ge h)] at hdx
    exact lt_irrefl _ hdx
  refine hBrW x ⟨hx.1, hxℓ⟩ (fun h => ?_)
  simp only [hddef, h, sub_self] at hdx
  exact lt_irrefl _ hdx

end AxayCO
