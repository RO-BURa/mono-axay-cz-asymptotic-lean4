/-
  AxayCZ.CleanS1W — the (S1) step with a pointwise weight.
  Prepared with an AI Assistant.

  `CleanS1B.disc_s1C` used one bound `G ≥ −C` on all of `[0, 1]`.  But `G ≥ −c·ω` (`GallF_ge`),
  and a multiple at class position `x` moves the z-colour at `ω = x/Λ`.  So the z-colour loss of
  lowering class `j₀` by `d` is at most `(c/Λ) ∫ x·d(x) dx`, and the cost does not rise when

      2·Brk(x) + (c/Λ)·x ≤ 0   wherever the class changes            (`disc_s1W`).

  The bracket itself is bounded by the front red mass of the partner class and the blue free
  z-mass alone (`brk_le_front`):

      Brk(ν, s, Λ, x) ≤ −min(x, 1) + ∫₀¹ (1 − s) + ∫₁^Λ (1 − ν)      (0 ≤ x ≤ Λ − 1),

  so with ε = (partner's blue mass on [0, 1]) + (blue free z-mass), every change at
  x ≥ 2ε/(2 − c/Λ), x ≤ 1, lowers the cost (`disc_s1W2`).  Near x = 0 the margin is only
  ∫ₓ¹ cc ≈ 1/(2Λ) in the family, and a degenerate direction (J₊ blue on [1, Λ], exact same
  cost) shows that the bracket at x = 0 can be as small as −∫₀¹ cc.
-/
import AxayCZ.CleanS1B

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- **the bracket is bounded by the partner's front blue mass and the blue free z-mass** -/
lemma brk_le_front {ν s : ℝ → ℝ} (hν : Col ν) (hs : Col s) {Λ x : ℝ} (hΛ : 1 ≤ Λ)
    (hx0 : 0 ≤ x) (hx : x ≤ Λ - 1) :
    AxayBath.Brk ν s Λ x
      ≤ -min x 1 + ((∫ ξ in (0:ℝ)..1, (1 - s ξ)) + ∫ ω in (1:ℝ)..Λ, (1 - ν ω)) := by
  unfold AxayBath.Brk Q
  have hQ : ∫ ξ in (0:ℝ)..1, s ξ ≤ ∫ ξ in (0:ℝ)..(Λ - x), s ξ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hs 0 1) (ii_col hs 1 (Λ - x))]
    have : 0 ≤ ∫ ξ in (1:ℝ)..(Λ - x), s ξ :=
      intervalIntegral.integral_nonneg (by linarith) (fun ξ _ => hs.nonneg ξ)
    linarith
  have h01 : ∫ ξ in (0:ℝ)..1, (1 - s ξ) = 1 - ∫ ξ in (0:ℝ)..1, s ξ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hs 0 1)]; simp
  have h1Λ : ∫ ω in (1:ℝ)..Λ, (1 - ν ω) = (Λ - 1) - ∫ ω in (1:ℝ)..Λ, ν ω := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hν 1 Λ)]; simp
  rcases le_or_gt x 1 with h | h
  · rw [min_eq_left h]
    have hsplit : ∫ ω in x..Λ, ν ω = (∫ ω in x..1, ν ω) + ∫ ω in (1:ℝ)..Λ, ν ω :=
      (intervalIntegral.integral_add_adjacent_intervals (ii_col hν x 1) (ii_col hν 1 Λ)).symm
    have : 0 ≤ ∫ ω in x..1, ν ω := intervalIntegral.integral_nonneg h (fun ω _ => hν.nonneg ω)
    linarith
  · rw [min_eq_right h.le]
    have hsplit : ∫ ω in (1:ℝ)..Λ, ν ω = (∫ ω in (1:ℝ)..x, ν ω) + ∫ ω in x..Λ, ν ω :=
      (intervalIntegral.integral_add_adjacent_intervals (ii_col hν 1 x) (ii_col hν x Λ)).symm
    have hle : ∫ ω in (1:ℝ)..x, ν ω ≤ ∫ ω in (1:ℝ)..x, (1:ℝ) :=
      intervalIntegral.integral_mono_on h.le (ii_col hν 1 x) intervalIntegrable_const
        (fun ω _ => hν.le_one ω)
    simp at hle
    linarith

variable {ν ν' : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **(S1) in the continuum, weighted form**: if the z-colour part costs at most
    `κ ∫ x·d(x)` and `2·Brk + κ·x ≤ 0` where `d > 0`, the class drop does not raise the cost. -/
theorem s1_tot_le3 {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν' : Col ν') (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {d : ℝ → ℝ} (hd : Col d)
    (hrd : Col (fun x => r j0 x - d x)) {Λ κ : ℝ} (hΛ : 0 ≤ Λ)
    (hz : TotF Λ c ν' r ≤ TotF Λ c ν r + κ * ∫ x in (0:ℝ)..Λ, d x * x)
    (hBrW : ∀ x ∈ Icc 0 Λ, 0 < d x → 2 * AxayBath.Brk ν' (r (c - j0)) Λ x + κ * x ≤ 0) :
    TotF Λ c ν' (Function.update r j0 (fun x => r j0 x - d x)) ≤ TotF Λ c ν r := by
  rw [s1_tot_exact hj1 hjc hjj hν' hr hd hrd hΛ]
  have idB : IntervalIntegrable (fun x => d x * AxayBath.Brk ν' (r (c - j0)) Λ x) volume 0 Λ :=
    (ii_col hd 0 Λ).mul_continuousOn
      (brk_cont hν' (hr (c - j0) (by omega) (by omega)) Λ).continuousOn
  have idx : IntervalIntegrable (fun x => d x * x) volume 0 Λ :=
    (ii_col hd 0 Λ).mul_continuousOn continuous_id.continuousOn
  have hcl : ∫ x in (0:ℝ)..Λ, d x * AxayBath.Brk ν' (r (c - j0)) Λ x
      ≤ ∫ x in (0:ℝ)..Λ, (-(κ / 2)) * (d x * x) := by
    apply intervalIntegral.integral_mono_on hΛ idB (idx.const_mul (-(κ / 2)))
    intro x hx
    rcases lt_or_eq_of_le (hd.nonneg x) with h | h
    · have := hBrW x hx h
      nlinarith
    · rw [← h]; simp
  rw [intervalIntegral.integral_const_mul] at hcl
  linarith

/-- the integral `∫₀^Λ c·ω·(Λ·d(Λω)) dω` is `(c/Λ) ∫₀^Λ d(x)·x dx` when `d` lives in `[0, Λ]` -/
lemma int_weight {d : ℝ → ℝ} (hd : Col d) {Λ ℓ : ℝ} (hΛ : 1 ≤ Λ) (hℓΛ : ℓ ≤ Λ)
    (hsupp : ∀ x, ℓ < x → d x = 0) (C : ℝ) :
    ∫ ω in (0:ℝ)..Λ, C * ω * (Λ * d (Λ * ω)) = C / Λ * ∫ x in (0:ℝ)..Λ, d x * x := by
  have hΛ0 : Λ ≠ 0 := by linarith
  have e1 : ∀ ω, C * ω * (Λ * d (Λ * ω)) = (fun x => C * (d x * x)) (Λ * ω) := by
    intro ω; simp only; ring
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_mul_left (fun x => C * (d x * x)) hΛ0, mul_zero, smul_eq_mul]
  have idx : ∀ u v, IntervalIntegrable (fun x => C * (d x * x)) volume u v :=
    fun u v => ((ii_col hd u v).mul_continuousOn continuous_id.continuousOn).const_mul C
  rw [← intervalIntegral.integral_add_adjacent_intervals (idx 0 Λ) (idx Λ (Λ * Λ))]
  have hz : ∫ x in Λ..(Λ * Λ), C * (d x * x) = 0 := by
    have : ∫ x in Λ..(Λ * Λ), C * (d x * x) = ∫ x in Λ..(Λ * Λ), (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le (by nlinarith)] at hx
      rw [hsupp x (lt_of_le_of_lt hℓΛ hx.1)]; ring
    rw [this]; simp
  rw [hz, add_zero, intervalIntegral.integral_const_mul]
  field_simp

/-- **the (S1) step for colourings, weighted form**: lowering class `j₀` (red → blue only, first
    `K ≤ m` blocks) does not raise the cost if `2·Brk(x) + (c/Λ)·x ≤ 0` wherever the class density
    changes. -/
theorem disc_s1W (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    (hBrW : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x →
      2 * AxayBath.Brk (ccG a c m col') (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x
        + (c:ℝ) / ((a:ℝ) / c) * x ≤ 0) :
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
        + (c:ℝ) / Λ * ∫ x in (0:ℝ)..Λ, d x * x := by
    rw [← int_weight hd hΛ1 hℓΛ hsupp (c:ℝ)]
    have iw : IntervalIntegrable (fun ω => (c:ℝ) * ω * (Λ * d (Λ * ω))) volume 0 Λ := by
      have h1 : IntervalIntegrable (fun ω => Λ * d (Λ * ω)) volume 0 Λ :=
        ii_of_bound (f := fun ω => Λ * d (Λ * ω))
          ((hd.meas.comp (measurable_const_mul Λ)).const_mul Λ)
          (C := Λ) (fun ω => by
            show |Λ * d (Λ * ω)| ≤ Λ
            rw [abs_mul, abs_of_nonneg hΛ0]
            have := hd.abs_le (Λ * ω)
            nlinarith) 0 Λ
      exact h1.continuousOn_mul (g := fun ω => (c:ℝ) * ω)
        ((continuous_const.mul continuous_id).continuousOn)
    unfold TotF
    rw [← intervalIntegral.integral_add (ii_totI (col_ccG a c m col) hr hc hΛ0) iw]
    apply intervalIntegral.integral_mono_on hΛ0 (ii_totI (col_ccG a c m col') hr hc hΛ0)
      ((ii_totI (col_ccG a c m col) hr hc hΛ0).add iw)
    intro ω hω
    rw [totI_nu c (ccG a c m col) (ccG a c m col') (fun i => rC a c i (c * m) col) ω]
    have hG := GallF_ge (r := fun i => rC a c i (c * m) col) hr hc hω.1
    have hmono := ccG_mono (a := a) (c := c) hblue m ω
    have hp := hpt ω hω
    have hw0 : 0 ≤ (c:ℝ) * ω := mul_nonneg hc0.le hω.1
    have : (ccG a c m col' ω - ccG a c m col ω) * GallF c (fun i => rC a c i (c * m) col) ω
        ≤ (ccG a c m col ω - ccG a c m col' ω) * ((c:ℝ) * ω) := by nlinarith
    have : (ccG a c m col ω - ccG a c m col' ω) * ((c:ℝ) * ω) ≤ (Λ * d (Λ * ω)) * ((c:ℝ) * ω) :=
      mul_le_mul_of_nonneg_right hp hw0
    nlinarith
  refine s1_tot_le3 (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col')
    hr hd hrd hΛ0 hz (fun x hx hdx => ?_)
  have hxℓ : x ≤ ℓ := by
    by_contra h
    rw [hsupp x (lt_of_not_ge h)] at hdx
    exact lt_irrefl _ hdx
  refine hBrW x ⟨hx.1, hxℓ⟩ (fun h => ?_)
  simp only [hddef, h, sub_self] at hdx
  exact lt_irrefl _ hdx

/-- **(S1) from two masses**: with `ε` = the partner's blue mass on `[0, 1]` plus the blue free
    z-mass on `[1, Λ]`, a lowering confined to class positions where `2(−min(x, 1) + ε) + (c/Λ)x ≤ 0`
    (e.g. `x ∈ [2ε/(2 − c/Λ), 1]`) does not raise the cost. -/
theorem disc_s1W2 (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    (hℓ1 : (K:ℝ) * a / (c * m : ℕ) ≤ (a:ℝ) / c - 1)
    (hwin : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x →
      2 * (-min x 1 + ((∫ ξ in (0:ℝ)..1, (1 - rC a c (c - j0) (c * m) col ξ))
          + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col' ω)))
        + (c:ℝ) / ((a:ℝ) / c) * x ≤ 0) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hΛ1 : 1 ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  refine disc_s1W hco hc hca ha2 m hm1 hj1 hjc hjj hKm hblue hcls hK (fun x hx hne => ?_)
  have hb := brk_le_front (col_ccG a c m col')
    (col_rC hco (show 1 ≤ c - j0 by omega) (show c - j0 ≤ c by omega) hca ha2 (c * m) col)
    hΛ1 hx.1 (hx.2.trans hℓ1)
  have := hwin x hx hne
  linarith

end AxayCO
