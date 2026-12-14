/-
  AxayCZ.CleanJPQuad — blue mass at the front of a cross class is paid quadratically.
  Prepared with an AI Assistant.

  For a cross class `j₀` (partner `c − j₀`), raising its density by `e ≥ 0` on `[y, 1]` changes the
  cost by exactly `−2 ∫ e·Brk(ν, r_{c−j₀})` (`clean_tot_cross_exact`).  On `[y, 1]`

      Brk(ν, s, Λ, x) ≥ (1 − x) − τ,   τ = Q s(Λ) + ∫_y¹ ν                    (`brk_ge_front`),

  (the partner's whole red mass plus the red z-mass on `[y, 1]`), and for `0 ≤ e ≤ 1` on `[y, 1]`
  with mass `E`, `∫_y¹ e(x)(1 − x) dx ≥ E²/2` (`tri_mass`).  Hence a colouring whose cross class
  misses red mass `E` on `[y, 1]` costs at least `E² − 2τE` more than the colouring with that mass
  filled in (`jp_front_quad`, discrete form `disc_jp_quad`).  In the family, with `y = 4/5` (the
  J₊ front already cleaned up to `4/5`, `CleanPair`), τ is the red z-mass of the end windows,
  ≈ 0.002 for (a, c) = (31, 3), far below the (S1) margin `∫₀¹ ν ≈ 1/(2Λ) ≈ 0.048`; so front blue
  mass of the J₊ partner beyond `2τ` costs quadratically.  This mass is the first part of the `ε`
  of `CleanS1W.disc_s1W2`.
-/
import AxayCZ.CleanS1W

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- the bracket on `[0, 1]` is at least `(1 − x)` minus the partner's red mass and the red z-mass on
    `[0, 1]` -/
lemma brk_ge_front {ν s : ℝ → ℝ} (hν : Col ν) (hs : Col s) {Λ x y : ℝ} (hΛ : 1 ≤ Λ)
    (hy : y ≤ x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) - (Q s Λ + ∫ ω in y..1, ν ω) ≤ AxayBath.Brk ν s Λ x := by
  unfold AxayBath.Brk Q
  have hQ : ∫ ξ in (0:ℝ)..(Λ - x), s ξ ≤ ∫ ξ in (0:ℝ)..Λ, s ξ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hs 0 (Λ - x)) (ii_col hs (Λ - x) Λ)]
    have : 0 ≤ ∫ ξ in (Λ - x)..Λ, s ξ :=
      intervalIntegral.integral_nonneg (by linarith) (fun ξ _ => hs.nonneg ξ)
    linarith
  have h1 : ∫ ω in x..Λ, ν ω = (∫ ω in x..1, ν ω) + ∫ ω in (1:ℝ)..Λ, ν ω :=
    (intervalIntegral.integral_add_adjacent_intervals (ii_col hν x 1) (ii_col hν 1 Λ)).symm
  have h2 : ∫ ω in y..1, ν ω = (∫ ω in y..x, ν ω) + ∫ ω in x..1, ν ω :=
    (intervalIntegral.integral_add_adjacent_intervals (ii_col hν y x) (ii_col hν x 1)).symm
  have h3 : 0 ≤ ∫ ω in y..x, ν ω := intervalIntegral.integral_nonneg hy (fun ω _ => hν.nonneg ω)
  have h4 : ∫ ω in (1:ℝ)..Λ, ν ω ≤ ∫ ω in (1:ℝ)..Λ, (1:ℝ) :=
    intervalIntegral.integral_mono_on hΛ (ii_col hν 1 Λ) intervalIntegrable_const
      (fun ω _ => hν.le_one ω)
  simp at h4
  linarith

/-- the integral of `max(0, x − t)` over `[t, 1]` -/
lemma int_ramp {t : ℝ} (ht : t ≤ 1) : ∫ x in t..1, (x - t) = (1 - t) ^ 2 / 2 := by
  have i1 : IntervalIntegrable (fun x : ℝ => x) volume t 1 := continuous_id.intervalIntegrable t 1
  rw [intervalIntegral.integral_sub i1 intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **mass at the end of `[y, 1]` costs at least `E²/2`**: `0 ≤ e ≤ 1`, `E = ∫_y¹ e` -/
lemma tri_mass {e : ℝ → ℝ} (he : Col e) {y : ℝ} (hy : y ≤ 1) :
    (∫ x in y..1, e x) ^ 2 / 2 ≤ ∫ x in y..1, e x * (1 - x) := by
  set E := ∫ x in y..1, e x with hE
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hy (fun x _ => he.nonneg x)
  have hE1 : E ≤ 1 - y := by
    have := intervalIntegral.integral_mono_on hy (ii_col he y 1)
      intervalIntegrable_const (fun x _ => he.le_one x)
    simpa using this
  set t := 1 - E with ht
  have hcR : Continuous (fun x : ℝ => max 0 (x - t)) := by fun_prop
  have iR : IntervalIntegrable (fun x => max 0 (x - t)) volume y 1 := hcR.intervalIntegrable y 1
  have iL : IntervalIntegrable (fun x => e x * (1 - x)) volume y 1 :=
    (ii_col he y 1).mul_continuousOn (g := fun x => 1 - x) (by fun_prop)
  have hpt : ∫ x in y..1, (E * e x - max 0 (x - t)) ≤ ∫ x in y..1, e x * (1 - x) := by
    apply intervalIntegral.integral_mono_on hy (((ii_col he y 1).const_mul E).sub iR) iL
    intro x _
    have h0 := he.nonneg x; have h1 := he.le_one x
    rcases le_or_gt x t with h | h
    · rw [max_eq_left (by linarith)]
      nlinarith
    · rw [max_eq_right (by linarith)]
      nlinarith
  have hR : ∫ x in y..1, max 0 (x - t) = E ^ 2 / 2 := by
    have ht0 : y ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcR.intervalIntegrable y t) (hcR.intervalIntegrable t 1)]
    have ha : ∫ x in y..t, max 0 (x - t) = ∫ x in y..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht0] at hx
      simp only; rw [max_eq_left (by linarith [hx.2])]
    have hb : ∫ x in t..1, max 0 (x - t) = ∫ x in t..1, (x - t) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht1] at hx
      simp only; rw [max_eq_right (by linarith [hx.1])]
    rw [ha, hb, int_ramp ht1]
    simp [ht]
  rw [intervalIntegral.integral_sub ((ii_col he y 1).const_mul E) iR,
    intervalIntegral.integral_const_mul, hR] at hpt
  nlinarith

variable {ν : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **blue mass of a cross class in `[y, 1]` is paid quadratically** (continuum) -/
theorem jp_front_quad {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {e : ℝ → ℝ} (he : Col e)
    (hre : Col (fun x => r j0 x + e x)) {Λ y : ℝ} (hΛ : 1 ≤ Λ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hlow : ∀ x, x < y → e x = 0) (hsupp : ∀ x, 1 < x → e x = 0) :
    TotF Λ c ν (Function.update r j0 (fun x => r j0 x + e x))
      + ((∫ x in y..1, e x) ^ 2
        - 2 * (Q (r (c - j0)) Λ + ∫ ω in y..1, ν ω) * ∫ x in y..1, e x)
      ≤ TotF Λ c ν r := by
  rw [clean_tot_cross_exact hj1 hjc hjj hν hr he hre (by linarith : (0:ℝ) ≤ Λ)]
  set τ := Q (r (c - j0)) Λ + ∫ ω in y..1, ν ω with hτ
  have hs := hr (c - j0) (by omega) (by omega)
  have iB : ∀ u v, IntervalIntegrable (fun x => e x * AxayBath.Brk ν (r (c - j0)) Λ x) volume u v :=
    fun u v => (ii_col he u v).mul_continuousOn (brk_cont hν hs Λ).continuousOn
  have hsplit : ∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk ν (r (c - j0)) Λ x
      = ∫ x in y..1, e x * AxayBath.Brk ν (r (c - j0)) Λ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iB 0 y) (iB y Λ),
      ← intervalIntegral.integral_add_adjacent_intervals (iB y 1) (iB 1 Λ)]
    have h1 : ∫ x in (1:ℝ)..Λ, e x * AxayBath.Brk ν (r (c - j0)) Λ x = ∫ x in (1:ℝ)..Λ, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le hΛ] at hx
      rw [hsupp x hx.1]; ring
    have h0 : ∫ x in (0:ℝ)..y, e x * AxayBath.Brk ν (r (c - j0)) Λ x = ∫ x in (0:ℝ)..y, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ y := by
        rw [ae_iff]; simp
      filter_upwards [hnull] with x hxy hx
      rw [Set.uIoc_of_le hy0] at hx
      rw [hlow x (lt_of_le_of_ne hx.2 hxy)]; ring
    rw [h1, h0]; simp
  have iL : IntervalIntegrable (fun x => e x * ((1 - x) - τ)) volume y 1 :=
    (ii_col he y 1).mul_continuousOn (g := fun x => (1 - x) - τ) (by fun_prop)
  have hlow' : ∫ x in y..1, e x * ((1 - x) - τ)
      ≤ ∫ x in y..1, e x * AxayBath.Brk ν (r (c - j0)) Λ x := by
    apply intervalIntegral.integral_mono_on hy1 iL (iB y 1)
    intro x hx
    exact mul_le_mul_of_nonneg_left
      (brk_ge_front hν hs hΛ hx.1 (hy0.trans hx.1) hx.2) (he.nonneg x)
  have heq : ∫ x in y..1, e x * ((1 - x) - τ)
      = (∫ x in y..1, e x * (1 - x)) - τ * ∫ x in y..1, e x := by
    have : ∀ x, e x * ((1 - x) - τ) = e x * (1 - x) - τ * e x := fun x => by ring
    simp_rw [this]
    have i1 : IntervalIntegrable (fun x => e x * (1 - x)) volume y 1 :=
      (ii_col he y 1).mul_continuousOn (g := fun x => 1 - x) (by fun_prop)
    rw [intervalIntegral.integral_sub i1 ((ii_col he y 1).const_mul τ),
      intervalIntegral.integral_const_mul]
  have htri := tri_mass he hy1
  rw [hsplit]
  nlinarith

/-- **blue mass of a cross class in `[y, 1]` is paid quadratically** (colourings): `col'` only adds
    red non-multiples of class `j₀` at class positions in `[y, 1]`; `E` is the added density mass
    and `τ` the partner's red mass plus the red z-mass on `[y, 1]`.  Then
    `cost(col') + E² − 2τE ≤ cost(col)`. -/
theorem disc_jp_quad (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0)
    (hred : ∀ x, col x = true → col' x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    (hm1 : 1 ≤ m) (hK1 : (K:ℝ) * a / (c * m : ℕ) ≤ 1) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hlow : ∀ x, x < y → rC a c j0 (c * m) col' x = rC a c j0 (c * m) col x) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      + ((∫ x in y..1, (rC a c j0 (c * m) col' x - rC a c j0 (c * m) col x)) ^ 2
        - 2 * (Q (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) + ∫ ω in y..1, ccG a c m col ω)
          * ∫ x in y..1, (rC a c j0 (c * m) col' x - rC a c j0 (c * m) col x))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hΛ1 : 1 ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hj1 hjc.le hcls (c * m)
    (F := fun x => rC a c j0 (c * m) col x + (rC a c j0 (c * m) col' x - rC a c j0 (c * m) col x))
    (fun x => by ring) i h1 h2)]
  have he := col_bump hco hca ha2 hj1 hjc.le hred (c * m)
  have hsupp := bump_supp ha2 hcm hK
  refine jp_front_quad (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col)
    (fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col) he ?_ hΛ1 hy0 hy1
    (fun x hx => by simp only [hlow x hx, sub_self])
    (fun x hx => hsupp x (lt_of_le_of_lt hK1 hx))
  have := col_rC hco hj1 hjc.le hca ha2 (c * m) col'
  convert this using 1; funext x; ring

end AxayCO
