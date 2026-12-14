/-
  AxayCZ.CleanFarFill — the blue free z-mass leaves the (S1) bracket once the partner is filled.
  Prepared with an AI Assistant.

  `CleanS1W.brk_le_front` bounds the (S1) bracket by `−min(x, 1) + ε`, where `ε` contains the blue
  free z-mass `∫₁^Λ (1 − ν)`.  Here that term is removed.

  * `brk_le_split` (pure inequality, any `y₀ ∈ [1, Λ − x]`, `0 ≤ x ≤ 1`):

        Brk(ν, s, Λ, x) ≤ ∫₀¹ (1 − s) − x − ∫ₓ¹ ν + ∫_{y₀}^Λ (1 − ν) + ∫₁^{y₀} (1 − s − ν).

    (`y₀ = 1` gives `brk_le_front`.)  The last term is the blue partner mass on `[1, y₀]` minus the
    red free z-mass there.
  * `brk_eq_blue`: `Brk(ν, r, Λ, y) = ∫_y^Λ (1 − ν) − Q r(Λ − y)`.  So raising the partner `s`
    (a cross class) at position `y` changes the cost by `−2 e(y)·(∫_y^Λ (1 − ν) − Q r(Λ − y))`,
    where `r` is the class whose (S1) step we want: wherever the blue z-mass beyond `y` is at least
    the red mass of `r` up to `Λ − y`, filling the partner is free (`far_fill_tot`, discrete form
    `disc_far_fill`, no support condition needed).
  * Filling the partner on `[1, y*]` up to the first point `y*` where that bracket turns negative
    leaves `∫_{y*}^Λ (1 − ν) ≤ Q r(Λ − y*) ≤ Q r(Λ)`: the blue free z-mass beyond `y*` is at most the
    whole red mass of the class `r` itself (`brk_after_fill`).
  * `disc_s1F`: the (S1) step on colourings with this bound in place of `−min(x, 1) + ε`.  So the
    blue free z-mass enters only through the stretch actually filled (`∫₁^{y*} (1 − s − ν)`, which is
    `≤ 0` as soon as the red free z-mass there exceeds the partner's remaining blue mass, at most
    `1/a` per unit length after the fill) and the last stretch of length `x`.
-/
import AxayCZ.CleanJPQuad

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- the bracket as blue z-mass beyond `y` minus the red mass of the partner up to `Λ − y` -/
lemma brk_eq_blue {ν s : ℝ → ℝ} (hν : Col ν) (Λ y : ℝ) :
    AxayBath.Brk ν s Λ y = (∫ ω in y..Λ, (1 - ν ω)) - Q s (Λ - y) := by
  unfold AxayBath.Brk
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hν y Λ)]; simp; ring

/-- **the bracket split at any `y₀ ∈ [1, Λ − x]`** -/
lemma brk_le_split {ν s : ℝ → ℝ} (hν : Col ν) (hs : Col s) {Λ x y₀ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : 1 ≤ y₀) (hyx : y₀ ≤ Λ - x) :
    AxayBath.Brk ν s Λ x
      ≤ (∫ ξ in (0:ℝ)..1, (1 - s ξ)) - x - (∫ ω in x..1, ν ω)
        + (∫ ω in y₀..Λ, (1 - ν ω)) + ∫ ξ in (1:ℝ)..y₀, (1 - s ξ - ν ξ) := by
  unfold AxayBath.Brk Q
  have hΛ : y₀ ≤ Λ := by linarith
  have hS : ∫ ξ in (0:ℝ)..(Λ - x), s ξ
      = (∫ ξ in (0:ℝ)..1, s ξ) + (∫ ξ in (1:ℝ)..y₀, s ξ) + ∫ ξ in y₀..(Λ - x), s ξ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii_col hs 0 1) (ii_col hs 1 y₀),
      intervalIntegral.integral_add_adjacent_intervals (ii_col hs 0 y₀) (ii_col hs y₀ (Λ - x))]
  have hN : ∫ ω in x..Λ, ν ω
      = (∫ ω in x..1, ν ω) + (∫ ω in (1:ℝ)..y₀, ν ω) + ∫ ω in y₀..Λ, ν ω := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii_col hν x 1) (ii_col hν 1 y₀),
      intervalIntegral.integral_add_adjacent_intervals (ii_col hν x y₀) (ii_col hν y₀ Λ)]
  have h0 : 0 ≤ ∫ ξ in y₀..(Λ - x), s ξ :=
    intervalIntegral.integral_nonneg hyx (fun ξ _ => hs.nonneg ξ)
  have e1 : ∫ ξ in (0:ℝ)..1, (1 - s ξ) = 1 - ∫ ξ in (0:ℝ)..1, s ξ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hs 0 1)]; simp
  have e2 : ∫ ω in y₀..Λ, (1 - ν ω) = (Λ - y₀) - ∫ ω in y₀..Λ, ν ω := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hν y₀ Λ)]; simp
  have e3 : ∫ ξ in (1:ℝ)..y₀, (1 - s ξ - ν ξ)
      = (y₀ - 1) - (∫ ξ in (1:ℝ)..y₀, s ξ) - ∫ ξ in (1:ℝ)..y₀, ν ξ := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (ii_col hs 1 y₀)) (ii_col hν 1 y₀),
      intervalIntegral.integral_sub intervalIntegrable_const (ii_col hs 1 y₀)]; simp
  rw [hS, hN, e1, e2, e3]
  linarith

variable {ν : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **filling a cross class where its bracket is nonnegative is free** (continuum) -/
theorem far_fill_tot {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {e : ℝ → ℝ} (he : Col e)
    (hre : Col (fun x => r j0 x + e x)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hBr : ∀ x ∈ Icc 0 Λ, 0 < e x → 0 ≤ AxayBath.Brk ν (r (c - j0)) Λ x) :
    TotF Λ c ν (Function.update r j0 (fun x => r j0 x + e x)) ≤ TotF Λ c ν r := by
  rw [clean_tot_cross_exact hj1 hjc hjj hν hr he hre hΛ]
  have : 0 ≤ ∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk ν (r (c - j0)) Λ x := by
    apply intervalIntegral.integral_nonneg hΛ
    intro x hx
    rcases (he.nonneg x).lt_or_eq with h | h
    · exact mul_nonneg h.le (hBr x hx h)
    · rw [← h]; ring_nf; rfl
  linarith

/-- **filling a cross class where its bracket is nonnegative is free** (colourings): `col'` only
    adds red non-multiples of class `j₀`, and wherever the class density changes, the bracket of
    the old z-colour and the old partner density is `≥ 0`. -/
theorem disc_far_fill (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    {col col' : ℕ → Bool} {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hred : ∀ x, col x = true → col' x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hBr : ∀ x ∈ Icc 0 ((a:ℝ) / c), rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x →
      0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hΛ0 : (0:ℝ) ≤ (a:ℝ) / c := by positivity
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hj1 hjc.le hcls (c * m)
    (F := fun x => rC a c j0 (c * m) col x + (rC a c j0 (c * m) col' x - rC a c j0 (c * m) col x))
    (fun x => by ring) i h1 h2)]
  have he := col_bump hco hca ha2 hj1 hjc.le hred (c * m)
  refine far_fill_tot (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col)
    (fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col) he ?_ hΛ0 ?_
  · have := col_rC hco hj1 hjc.le hca ha2 (c * m) col'
    convert this using 1; funext x; ring
  · intro x hx hpos
    exact hBr x hx (fun h => by rw [h, sub_self] at hpos; exact lt_irrefl 0 hpos)

/-- **after the fill**: the partner `s` is filled on `[1, y*]`; either the fill reached `Λ − x`,
    or it stopped at a point where the bracket of the class `r` is `≤ 0`.  Then the (S1) bracket
    of `r`'s front is at most the partner's blue mass on `[0, 1]` plus the red mass of `r`, minus
    `x` and the red z-mass on `[x, 1]`, plus the blue partner mass on the filled stretch minus the
    red free z-mass there, plus (only when the fill reached `Λ − x`) the blue z-mass on the last
    stretch of length `x`. -/
theorem brk_after_fill {ν s r : ℝ → ℝ} (hν : Col ν) (hs : Col s) (hr : Col r) {Λ x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : 1 ≤ y) (hxΛ : 1 ≤ Λ - x)
    (hstop : y < Λ - x → AxayBath.Brk ν r Λ y ≤ 0) :
    AxayBath.Brk ν s Λ x
      ≤ (∫ ξ in (0:ℝ)..1, (1 - s ξ)) - x - (∫ ω in x..1, ν ω)
        + max (Q r Λ) (∫ ω in (Λ - x)..Λ, (1 - ν ω))
        + ∫ ξ in (1:ℝ)..(min y (Λ - x)), (1 - s ξ - ν ξ) := by
  rcases lt_or_ge y (Λ - x) with h | h
  · rw [min_eq_left h.le]
    have hb := hstop h
    rw [brk_eq_blue hν] at hb
    have hQ : Q r (Λ - y) ≤ Q r Λ := by
      unfold Q
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hr 0 (Λ - y))
        (ii_col hr (Λ - y) Λ)]
      have : 0 ≤ ∫ ξ in (Λ - y)..Λ, r ξ :=
        intervalIntegral.integral_nonneg (by linarith) (fun ξ _ => hr.nonneg ξ)
      linarith
    have := brk_le_split hν hs hx0 hx1 hy1 h.le
    have hm := le_max_left (Q r Λ) (∫ ω in (Λ - x)..Λ, (1 - ν ω))
    linarith
  · rw [min_eq_right h]
    have := brk_le_split hν hs hx0 hx1 hxΛ le_rfl
    have hm := le_max_right (Q r Λ) (∫ ω in (Λ - x)..Λ, (1 - ν ω))
    linarith

/-- **(S1) after the far fill** (colourings): as `CleanS1W.disc_s1W`, with the bracket bound of
    `brk_after_fill`.  The partner (class `c − j₀`) is assumed filled up to `y ≥ 1` in the sense of
    the stop condition: wherever `y < Λ − x`, the bracket of class `j₀` at `y` is `≤ 0` (for the old
    colouring; beyond `ω = 1` the z-colour does not change).  The lowering must stay within
    `x ≤ min(1, Λ − 1)`. -/
theorem disc_s1F (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    (hℓ1 : (K:ℝ) * a / (c * m : ℕ) ≤ 1) (hℓΛ : (K:ℝ) * a / (c * m : ℕ) ≤ (a:ℝ) / c - 1)
    {y : ℝ} (hy1 : 1 ≤ y)
    (hstop : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)), y < (a:ℝ) / c - x →
      AxayBath.Brk (ccG a c m col) (rC a c j0 (c * m) col) ((a:ℝ) / c) y ≤ 0)
    (hwin : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x →
      2 * ((∫ ξ in (0:ℝ)..1, (1 - rC a c (c - j0) (c * m) col ξ)) - x
          - (∫ ω in x..1, ccG a c m col' ω)
          + max (Q (rC a c j0 (c * m) col) ((a:ℝ) / c))
              (∫ ω in ((a:ℝ) / c - x)..((a:ℝ) / c), (1 - ccG a c m col' ω))
          + ∫ ξ in (1:ℝ)..(min y ((a:ℝ) / c - x)),
              (1 - rC a c (c - j0) (c * m) col ξ - ccG a c m col' ξ))
        + (c:ℝ) / ((a:ℝ) / c) * x ≤ 0) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  refine disc_s1W hco hc hca ha2 m hm1 hj1 hjc hjj hKm hblue hcls hK (fun x hx hne => ?_)
  have hν' := col_ccG a c m col'
  have hstop' : y < (a:ℝ) / c - x →
      AxayBath.Brk (ccG a c m col') (rC a c j0 (c * m) col) ((a:ℝ) / c) y ≤ 0 := by
    intro hlt
    have h0 := hstop x hx hlt
    rw [brk_eq_blue (col_ccG a c m col)] at h0
    rw [brk_eq_blue hν']
    have heq : ∫ ω in y..((a:ℝ) / c), (1 - ccG a c m col' ω)
        = ∫ ω in y..((a:ℝ) / c), (1 - ccG a c m col ω) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun ω hω => ?_)
      have hyΛ : y ≤ (a:ℝ) / c := by linarith [hx.1]
      rw [Set.uIoc_of_le hyΛ] at hω
      rw [ccG_far hca hc hm1 hjc hKm hcls hK (lt_of_le_of_lt hy1 hω.1)]
    rw [heq]; exact h0
  have hb := brk_after_fill hν'
    (col_rC hco (show 1 ≤ c - j0 by omega) (show c - j0 ≤ c by omega) hca ha2 (c * m) col)
    (col_rC hco hj1 hjc.le hca ha2 (c * m) col) hx.1 (hx.2.trans hℓ1) hy1
    (by linarith [hx.2.trans hℓΛ]) hstop'
  have := hwin x hx hne
  linarith

end AxayCO
