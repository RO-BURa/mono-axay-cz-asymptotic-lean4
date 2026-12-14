/-
  AxayCZ.CleanJPFront — the front fill of a cross class in one step.
  Prepared with an AI Assistant.

  `CleanJPMult.disc_jp_rise` asks `(c/Λ)·x ≤ 2·Brk(ν, r_{c−j}, Λ, x)` wherever the class density
  changes.  With `CleanJPQuad.brk_ge_front` at `y = 0`, `Brk ≥ (1 − x) − τ₀`, where
  `τ₀ = Q r_{c−j}(Λ) + ∫₀¹ ν` is read off the old colouring.  The left side grows and the lower bound
  falls with `x`, so one window condition at the far end `X` of the change is enough
  (`disc_jp_front`): if the change only adds red inside class `j` at class positions `x ≤ X ≤ 1` and

      (c/Λ)·X + 2·τ₀ ≤ 2·(1 − X),

  the cost does not rise.  So the whole stretch `[0, (1 − τ₀)/(1 + c/(2Λ))]` of the class, multiples
  included, can be turned red at once.

  Once the multiples of one class are red in the first `K'` blocks, every block average of the
  multiples' colours is at least `1/c`, so `ccG ≥ 1/c` on `(0, K'/m]` (`ccG_ge_inv`).  Hence the
  front margin of the (S1) step is at least `K'/(c m)` (`front_margin`, `disc_front_margin`):

      K'/(c m) ≤ (1 − c/(2Λ))·x + ∫ₓ¹ ccG     (0 ≤ x ≤ 1, when 1 − c/(2Λ) ≥ 1/c),

  and the (S1) window `2(ε − x − ∫ₓ¹ ν) + (c/Λ) x ≤ 0` holds on the whole front once
  `ε ≤ K'/(c m)` (`s1_win_of_margin`).  `hmul_of_class` reads the block hypothesis off the
  multiples of one class, the ones that `muC` (hence the class density `rC`) uses.
-/
import AxayCZ.CleanJPMult

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

namespace AxayCO

variable {a c : ℕ}

theorem disc_jp_front (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hred : ∀ x, col x = true → col' x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    {X : ℝ} (hX1 : X ≤ 1)
    (hpos : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x → x ≤ X)
    (hwin : (c:ℝ) / ((a:ℝ) / c) * X
        + 2 * (Q (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) + ∫ ω in (0:ℝ)..1, ccG a c m col ω)
        ≤ 2 * (1 - X)) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hΛ1 : 1 ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  have hΛ0 : 0 < (a:ℝ) / c := by linarith
  have hk0 : 0 ≤ (c:ℝ) / ((a:ℝ) / c) := div_nonneg hc0.le hΛ0.le
  have hs : Col (rC a c (c - j0) (c * m) col) :=
    col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  refine disc_jp_rise hco hc hca ha2 m hm1 hj1 hjc hjj hKm hred hcls hK ?_
  intro x hx hne
  have hxX := hpos x hx hne
  have hb := brk_ge_front (col_ccG a c m col) hs hΛ1 (y := 0) hx.1 hx.1 (le_trans hxX hX1)
  have : (c:ℝ) / ((a:ℝ) / c) * x ≤ (c:ℝ) / ((a:ℝ) / c) * X := mul_le_mul_of_nonneg_left hxX hk0
  linarith

lemma nuG_ge_inv (hc : 1 ≤ c) (col : ℕ → Bool) {k : ℕ}
    (h : ∃ j < c, col (a * (c * k + j + 1)) = true) : 1 / (c:ℝ) ≤ nuG a c col k := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  obtain ⟨j, hj, hcol⟩ := h
  unfold nuG
  apply div_le_div_of_nonneg_right _ hc0.le
  have := Finset.single_le_sum (f := fun j => fr col (a * (c * k + j + 1)))
    (fun i _ => fr_nonneg _ _) (Finset.mem_range.2 hj)
  have h1 : fr col (a * (c * k + j + 1)) = 1 := by simp [fr, hcol]
  linarith

lemma ccG_ge_inv (hc : 1 ≤ c) {m : ℕ} (hm : 1 ≤ m) (col : ℕ → Bool) {K' : ℕ}
    (hmul : ∀ k < K', ∃ j < c, col (a * (c * k + j + 1)) = true)
    {ω : ℝ} (h0 : 0 < ω) (h1 : ω ≤ 1) (hK : (m:ℝ) * ω ≤ K') :
    1 / (c:ℝ) ≤ ccG a c m col ω := by
  unfold ccG; rw [if_pos h1]
  apply nuG_ge_inv hc col
  apply hmul
  have e1 : ⌈(m:ℝ) * ω⌉₊ ≤ K' := Nat.ceil_le.2 hK
  have hm0 : 0 < (m:ℝ) * ω := mul_pos (by exact_mod_cast hm) h0
  have e2 : 0 < ⌈(m:ℝ) * ω⌉₊ := Nat.ceil_pos.2 hm0
  omega

lemma front_margin {ν : ℝ → ℝ} (hν : Col ν) {cc β L x : ℝ} (hc0 : 0 < cc) (hβ : 1 / cc ≤ β)
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hge : ∀ ω ∈ Ioo 0 L, 1 / cc ≤ ν ω) :
    L / cc ≤ β * x + ∫ ω in x..1, ν ω := by
  have hbx : x / cc ≤ β * x := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hβ hx0
  rcases le_total x L with hxL | hLx
  · have hsplit : ∫ ω in x..1, ν ω = (∫ ω in x..L, ν ω) + ∫ ω in L..1, ν ω :=
      (intervalIntegral.integral_add_adjacent_intervals (ii_col hν x L) (ii_col hν L 1)).symm
    have h2 : 0 ≤ ∫ ω in L..1, ν ω := intervalIntegral.integral_nonneg hL1 (fun ω _ => hν.nonneg ω)
    have h3 : ∫ ω in x..L, (1 / cc) ≤ ∫ ω in x..L, ν ω :=
      intervalIntegral.integral_mono_on_of_le_Ioo hxL intervalIntegrable_const (ii_col hν x L)
        (fun ω hω => hge ω ⟨lt_of_le_of_lt hx0 hω.1, hω.2⟩)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h3
    have : L / cc = (L - x) * (1 / cc) + x / cc := by field_simp; ring
    nlinarith
  · have h2 : 0 ≤ ∫ ω in x..1, ν ω := intervalIntegral.integral_nonneg hx1 (fun ω _ => hν.nonneg ω)
    have : L / cc ≤ x / cc := div_le_div_of_nonneg_right hLx hc0.le
    linarith

/-- the multiples of class `i` in the first `K'` blocks are red (the multiple that `muC` reads) -/
lemma hmul_of_class (hco : Nat.Coprime a c) (hc : 1 ≤ c) (i : ℕ) (col : ℕ → Bool) {K' : ℕ}
    (h : ∀ k < K', col (a * (c * k + dM a c i k + 1)) = true) :
    ∀ k < K', ∃ j < c, col (a * (c * k + j + 1)) = true :=
  fun k hk => ⟨dM a c i k, (filter_isM hco hc i k).2.1, h k hk⟩

theorem disc_front_margin (hc : 1 ≤ c) {m : ℕ} (hm1 : 1 ≤ m) (col : ℕ → Bool) {K' : ℕ}
    (hK'm : K' ≤ m) (hmul : ∀ k < K', ∃ j < c, col (a * (c * k + j + 1)) = true)
    (hβ : 1 / (c:ℝ) ≤ 1 - (c:ℝ) / (2 * ((a:ℝ) / c))) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (K':ℝ) / (c * m) ≤ (1 - (c:ℝ) / (2 * ((a:ℝ) / c))) * x + ∫ ω in x..1, ccG a c m col ω := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hL0 : 0 ≤ (K':ℝ) / m := by positivity
  have hL1 : (K':ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hK'm
  have := front_margin (col_ccG a c m col) hc0 hβ hL0 hL1 hx0 hx1 (fun ω hω => by
    apply ccG_ge_inv hc hm1 col hmul hω.1 (le_trans hω.2.le hL1)
    have := hω.2.le
    rw [le_div_iff₀ hm0] at this; linarith)
  have e : (K':ℝ) / (c * m) = (K':ℝ) / m / c := by rw [div_div, mul_comm]
  rw [e]; exact this

lemma s1_win_of_margin {cc Λ x ν1 ε M : ℝ}
    (hM : M ≤ (1 - cc / (2 * Λ)) * x + ν1) (hε : ε ≤ M) (hΛ : 0 < Λ) :
    2 * (ε - x - ν1) + cc / Λ * x ≤ 0 := by
  have : cc / Λ * x = 2 * (cc / (2 * Λ) * x) := by field_simp
  nlinarith

end AxayCO
