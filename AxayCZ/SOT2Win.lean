/-
  AxayCZ.SOT2Win — lemma L5 with a window cut `(l, x]`.
  Only the red of the `−` element in the window `(l, x]` is charged against the self blue
  excess, so the condition is `X ≥ 2 Σ (Q₋(x) − Q₋(l))` and red below `l` costs nothing.
  With `l = ω − 1` (the `+` element red on `[0, 1]`) this follows the sliding window of the
  exact `min(X, R_P)`.
-/
import AxayCZ.SOT2Steps

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {f g h : ℝ → ℝ}

/-- the pair term on `[u, v]` is at least `∫_p^q h(ξ)(Q g(v − ξ) − Q g(u − ξ))` for any
  `0 ≤ p ≤ q ≤ u ≤ v` -/
theorem int_RRx_gen (hh : Col h) (hg : Col g) {p q u v : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hqu : q ≤ u) (huv : u ≤ v) :
    ∫ ξ in p..q, h ξ * (Q g (v - ξ) - Q g (u - ξ)) ≤ ∫ ω in u..v, RRx h g ω := by
  have hu : 0 ≤ u := hp.trans (hpq.trans hqu)
  have hv : 0 ≤ v := hu.trans huv
  rw [← intervalIntegral.integral_interval_sub_left (ii_RRx hh hg hv) (ii_RRx hh hg hu),
    int_RRx_tri hh hg hv, int_RRx_tri hh hg hu]
  set Fv : ℝ → ℝ := fun ξ => h ξ * Q g (v - ξ)
  set Fu : ℝ → ℝ := fun ξ => h ξ * Q g (u - ξ)
  have iV : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable Fv volume a b :=
    fun hab => ii_fQ hh hg v hab
  have iU : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable Fu volume a b :=
    fun hab => ii_fQ hh hg u hab
  have hD : ∀ ξ, ξ ≤ u → 0 ≤ Fv ξ - Fu ξ := by
    intro ξ hξ
    simp only [Fv, Fu]
    have : Q g (u - ξ) ≤ Q g (v - ξ) := Q_mono hg (by linarith)
    nlinarith [hh.nonneg ξ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iV hp) (iV (hpq.trans (hqu.trans huv))),
    ← intervalIntegral.integral_add_adjacent_intervals (iV hpq) (iV (hqu.trans huv)),
    ← intervalIntegral.integral_add_adjacent_intervals (iV hqu) (iV huv),
    ← intervalIntegral.integral_add_adjacent_intervals (iU hp) (iU (hpq.trans hqu)),
    ← intervalIntegral.integral_add_adjacent_intervals (iU hpq) (iU hqu)]
  have a1 : ∫ ξ in p..q, h ξ * (Q g (v - ξ) - Q g (u - ξ))
      = (∫ ξ in p..q, Fv ξ) - ∫ ξ in p..q, Fu ξ := by
    rw [← intervalIntegral.integral_sub (iV hpq) (iU hpq)]
    apply intervalIntegral.integral_congr
    intro ξ _; simp only [Fv, Fu]; ring
  have a0 : 0 ≤ (∫ ξ in (0:ℝ)..p, Fv ξ) - ∫ ξ in (0:ℝ)..p, Fu ξ := by
    rw [← intervalIntegral.integral_sub (iV hp) (iU hp)]
    apply intervalIntegral.integral_nonneg hp
    intro ξ hξ; exact hD ξ (by linarith [hξ.2])
  have a2 : 0 ≤ (∫ ξ in q..u, Fv ξ) - ∫ ξ in q..u, Fu ξ := by
    rw [← intervalIntegral.integral_sub (iV hqu) (iU hqu)]
    apply intervalIntegral.integral_nonneg hqu
    intro ξ hξ; exact hD ξ hξ.2
  have a3 : 0 ≤ ∫ ξ in u..v, Fv ξ := by
    apply intervalIntegral.integral_nonneg huv
    intro ξ hξ
    exact mul_nonneg (hh.nonneg ξ) (Q_nonneg hg (by linarith [hξ.2]))
  linarith

/-- the window cut is the difference of two cuts -/
lemma winF_eq_sub {l x : ℝ} (hlx : l ≤ x) :
    winF l x f = fun ξ => cutF x f ξ - cutF l f ξ := by
  funext ξ
  unfold winF cutF
  by_cases h1 : ξ ≤ l
  · have h2 : ξ ≤ x := h1.trans hlx
    have h3 : ¬ (l < ξ ∧ ξ ≤ x) := fun h => absurd h.1 (not_lt.mpr h1)
    simp [h1, h2, h3]
  · have h1' : l < ξ := lt_of_not_ge h1
    by_cases h2 : ξ ≤ x
    · simp [h1, h2, h1']
    · have h3 : ¬ (l < ξ ∧ ξ ≤ x) := fun h => h2 h.2
      simp [h1, h2, h3]

/-- mass of the window cut once `ω ≥ x` -/
lemma Q_winF_ge (hf : Col f) {l x ω : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxω : x ≤ ω) :
    Q (winF l x f) ω = Q f x - Q f l := by
  rw [winF_eq_sub hlx]
  have hc1 := hf.cutF x
  have hc2 := hf.cutF l
  have e : Q (fun ξ => cutF x f ξ - cutF l f ξ) ω = Q (cutF x f) ω - Q (cutF l f) ω := by
    unfold Q
    exact intervalIntegral.integral_sub (ii_col hc1 0 ω) (ii_col hc2 0 ω)
  rw [e, Q_cutF_ge hf (hl.trans hlx) hxω, Q_cutF_ge hf hl (hlx.trans hxω)]

/-- pointwise bounds for the window cut pair term -/
lemma win_pair_bounds (hf : Col f) (hg : Col g) {l x ω : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x)
    (hxω : x ≤ ω) :
    RRx (winF l x f) g ω ≤ RRx f g ω ∧ RRx (winF l x f) g ω ≤ Q f x - Q f l := by
  have hc := hf.winF l x
  have hω0 : 0 ≤ ω := hl.trans (hlx.trans hxω)
  refine ⟨RRx_mono hc hf hg hg (winF_le hf l x) (fun _ => le_rfl) hω0, ?_⟩
  have := RRx_le_Q hc hg hω0
  rw [Q_winF_ge hf hl hlx hxω] at this
  exact this

/-- the window integral of `winF` is the window integral of `f` -/
lemma int_winF_eq (hf : Col f) {l x : ℝ} (hlx : l ≤ x) (k : ℝ → ℝ) :
    ∫ ξ in l..x, winF l x f ξ * k ξ = ∫ ξ in l..x, f ξ * k ξ := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards with ξ hξ
  rw [uIoc_of_le hlx] at hξ
  simp [winF, hξ.1, hξ.2]

/-- the payment of a window step: `2 Σ ∫_l^x r₋(ξ)(Q₊(v − ξ) − Q₊(u − ξ))` -/
def payW {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ) (l x u v : ℝ) : ℝ :=
  2 * ∑ i ∈ S, ∫ ξ in l..x, fm i ξ * (Q (fp i) (v - ξ) - Q (fp i) (u - ξ))

/-- **L5 with a window cut**: if `0 ≤ l ≤ x ≤ u ≤ L` and on `[u, L]` the self blue excess is at
  least `2 Σ (Q₋(x) − Q₋(l))`, then `∫_u^L min(X₊, R_P)` pays
  `2 Σ ∫_l^x r₋(ξ)(Q₊(L − ξ) − Q₊(u − ξ))`. -/
theorem T2_ge_win {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {l x u L : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxu : x ≤ u) (huL : u ≤ L)
    (hX : ∀ ω ∈ Icc u L, 2 * ∑ i ∈ S, (Q (fm i) x - Q (fm i) l) ≤ X ω) :
    payW S fm fp l x u L ≤ ∫ ω in u..L, T2f S fm fp X ω := by
  have hx0 : 0 ≤ x := hl.trans hlx
  have hu0 : 0 ≤ u := hx0.trans hxu
  set G : ℝ → ℝ := fun ω => 2 * ∑ i ∈ S, RRx (winF l x (fm i)) (fp i) ω
  have iG1 : ∀ i ∈ S, IntervalIntegrable (RRx (winF l x (fm i)) (fp i)) volume u L := by
    intro i _
    have h0 := ii_RRx ((hfm i).winF l x) (hfp i) (v := L) (hu0.trans huL)
    exact h0.mono_set (by
      rw [uIcc_of_le (hu0.trans huL), uIcc_of_le huL]
      exact Icc_subset_Icc hu0 le_rfl)
  have iG : IntervalIntegrable G volume u L := by
    have h := (IntervalIntegrable.sum S iG1).const_mul 2
    have e : (fun y => 2 * (∑ i ∈ S, RRx (winF l x (fm i)) (fp i)) y) = G := by
      funext y; simp [G, Finset.sum_apply]
    rw [e] at h; exact h
  have hpt : ∀ ω ∈ Icc u L, G ω ≤ T2f S fm fp X ω := by
    intro ω hω
    have h1 : x ≤ ω := hxu.trans hω.1
    unfold T2f
    apply le_min
    · have : G ω ≤ 2 * ∑ i ∈ S, (Q (fm i) x - Q (fm i) l) := by
        simp only [G]
        have := Finset.sum_le_sum
          (fun i (_ : i ∈ S) => (win_pair_bounds (hfm i) (hfp i) hl hlx h1).2)
        linarith
      linarith [hX ω hω, le_max_left (X ω) 0]
    · simp only [G]
      have := Finset.sum_le_sum
        (fun i (_ : i ∈ S) => (win_pair_bounds (hfm i) (hfp i) hl hlx h1).1)
      linarith
  have hint := intervalIntegral.integral_mono_on huL iG
    (ii_T2f S fm fp hfm hfp hXm hu0 huL) hpt
  refine le_trans ?_ hint
  simp only [G]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum iG1]
  unfold payW
  have : ∀ i ∈ S, ∫ ξ in l..x, fm i ξ * (Q (fp i) (L - ξ) - Q (fp i) (u - ξ))
      ≤ ∫ ω in u..L, RRx (winF l x (fm i)) (fp i) ω := by
    intro i _
    rw [← int_winF_eq (hfm i) hlx (fun ξ => Q (fp i) (L - ξ) - Q (fp i) (u - ξ))]
    exact int_RRx_gen ((hfm i).winF l x) (hfp i) hl hlx hxu huL
  have := Finset.sum_le_sum this
  linarith

/-- **Stepped window cut.** On each step `[u_k, u_{k+1}]` a window `[l_k, x_k]` of the
`J₋` red is charged, provided `X ≥ 2 Σ (Q₋(x_k) − Q₋(l_k))` there.  The windows may slide
with the step (a sliding cut), which is what dense `J₋` red away from `0` needs. -/
theorem T2_ge_winSteps {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    (u l x : ℕ → ℝ) (hl0 : ∀ k, 0 ≤ l k) (hlx : ∀ k, l k ≤ x k) (hxu : ∀ k, x k ≤ u k)
    (hu : ∀ k, u k ≤ u (k + 1)) (n : ℕ)
    (hX : ∀ k < n, ∀ ω ∈ Icc (u k) (u (k + 1)),
      2 * ∑ i ∈ S, (Q (fm i) (x k) - Q (fm i) (l k)) ≤ X ω) :
    ∑ k ∈ Finset.range n, payW S fm fp (l k) (x k) (u k) (u (k + 1))
      ≤ ∫ ω in (u 0)..(u n), T2f S fm fp X ω := by
  have hmono : Monotone u := monotone_nat_of_le_succ hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => ((hl0 k).trans (hlx k)).trans (hxu k)
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk ω hω => hX k (by omega) ω hω)
    have step := T2_ge_win S fm fp hfm hfp hXm (hl0 n) (hlx n) (hxu n) (hu n)
      (hX n (by omega))
    rw [Finset.sum_range_succ,
      ← intervalIntegral.integral_add_adjacent_intervals
        (ii_T2f S fm fp hfm hfp hXm (hu0 0) (hmono (Nat.zero_le n)))
        (ii_T2f S fm fp hfm hfp hXm (hu0 n) (hu n))]
    linarith


end AxaySO
