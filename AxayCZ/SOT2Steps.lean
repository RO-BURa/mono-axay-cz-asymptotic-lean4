/-
  AxayCZ.SOT2Steps — lemma L5 with a cut that moves in steps.
  On consecutive intervals `[u k, u (k+1)]` the self blue excess may pay a different cut `x k`,
  so the red of the `−` element at `ξ` is paid from the first step whose cut reaches `ξ`.
  This is the exact `min(X, R_P)` payment up to the step size.
-/
import AxayCZ.SOFreeU

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

/-- the integrand of the free sum term `T₂` -/
def T2f {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ) (X : ℝ → ℝ) (ω : ℝ) : ℝ :=
  min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω)

/-- the payment of one step: `2 Σ ∫₀^x r₋(ξ)(Q₊(v − ξ) − Q₊(u − ξ))` -/
def payT {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ) (x u v : ℝ) : ℝ :=
  2 * ∑ i ∈ S, ∫ ξ in (0:ℝ)..x, fm i ξ * (Q (fp i) (v - ξ) - Q (fp i) (u - ξ))

lemma ii_T2f {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {u L : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ L) :
    IntervalIntegrable (T2f S fm fp X) volume u L := by
  have mRP : Measurable (fun ω => 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) :=
    measurable_const.mul (Finset.measurable_sum S (fun i _ => measurable_RRx (hfm i) (hfp i)))
  refine ii_of_bound_on ((hXm.max measurable_const).min mRP) huL (C := 2 * (S.card * L)) ?_
  intro ω hω
  have hω0 : 0 ≤ ω := by linarith [hω.1]
  have p0 : 0 ≤ 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => RRx_nonneg (hfm i) (hfp i) hω0))
  have p1 : 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω ≤ 2 * (S.card * ω) := by
    have : ∑ i ∈ S, RRx (fm i) (fp i) ω ≤ ∑ i ∈ S, ω :=
      Finset.sum_le_sum (fun i _ => RRx_le (hfm i) (hfp i) hω0)
    rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
  have hm0 : 0 ≤ min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) :=
    le_min (le_max_right _ _) p0
  rw [abs_of_nonneg hm0]
  have := min_le_right (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω)
  have hc : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith [hω.2]

/-- **L5 with a stepped cut**: if `0 ≤ x k ≤ u k ≤ u (k+1)` and on each step `[u k, u (k+1)]`
  the self blue excess is at least `2 Σ Q₋(x k)`, then `∫_{u 0}^{u n} min(X₊, R_P)` pays the sum
  of the step payments. -/
theorem T2_ge_steps {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    (u x : ℕ → ℝ) (hx0 : ∀ k, 0 ≤ x k) (hxu : ∀ k, x k ≤ u k) (hu : ∀ k, u k ≤ u (k + 1))
    (n : ℕ) (hX : ∀ k < n, ∀ ω ∈ Icc (u k) (u (k + 1)), 2 * ∑ i ∈ S, Q (fm i) (x k) ≤ X ω) :
    ∑ k ∈ Finset.range n, payT S fm fp (x k) (u k) (u (k + 1))
      ≤ ∫ ω in (u 0)..(u n), T2f S fm fp X ω := by
  have hmono : Monotone u := monotone_nat_of_le_succ hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => (hx0 k).trans (hxu k)
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk ω hω => hX k (by omega) ω hω)
    have step := T2_ge_u S fm fp hfm hfp hXm (hx0 n) (hxu n) (hu n) (hX n (by omega))
    rw [Finset.sum_range_succ,
      ← intervalIntegral.integral_add_adjacent_intervals
        (ii_T2f S fm fp hfm hfp hXm (hu0 0) (hmono (Nat.zero_le n)))
        (ii_T2f S fm fp hfm hfp hXm (hu0 n) (hu n))]
    have e : payT S fm fp (x n) (u n) (u (n + 1))
        = 2 * ∑ i ∈ S, ∫ ξ in (0:ℝ)..x n, fm i ξ * (Q (fp i) (u (n + 1) - ξ) - Q (fp i) (u n - ξ)) := rfl
    have e2 : ∫ ω in (u n)..(u (n + 1)), T2f S fm fp X ω
        = ∫ ω in (u n)..(u (n + 1)), min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := rfl
    rw [e, e2]
    linarith

/-- the payment of a step is monotone in the cut: a larger cut pays more
  (each factor `Q₊(v − ξ) − Q₊(u − ξ)` is nonnegative). -/
lemma payT_mono_x {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {x x' u v : ℝ} (hx0 : 0 ≤ x) (hxx : x ≤ x')
    (huv : u ≤ v) :
    payT S fm fp x u v ≤ payT S fm fp x' u v := by
  unfold payT
  have hnn : ∀ i ξ, 0 ≤ fm i ξ * (Q (fp i) (v - ξ) - Q (fp i) (u - ξ)) := by
    intro i ξ
    have : Q (fp i) (u - ξ) ≤ Q (fp i) (v - ξ) := Q_mono (hfp i) (by linarith)
    exact mul_nonneg ((hfm i).nonneg ξ) (by linarith)
  have hint : ∀ i, ∀ p q : ℝ, p ≤ q → IntervalIntegrable
      (fun ξ => fm i ξ * (Q (fp i) (v - ξ) - Q (fp i) (u - ξ))) volume p q := by
    intro i p q hpq
    have h := (ii_fQ (hfm i) (hfp i) v hpq).sub (ii_fQ (hfm i) (hfp i) u hpq)
    refine h.congr ?_
    intro ξ _; simp only; ring
  have : ∀ i ∈ S, ∫ ξ in (0:ℝ)..x, fm i ξ * (Q (fp i) (v - ξ) - Q (fp i) (u - ξ))
      ≤ ∫ ξ in (0:ℝ)..x', fm i ξ * (Q (fp i) (v - ξ) - Q (fp i) (u - ξ)) := by
    intro i _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint i 0 x hx0) (hint i x x' hxx)]
    have : 0 ≤ ∫ ξ in x..x', fm i ξ * (Q (fp i) (v - ξ) - Q (fp i) (u - ξ)) :=
      intervalIntegral.integral_nonneg hxx (fun ξ _ => hnn i ξ)
    linarith
  have := Finset.sum_le_sum this
  linarith

end AxaySO
