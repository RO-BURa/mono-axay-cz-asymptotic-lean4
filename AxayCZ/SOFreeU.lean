/-
  AxayCZ.SOFreeU — lemma L5 with a general lower limit `u` and a general cut `x ≤ u`.
  The red of the `−` element at `ξ ∈ [0, x]` is paid by the red of the `+` element on
  `[u − ξ, L − ξ]`, so red of `+` just below 1 already pays (no "far red" hypothesis).
-/
import AxayCZ.SOFree
import Asym.Bal5

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {f g : ℝ → ℝ}

/-- the cut pair term on `[u, v]` is at least `∫₀^x f(ξ)(Q g(v − ξ) − Q g(u − ξ))` -/
theorem int_RRx_cut (hf : Col f) (hg : Col g) {u v x : ℝ} (hx0 : 0 ≤ x) (hxu : x ≤ u)
    (huv : u ≤ v) :
    ∫ ξ in (0:ℝ)..x, f ξ * (Q g (v - ξ) - Q g (u - ξ))
      ≤ ∫ ω in u..v, RRx (cutF x f) g ω := by
  have hc := hf.cutF x
  have hu : 0 ≤ u := hx0.trans hxu
  have hv : 0 ≤ v := hu.trans huv
  rw [← intervalIntegral.integral_interval_sub_left (ii_RRx hc hg hv) (ii_RRx hc hg hu),
    int_RRx_tri hc hg hv, int_RRx_tri hc hg hu]
  set Fv : ℝ → ℝ := fun ξ => cutF x f ξ * Q g (v - ξ)
  set Fu : ℝ → ℝ := fun ξ => cutF x f ξ * Q g (u - ξ)
  have iV : ∀ {p q : ℝ}, p ≤ q → IntervalIntegrable Fv volume p q :=
    fun h => ii_fQ hc hg v h
  have iU : ∀ {p q : ℝ}, p ≤ q → IntervalIntegrable Fu volume p q :=
    fun h => ii_fQ hc hg u h
  rw [← intervalIntegral.integral_add_adjacent_intervals (iV hx0) (iV (hxu.trans huv)),
    ← intervalIntegral.integral_add_adjacent_intervals (iV hxu) (iV huv),
    ← intervalIntegral.integral_add_adjacent_intervals (iU hx0) (iU hxu)]
  have a1 : ∫ ξ in (0:ℝ)..x, f ξ * (Q g (v - ξ) - Q g (u - ξ))
      = ∫ ξ in (0:ℝ)..x, (Fv ξ - Fu ξ) := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le hx0] at hξ
    simp only [Fv, Fu, cutF, if_pos hξ.2]; ring
  have a2 : 0 ≤ ∫ ξ in x..u, (Fv ξ - Fu ξ) := by
    apply intervalIntegral.integral_nonneg hxu
    intro ξ hξ
    simp only [Fv, Fu]
    have : Q g (u - ξ) ≤ Q g (v - ξ) := Q_mono hg (by linarith)
    nlinarith [hc.nonneg ξ]
  have a3 : 0 ≤ ∫ ξ in u..v, Fv ξ := by
    apply intervalIntegral.integral_nonneg huv
    intro ξ hξ
    exact mul_nonneg (hc.nonneg ξ) (Q_nonneg hg (by linarith [hξ.2]))
  rw [intervalIntegral.integral_sub (iV hx0) (iU hx0)] at a1
  rw [intervalIntegral.integral_sub (iV hxu) (iU hxu)] at a2
  linarith

/-- the cut pair term is below the full pair term and below `Q_−(x)` once `ω ≥ x` -/
lemma cut_pair_bounds_x (hf : Col f) (hg : Col g) {x ω : ℝ} (hx0 : 0 ≤ x) (hω : x ≤ ω) :
    RRx (cutF x f) g ω ≤ RRx f g ω ∧ RRx (cutF x f) g ω ≤ Q f x := by
  have hc := hf.cutF x
  have hω0 : 0 ≤ ω := hx0.trans hω
  refine ⟨RRx_mono hc hf hg hg (cutF_le hf x) (fun _ => le_rfl) hω0, ?_⟩
  have := RRx_le_Q hc hg hω0
  rw [Q_cutF_ge hf hx0 hω] at this
  exact this

/-- **lemma L5, general limits**: if on `[u, L]` the self blue excess `X` is at least
  `2 Σ Q_−(x)` (with `0 ≤ x ≤ u ≤ L`), then `∫_u^L min(X₊, R_P)` pays
  `2 Σ ∫₀^x r_−(ξ) (Q_+(L − ξ) − Q_+(u − ξ)) dξ` -/
theorem T2_ge_u {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {x u L : ℝ} (hx0 : 0 ≤ x) (hxu : x ≤ u) (huL : u ≤ L)
    (hX : ∀ ω ∈ Icc u L, 2 * ∑ i ∈ S, Q (fm i) x ≤ X ω) :
    2 * ∑ i ∈ S, ∫ ξ in (0:ℝ)..x, fm i ξ * (Q (fp i) (L - ξ) - Q (fp i) (u - ξ))
      ≤ ∫ ω in u..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
  have hu0 : 0 ≤ u := hx0.trans hxu
  set G : ℝ → ℝ := fun ω => 2 * ∑ i ∈ S, RRx (cutF x (fm i)) (fp i) ω
  have iG1 : ∀ i ∈ S, IntervalIntegrable (RRx (cutF x (fm i)) (fp i)) volume u L := by
    intro i _
    have h0 := ii_RRx ((hfm i).cutF x) (hfp i) (v := L) (hu0.trans huL)
    exact h0.mono_set (by
      rw [uIcc_of_le (hu0.trans huL), uIcc_of_le huL]
      exact Icc_subset_Icc hu0 le_rfl)
  have iG : IntervalIntegrable G volume u L := by
    have h := (IntervalIntegrable.sum S iG1).const_mul 2
    have e : (fun y => 2 * (∑ i ∈ S, RRx (cutF x (fm i)) (fp i)) y) = G := by
      funext y; simp [G, Finset.sum_apply]
    rw [e] at h; exact h
  have hRP0 : ∀ ω, 0 ≤ ω → 0 ≤ 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω := fun ω hω =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => RRx_nonneg (hfm i) (hfp i) hω))
  have hRPle : ∀ ω, 0 ≤ ω → 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω ≤ 2 * (S.card * ω) := by
    intro ω hω
    have : ∑ i ∈ S, RRx (fm i) (fp i) ω ≤ ∑ i ∈ S, ω :=
      Finset.sum_le_sum (fun i _ => RRx_le (hfm i) (hfp i) hω)
    rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
  have mRP : Measurable (fun ω => 2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) :=
    measurable_const.mul (Finset.measurable_sum S (fun i _ => measurable_RRx (hfm i) (hfp i)))
  have iM : IntervalIntegrable (fun ω => min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω))
      volume u L := by
    refine ii_of_bound_on ((hXm.max measurable_const).min mRP) huL (C := 2 * (S.card * L)) ?_
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have p0 := hRP0 ω hω0
    have p1 := hRPle ω hω0
    have hm0 : 0 ≤ min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) :=
      le_min (le_max_right _ _) p0
    rw [abs_of_nonneg hm0]
    have := min_le_right (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω)
    have hc : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith [hω.2]
  have hpt : ∀ ω ∈ Icc u L,
      G ω ≤ min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
    intro ω hω
    have h1 : x ≤ ω := hxu.trans hω.1
    apply le_min
    · have : G ω ≤ 2 * ∑ i ∈ S, Q (fm i) x := by
        simp only [G]
        have := Finset.sum_le_sum
          (fun i (_ : i ∈ S) => (cut_pair_bounds_x (hfm i) (hfp i) hx0 h1).2)
        linarith
      linarith [hX ω hω, le_max_left (X ω) 0]
    · simp only [G]
      have := Finset.sum_le_sum
        (fun i (_ : i ∈ S) => (cut_pair_bounds_x (hfm i) (hfp i) hx0 h1).1)
      linarith
  have hint := intervalIntegral.integral_mono_on huL iG iM hpt
  refine le_trans ?_ hint
  simp only [G]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum iG1]
  have := Finset.sum_le_sum
    (fun i (_ : i ∈ S) => int_RRx_cut (hfm i) (hfp i) (u := u) (v := L) hx0 hxu huL)
  linarith

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- **self blue excess past the threshold**: if `q` is red-first on `[0, Y]` with threshold `b`
  and error `e`, then for `b ≤ ω ≤ Y` the self excess `ω − 2Q(r₀)(ω)` is at least
  `(1 − 2/a)ω − 2(1 − 1/a)(b + e)` -/
theorem X_ge_redfirst (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {Y b e ω : ℝ}
    (hRF : RedFirst q Y b e) (hbω : b ≤ ω) (hωY : ω ≤ Y) :
    (1 - 2 / a) * ω - 2 * (1 - 1 / a) * (b + e) ≤ ω - 2 * Q (rd a μ q) ω := by
  obtain ⟨hb0, _, hRe⟩ := hRF
  have hω0 : 0 ≤ ω := hb0.trans hbω
  have hQb : Q q b ≤ b := Q_le hq hb0
  have hQωY : Q q ω ≤ Q q Y := Q_mono hq hωY
  have hQω : Q q ω ≤ b + e := by linarith
  have e1 := int_rd_split (a := a) hμ hq 0 ω
  have hm1 : ∫ s in (0:ℝ)..ω, μ s ≤ ω := by
    have := Q_le hμ hω0; unfold Q at this; exact this
  have hQ : Q (rd a μ q) ω = (1 / a) * (∫ s in (0:ℝ)..ω, μ s) + (1 - 1 / a) * Q q ω := by
    unfold Q; exact e1
  have ha0 : 0 < a := by linarith
  have hia : 0 ≤ 1 / a := by positivity
  have hia1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hk : 0 ≤ 1 - 1 / a := by linarith
  have h1 := mul_le_mul_of_nonneg_left hm1 hia
  have h2 := mul_le_mul_of_nonneg_left hQω hk
  rw [hQ]
  have : 2 / a = 2 * (1 / a) := by ring
  rw [this]; nlinarith

end AxaySO
