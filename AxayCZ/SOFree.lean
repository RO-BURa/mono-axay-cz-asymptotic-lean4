/-
  AxayCZ.SOFree — two more lemmas of `proof_c_general_second_order.md` §2:
    * `BBx_self_ge` — lemma L2′ (blue of a self-paired class against itself);
    * `free_pair_red`, `T2_ge` — lemma L5 (red pair sums on free sums `[2, λ]`).
-/
import AxayCZ.SOBasic

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {μ q : ℝ → ℝ} {a ω : ℝ}

/-- **lemma L2′**: with `b = 1 − rd a μ q = wν + u`, `ν = 1 − μ`, `u = (1 − w)(1 − q)`,
  the self blue term is at least the cross term `2w · ν ∗ u` -/
theorem BBx_self_ge (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hω : 0 ≤ ω) :
    2 * (1 / a) * RRx (fun x => 1 - μ x) (fun x => (1 - 1 / a) * (1 - q x)) ω
      ≤ BBx (rd a μ q) (rd a μ q) ω := by
  have ha0 : 0 < a := by linarith
  have hw0 : 0 ≤ 1 / a := by positivity
  have hw1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hν : Col (fun x => 1 - μ x) := hμ.compl
  have hu : Col (fun x => (1 - 1 / a) * (1 - q x)) :=
    ⟨measurable_const.mul hq.compl.meas,
      fun x => mul_nonneg (by linarith) (hq.compl.nonneg x),
      fun x => by have := hq.compl.le_one x; have := hq.compl.nonneg x; nlinarith⟩
  have hb : Col (fun x => 1 - rd a μ q x) := (Col.rd ha hμ hq).compl
  set ν : ℝ → ℝ := fun x => 1 - μ x
  set u : ℝ → ℝ := fun x => (1 - 1 / a) * (1 - q x)
  have hdec : ∀ x, 1 - rd a μ q x = (1 / a) * ν x + u x := by
    intro x; simp only [ν, u, rd]; ring
  -- pointwise: b(ξ) b(ω−ξ) ≥ w ν(ξ) u(ω−ξ) + w u(ξ) ν(ω−ξ)
  have hpt : ∀ ξ, (1 / a) * (ν ξ * u (ω - ξ)) + (1 / a) * (u ξ * ν (ω - ξ))
      ≤ (1 - rd a μ q ξ) * (1 - rd a μ q (ω - ξ)) := by
    intro ξ
    rw [hdec ξ, hdec (ω - ξ)]
    have := hν.nonneg ξ; have := hν.nonneg (ω - ξ); have := hu.nonneg ξ; have := hu.nonneg (ω - ξ)
    nlinarith [mul_nonneg (mul_nonneg hw0 hw0) (mul_nonneg (hν.nonneg ξ) (hν.nonneg (ω - ξ))),
      mul_nonneg (hu.nonneg ξ) (hu.nonneg (ω - ξ))]
  have i1 := (ii_prod hν hu ω 0 ω).const_mul (1 / a)
  have i2 := (ii_prod hu hν ω 0 ω).const_mul (1 / a)
  have hmono : ∫ ξ in (0:ℝ)..ω, ((1 / a) * (ν ξ * u (ω - ξ)) + (1 / a) * (u ξ * ν (ω - ξ)))
      ≤ BBx (rd a μ q) (rd a μ q) ω := by
    unfold BBx RRx
    exact intervalIntegral.integral_mono_on hω (i1.add i2) (ii_prod hb hb ω 0 ω)
      (fun ξ _ => hpt ξ)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hc : ∫ ξ in (0:ℝ)..ω, u ξ * ν (ω - ξ) = RRx ν u ω := by
    rw [RRx_comm]; rfl
  rw [hc] at hmono
  have e : RRx ν u ω = ∫ ξ in (0:ℝ)..ω, ν ξ * u (ω - ξ) := rfl
  rw [← e] at hmono
  linarith

variable {f g : ℝ → ℝ}

/-- **one pair on free sums**: the part of `r_− ∗ r_+` with the `−` element in `[0, 1]` -/
theorem free_pair_red (hf : Col f) (hg : Col g) {L : ℝ} (hL : 3 ≤ L) :
    Q f 1 * (Q g (L - 1) - Q g 2) ≤ ∫ ω in (2:ℝ)..L, RRx (cutF 1 f) g ω := by
  have hc := hf.cutF 1
  have h0 := int_RRx_interval hc hg (u := 2) (v := L) (x := 1) (by norm_num) (by linarith)
    (by norm_num) (by linarith)
  refine le_trans ?_ h0
  have hi1 : IntervalIntegrable (fun ξ => cutF 1 f ξ * (Q g (L - 1) - Q g 2)) volume 0 1 :=
    (ii_col hc 0 1).mul_const _
  have hi2 : IntervalIntegrable (fun ξ => cutF 1 f ξ * (Q g (L - ξ) - Q g 2)) volume 0 1 := by
    have e : (fun ξ => cutF 1 f ξ * (Q g (L - ξ) - Q g 2))
        = fun ξ => cutF 1 f ξ * Q g (L - ξ) - Q g 2 * cutF 1 f ξ := by
      funext ξ; ring
    rw [e]; exact (ii_fQ hc hg L (by norm_num)).sub ((ii_col hc 0 1).const_mul _)
  have hle : ∫ ξ in (0:ℝ)..1, cutF 1 f ξ * (Q g (L - 1) - Q g 2)
      ≤ ∫ ξ in (0:ℝ)..1, cutF 1 f ξ * (Q g (L - ξ) - Q g 2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hi1 hi2
    intro ξ hξ
    have : Q g (L - 1) ≤ Q g (L - ξ) := Q_mono hg (by linarith [hξ.2])
    nlinarith [hc.nonneg ξ]
  refine le_trans (le_of_eq ?_) hle
  rw [intervalIntegral.integral_mul_const]
  have : ∫ ξ in (0:ℝ)..1, cutF 1 f ξ = Q f 1 := by
    have := Q_cutF_le (f := f) (σ := 1) (by norm_num) (y := 1) (by norm_num) le_rfl
    unfold Q at this; exact this
  rw [this]

/-- the cut pair term is below the full pair term and below `Q_−(1)` -/
lemma cut_pair_bounds (hf : Col f) (hg : Col g) {ω : ℝ} (hω : 1 ≤ ω) :
    RRx (cutF 1 f) g ω ≤ RRx f g ω ∧ RRx (cutF 1 f) g ω ≤ Q f 1 := by
  have hc := hf.cutF 1
  have hω0 : 0 ≤ ω := by linarith
  refine ⟨RRx_mono hc hf hg hg (cutF_le hf 1) (fun _ => le_rfl) hω0, ?_⟩
  have := RRx_le_Q hc hg hω0
  rw [Q_cutF_ge hf (by norm_num) hω] at this
  exact this

/-- **lemma L5** for a family of pairs: if on the free sums `[2, L]` the self blue excess `X`
  is at least `2 Σ Q_−(1)`, then the term `T₂ = ∫ min(X₊, R_P)` pays
  `2 Σ Q_−(1) (Q_+(L − 1) − Q_+(2))` -/
theorem T2_ge {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {L : ℝ} (hL : 3 ≤ L) (hX : ∀ ω ∈ Icc (2:ℝ) L, 2 * ∑ i ∈ S, Q (fm i) 1 ≤ X ω) :
    2 * ∑ i ∈ S, Q (fm i) 1 * (Q (fp i) (L - 1) - Q (fp i) 2)
      ≤ ∫ ω in (2:ℝ)..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
  have hL2 : (2:ℝ) ≤ L := by linarith
  set G : ℝ → ℝ := fun ω => 2 * ∑ i ∈ S, RRx (cutF 1 (fm i)) (fp i) ω
  have iG1 : ∀ i ∈ S, IntervalIntegrable (RRx (cutF 1 (fm i)) (fp i)) volume 2 L := by
    intro i _
    have h0 := ii_RRx ((hfm i).cutF 1) (hfp i) (v := L) (by linarith)
    exact h0.mono_set (by
      rw [uIcc_of_le (by linarith : (0:ℝ) ≤ L), uIcc_of_le hL2]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have iG : IntervalIntegrable G volume 2 L := by
    have h := (IntervalIntegrable.sum S iG1).const_mul 2
    have e : (fun x => 2 * (∑ i ∈ S, RRx (cutF 1 (fm i)) (fp i)) x) = G := by
      funext x; simp [G, Finset.sum_apply]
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
      volume 2 L := by
    refine ii_of_bound_on ((hXm.max measurable_const).min mRP) hL2 (C := 2 * (S.card * L)) ?_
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
  -- pointwise G ≤ min
  have hpt : ∀ ω ∈ Icc (2:ℝ) L,
      G ω ≤ min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
    intro ω hω
    have h1 : (1:ℝ) ≤ ω := by linarith [hω.1]
    apply le_min
    · have : G ω ≤ 2 * ∑ i ∈ S, Q (fm i) 1 := by
        simp only [G]
        have := Finset.sum_le_sum (fun i (_ : i ∈ S) => (cut_pair_bounds (hfm i) (hfp i) h1).2)
        linarith
      linarith [hX ω hω, le_max_left (X ω) 0]
    · simp only [G]
      have := Finset.sum_le_sum (fun i (_ : i ∈ S) => (cut_pair_bounds (hfm i) (hfp i) h1).1)
      linarith
  have hint := intervalIntegral.integral_mono_on hL2 iG iM hpt
  refine le_trans ?_ hint
  simp only [G]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum iG1]
  have := Finset.sum_le_sum (fun i (_ : i ∈ S) => free_pair_red (hfm i) (hfp i) hL)
  linarith

end AxaySO
