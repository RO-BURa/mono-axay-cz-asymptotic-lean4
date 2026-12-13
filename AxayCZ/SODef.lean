/-
  AxayCZ.SODef — lemmas for the deficit below the balance point (γ < ½),
  `proof_c_general_second_order.md` §4.4:
    * `Pbar_upper` — lemma L6 (tiny sums beyond 2γ are short of the diagonal);
    * `far_pair_red`, `T2_ge_ext` — lemma L7 (red multiples of the `−` member near the top
      pay through the free pair sums, on top of lemma L5).
-/
import AxayCZ.SOFree

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

/-- **lemma L6** (odd `c`, one self class): beyond the balance point the tiny-sum excess is at most
  `−(ω − 2γ)` plus the self red mass on `[2γ, ω]` plus the `−` members' red mass -/
lemma Pbar_upper {ι : Type*} (S : Finset ι) (r0 : ℝ → ℝ) (fm fp : ι → ℝ → ℝ)
    (hfp : ∀ i, Col (fp i)) {γ ω : ℝ} (hω : 0 ≤ ω) (hbal : Q r0 (2 * γ) = γ) :
    (2 * Q r0 ω - ω) + 2 * ∑ i ∈ S, (Q (fm i) ω + Q (fp i) ω - ω)
      ≤ -(ω - 2 * γ) + 2 * (Q r0 ω - Q r0 (2 * γ)) + 2 * ∑ i ∈ S, Q (fm i) ω := by
  have h : ∑ i ∈ S, (Q (fm i) ω + Q (fp i) ω - ω) ≤ ∑ i ∈ S, Q (fm i) ω :=
    Finset.sum_le_sum (fun i _ => by have := Q_le (hfp i) hω; linarith)
  rw [hbal]; linarith

variable {f g : ℝ → ℝ}

/-- the `−` member cut to `[0,1]` plus its window `(p₀, L]`, `p₀ ≥ 1` -/
def cw (p₀ L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := cutF 1 f x + winF p₀ L f x

lemma cw_le (hf : Col f) {p₀ : ℝ} (hp : 1 ≤ p₀) (L x : ℝ) : cw p₀ L f x ≤ f x := by
  unfold cw cutF winF
  by_cases h1 : x ≤ 1
  · rw [if_pos h1, if_neg (by intro h; linarith [h.1])]; simp only [add_zero]; exact le_rfl
  · rw [if_neg h1]; split_ifs <;> simp [hf.nonneg x]

lemma _root_.Asym.Col.cw (hf : Col f) {p₀ : ℝ} (hp : 1 ≤ p₀) (L : ℝ) : Col (cw p₀ L f) where
  meas := (hf.cutF 1).meas.add (hf.winF p₀ L).meas
  nonneg := fun x => add_nonneg ((hf.cutF 1).nonneg x) ((hf.winF p₀ L).nonneg x)
  le_one := fun x => (cw_le hf hp L x).trans (hf.le_one x)

lemma RRx_add_left (h1 : Col f) (h2 : Col g) {k : ℝ → ℝ} (hk : Col k) (ω : ℝ) :
    RRx (fun x => f x + g x) k ω = RRx f k ω + RRx g k ω := by
  unfold RRx
  rw [← intervalIntegral.integral_add (ii_prod h1 hk ω 0 ω) (ii_prod h2 hk ω 0 ω)]
  congr 1; funext ξ; ring

/-- **lemma L7, one pair**: red multiples of the `−` member in `(p₀, L]` meet the `+` member's red
  mass on the free sums, `∫_{p₀}^L f(p) Q_+(L − p) dp`, with no overlap with lemma L5's part -/
theorem far_pair_red (hf : Col f) (hg : Col g) {p₀ L : ℝ} (hp : 2 ≤ p₀) (hpL : p₀ ≤ L) :
    Q f 1 * (Q g (L - 1) - Q g 2) + ∫ ξ in p₀..L, f ξ * Q g (L - ξ)
      ≤ ∫ ω in (2:ℝ)..L, RRx (cw p₀ L f) g ω := by
  have hL : (3:ℝ) ≤ L ∨ L < 3 := le_or_gt 3 L
  have hc := hf.cutF 1
  have hw := hf.winF p₀ L
  have hL0 : (0:ℝ) ≤ L := by linarith
  have e : RRx (cw p₀ L f) g = fun ω => RRx (cutF 1 f) g ω + RRx (winF p₀ L f) g ω := by
    funext ω; exact RRx_add_left hc hw hg ω
  have i1 : IntervalIntegrable (RRx (cutF 1 f) g) volume 2 L :=
    (ii_RRx hc hg hL0).mono_set (by
      rw [uIcc_of_le hL0, uIcc_of_le (by linarith : (2:ℝ) ≤ L)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have i2' := ii_RRx hw hg hL0
  have i2 : IntervalIntegrable (RRx (winF p₀ L f) g) volume 2 L :=
    i2'.mono_set (by
      rw [uIcc_of_le hL0, uIcc_of_le (by linarith : (2:ℝ) ≤ L)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [e, intervalIntegral.integral_add i1 i2]
  -- the window part
  have hwin : ∫ ξ in p₀..L, f ξ * Q g (L - ξ) ≤ ∫ ω in (2:ℝ)..L, RRx (winF p₀ L f) g ω := by
    have h0 := int_RRx_interval hw hg (u := 0) (v := L) (x := L) le_rfl hL0 hL0 (by simp)
    have hQ0 : Q g 0 = 0 := by unfold Q; simp
    rw [hQ0] at h0
    simp only [sub_zero] at h0
    -- left side: the window integrand vanishes below p₀
    have hl : ∫ ξ in (0:ℝ)..L, winF p₀ L f ξ * Q g (L - ξ) = ∫ ξ in p₀..L, f ξ * Q g (L - ξ) := by
      have ii : ∀ {u v : ℝ}, u ≤ v → IntervalIntegrable (fun ξ => winF p₀ L f ξ * Q g (L - ξ)) volume u v :=
        fun h => ii_fQ hw hg L h
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii (by linarith : (0:ℝ) ≤ p₀)) (ii hpL)]
      have z : ∫ ξ in (0:ℝ)..p₀, winF p₀ L f ξ * Q g (L - ξ) = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
        · simp
        refine Filter.Eventually.of_forall (fun x hx => ?_)
        rw [uIoc_of_le (by linarith : (0:ℝ) ≤ p₀)] at hx
        simp only [winF]; rw [if_neg (by intro h; linarith [h.1, hx.2])]; simp
      rw [z, zero_add]
      rw [intervalIntegral.integral_congr_ae (g := fun ξ => f ξ * Q g (L - ξ)) ?_]
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [uIoc_of_le hpL] at hx
      simp only [winF]; rw [if_pos ⟨hx.1, hx.2⟩]
    -- right side: the window convolution vanishes below p₀
    have hr : ∫ ω in (0:ℝ)..L, RRx (winF p₀ L f) g ω = ∫ ω in (2:ℝ)..L, RRx (winF p₀ L f) g ω := by
      have i02 : IntervalIntegrable (RRx (winF p₀ L f) g) volume 0 2 := by
        refine i2'.mono_set ?_
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2), uIcc_of_le hL0]
        exact Icc_subset_Icc le_rfl (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals i02 i2]
      have z : ∫ ω in (0:ℝ)..2, RRx (winF p₀ L f) g ω = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
        · simp
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hx
        exact RRx_winF_zero (by linarith) hx.1 (by linarith [hx.2]) L
      rw [z, zero_add]
    rw [← hl, ← hr]; exact h0
  rcases hL with hL3 | hL3
  · have := free_pair_red hf hg hL3
    linarith
  · -- L < 3: then the L5 part has Q g (L-1) ≤ Q g 2 and its product is ≤ 0
    have h1 : Q g (L - 1) - Q g 2 ≤ 0 := by
      have := Q_mono hg (by linarith : L - 1 ≤ 2); linarith
    have h2 : 0 ≤ Q f 1 := Q_nonneg hf (by norm_num)
    have h3 : 0 ≤ ∫ ω in (2:ℝ)..L, RRx (cutF 1 f) g ω :=
      intervalIntegral.integral_nonneg (by linarith) (fun ω hω => RRx_nonneg hc hg (by linarith [hω.1]))
    nlinarith

/-- **lemmas L5 + L7 for a family of pairs**: if on the free sums `[2, L]` the self blue excess `X`
  is at least `2 Σ Q_−(ω)`, the free-sum term pays both the `−` red mass near `0` (L5) and the `−`
  red multiples in `(p₀, L]` (L7) -/
theorem T2_ge_ext {ι : Type*} (S : Finset ι) (fm fp : ι → ℝ → ℝ)
    (hfm : ∀ i, Col (fm i)) (hfp : ∀ i, Col (fp i)) {X : ℝ → ℝ} (hXm : Measurable X)
    {p₀ L : ℝ} (hp : 2 ≤ p₀) (hpL : p₀ ≤ L)
    (hX : ∀ ω ∈ Icc (2:ℝ) L, 2 * ∑ i ∈ S, Q (fm i) ω ≤ X ω) :
    2 * ∑ i ∈ S, (Q (fm i) 1 * (Q (fp i) (L - 1) - Q (fp i) 2)
        + ∫ ξ in p₀..L, fm i ξ * Q (fp i) (L - ξ))
      ≤ ∫ ω in (2:ℝ)..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
  have hL2 : (2:ℝ) ≤ L := hp.trans hpL
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hp1 : (1:ℝ) ≤ p₀ := by linarith
  set G : ℝ → ℝ := fun ω => 2 * ∑ i ∈ S, RRx (cw p₀ L (fm i)) (fp i) ω
  have iG1 : ∀ i ∈ S, IntervalIntegrable (RRx (cw p₀ L (fm i)) (fp i)) volume 2 L := by
    intro i _
    exact (ii_RRx ((hfm i).cw hp1 L) (hfp i) hL0).mono_set (by
      rw [uIcc_of_le hL0, uIcc_of_le hL2]; exact Icc_subset_Icc (by norm_num) le_rfl)
  have iG : IntervalIntegrable G volume 2 L := by
    have h := (IntervalIntegrable.sum S iG1).const_mul 2
    have e : (fun x => 2 * (∑ i ∈ S, RRx (cw p₀ L (fm i)) (fp i)) x) = G := by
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
  have hpt : ∀ ω ∈ Icc (2:ℝ) L,
      G ω ≤ min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := by
    intro ω hω
    have hω0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    apply le_min
    · have : G ω ≤ 2 * ∑ i ∈ S, Q (fm i) ω := by
        simp only [G]
        have := Finset.sum_le_sum (fun i (_ : i ∈ S) =>
          (RRx_le_Q ((hfm i).cw hp1 L) (hfp i) hω0).trans
            (show Q (cw p₀ L (fm i)) ω ≤ Q (fm i) ω from by
              unfold Q
              exact intervalIntegral.integral_mono_on hω0 (ii_col ((hfm i).cw hp1 L) 0 ω)
                (ii_col (hfm i) 0 ω) (fun x _ => cw_le (hfm i) hp1 L x)))
        linarith
      linarith [hX ω hω, le_max_left (X ω) 0]
    · simp only [G]
      have := Finset.sum_le_sum (fun i (_ : i ∈ S) =>
        RRx_mono ((hfm i).cw hp1 L) (hfm i) (hfp i) (hfp i) (cw_le (hfm i) hp1 L)
          (fun _ => le_rfl) hω0)
      linarith
  have hint := intervalIntegral.integral_mono_on hL2 iG iM hpt
  refine le_trans ?_ hint
  simp only [G]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum iG1]
  have := Finset.sum_le_sum (fun i (_ : i ∈ S) => far_pair_red (hfm i) (hfp i) hp hpL)
  linarith

end AxaySO
