/-
  AxayCZ.CleanVar — the exact variation of the cleaning step (sections 35.2 and 36.3).

  Raise a class density `r` by `e ≥ 0` (blue non-multiples made red).  With the z-colour `κ`
  held fixed (the non-multiples of `a` are never a `z`), the cost changes exactly by
  * self class (`RR r`):  `− 2 ∫₀^Λ e(x)·Brk(x) + ∫₀^Λ RR e`  (`clean_self_exact`),
  * cross class (`RRx(r, s)`):  `− ∫₀^Λ e(x)·Brk(x)`, no quadratic term  (`clean_cross_exact`),
  where `Brk κ r Λ x = (Λ − x − Q r(Λ − x)) − ∫ₓ^Λ κ` is the cleaning bracket.  Since
  `∫₀^Λ RR e ≤ (∫₀^Λ e)²` (`RR_mass_sq`), a bracket `≥ κ₀` on the support of `e` and a mass
  `∫ e ≤ 2κ₀` make the cost go down (`clean_self`, `clean_cross`).
  Prepared with an AI Assistant.
-/
import Asym.Bal4
import Asym.Ident
import Asym.DiscStep

open MeasureTheory Set Asym

noncomputable section

namespace AxayBath

/-! ## Fubini on the triangle `0 ≤ ξ ≤ ω ≤ X` -/

/-- the triangle kernel -/
def triK (G : ℝ → ℝ → ℝ) (ω ξ : ℝ) : ℝ := if ξ ≤ ω then G ω ξ else 0

section tri

variable {G : ℝ → ℝ → ℝ} {M : ℝ}

lemma triK_meas (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) :
    Measurable (fun p : ℝ × ℝ => triK G p.1 p.2) := by
  unfold triK
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) hG measurable_const

lemma triK_abs (hM : 0 ≤ M) (hGM : ∀ ω ξ, |G ω ξ| ≤ M) (ω ξ : ℝ) : |triK G ω ξ| ≤ M := by
  unfold triK; split_ifs
  · exact hGM ω ξ
  · simpa using hM

lemma triK_int_ξ (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) (hM : 0 ≤ M)
    (hGM : ∀ ω ξ, |G ω ξ| ≤ M) {X ω : ℝ} (hω0 : 0 ≤ ω) (hωX : ω ≤ X) :
    ∫ ξ in (0:ℝ)..X, triK G ω ξ = ∫ ξ in (0:ℝ)..ω, G ω ξ := by
  have hi : ∀ u v, IntervalIntegrable (fun ξ => triK G ω ξ) volume u v := fun u v =>
    ii_of_bound ((triK_meas hG).comp (measurable_const.prodMk measurable_id))
      (fun ξ => triK_abs hM hGM ω ξ) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ω) (hi ω X)]
  have h2 : ∫ ξ in ω..X, triK G ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hωX] at hξ
    simp only [triK]; rw [if_neg (by linarith [hξ.1])]
  rw [h2, add_zero]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hω0] at hξ
  simp only [triK]; rw [if_pos hξ.2]

lemma triK_int_ω (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) (hM : 0 ≤ M)
    (hGM : ∀ ω ξ, |G ω ξ| ≤ M) {X ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξX : ξ ≤ X) :
    ∫ ω in (0:ℝ)..X, triK G ω ξ = ∫ ω in ξ..X, G ω ξ := by
  have hi : ∀ u v, IntervalIntegrable (fun ω => triK G ω ξ) volume u v := fun u v =>
    ii_of_bound ((triK_meas hG).comp (measurable_id.prodMk measurable_const))
      (fun ω => triK_abs hM hGM ω ξ) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ξ) (hi ξ X)]
  have h1 : ∫ ω in (0:ℝ)..ξ, triK G ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    filter_upwards [(Set.countable_singleton ξ).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le hξ0] at hmem
    have hne : ω ≠ ξ := by simpa using hω
    have hlt : ω < ξ := lt_of_le_of_ne hmem.2 hne
    simp only [triK]; rw [if_neg (by linarith)]
  rw [h1, zero_add]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ω hω => ?_)
  rw [Set.uIoc_of_le hξX] at hω
  simp only [triK]; rw [if_pos hω.1.le]

lemma ii_triK_ω (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) (hM : 0 ≤ M)
    (hGM : ∀ ω ξ, |G ω ξ| ≤ M) {X : ℝ} (hX : 0 ≤ X) :
    IntervalIntegrable (fun ξ => ∫ ω in (0:ℝ)..X, triK G ω ξ) volume 0 X := by
  have hm : Measurable (fun ξ => ∫ ω in (0:ℝ)..X, triK G ω ξ) :=
    measurable_int_const (F := fun ξ ω => triK G ω ξ)
      ((triK_meas hG).comp measurable_swap) 0 X
  refine ii_of_bound hm (C := M * |X - 0|) (fun ξ => ?_) 0 X
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := X)
    (f := fun ω => triK G ω ξ) (C := M) (fun ω _ => by
      rw [Real.norm_eq_abs]; exact triK_abs hM hGM ω ξ)
  rwa [Real.norm_eq_abs] at this

lemma ii_triK_ξ (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) (hM : 0 ≤ M)
    (hGM : ∀ ω ξ, |G ω ξ| ≤ M) {X : ℝ} (hX : 0 ≤ X) :
    IntervalIntegrable (fun ω => ∫ ξ in (0:ℝ)..X, triK G ω ξ) volume 0 X := by
  have hm : Measurable (fun ω => ∫ ξ in (0:ℝ)..X, triK G ω ξ) :=
    measurable_int_const (F := fun ω ξ => triK G ω ξ) (triK_meas hG) 0 X
  refine ii_of_bound hm (C := M * |X - 0|) (fun ω => ?_) 0 X
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := X)
    (f := fun ξ => triK G ω ξ) (C := M) (fun ξ _ => by
      rw [Real.norm_eq_abs]; exact triK_abs hM hGM ω ξ)
  rwa [Real.norm_eq_abs] at this

/-- **Fubini on the triangle** -/
theorem tri_swap (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) (hM : 0 ≤ M)
    (hGM : ∀ ω ξ, |G ω ξ| ≤ M) (X : ℝ) :
    ∫ ω in (0:ℝ)..X, ∫ ξ in (0:ℝ)..X, triK G ω ξ
      = ∫ ξ in (0:ℝ)..X, ∫ ω in (0:ℝ)..X, triK G ω ξ := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := M) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact (triK_meas hG).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, Function.uncurry] using triK_abs hM hGM p.1 p.2)

end tri

/-! ## The bracket and the linear part -/

/-- the cleaning bracket: `(Λ − x − Q r(Λ − x)) − ∫ₓ^Λ κ` -/
def Brk (κ r : ℝ → ℝ) (Λ x : ℝ) : ℝ := (Λ - x - Q r (Λ - x)) - ∫ ω in x..Λ, κ ω

variable {κ r s e : ℝ → ℝ}

/-- the kernel of the linear part -/
def lin (κ s e : ℝ → ℝ) (ω ξ : ℝ) : ℝ := e ξ * (s (ω - ξ) - (1 - κ ω))

lemma lin_meas (hκ : Col κ) (hs : Col s) (he : Col e) :
    Measurable (fun p : ℝ × ℝ => lin κ s e p.1 p.2) := by
  unfold lin
  exact (he.meas.comp measurable_snd).mul ((hs.meas.comp (measurable_fst.sub measurable_snd)).sub
    (measurable_const.sub (hκ.meas.comp measurable_fst)))

lemma lin_abs (hκ : Col κ) (hs : Col s) (he : Col e) (ω ξ : ℝ) : |lin κ s e ω ξ| ≤ 1 := by
  unfold lin
  refine abs_mul_le_one (he.abs_le ξ) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [hs.nonneg (ω - ξ), hκ.nonneg ω]
  · linarith [hs.le_one (ω - ξ), hκ.le_one ω, hκ.nonneg ω]

/-- the inner integral of the linear part, after the swap, is minus `e·Brk` -/
lemma lin_inner (hκ : Col κ) (hs : Col s) (he : Col e) {Λ ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξΛ : ξ ≤ Λ) :
    ∫ ω in (0:ℝ)..Λ, triK (lin κ s e) ω ξ = - (e ξ * Brk κ s Λ ξ) := by
  rw [triK_int_ω (lin_meas hκ hs he) zero_le_one (lin_abs hκ hs he) hξ0 hξΛ]
  unfold lin Brk
  rw [intervalIntegral.integral_const_mul]
  have i1 : IntervalIntegrable (fun ω => s (ω - ξ)) volume ξ Λ :=
    ii_of_bound (hs.meas.comp (measurable_id.sub measurable_const)) (fun _ => hs.abs_le _) ξ Λ
  have i2 : IntervalIntegrable (fun ω => 1 - κ ω) volume ξ Λ := ii_col hκ.compl ξ Λ
  rw [intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_sub intervalIntegrable_const (ii_col hκ ξ Λ),
    intervalIntegral.integral_comp_sub_right (fun x => s x) ξ, sub_self]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  unfold Q
  ring

/-- **the linear part, swapped** -/
theorem lin_swap (hκ : Col κ) (hs : Col s) (he : Col e) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∫ ω in (0:ℝ)..Λ, ∫ ξ in (0:ℝ)..Λ, triK (lin κ s e) ω ξ
      = - ∫ x in (0:ℝ)..Λ, e x * Brk κ s Λ x := by
  rw [tri_swap (lin_meas hκ hs he) zero_le_one (lin_abs hκ hs he) Λ,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro ξ hξ
  rw [Set.uIcc_of_le hΛ] at hξ
  exact lin_inner hκ hs he hξ.1 hξ.2

/-- a bracket `≥ κ₀` on the support of `e` bounds the linear part -/
theorem lin_bound (hκ : Col κ) (hs : Col s) (he : Col e) {Λ ℓ κ0 : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x, ℓ < x → e x = 0) (hBr : ∀ x ∈ Icc 0 ℓ, κ0 ≤ Brk κ s Λ x) :
    ∫ ω in (0:ℝ)..Λ, ∫ ξ in (0:ℝ)..Λ, triK (lin κ s e) ω ξ ≤ - (κ0 * Q e Λ) := by
  rw [tri_swap (lin_meas hκ hs he) zero_le_one (lin_abs hκ hs he) Λ]
  have h2 : - (κ0 * Q e Λ) = ∫ ξ in (0:ℝ)..Λ, (-κ0) * e ξ := by
    rw [intervalIntegral.integral_const_mul]; unfold Q; ring
  rw [h2]
  refine intervalIntegral.integral_mono_on hΛ
    (ii_triK_ω (lin_meas hκ hs he) zero_le_one (lin_abs hκ hs he) hΛ)
    ((ii_col he 0 Λ).const_mul _) (fun ξ hξ => ?_)
  rw [lin_inner hκ hs he hξ.1 hξ.2]
  rcases le_or_gt ξ ℓ with h | h
  · have := hBr ξ ⟨hξ.1, h⟩
    have := he.nonneg ξ
    nlinarith
  · rw [hsupp ξ h]; simp

/-! ## The self class: exact variation and the quadratic remainder -/

lemma var_point (hκ : Col κ) (hr : Col r) (he : Col e) (hre : Col (fun x => r x + e x))
    (ω : ℝ) :
    κ ω * RR (fun x => r x + e x) ω + (1 - κ ω) * BB (fun x => r x + e x) ω
      = κ ω * RR r ω + (1 - κ ω) * BB r ω + 2 * (∫ ξ in (0:ℝ)..ω, lin κ r e ω ξ) + RR e ω := by
  have iA : IntervalIntegrable (fun ξ => (r ξ + e ξ) * (r (ω - ξ) + e (ω - ξ))) volume 0 ω :=
    ii_conv hre ω 0 ω
  have iB : IntervalIntegrable (fun ξ => (1 - (r ξ + e ξ)) * (1 - (r (ω - ξ) + e (ω - ξ))))
      volume 0 ω := ii_conv hre.compl ω 0 ω
  have iC : IntervalIntegrable (fun ξ => r ξ * r (ω - ξ)) volume 0 ω := ii_conv hr ω 0 ω
  have iD : IntervalIntegrable (fun ξ => (1 - r ξ) * (1 - r (ω - ξ))) volume 0 ω :=
    ii_conv hr.compl ω 0 ω
  have iE : IntervalIntegrable (fun ξ => e ξ * e (ω - ξ)) volume 0 ω := ii_conv he ω 0 ω
  have iT1 : IntervalIntegrable (fun ξ => lin κ r e ω ξ) volume 0 ω :=
    ii_of_bound ((lin_meas hκ hr he).comp (measurable_const.prodMk measurable_id))
      (fun ξ => lin_abs hκ hr he ω ξ) 0 ω
  have iT2 : IntervalIntegrable (fun ξ => e (ω - ξ) * (r ξ - (1 - κ ω))) volume 0 ω :=
    ii_of_bound ((he.meas.comp (measurable_const.sub measurable_id)).mul
      (hr.meas.sub measurable_const)) (fun ξ => by
        show |e (ω - ξ) * (r ξ - (1 - κ ω))| ≤ 1
        refine abs_mul_le_one (he.abs_le _) (abs_le.2 ⟨?_, ?_⟩)
        · linarith [hr.nonneg ξ, hκ.nonneg ω]
        · linarith [hr.le_one ξ, hκ.le_one ω, hκ.nonneg ω]) 0 ω
  have hsym : ∫ ξ in (0:ℝ)..ω, e (ω - ξ) * (r ξ - (1 - κ ω))
      = ∫ ξ in (0:ℝ)..ω, lin κ r e ω ξ := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun ξ => e ξ * (r (ω - ξ) - (1 - κ ω))) (a := 0) (b := ω) ω
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    unfold lin; exact h
  have key : ∫ ξ in (0:ℝ)..ω, (κ ω * ((r ξ + e ξ) * (r (ω - ξ) + e (ω - ξ)))
        + (1 - κ ω) * ((1 - (r ξ + e ξ)) * (1 - (r (ω - ξ) + e (ω - ξ)))))
      = ∫ ξ in (0:ℝ)..ω, ((κ ω * (r ξ * r (ω - ξ)) + (1 - κ ω) * ((1 - r ξ) * (1 - r (ω - ξ))))
        + (lin κ r e ω ξ + e (ω - ξ) * (r ξ - (1 - κ ω))) + e ξ * e (ω - ξ)) := by
    apply intervalIntegral.integral_congr
    intro ξ _
    simp only [lin]; ring
  rw [intervalIntegral.integral_add (iA.const_mul _) (iB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((iC.const_mul _).add (iD.const_mul _)).add (iT1.add iT2)) iE,
    intervalIntegral.integral_add ((iC.const_mul _).add (iD.const_mul _)) (iT1.add iT2),
    intervalIntegral.integral_add (iC.const_mul _) (iD.const_mul _),
    intervalIntegral.integral_add iT1 iT2, hsym,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  simp only [BB, RR]
  linarith

/-- the quadratic remainder is at most the square of the mass -/
theorem RR_mass_sq (he : Col e) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∫ ω in (0:ℝ)..Λ, RR e ω ≤ Q e Λ ^ 2 := by
  rw [int_RR_tri he hΛ]
  have hQ : ∀ ξ ∈ Icc (0:ℝ) Λ, Q e (Λ - ξ) ≤ Q e Λ := by
    intro ξ hξ
    unfold Q
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col he 0 (Λ - ξ))
      (ii_col he (Λ - ξ) Λ)]
    have : 0 ≤ ∫ x in (Λ - ξ)..Λ, e x :=
      intervalIntegral.integral_nonneg (by linarith [hξ.1]) (fun _ _ => he.nonneg _)
    linarith
  have i1 : IntervalIntegrable (fun ξ => e ξ * Q e (Λ - ξ)) volume 0 Λ := by
    refine ii_of_bound_on (he.meas.mul ((continuous_Q he).comp
      (continuous_const.sub continuous_id)).measurable) hΛ (C := Λ) (fun ξ hξ => ?_)
    have q0 := Q_nonneg he (show 0 ≤ Λ - ξ by linarith [hξ.2])
    have q1 := Q_le he (show 0 ≤ Λ - ξ by linarith [hξ.2])
    show |e ξ * Q e (Λ - ξ)| ≤ Λ
    rw [abs_of_nonneg (mul_nonneg (he.nonneg ξ) q0)]
    nlinarith [he.le_one ξ, he.nonneg ξ, hξ.1]
  have s1 := intervalIntegral.integral_mono_on hΛ i1 ((ii_col he 0 Λ).mul_const (Q e Λ))
    (fun ξ hξ => mul_le_mul_of_nonneg_left (hQ ξ hξ) (he.nonneg ξ))
  rw [intervalIntegral.integral_mul_const] at s1
  unfold Q at s1 ⊢
  nlinarith [s1]

/-- **exact variation of the self class** (section 35.2, slope formula, as an identity) -/
theorem clean_self_exact (hκ : Col κ) (hr : Col r) (he : Col e) (hre : Col (fun x => r x + e x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∫ ω in (0:ℝ)..Λ, (κ ω * RR (fun x => r x + e x) ω + (1 - κ ω) * BB (fun x => r x + e x) ω)
      = (∫ ω in (0:ℝ)..Λ, (κ ω * RR r ω + (1 - κ ω) * BB r ω))
        - 2 * (∫ x in (0:ℝ)..Λ, e x * Brk κ r Λ x) + ∫ ω in (0:ℝ)..Λ, RR e ω := by
  have hpt : ∀ ω ∈ uIcc 0 Λ,
      κ ω * RR (fun x => r x + e x) ω + (1 - κ ω) * BB (fun x => r x + e x) ω
        = (κ ω * RR r ω + (1 - κ ω) * BB r ω
          + 2 * ∫ ξ in (0:ℝ)..Λ, triK (lin κ r e) ω ξ) + RR e ω := by
    intro ω hω
    rw [Set.uIcc_of_le hΛ] at hω
    have h1 := var_point hκ hr he hre ω
    have h2 := triK_int_ξ (lin_meas hκ hr he) zero_le_one (lin_abs hκ hr he) hω.1 hω.2
    linarith
  have iBase : IntervalIntegrable (fun ω => κ ω * RR r ω + (1 - κ ω) * BB r ω) volume 0 Λ := by
    refine ii_of_bound_on ((hκ.meas.mul (measurable_RR hr)).add
      (hκ.compl.meas.mul (measurable_BB hr))) hΛ (C := Λ) (fun ω hω => ?_)
    have a1 := RR_nonneg hr hω.1; have a2 := RR_le hr hω.1
    have b1 := BB_nonneg hr hω.1; have b2 := BB_le hr hω.1
    have k1 := hκ.nonneg ω; have k2 := hκ.le_one ω
    have c1 : κ ω * RR r ω ≤ κ ω * ω := mul_le_mul_of_nonneg_left a2 k1
    have c2 : (1 - κ ω) * BB r ω ≤ (1 - κ ω) * ω := mul_le_mul_of_nonneg_left b2 (by linarith)
    have c3 : 0 ≤ κ ω * RR r ω + (1 - κ ω) * BB r ω :=
      add_nonneg (mul_nonneg k1 a1) (mul_nonneg (by linarith) b1)
    show |κ ω * RR r ω + (1 - κ ω) * BB r ω| ≤ Λ
    rw [abs_of_nonneg c3]
    nlinarith [hω.2]
  have iL := (ii_triK_ξ (lin_meas hκ hr he) zero_le_one (lin_abs hκ hr he) hΛ).const_mul 2
  have iR : IntervalIntegrable (fun ω => RR e ω) volume 0 Λ := by
    refine ii_of_bound_on (measurable_RR he) hΛ (C := Λ) (fun ω hω => ?_)
    rw [abs_of_nonneg (RR_nonneg he hω.1)]
    linarith [RR_le he hω.1, hω.2]
  have E0 := intervalIntegral.integral_congr (μ := volume) hpt
  have E1 : ∫ ω in (0:ℝ)..Λ, ((κ ω * RR r ω + (1 - κ ω) * BB r ω
        + 2 * ∫ ξ in (0:ℝ)..Λ, triK (lin κ r e) ω ξ) + RR e ω)
      = (∫ ω in (0:ℝ)..Λ, (κ ω * RR r ω + (1 - κ ω) * BB r ω))
        + 2 * (∫ ω in (0:ℝ)..Λ, ∫ ξ in (0:ℝ)..Λ, triK (lin κ r e) ω ξ)
        + ∫ ω in (0:ℝ)..Λ, RR e ω := by
    rw [intervalIntegral.integral_add (iBase.add iL) iR, intervalIntegral.integral_add iBase iL,
      intervalIntegral.integral_const_mul]
  have E2 := lin_swap hκ hr he hΛ
  rw [E0, E1, E2]; ring

/-- **the cleaning lowers the self-class cost** (sections 35.2 and 36.3) -/
theorem clean_self (hκ : Col κ) (hr : Col r) (he : Col e) (hre : Col (fun x => r x + e x))
    {Λ ℓ κ0 : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x, ℓ < x → e x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, κ0 ≤ Brk κ r Λ x) (hm : Q e Λ ≤ 2 * κ0) :
    ∫ ω in (0:ℝ)..Λ, (κ ω * RR (fun x => r x + e x) ω + (1 - κ ω) * BB (fun x => r x + e x) ω)
      ≤ ∫ ω in (0:ℝ)..Λ, (κ ω * RR r ω + (1 - κ ω) * BB r ω) := by
  rw [clean_self_exact hκ hr he hre hΛ]
  have h1 := lin_bound hκ hr he hΛ hsupp hBr
  rw [lin_swap hκ hr he hΛ] at h1
  have h2 := RR_mass_sq he hΛ
  have h3 := Q_nonneg he hΛ
  have h4 : Q e Λ ^ 2 ≤ 2 * κ0 * Q e Λ := by nlinarith
  linarith

/-! ## A cross class: the variation is linear -/

lemma varx_point (hκ : Col κ) (hr : Col r) (hs : Col s) (he : Col e)
    (hre : Col (fun x => r x + e x)) (ω : ℝ) :
    κ ω * (∫ ξ in (0:ℝ)..ω, (r ξ + e ξ) * s (ω - ξ))
        + (1 - κ ω) * (∫ ξ in (0:ℝ)..ω, (1 - (r ξ + e ξ)) * (1 - s (ω - ξ)))
      = κ ω * (∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ))
        + (1 - κ ω) * (∫ ξ in (0:ℝ)..ω, (1 - r ξ) * (1 - s (ω - ξ)))
        + ∫ ξ in (0:ℝ)..ω, lin κ s e ω ξ := by
  have ii2 : ∀ {f g : ℝ → ℝ}, Col f → Col g →
      IntervalIntegrable (fun ξ => f ξ * g (ω - ξ)) volume 0 ω := fun hf hg =>
    ii_of_bound (hf.meas.mul (hg.meas.comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (hf.abs_le ξ) (hg.abs_le (ω - ξ))) 0 ω
  have iA : IntervalIntegrable (fun ξ => (r ξ + e ξ) * s (ω - ξ)) volume 0 ω := ii2 hre hs
  have iB : IntervalIntegrable (fun ξ => (1 - (r ξ + e ξ)) * (1 - s (ω - ξ))) volume 0 ω :=
    ii2 hre.compl hs.compl
  have iC : IntervalIntegrable (fun ξ => r ξ * s (ω - ξ)) volume 0 ω := ii2 hr hs
  have iD : IntervalIntegrable (fun ξ => (1 - r ξ) * (1 - s (ω - ξ))) volume 0 ω :=
    ii2 hr.compl hs.compl
  have iT : IntervalIntegrable (fun ξ => lin κ s e ω ξ) volume 0 ω :=
    ii_of_bound ((lin_meas hκ hs he).comp (measurable_const.prodMk measurable_id))
      (fun ξ => lin_abs hκ hs he ω ξ) 0 ω
  have key : ∫ ξ in (0:ℝ)..ω, (κ ω * ((r ξ + e ξ) * s (ω - ξ))
        + (1 - κ ω) * ((1 - (r ξ + e ξ)) * (1 - s (ω - ξ))))
      = ∫ ξ in (0:ℝ)..ω, ((κ ω * (r ξ * s (ω - ξ)) + (1 - κ ω) * ((1 - r ξ) * (1 - s (ω - ξ))))
        + lin κ s e ω ξ) := by
    apply intervalIntegral.integral_congr
    intro ξ _
    simp only [lin]; ring
  rw [intervalIntegral.integral_add (iA.const_mul _) (iB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((iC.const_mul _).add (iD.const_mul _)) iT,
    intervalIntegral.integral_add (iC.const_mul _) (iD.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  linarith

/-- the cross cost density -/
def costX (κ r s : ℝ → ℝ) (ω : ℝ) : ℝ :=
  κ ω * (∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ))
    + (1 - κ ω) * (∫ ξ in (0:ℝ)..ω, (1 - r ξ) * (1 - s (ω - ξ)))

lemma ii_costX (hκ : Col κ) (hr : Col r) (hs : Col s) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    IntervalIntegrable (costX κ r s) volume 0 Λ := by
  have m1 : Measurable (fun ω => ∫ ξ in (0:ℝ)..ω, r ξ * s (ω - ξ)) :=
    measurable_pint (F := fun ξ ω => r ξ * s (ω - ξ))
      ((hr.meas.comp measurable_snd).mul (hs.meas.comp (measurable_fst.sub measurable_snd)))
  have m2 : Measurable (fun ω => ∫ ξ in (0:ℝ)..ω, (1 - r ξ) * (1 - s (ω - ξ))) :=
    measurable_pint (F := fun ξ ω => (1 - r ξ) * (1 - s (ω - ξ)))
      ((hr.compl.meas.comp measurable_snd).mul
        (hs.compl.meas.comp (measurable_fst.sub measurable_snd)))
  refine ii_of_bound_on ((hκ.meas.mul m1).add (hκ.compl.meas.mul m2)) hΛ (C := Λ)
    (fun ω hω => ?_)
  have bd : ∀ {f g : ℝ → ℝ}, Col f → Col g →
      0 ≤ ∫ ξ in (0:ℝ)..ω, f ξ * g (ω - ξ) ∧ ∫ ξ in (0:ℝ)..ω, f ξ * g (ω - ξ) ≤ ω := by
    intro f g hf hg
    refine ⟨intervalIntegral.integral_nonneg hω.1 (fun _ _ => mul_nonneg (hf.nonneg _)
      (hg.nonneg _)), ?_⟩
    have : ∫ ξ in (0:ℝ)..ω, f ξ * g (ω - ξ) ≤ ∫ ξ in (0:ℝ)..ω, (1:ℝ) :=
      intervalIntegral.integral_mono_on hω.1
        (ii_of_bound (hf.meas.mul (hg.meas.comp (measurable_const.sub measurable_id)))
          (fun ξ => abs_mul_le_one (hf.abs_le ξ) (hg.abs_le (ω - ξ))) 0 ω)
        intervalIntegrable_const (fun _ _ => mul_le_one_of (hf.le_one _) (hg.nonneg _)
          (hg.le_one _))
    simpa using this
  obtain ⟨a1, a2⟩ := bd hr hs
  obtain ⟨b1, b2⟩ := bd hr.compl hs.compl
  have k1 := hκ.nonneg ω; have k2 := hκ.le_one ω
  show |costX κ r s ω| ≤ Λ
  unfold costX
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith [hω.2]

/-- **exact variation of a cross class** -/
theorem clean_cross_exact (hκ : Col κ) (hr : Col r) (hs : Col s) (he : Col e)
    (hre : Col (fun x => r x + e x)) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∫ ω in (0:ℝ)..Λ, costX κ (fun x => r x + e x) s ω
      = (∫ ω in (0:ℝ)..Λ, costX κ r s ω) - ∫ x in (0:ℝ)..Λ, e x * Brk κ s Λ x := by
  have hpt : ∀ ω ∈ uIcc 0 Λ, costX κ (fun x => r x + e x) s ω
      = costX κ r s ω + ∫ ξ in (0:ℝ)..Λ, triK (lin κ s e) ω ξ := by
    intro ω hω
    rw [Set.uIcc_of_le hΛ] at hω
    unfold costX
    have h1 := varx_point hκ hr hs he hre ω
    have h2 := triK_int_ξ (lin_meas hκ hs he) zero_le_one (lin_abs hκ hs he) hω.1 hω.2
    linarith
  have E0 := intervalIntegral.integral_congr (μ := volume) hpt
  have E1 := intervalIntegral.integral_add (ii_costX hκ hr hs hΛ)
      (ii_triK_ξ (lin_meas hκ hs he) zero_le_one (lin_abs hκ hs he) hΛ)
  have E2 := lin_swap hκ hs he hΛ
  rw [E0, E1, E2]; ring

/-- **the cleaning lowers the cross cost** (no quadratic term) -/
theorem clean_cross (hκ : Col κ) (hr : Col r) (hs : Col s) (he : Col e)
    (hre : Col (fun x => r x + e x)) {Λ ℓ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x, ℓ < x → e x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, 0 ≤ Brk κ s Λ x) :
    ∫ ω in (0:ℝ)..Λ, costX κ (fun x => r x + e x) s ω ≤ ∫ ω in (0:ℝ)..Λ, costX κ r s ω := by
  rw [clean_cross_exact hκ hr hs he hre hΛ]
  have h1 := lin_bound hκ hs he hΛ hsupp hBr
  rw [lin_swap hκ hs he hΛ] at h1
  simp only [zero_mul, neg_zero] at h1
  linarith

end AxayBath
