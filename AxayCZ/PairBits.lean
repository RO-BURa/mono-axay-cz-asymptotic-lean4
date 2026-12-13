/-
  AxayCZ.PairBits — cut-off densities and the integral pieces of the pair lemma P3:
  the blue-pair piece, the small-blue piece Z and the multiple piece A.
-/
import AxayCZ.PairTools
import AxayCZ.CKStruct

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {f g μ r : ℝ → ℝ} {σ p : ℝ}

/-- `f` cut to `x ≤ σ` -/
def cutF (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ σ then f x else 0
/-- `f` cut to the window `p < x ≤ q` -/
def winF (p q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if p < x ∧ x ≤ q then f x else 0

lemma _root_.Asym.Col.cutF (hf : Col f) (σ : ℝ) : Col (cutF σ f) where
  meas := Measurable.ite (measurableSet_le measurable_id measurable_const) hf.meas measurable_const
  nonneg := fun x => by unfold AxayCO.cutF; split_ifs <;> simp [hf.nonneg x]
  le_one := fun x => by unfold AxayCO.cutF; split_ifs <;> simp [hf.le_one x]

lemma _root_.Asym.Col.winF (hf : Col f) (p q : ℝ) : Col (winF p q f) where
  meas := Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)) hf.meas measurable_const
  nonneg := fun x => by unfold AxayCO.winF; split_ifs <;> simp [hf.nonneg x]
  le_one := fun x => by unfold AxayCO.winF; split_ifs <;> simp [hf.le_one x]

lemma cutF_le (hf : Col f) (σ x : ℝ) : cutF σ f x ≤ f x := by
  unfold cutF; split_ifs <;> simp [hf.nonneg x]

lemma winF_le (hf : Col f) (p q x : ℝ) : winF p q f x ≤ f x := by
  unfold winF; split_ifs <;> simp [hf.nonneg x]

lemma Q_cutF_le (hσ : 0 ≤ σ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ σ) : Q (cutF σ f) y = Q f y := by
  unfold Q
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hy0] at hx
  simp only [cutF]; rw [if_pos (hx.2.trans hy)]

lemma Q_cutF_ge (hf : Col f) (hσ : 0 ≤ σ) {y : ℝ} (hy : σ ≤ y) : Q (cutF σ f) y = Q f σ := by
  have hc := hf.cutF σ
  have h := Q_sub hc σ y
  have h0 : ∫ x in σ..y, cutF σ f x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le hy] at hx
    simp only [cutF]; rw [if_neg (by linarith [hx.1])]
  rw [h0, Q_cutF_le hσ hσ le_rfl] at h; linarith

lemma Q_cutF_le_σ (hf : Col f) (hσ : 0 ≤ σ) {y : ℝ} (hy0 : 0 ≤ y) : Q (cutF σ f) y ≤ σ := by
  rcases le_total y σ with h | h
  · rw [Q_cutF_le hσ hy0 h]; exact (Q_le hf hy0).trans h
  · rw [Q_cutF_ge hf hσ h]; exact Q_le hf hσ

lemma RRx_winF_zero (hp : 0 ≤ p) {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ p) (q : ℝ) :
    RRx (winF p q f) g ω = 0 := by
  unfold RRx
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
  · simp
  intro x hx
  rw [Set.uIcc_of_le hω0] at hx
  simp only [winF]; rw [if_neg (by intro h; linarith [h.1, hx.2])]; simp

/-- **blue-pair piece**: a window of `f` against the cut-off `g` -/
theorem int_win_cut (hf : Col f) (hg : Col g) {t fh s σ : ℝ} (ht : 0 ≤ t) (htf : t ≤ fh)
    (hσ : 0 ≤ σ) (hfs : fh + σ ≤ s) :
    (Q f fh - Q f t) * Q g σ ≤ ∫ ω in t..s, RRx (winF t fh f) (cutF σ g) ω := by
  have hw := hf.winF t fh; have hc := hg.cutF σ
  have hs : 0 ≤ s := by linarith
  have hts : t ≤ s := by linarith
  have e0 : ∫ ω in (0:ℝ)..t, RRx (winF t fh f) (cutF σ g) ω = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro ω hω
    rw [Set.uIcc_of_le ht] at hω
    exact RRx_winF_zero ht hω.1 hω.2 fh
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (ii_RRx hw hc ht)
    (ii_of_bound_on (measurable_RRx hw hc) hts (C := s) (fun ω hω => by
      rw [abs_of_nonneg (RRx_nonneg hw hc (ht.trans hω.1))]
      exact (RRx_le hw hc (ht.trans hω.1)).trans hω.2))
  rw [e0, zero_add, int_RRx_tri hw hc hs] at hsplit
  rw [hsplit]
  have h1 : ∫ ξ in t..fh, winF t fh f ξ * Q (cutF σ g) (s - ξ)
      ≤ ∫ ξ in (0:ℝ)..s, winF t fh f ξ * Q (cutF σ g) (s - ξ) := by
    apply intervalIntegral.integral_mono_interval ht htf (by linarith)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun ξ hξ =>
        mul_nonneg (hw.nonneg _) (Q_nonneg hc (by linarith [hξ.2])))
    · exact ii_fQ hw hc s hs
  have h2 : ∫ ξ in t..fh, winF t fh f ξ * Q (cutF σ g) (s - ξ)
      = ∫ ξ in t..fh, f ξ * Q g σ := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le htf] at hξ
    simp only [winF]; rw [if_pos (show t < ξ ∧ ξ ≤ fh from hξ), Q_cutF_ge hg hσ (by linarith [hξ.2])]
  rw [h2, intervalIntegral.integral_mul_const, ← Q_sub hf t fh] at h1
  exact h1

/-- **small-blue piece** `Z`: the blue of `[0, σ]` against the blue block -/
theorem int_Z (hr : Col r) {t s σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hσs : σ ≤ s - t) :
    (σ - Q r σ) * ((s - σ - Q r (s - σ)) - (t - Q r t))
      ≤ ∫ ω in t..s, RRx (cutF σ (fun x => 1 - r x)) (fun x => 1 - r x) ω := by
  have hb := hr.compl
  have hc := hb.cutF σ
  have h := int_RRx_interval hc hb ht (by linarith) hσ hσs
  refine le_trans ?_ h
  have e1 : ∫ ξ in (0:ℝ)..σ, cutF σ (fun x => 1 - r x) ξ
      * (Q (fun x => 1 - r x) (s - ξ) - Q (fun x => 1 - r x) t)
      ≥ ∫ ξ in (0:ℝ)..σ, cutF σ (fun x => 1 - r x) ξ
      * (Q (fun x => 1 - r x) (s - σ) - Q (fun x => 1 - r x) t) := by
    apply intervalIntegral.integral_mono_on hσ
    · exact (ii_col hc 0 σ).mul_const _
    · have e : (fun ξ => cutF σ (fun x => 1 - r x) ξ
          * (Q (fun x => 1 - r x) (s - ξ) - Q (fun x => 1 - r x) t))
          = fun ξ => cutF σ (fun x => 1 - r x) ξ * Q (fun x => 1 - r x) (s - ξ)
            - Q (fun x => 1 - r x) t * cutF σ (fun x => 1 - r x) ξ := by
        funext ξ; ring
      rw [e]; exact (ii_fQ hc hb s hσ).sub ((ii_col hc 0 σ).const_mul _)
    intro ξ hξ
    have : Q (fun x => 1 - r x) (s - σ) ≤ Q (fun x => 1 - r x) (s - ξ) :=
      Q_mono hb (by linarith [hξ.2])
    nlinarith [hc.nonneg ξ]
  rw [intervalIntegral.integral_mul_const] at e1
  have e2 : ∫ ξ in (0:ℝ)..σ, cutF σ (fun x => 1 - r x) ξ = σ - Q r σ := by
    have := Q_cutF_le (f := fun x => 1 - r x) hσ hσ le_rfl
    unfold Q at this; rw [this, ← Q_compl r hr σ]; rfl
  rw [e2, Q_compl r hr (s - σ)] at e1
  rw [Q_compl r hr t] at e1 ⊢
  exact e1

lemma RRx_smul (α β : ℝ) (f g : ℝ → ℝ) (ω : ℝ) :
    RRx (fun x => α * f x) (fun x => β * g x) ω = α * β * RRx f g ω := by
  unfold RRx
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext ξ; ring


lemma int_lin (a1 b1 x : ℝ) : ∫ ζ in (0:ℝ)..x, (a1 * ζ + b1) = a1 * x ^ 2 / 2 + b1 * x := by
  have h1 : ∫ ζ in (0:ℝ)..x, a1 * ζ = a1 * (x ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hi : IntervalIntegrable (fun ζ : ℝ => a1 * ζ) volume 0 x :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 x
  rw [intervalIntegral.integral_add (f := fun ζ => a1 * ζ) (g := fun _ => b1) hi
    intervalIntegrable_const, h1]
  simp; ring

/-- **multiple piece** `A`: red multiples pay in the tiny sums, blue ones in the middle -/
theorem A_bound (hμ : Col μ) (hg : Col g) {P : ℝ → ℝ} (hPm : Measurable P)
    {Λ σ t s x δ κ θ β : ℝ} (hΛ : 0 < Λ) (hσ0 : 0 ≤ σ) (hx0 : 0 ≤ x) (hxσ : x ≤ Λ * σ)
    (ht : 0 ≤ t) (hxs : x ≤ s - t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hκδ : 3 * σ ≤ κ * δ * Λ)
    (hP : ∀ ω ∈ Icc 0 σ, 0 ≤ P ω ∧ P ω ≤ 3 * ω ∧ (1 + 2 * θ) * ω - 2 * β ≤ P ω)
    (hm : ∀ ξ ∈ Icc 0 x, δ ≤ Q g (s - ξ) - Q g t) :
    (1 + 2 * θ) * x ^ 2 / 2 - 2 * Λ * β * x
      ≤ Λ ^ 2 * ((∫ ω in (0:ℝ)..σ, μ (Λ * ω) * P ω)
        + κ * ∫ ω in t..s, RRx (fun y => 1 - μ y) g ω) := by
  have hΛ0 : Λ ≠ 0 := hΛ.ne'
  have hxΛ : x / Λ ≤ σ := by rw [div_le_iff₀ hΛ]; linarith
  have hxΛ0 : 0 ≤ x / Λ := div_nonneg hx0 hΛ.le
  -- step 1: drop (x/Λ, σ]
  have mP1 : Measurable (fun ω => μ (Λ * ω) * P ω) :=
    (hμ.meas.comp (measurable_const_mul Λ)).mul hPm
  have s1 : ∫ ω in (0:ℝ)..(x / Λ), μ (Λ * ω) * P ω ≤ ∫ ω in (0:ℝ)..σ, μ (Λ * ω) * P ω := by
    apply intervalIntegral.integral_mono_interval le_rfl hxΛ0 hxΛ
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun ω hω =>
        mul_nonneg (hμ.nonneg _) (hP ω ⟨hω.1.le, hω.2⟩).1)
    · refine ii_of_bound_on mP1 hσ0 (C := 3 * σ) (fun ω hω => ?_)
      have h := hP ω hω
      rw [abs_mul, abs_of_nonneg (hμ.nonneg _), abs_of_nonneg h.1]
      calc μ (Λ * ω) * P ω ≤ 1 * P ω := mul_le_mul_of_nonneg_right (hμ.le_one _) h.1
        _ ≤ 3 * σ := by linarith [h.2.1, hω.2]
  -- step 2: change of variables
  set F : ℝ → ℝ := fun ζ => μ ζ * P (ζ / Λ)
  have s2 : ∫ ω in (0:ℝ)..(x / Λ), μ (Λ * ω) * P ω = Λ⁻¹ * ∫ ζ in (0:ℝ)..x, F ζ := by
    have e : ∀ ω, μ (Λ * ω) * P ω = F (Λ * ω) := by
      intro ω; simp only [F]; congr 2; field_simp
    simp_rw [e]
    rw [intervalIntegral.integral_comp_mul_left F hΛ0, smul_eq_mul, mul_zero,
      mul_div_cancel₀ x hΛ0]
  -- step 3: Fubini for the blue multiples
  have hb := hμ.compl
  have s3 := int_RRx_interval hb hg ht (by linarith) hx0 hxs
  have iB : IntervalIntegrable (fun ξ => (1 - μ ξ) * (Q g (s - ξ) - Q g t)) volume 0 x := by
    have e : (fun ξ => (1 - μ ξ) * (Q g (s - ξ) - Q g t))
        = fun ξ => (1 - μ ξ) * Q g (s - ξ) - Q g t * (1 - μ ξ) := by funext ξ; ring
    rw [e]; exact (ii_fQ hb hg s hx0).sub ((ii_col hb 0 x).const_mul _)
  have s3' : ∫ ξ in (0:ℝ)..x, (1 - μ ξ) * δ
      ≤ ∫ ξ in (0:ℝ)..x, (1 - μ ξ) * (Q g (s - ξ) - Q g t) := by
    apply intervalIntegral.integral_mono_on hx0 ((ii_col hb 0 x).mul_const δ) iB
    intro ξ hξ
    exact mul_le_mul_of_nonneg_left (hm ξ hξ) (hb.nonneg ξ)
  -- step 4: pointwise combination
  have iF : IntervalIntegrable F volume 0 x := by
    refine ii_of_bound_on (hμ.meas.mul (hPm.comp (measurable_id.div_const Λ))) hx0
      (C := 3 * σ) (fun ζ hζ => ?_)
    have hz : ζ / Λ ∈ Icc 0 σ := ⟨div_nonneg hζ.1 hΛ.le, le_trans
      (div_le_div_of_nonneg_right hζ.2 hΛ.le) hxΛ⟩
    have h := hP _ hz
    change |μ ζ * P (ζ / Λ)| ≤ _
    rw [abs_mul, abs_of_nonneg (hμ.nonneg _), abs_of_nonneg h.1]
    calc μ ζ * P (ζ / Λ) ≤ 1 * P (ζ / Λ) := mul_le_mul_of_nonneg_right (hμ.le_one _) h.1
      _ ≤ 3 * σ := by linarith [h.2.1, hz.2]
  have s4 : ∫ ζ in (0:ℝ)..x, ((1 + 2 * θ) / Λ ^ 2 * ζ + (-2 * β / Λ))
      ≤ ∫ ζ in (0:ℝ)..x, (Λ⁻¹ * F ζ + κ * ((1 - μ ζ) * δ)) := by
    apply intervalIntegral.integral_mono_on hx0
    · exact ((continuous_const.mul continuous_id).intervalIntegrable _ _).add intervalIntegrable_const
    · exact (iF.const_mul _).add (((ii_col hb 0 x).mul_const δ).const_mul κ)
    intro ζ hζ
    have hz : ζ / Λ ∈ Icc 0 σ := ⟨div_nonneg hζ.1 hΛ.le, le_trans
      (div_le_div_of_nonneg_right hζ.2 hΛ.le) hxΛ⟩
    have h := hP _ hz
    change _ ≤ Λ⁻¹ * (μ ζ * P (ζ / Λ)) + κ * ((1 - μ ζ) * δ)
    have m0 := hμ.nonneg ζ; have m1 := hμ.le_one ζ
    set u := ζ / Λ with hu
    have hζu : ζ = Λ * u := by rw [hu]; field_simp
    have hlow : (1 + 2 * θ) / Λ ^ 2 * ζ + (-2 * β / Λ) = ((1 + 2 * θ) * u - 2 * β) / Λ := by
      rw [hζu]; field_simp; ring
    rw [hlow]
    have hPl : ((1 + 2 * θ) * u - 2 * β) / Λ ≤ κ * δ := by
      rw [div_le_iff₀ hΛ]
      have : (1 + 2 * θ) * u ≤ 3 * u := by nlinarith [hz.1]
      nlinarith [hz.2]
    have hPl2 : ((1 + 2 * θ) * u - 2 * β) / Λ ≤ P u / Λ :=
      div_le_div_of_nonneg_right h.2.2 hΛ.le
    have e5 : Λ⁻¹ * (μ ζ * P u) = μ ζ * (P u / Λ) := by field_simp
    rw [e5]
    nlinarith
  rw [int_lin, intervalIntegral.integral_add (iF.const_mul _)
    (((ii_col hb 0 x).mul_const δ).const_mul κ), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at s4
  have hfin : (1 + 2 * θ) * x ^ 2 / 2 - 2 * Λ * β * x
      = Λ ^ 2 * ((1 + 2 * θ) / Λ ^ 2 * x ^ 2 / 2 + -2 * β / Λ * x) := by
    field_simp; ring
  rw [hfin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← s2] at s4
  have := mul_le_mul_of_nonneg_left (s3'.trans s3) hκ
  linarith

end AxayCO
