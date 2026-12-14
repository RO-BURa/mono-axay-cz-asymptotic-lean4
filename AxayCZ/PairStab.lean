/-
  AxayCZ.PairStab — stability for a pair of residue classes (j, −j), c ≥ 3.

  For c ≥ 3 the classes j and −j are coupled by the cross convolution
    RRx(q,p)(ω) = ∫₀^ω q(ξ) p(ω − ξ),   BBx(q,p) = RRx(1 − q, 1 − p).
  The two-colour cancellation stays linear:  RRx − BBx = Q_q + Q_p − ω,
  and on the half-square [0,Y]² the restricted cross count has mass Q_q(Y)·Q_p(Y).
  Hence (`Ex_ge_half`)
    E_{2Y}(q,p) ≥ Q_q(Y) Q_p(Y) − ∫₀^Y P₊ − ∫₀^Y (P(Y) − P)₊,   P = Q_q + Q_p − t,
  and with the colour swap (`Ex_orient`)
    2 E_{2Y}(q,p) ≥ Q_q(Y) Q_p(Y) + (Y − Q_q(Y))(Y − Q_p(Y)) − ∫₀^Y |P| − ∫₀^Y |P(Y) − P|.
  A pair with small cost and balanced mean is therefore one-sided: one class nearly all red on
  [0,Y], the other nearly all blue (the (1,0) orientation of the pairing family).
  Prepared with an AI Assistant.
-/
import Asym.LemmaS1
import Asym.Swap

open MeasureTheory Set Asym

noncomputable section

namespace AxayPair

variable {q p : ℝ → ℝ}

/-- cross count of the pair `(q, p)` -/
def RRx (q p : ℝ → ℝ) (ω : ℝ) : ℝ := ∫ ξ in (0:ℝ)..ω, q ξ * p (ω - ξ)
def BBx (q p : ℝ → ℝ) (ω : ℝ) : ℝ := RRx (fun x => 1 - q x) (fun x => 1 - p x) ω
/-- the stability functional of the pair -/
def Ex (X : ℝ) (q p : ℝ → ℝ) : ℝ := ∫ ω in (0:ℝ)..X, min (RRx q p ω) (BBx q p ω)
/-- red minus blue mass of the pair on `[0,t]` -/
def Px (q p : ℝ → ℝ) (t : ℝ) : ℝ := Q q t + Q p t - t

lemma meas_convx (hq : Col q) (hp : Col p) (ω : ℝ) : Measurable (fun ξ => q ξ * p (ω - ξ)) :=
  hq.meas.mul (hp.meas.comp (measurable_const.sub measurable_id))

lemma ii_convx (hq : Col q) (hp : Col p) (ω u v : ℝ) :
    IntervalIntegrable (fun ξ => q ξ * p (ω - ξ)) volume u v :=
  ii_of_bound (meas_convx hq hp ω) (fun _ => abs_mul_le_one (hq.abs_le _) (hp.abs_le _)) u v

lemma RRx_nonneg (hq : Col q) (hp : Col p) {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ RRx q p ω :=
  intervalIntegral.integral_nonneg hω (fun _ _ => mul_nonneg (hq.nonneg _) (hp.nonneg _))

lemma RRx_le (hq : Col q) (hp : Col p) {ω : ℝ} (hω : 0 ≤ ω) : RRx q p ω ≤ ω := by
  have h : RRx q p ω ≤ ∫ ξ in (0:ℝ)..ω, (1:ℝ) :=
    intervalIntegral.integral_mono_on hω (ii_convx hq hp ω 0 ω) intervalIntegrable_const
      (fun _ _ => mul_le_one_of (hq.le_one _) (hp.nonneg _) (hp.le_one _))
  simpa using h

lemma BBx_nonneg (hq : Col q) (hp : Col p) {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ BBx q p ω :=
  RRx_nonneg hq.compl hp.compl hω

lemma measurable_RRx (hq : Col q) (hp : Col p) : Measurable (RRx q p) := by
  unfold RRx
  exact measurable_pint (F := fun ξ ω => q ξ * p (ω - ξ))
    ((hq.meas.comp measurable_snd).mul (hp.meas.comp (measurable_fst.sub measurable_snd)))

lemma measurable_BBx (hq : Col q) (hp : Col p) : Measurable (BBx q p) := by
  unfold BBx
  exact measurable_RRx hq.compl hp.compl

/-- **two-colour cancellation for the pair**: `RRx − BBx = Q_q + Q_p − ω` -/
theorem RRx_sub_BBx (hq : Col q) (hp : Col p) (ω : ℝ) :
    RRx q p ω - BBx q p ω = Px q p ω := by
  unfold BBx RRx Px Q
  have h1 := ii_convx hq hp ω 0 ω
  have h2 := ii_convx hq.compl hp.compl ω 0 ω
  rw [← intervalIntegral.integral_sub h1 h2]
  have e : ∀ ξ, q ξ * p (ω - ξ) - (1 - q ξ) * (1 - p (ω - ξ)) = (q ξ + p (ω - ξ)) - 1 := by
    intro ξ; ring
  simp_rw [e]
  have hr1 : IntervalIntegrable q volume 0 ω := ii_col hq 0 ω
  have hr2 : IntervalIntegrable (fun ξ => p (ω - ξ)) volume 0 ω := ii_rev hp ω 0 ω
  rw [intervalIntegral.integral_sub (hr1.add hr2) intervalIntegrable_const,
    intervalIntegral.integral_add hr1 hr2, intervalIntegral.integral_comp_sub_left
      (fun x => p x)]
  simp only [sub_self, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]

lemma continuous_Px (hq : Col q) (hp : Col p) : Continuous (Px q p) := by
  unfold Px
  exact ((continuous_Q hq).add (continuous_Q hp)).sub continuous_id

/-! ## The half-square cross kernel -/

def Hx (q p : ℝ → ℝ) (Y ω ξ : ℝ) : ℝ := if ω - Y < ξ ∧ ξ ≤ ω then q ξ * p (ω - ξ) else 0

lemma Hx_meas (hq : Col q) (hp : Col p) (Y : ℝ) :
    Measurable (fun z : ℝ × ℝ => Hx q p Y z.1 z.2) := by
  unfold Hx
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  · exact (hq.meas.comp measurable_snd).mul (hp.meas.comp (measurable_fst.sub measurable_snd))

lemma Hx_abs (hq : Col q) (hp : Col p) (Y ω ξ : ℝ) : |Hx q p Y ω ξ| ≤ 1 := by
  unfold Hx; split_ifs
  · exact abs_mul_le_one (hq.abs_le ξ) (hp.abs_le (ω - ξ))
  · simp

lemma ii_Hx_ξ (hq : Col q) (hp : Col p) (Y ω u v : ℝ) :
    IntervalIntegrable (fun ξ => Hx q p Y ω ξ) volume u v :=
  ii_of_bound ((Hx_meas hq hp Y).comp (measurable_const.prodMk measurable_id))
    (fun ξ => Hx_abs hq hp Y ω ξ) u v

lemma ii_Hx_ω (hq : Col q) (hp : Col p) (Y ξ u v : ℝ) :
    IntervalIntegrable (fun ω => Hx q p Y ω ξ) volume u v :=
  ii_of_bound ((Hx_meas hq hp Y).comp (measurable_id.prodMk measurable_const))
    (fun ω => Hx_abs hq hp Y ω ξ) u v

lemma abs_int_Hx_le (hq : Col q) (hp : Col p) (Y ω : ℝ) (hY : 0 ≤ Y) :
    |∫ ξ in (0:ℝ)..Y, Hx q p Y ω ξ| ≤ Y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Y) (C := 1)
    (f := fun ξ => Hx q p Y ω ξ) (fun ξ _ => by simpa [Real.norm_eq_abs] using Hx_abs hq hp Y ω ξ)
  simpa [Real.norm_eq_abs, abs_of_nonneg hY] using h

lemma Hx_int_lo (hq : Col q) (hp : Col p) {Y ω : ℝ} (hω0 : 0 ≤ ω) (hωY : ω ≤ Y) :
    ∫ ξ in (0:ℝ)..Y, Hx q p Y ω ξ = RRx q p ω := by
  have hi := ii_Hx_ξ hq hp Y ω
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ω) (hi ω Y)]
  have h2 : ∫ ξ in ω..Y, Hx q p Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hωY] at hξ
    simp only [Hx]; rw [if_neg (fun h => by linarith [h.2, hξ.1])]
  rw [h2, add_zero]
  unfold RRx
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hω0] at hξ
  simp only [Hx]; rw [if_pos ⟨by linarith [hξ.1], hξ.2⟩]

lemma Hx_int_hi (hq : Col q) (hp : Col p) {Y ω : ℝ} (hYω : Y ≤ ω) (hω2 : ω ≤ 2 * Y) :
    ∫ ξ in (0:ℝ)..Y, Hx q p Y ω ξ = ∫ ξ in (ω - Y)..Y, q ξ * p (ω - ξ) := by
  have hi := ii_Hx_ξ hq hp Y ω
  have hY0 : 0 ≤ ω - Y := by linarith
  have hY1 : ω - Y ≤ Y := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (ω - Y)) (hi (ω - Y) Y)]
  have h1 : ∫ ξ in (0:ℝ)..(ω - Y), Hx q p Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hY0] at hξ
    simp only [Hx]; rw [if_neg (fun h => by linarith [h.1, hξ.2])]
  rw [h1, zero_add]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hY1] at hξ
  simp only [Hx]; rw [if_pos ⟨hξ.1, by linarith [hξ.2]⟩]

lemma Hx_int_ω (hq : Col q) (hp : Col p) {Y ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξY : ξ ≤ Y) :
    ∫ ω in (0:ℝ)..(2 * Y), Hx q p Y ω ξ = q ξ * Q p Y := by
  have hi := ii_Hx_ω hq hp Y ξ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ξ) (hi ξ (2 * Y)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ξ (ξ + Y)) (hi (ξ + Y) (2 * Y))]
  have h1 : ∫ ω in (0:ℝ)..ξ, Hx q p Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    filter_upwards [(Set.countable_singleton ξ).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le hξ0] at hmem
    have hne : ω ≠ ξ := by simpa using hω
    have hlt : ω < ξ := lt_of_le_of_ne hmem.2 hne
    simp only [Hx]; rw [if_neg (fun h => by linarith [h.2])]
  have h3 : ∫ ω in (ξ + Y)..(2 * Y), Hx q p Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro ω hω
    rw [Set.uIcc_of_le (by linarith)] at hω
    simp only [Hx]; rw [if_neg (fun h => by linarith [h.1, hω.1])]
  have h2 : ∫ ω in ξ..(ξ + Y), Hx q p Y ω ξ = ∫ ω in ξ..(ξ + Y), q ξ * p (ω - ξ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (ξ + Y)).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hne : ω ≠ ξ + Y := by simpa using hω
    have hlt : ω < ξ + Y := lt_of_le_of_ne hmem.2 hne
    simp only [Hx]; rw [if_pos ⟨by linarith, hmem.1.le⟩]
  rw [h1, h2, h3, zero_add, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => p x) ξ, sub_self, add_sub_cancel_left]
  rfl

lemma Hx_swap (hq : Col q) (hp : Col p) (Y A B : ℝ) :
    ∫ ω in (0:ℝ)..A, ∫ ξ in (0:ℝ)..B, Hx q p Y ω ξ
      = ∫ ξ in (0:ℝ)..B, ∫ ω in (0:ℝ)..A, Hx q p Y ω ξ := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact (Hx_meas hq hp Y).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z => by
      simpa [Real.norm_eq_abs, Function.uncurry] using Hx_abs hq hp Y z.1 z.2)

/-- **the cross square** `[0,Y]²`: `∫₀^{2Y} (restricted cross count) = Q_q(Y) Q_p(Y)` -/
lemma Hx_square (hq : Col q) (hp : Col p) {Y : ℝ} (hY : 0 ≤ Y) :
    ∫ ω in (0:ℝ)..(2 * Y), ∫ ξ in (0:ℝ)..Y, Hx q p Y ω ξ = Q q Y * Q p Y := by
  rw [Hx_swap hq hp Y (2 * Y) Y]
  have e : ∫ ξ in (0:ℝ)..Y, ∫ ω in (0:ℝ)..(2 * Y), Hx q p Y ω ξ
      = ∫ ξ in (0:ℝ)..Y, q ξ * Q p Y := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [Set.uIcc_of_le hY] at hξ
    exact Hx_int_ω hq hp hξ.1 hξ.2
  rw [e, intervalIntegral.integral_mul_const]
  rfl

lemma RRhx_le (hq : Col q) (hp : Col p) {Y ω : ℝ} (hYω : Y ≤ ω) (hω2 : ω ≤ 2 * Y) :
    ∫ ξ in (ω - Y)..Y, q ξ * p (ω - ξ) ≤ RRx q p ω := by
  unfold RRx
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
  · exact Filter.Eventually.of_forall (fun ξ => mul_nonneg (hq.nonneg _) (hp.nonneg _))
  · exact ii_convx hq hp ω 0 ω

lemma RRhx_sub_BBhx (hq : Col q) (hp : Col p) (Y ω : ℝ) :
    (∫ ξ in (ω - Y)..Y, q ξ * p (ω - ξ)) - (∫ ξ in (ω - Y)..Y, (1 - q ξ) * (1 - p (ω - ξ)))
      = Px q p Y - Px q p (ω - Y) := by
  have h1 := ii_convx hq hp ω (ω - Y) Y
  have h2 := ii_convx hq.compl hp.compl ω (ω - Y) Y
  rw [← intervalIntegral.integral_sub h1 h2]
  have e : ∀ ξ, q ξ * p (ω - ξ) - (1 - q ξ) * (1 - p (ω - ξ)) = (q ξ + p (ω - ξ)) - 1 := by
    intro ξ; ring
  simp_rw [e]
  have hr1 : IntervalIntegrable q volume (ω - Y) Y := ii_col hq _ _
  have hr2 : IntervalIntegrable (fun ξ => p (ω - ξ)) volume (ω - Y) Y := ii_rev hp ω _ _
  have hrev : ∫ ξ in (ω - Y)..Y, p (ω - ξ) = Q p Y - Q p (ω - Y) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => p x), sub_sub_cancel, Q_sub hp]
  have hdir : ∫ ξ in (ω - Y)..Y, q ξ = Q q Y - Q q (ω - Y) := (Q_sub hq _ _).symm
  rw [intervalIntegral.integral_sub (hr1.add hr2) intervalIntegrable_const,
    intervalIntegral.integral_add hr1 hr2, hrev, hdir]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  unfold Px
  ring

/-! ## The half-square bound for a pair -/

/-- **half-square bound for a pair**:
    `E_{2Y}(q,p) ≥ Q_q(Y) Q_p(Y) − ∫₀^Y P₊ − ∫₀^Y (P(Y) − P)₊` -/
theorem Ex_ge_half (hq : Col q) (hp : Col p) {Y : ℝ} (hY : 0 ≤ Y) :
    Q q Y * Q p Y - (∫ t in (0:ℝ)..Y, max (Px q p t) 0)
      - (∫ t in (0:ℝ)..Y, max (Px q p Y - Px q p t) 0) ≤ Ex (2 * Y) q p := by
  set K : ℝ → ℝ := fun ω => ∫ ξ in (0:ℝ)..Y, Hx q p Y ω ξ with hK
  have hKm : Measurable K :=
    measurable_int_const (F := fun ω ξ => Hx q p Y ω ξ) (Hx_meas hq hp Y) 0 Y
  have hKi : ∀ u v, IntervalIntegrable K volume u v :=
    fun u v => ii_of_bound hKm (fun ω => abs_int_Hx_le hq hp Y ω hY) u v
  have hsq : ∫ ω in (0:ℝ)..(2 * Y), K ω = Q q Y * Q p Y := Hx_square hq hp hY
  have hPc := continuous_Px hq hp
  have hA_c : Continuous (fun t => max (Px q p t) 0) := hPc.max continuous_const
  have hB_c : Continuous (fun ω => max (Px q p Y - Px q p (ω - Y)) 0) :=
    (continuous_const.sub (hPc.comp (continuous_sub_right Y))).max continuous_const
  have hmin_m : Measurable (fun ω => min (RRx q p ω) (BBx q p ω)) :=
    (measurable_RRx hq hp).min (measurable_BBx hq hp)
  have hmin_i : ∀ u v, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun ω => min (RRx q p ω) (BBx q p ω)) volume u v := by
    intro u v hu huv
    refine ii_of_bound_on hmin_m huv (C := v) (fun ω hω => ?_)
    have h0' : 0 ≤ min (RRx q p ω) (BBx q p ω) :=
      le_min (RRx_nonneg hq hp (hu.trans hω.1)) (BBx_nonneg hq hp (hu.trans hω.1))
    have h1' : min (RRx q p ω) (BBx q p ω) ≤ ω :=
      (min_le_left _ _).trans (RRx_le hq hp (hu.trans hω.1))
    rw [abs_of_nonneg h0']; linarith [hω.2]
  have hY2 : Y ≤ 2 * Y := by linarith
  have hE : Ex (2 * Y) q p = (∫ ω in (0:ℝ)..Y, min (RRx q p ω) (BBx q p ω))
      + ∫ ω in Y..(2 * Y), min (RRx q p ω) (BBx q p ω) := by
    unfold Ex
    rw [intervalIntegral.integral_add_adjacent_intervals (hmin_i 0 Y le_rfl hY)
      (hmin_i Y (2 * Y) hY hY2)]
  have hlow : ∫ ω in (0:ℝ)..Y, min (RRx q p ω) (BBx q p ω)
      = ∫ ω in (0:ℝ)..Y, (K ω - max (Px q p ω) 0) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le hY] at hω
    simp only [hK]
    rw [Hx_int_lo hq hp hω.1 hω.2]
    have := RRx_sub_BBx hq hp ω
    rcases le_total (RRx q p ω) (BBx q p ω) with h | h
    · rw [min_eq_left h, max_eq_right (show Px q p ω ≤ 0 by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (show 0 ≤ Px q p ω by linarith)]; linarith
  have hupp : ∫ ω in Y..(2 * Y), (K ω - max (Px q p Y - Px q p (ω - Y)) 0)
      ≤ ∫ ω in Y..(2 * Y), min (RRx q p ω) (BBx q p ω) := by
    refine intervalIntegral.integral_mono_on hY2 ((hKi _ _).sub (hB_c.intervalIntegrable _ _))
      (hmin_i Y (2 * Y) hY hY2) (fun ω hω => ?_)
    simp only [hK]
    rw [Hx_int_hi hq hp hω.1 hω.2]
    have hx := RRhx_le hq hp hω.1 hω.2
    have hy : ∫ ξ in (ω - Y)..Y, (1 - q ξ) * (1 - p (ω - ξ)) ≤ BBx q p ω :=
      RRhx_le hq.compl hp.compl hω.1 hω.2
    have hxy := RRhx_sub_BBhx hq hp Y ω
    have hm1 := le_max_right (Px q p Y - Px q p (ω - Y)) 0
    have hm2 := le_max_left (Px q p Y - Px q p (ω - Y)) 0
    exact le_min (by linarith) (by linarith)
  have hshift : ∫ ω in Y..(2 * Y), max (Px q p Y - Px q p (ω - Y)) 0
      = ∫ t in (0:ℝ)..Y, max (Px q p Y - Px q p t) 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => max (Px q p Y - Px q p t) 0) Y, sub_self,
      show (2:ℝ) * Y - Y = Y by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hKi 0 Y) (hKi Y (2 * Y))
  rw [intervalIntegral.integral_sub (hKi _ _) (hA_c.intervalIntegrable _ _)] at hlow
  rw [intervalIntegral.integral_sub (hKi _ _) (hB_c.intervalIntegrable _ _), hshift] at hupp
  rw [hE]
  linarith


/-! ## Colour swap and orientation -/

lemma BBx_compl (q p : ℝ → ℝ) (ω : ℝ) :
    BBx (fun x => 1 - q x) (fun x => 1 - p x) ω = RRx q p ω := by
  unfold BBx RRx
  apply intervalIntegral.integral_congr; intro ξ _; simp only; ring

lemma Ex_compl (q p : ℝ → ℝ) (X : ℝ) :
    Ex X (fun x => 1 - q x) (fun x => 1 - p x) = Ex X q p := by
  unfold Ex
  apply intervalIntegral.integral_congr; intro ω _
  simp only
  rw [BBx_compl, min_comm]
  rfl

lemma Px_compl (hq : Col q) (hp : Col p) (t : ℝ) :
    Px (fun x => 1 - q x) (fun x => 1 - p x) t = - Px q p t := by
  unfold Px; rw [Q_compl q hq, Q_compl p hp]; ring

/-- **orientation**: a cheap, balanced pair is one-sided on `[0,Y]`.
    If `|Q_q + Q_p − t| ≤ δ` on `[0,Y]`, then `Q_q(Y) · Q_p(Y) ≤ E_{2Y}(q,p) + 4Yδ`. -/
theorem Ex_orient (hq : Col q) (hp : Col p) {Y δ : ℝ} (hY : 0 ≤ Y)
    (hP : ∀ t ∈ Icc (0:ℝ) Y, |Px q p t| ≤ δ) :
    Q q Y * Q p Y ≤ Ex (2 * Y) q p + 4 * Y * δ := by
  have h1 := Ex_ge_half hq hp hY
  have h2 := Ex_ge_half hq.compl hp.compl hY
  rw [Ex_compl, Q_compl q hq, Q_compl p hp] at h2
  simp only [Px_compl hq hp] at h2
  have hPY := hP Y ⟨hY, le_rfl⟩
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hPY
  have hPc := continuous_Px hq hp
  have bnd : ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ Icc (0:ℝ) Y, f t ≤ δ) →
      ∫ t in (0:ℝ)..Y, max (f t) 0 ≤ Y * δ := by
    intro f hf hfb
    have h := intervalIntegral.integral_mono_on hY ((hf.max (continuous_const (y := (0:ℝ)))).intervalIntegrable 0 Y)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => δ) volume 0 Y) (fun t ht => max_le (hfb t ht) hδ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h; linarith
  have bnd2 : ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ Icc (0:ℝ) Y, f t ≤ 2 * δ) →
      ∫ t in (0:ℝ)..Y, max (f t) 0 ≤ Y * (2 * δ) := by
    intro f hf hfb
    have h := intervalIntegral.integral_mono_on hY ((hf.max (continuous_const (y := (0:ℝ)))).intervalIntegrable 0 Y)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => 2 * δ) volume 0 Y) (fun t ht => max_le (hfb t ht) (by linarith))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h; linarith
  have a1 := bnd (Px q p) hPc (fun t ht => (le_abs_self _).trans (hP t ht))
  have a2 := bnd (fun t => - Px q p t) hPc.neg (fun t ht => (neg_le_abs _).trans (hP t ht))
  have a3 := bnd2 (fun t => Px q p Y - Px q p t) (continuous_const.sub hPc) (fun t ht => by
    have := abs_le.1 (hP t ht); have := abs_le.1 hPY; linarith)
  have a4 := bnd2 (fun t => - Px q p Y - - Px q p t) (continuous_const.sub hPc.neg) (fun t ht => by
    have := abs_le.1 (hP t ht); have := abs_le.1 hPY; linarith)
  have hsum : Q q Y + Q p Y = Y + Px q p Y := by unfold Px; ring
  have hPY' := abs_le.1 hPY
  have hexp : (Y - Q q Y) * (Y - Q p Y) = Q q Y * Q p Y - Y * Px q p Y := by
    linear_combination (-Y) * hsum
  have hYP : Y * Px q p Y ≤ Y * δ := mul_le_mul_of_nonneg_left hPY'.2 hY
  rw [hexp] at h2
  linarith

end AxayPair
