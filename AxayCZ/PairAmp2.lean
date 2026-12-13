/-
  AxayCZ.PairAmp2 — **a window of blue at the start of one class clears the other class's blue.**
  If class `k` carries blue mass `β` on `[0, σ]`, then every blue mass of class `j` on `[u, v − σ]`
  meets it in the middle sums `[u, v]`, and the pair pays `4 β · blue_j[u, v − σ]` in `c · LP`
  (Fubini on the window). With `Λ² · c · LP ≤ Π` this gives `blue_j ≤ Π / (4 Λ² β)`.
-/
import AxayCZ.PairAmp

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {Λ c : ℝ} {μj μk ν rc rj rk f g : ℝ → ℝ}

/-- the window product `W(ω) = ∫₀^σ f(η) g(ω − η)` -/
def Wn (f g : ℝ → ℝ) (σ ω : ℝ) : ℝ := ∫ η in (0:ℝ)..σ, f η * g (ω - η)

lemma Wn_meas (hf : Col f) (hg : Col g) {σ : ℝ} (hσ : 0 ≤ σ) : Measurable (Wn f g σ) := by
  have hF : Measurable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)) :=
    (hf.meas.comp measurable_snd).mul (hg.meas.comp (measurable_fst.sub measurable_snd))
  have h1 := measurable_setIntegral_Ioc (F := fun η ω => f η * g (ω - η)) hF (fun _ => 0)
    (fun _ => σ) measurable_const measurable_const
  have e : Wn f g σ = fun ω => ∫ η in Ioc 0 σ, f η * g (ω - η) := by
    funext ω; unfold Wn; rw [intervalIntegral.integral_of_le hσ]
  rw [e]; exact h1

lemma Wn_bounds (hf : Col f) (hg : Col g) {σ ω : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ Wn f g σ ω ∧ Wn f g σ ω ≤ σ := by
  have ii : IntervalIntegrable (fun η => f η * g (ω - η)) volume 0 σ :=
    ii_of_bound_on ((hf.meas).mul (hg.meas.comp (measurable_const.sub measurable_id))) hσ
      (C := 1) (fun η _ => by
        show |f η * g (ω - η)| ≤ 1
        rw [abs_mul, abs_of_nonneg (hf.nonneg _), abs_of_nonneg (hg.nonneg _)]
        nlinarith [hf.nonneg η, hf.le_one η, hg.nonneg (ω - η), hg.le_one (ω - η)])
  constructor
  · exact intervalIntegral.integral_nonneg hσ (fun η _ =>
      mul_nonneg (hf.nonneg _) (hg.nonneg _))
  · have h := intervalIntegral.integral_mono_on hσ ii intervalIntegrable_const
      (fun η _ => show f η * g (ω - η) ≤ (1:ℝ) by
        nlinarith [hf.nonneg η, hf.le_one η, hg.nonneg (ω - η), hg.le_one (ω - η)])
    simp at h; unfold Wn; linarith

/-- `RRx f g ω ≥ W(ω)` once `σ ≤ ω` (the window is part of the convolution) -/
lemma RRx_ge_Wn (hf : Col f) (hg : Col g) {σ ω : ℝ} (_hσ : 0 ≤ σ) (hσω : σ ≤ ω) :
    Wn f g σ ω ≤ RRx g f ω := by
  rw [RRx_comm]
  unfold RRx Wn
  have ii : ∀ u v, IntervalIntegrable (fun η => f η * g (ω - η)) volume u v := fun u v =>
    (ii_of_bound ((hf.meas).mul (hg.meas.comp (measurable_const.sub measurable_id)))
      (C := 1) (fun η => by
        show |f η * g (ω - η)| ≤ 1
        rw [abs_mul, abs_of_nonneg (hf.nonneg _), abs_of_nonneg (hg.nonneg _)]
        nlinarith [hf.nonneg η, hf.le_one η, hg.nonneg (ω - η), hg.le_one (ω - η)]) u v)
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 σ) (ii σ ω)]
  have : 0 ≤ ∫ η in σ..ω, f η * g (ω - η) :=
    intervalIntegral.integral_nonneg hσω (fun η _ => mul_nonneg (hf.nonneg _) (hg.nonneg _))
  linarith

/-- **window Fubini**: `∫_u^v W ≥ Q f σ · (Q g (v − σ) − Q g u)` -/
lemma int_Wn_ge (hf : Col f) (hg : Col g) {σ u v : ℝ} (hσ : 0 ≤ σ) (huv : u + σ ≤ v) :
    Q f σ * (Q g (v - σ) - Q g u) ≤ ∫ ω in u..v, Wn f g σ ω := by
  have hsw : ∫ ω in u..v, Wn f g σ ω = ∫ η in (0:ℝ)..σ, ∫ ω in u..v, f η * g (ω - η) := by
    unfold Wn
    apply intervalIntegral_intervalIntegral_swap
    refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      refine ENNReal.mul_ne_top ?_ ?_ <;>
        · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · exact ((hf.meas.comp measurable_snd).mul
        (hg.meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun p => by
        simp only [Function.uncurry, Real.norm_eq_abs]
        rw [abs_mul, abs_of_nonneg (hf.nonneg _), abs_of_nonneg (hg.nonneg _)]
        nlinarith [hf.nonneg p.2, hf.le_one p.2, hg.nonneg (p.1 - p.2), hg.le_one (p.1 - p.2)])
  rw [hsw]
  have inner : ∀ η ∈ Icc (0:ℝ) σ,
      f η * (Q g (v - σ) - Q g u) ≤ ∫ ω in u..v, f η * g (ω - η) := by
    intro η hη
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
    apply mul_le_mul_of_nonneg_left _ (hf.nonneg η)
    have m1 := Q_mono hg (show v - σ ≤ v - η by linarith [hη.2])
    have m2 := Q_mono hg (show u - η ≤ u by linarith [hη.1])
    have e1 := Q_sub hg (u - η) (v - η)
    unfold Q at m1 m2 e1 ⊢
    linarith
  have hfi : IntervalIntegrable f volume 0 σ := ii_col hf 0 σ
  have k := intervalIntegral.integral_mono_on hσ (hfi.mul_const (Q g (v - σ) - Q g u)) ?_ inner
  · rw [intervalIntegral.integral_mul_const] at k
    unfold Q at k ⊢; linarith
  · apply ii_of_bound_on _ hσ (C := v - u) (fun η hη => ?_)
    · have hF : Measurable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) :=
        (hf.meas.comp measurable_fst).mul (hg.meas.comp (measurable_snd.sub measurable_fst))
      have h1 := measurable_setIntegral_Ioc (F := fun ω η => f η * g (ω - η)) hF (fun _ => u)
        (fun _ => v) measurable_const measurable_const
      have e : (fun η => ∫ ω in u..v, f η * g (ω - η))
          = fun η => ∫ ω in Ioc u v, f η * g (ω - η) := by
        funext η; rw [intervalIntegral.integral_of_le (by linarith)]
      rw [e]; exact h1
    · have b0 : 0 ≤ ∫ ω in u..v, f η * g (ω - η) := intervalIntegral.integral_nonneg
        (by linarith) (fun ω _ => mul_nonneg (hf.nonneg _) (hg.nonneg _))
      have b1 : ∫ ω in u..v, f η * g (ω - η) ≤ ∫ ω in u..v, (1:ℝ) :=
        intervalIntegral.integral_mono_on (by linarith)
          (ii_of_bound_on ((hf.meas.comp measurable_const).mul
            (hg.meas.comp (measurable_id.sub measurable_const))) (by linarith) (C := 1)
            (fun ω _ => by
              show |f η * g (ω - η)| ≤ 1
              rw [abs_mul, abs_of_nonneg (hf.nonneg _), abs_of_nonneg (hg.nonneg _)]
              nlinarith [hf.nonneg η, hf.le_one η, hg.nonneg (ω - η), hg.le_one (ω - η)]))
          intervalIntegrable_const
          (fun ω _ => by nlinarith [hf.nonneg η, hf.le_one η, hg.nonneg (ω - η), hg.le_one (ω - η)])
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at b1
      show |∫ ω in u..v, f η * g (ω - η)| ≤ v - u
      rw [abs_of_nonneg b0]; linarith

/-- **blue clearing**: class `k` blue `β = Q (1 − rk) σ` on `[0, σ]` makes every blue of class `j`
on `[u, v − σ]` cost `4 β · blue_j` in `c · LP` -/
theorem pair_blue_clear (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hc : Col rc)
    (hj : Col rj) (hk : Col rk) {B e σ u v : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e) (hσ : 0 ≤ σ) (hσu : σ ≤ u)
    (huv : u + σ ≤ v) (hv : v ≤ 2 * B) (hΛ : 2 * B ≤ Λ)
    (hm : ∀ ω ∈ Icc u v, 2 * σ ≤ min ω (2 * B - ω) - 2 * e) :
    4 * (Q (fun x => 1 - rk x) σ
      * (Q (fun x => 1 - rj x) (v - σ) - Q (fun x => 1 - rj x) u))
      ≤ c * LP Λ c μj μk ν rc rj rk := by
  have hu0 : 0 ≤ u := hσ.trans hσu
  have hA := pair_amp (Λ := Λ) (ν := ν) (μj := μj) (μk := μk) hc2 hμj hμk hν hc hj hk
    (t := u) (s := v) (S := 2 * B) (L := 0) hB he hS2 hu0 (by linarith) hv le_rfl le_rfl
    (by linarith) (by linarith)
  simp only [add_zero, intervalIntegral.integral_same, mul_zero] at hA
  have hbj := hj.compl; have hbk := hk.compl
  have mB : Measurable (fun ω => 2 * BBx rj rk ω) := (measurable_RRx hbj hbk).const_mul 2
  have iM : IntervalIntegrable (fun ω => min (RR rc ω) (2 * BBx rj rk ω)) volume u v := by
    refine ii_of_bound_on (Measurable.min (measurable_RR hc) mB) (by linarith) (C := v)
      (fun ω hω => ?_)
    have ω0 : 0 ≤ ω := hu0.trans hω.1
    have r0 := RR_nonneg hc ω0; have r1 := RR_le hc ω0
    have b0 : 0 ≤ BBx rj rk ω := RRx_nonneg hbj hbk ω0
    rw [abs_le]; constructor
    · exact le_min (by linarith [hω.1, hω.2]) (by linarith [hω.1, hω.2])
    · exact le_trans (min_le_left _ _) (by linarith [hω.2])
  have iW : IntervalIntegrable (fun ω => 2 * Wn (fun x => 1 - rk x) (fun x => 1 - rj x) σ ω)
      volume u v :=
    (ii_of_bound_on (Wn_meas hbk hbj hσ) (by linarith) (C := σ) (fun ω _ => by
      have h := Wn_bounds hbk hbj (ω := ω) hσ
      rw [abs_of_nonneg h.1]; exact h.2)).const_mul 2
  have hpt : ∀ ω ∈ Icc u v, 2 * Wn (fun x => 1 - rk x) (fun x => 1 - rj x) σ ω
      ≤ min (RR rc ω) (2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := hu0.trans hω.1
    have hW := Wn_bounds hbk hbj (ω := ω) hσ
    have hR := RR_midP hc hS1 ω0 (show ω ≤ 2 * B by linarith [hω.2])
    have hx := RRx_ge_Wn hbk hbj hσ (show σ ≤ ω by linarith [hω.1])
    have hBB : BBx rj rk ω = RRx (fun x => 1 - rj x) (fun x => 1 - rk x) ω := rfl
    have := hm ω hω
    exact le_min (by linarith) (by rw [hBB]; linarith)
  have k1 := intervalIntegral.integral_mono_on (by linarith) iW iM hpt
  rw [intervalIntegral.integral_const_mul] at k1
  have k2 := int_Wn_ge hbk hbj (σ := σ) (u := u) (v := v) hσ huv
  linarith

end AxayCO
