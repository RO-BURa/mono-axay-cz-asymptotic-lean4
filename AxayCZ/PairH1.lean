/-
  AxayCZ.PairH1 — the red-mass condition (H1) of the case-A proof, reduced to the self classes.

  Classes i ∈ I with partner σ i (the class −i); RRt, BBt are the class sums of the cross
  convolutions RRx, BBx.  By `RRx_sub_BBx`, RRx − BBx = P_i := Q_i + Q_{σi} − ω, hence
  RRx ≥ max(P_i, 0) and BBx ≥ max(−P_i, 0).

  `H1_pointwise`: if the total is red-heavy at x0 (Σ P_i(x0) ≥ 0, i.e. (H1) fails at x0) while the
  self classes T (σ i = i) carry red mass at most M up to x0, then on the whole window [x0 − h, x0]
  both RRt and BBt are at least S/2, S = |T|(x0 − h − 2M), provided |I|·h ≤ S/2.
  `H1_integral`: the integral of min(RRt, BBt) over that window is at least h·S/2.

  So a failure of (H1) costs order (|T| x0)²/|I| in the free region; the pair classes need no
  separate red-mass bound.  Prepared with an AI Assistant.
-/
import AxayCZ.PairStab

open MeasureTheory Set Asym

noncomputable section

namespace AxayPair

variable {q p : ℝ → ℝ} {ι : Type*}

def RRt (I : Finset ι) (r : ι → ℝ → ℝ) (σ : ι → ι) (ω : ℝ) : ℝ :=
  ∑ i ∈ I, RRx (r i) (r (σ i)) ω

def BBt (I : Finset ι) (r : ι → ℝ → ℝ) (σ : ι → ι) (ω : ℝ) : ℝ :=
  ∑ i ∈ I, BBx (r i) (r (σ i)) ω

lemma max_Px_le_RRx (hq : Col q) (hp : Col p) {ω : ℝ} (hω : 0 ≤ ω) :
    max (Px q p ω) 0 ≤ RRx q p ω := by
  have h1 := RRx_sub_BBx hq hp ω
  have h2 := BBx_nonneg hq hp hω
  have h3 := RRx_nonneg hq hp hω
  exact max_le (by linarith) h3

lemma max_negPx_le_BBx (hq : Col q) (hp : Col p) {ω : ℝ} (hω : 0 ≤ ω) :
    max (-Px q p ω) 0 ≤ BBx q p ω := by
  have h1 := RRx_sub_BBx hq hp ω
  have h2 := BBx_nonneg hq hp hω
  have h3 := RRx_nonneg hq hp hω
  exact max_le (by linarith) h2

lemma Px_lip (hq : Col q) (hp : Col p) {ω x0 : ℝ} (h : ω ≤ x0) :
    Px q p x0 - (x0 - ω) ≤ Px q p ω := by
  unfold Px
  have := Q_lip hq h
  have := Q_lip hp h
  linarith

lemma max_Px_lip (hq : Col q) (hp : Col p) {ω x0 : ℝ} (h : ω ≤ x0) :
    max (Px q p x0) 0 - (x0 - ω) ≤ max (Px q p ω) 0 := by
  have h1 := Px_lip hq hp h
  have h2 : max (Px q p x0) 0 ≤ max (Px q p ω) 0 + (x0 - ω) := by
    apply max_le
    · linarith [le_max_left (Px q p ω) 0]
    · linarith [le_max_right (Px q p ω) 0]
  linarith

lemma self_negPx (hq : Col q) {ω x0 M : ℝ} (h : ω ≤ x0) (hM : Q q x0 ≤ M) :
    ω - 2 * M ≤ -Px q q ω := by
  unfold Px
  have := Q_mono hq h
  linarith

/-- the self classes alone give a lower bound for the blue-excess sum -/
lemma self_sum_le (I T : Finset ι) (hTI : T ⊆ I) (r : ι → ℝ → ℝ) (σ : ι → ι)
    (hr : ∀ i, Col (r i)) (hself : ∀ i ∈ T, σ i = i) {ω x0 M : ℝ} (h : ω ≤ x0)
    (hM : ∀ i ∈ T, Q (r i) x0 ≤ M) :
    (T.card : ℝ) * (ω - 2 * M) ≤ ∑ i ∈ I, max (-Px (r i) (r (σ i)) ω) 0 := by
  have h1 : ∑ i ∈ T, max (-Px (r i) (r (σ i)) ω) 0 ≤ ∑ i ∈ I, max (-Px (r i) (r (σ i)) ω) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTI (fun _ _ _ => le_max_right _ _)
  have h2 : ∑ _i ∈ T, (ω - 2 * M) ≤ ∑ i ∈ T, max (-Px (r i) (r (σ i)) ω) 0 := by
    apply Finset.sum_le_sum
    intro i hi
    rw [hself i hi]
    exact (self_negPx (hr i) h (hM i hi)).trans (le_max_left _ _)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

/-- **(H1) failure is expensive, pointwise.** -/
theorem H1_pointwise (I T : Finset ι) (hTI : T ⊆ I) (r : ι → ℝ → ℝ) (σ : ι → ι)
    (hr : ∀ i, Col (r i)) (hself : ∀ i ∈ T, σ i = i) {x0 h M : ℝ}
    (hM : ∀ i ∈ T, Q (r i) x0 ≤ M) (hred : 0 ≤ ∑ i ∈ I, Px (r i) (r (σ i)) x0)
    (hh : 0 ≤ h) (hx : h ≤ x0)
    (hS : (I.card : ℝ) * h ≤ (T.card : ℝ) * (x0 - h - 2 * M) / 2) :
    ∀ ω ∈ Icc (x0 - h) x0,
      (T.card : ℝ) * (x0 - h - 2 * M) / 2 ≤ min (RRt I r σ ω) (BBt I r σ ω) := by
  intro ω hω
  set S := (T.card : ℝ) * (x0 - h - 2 * M) with hSdef
  have hω0 : 0 ≤ ω := by linarith [hω.1]
  have hI0 : 0 ≤ (I.card : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
  have hS0 : 0 ≤ S := by linarith
  have hT0 : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  -- blue side
  have hBB : S ≤ BBt I r σ ω := by
    have h1 := self_sum_le I T hTI r σ hr hself hω.2 hM
    have h2 : ∑ i ∈ I, max (-Px (r i) (r (σ i)) ω) 0 ≤ BBt I r σ ω :=
      Finset.sum_le_sum (fun i _ => max_negPx_le_BBx (hr i) (hr (σ i)) hω0)
    have h3 : S ≤ (T.card : ℝ) * (ω - 2 * M) := by
      rw [hSdef]; exact mul_le_mul_of_nonneg_left (by linarith [hω.1]) hT0
    linarith
  -- red side
  have hRR : S - (I.card : ℝ) * h ≤ RRt I r σ ω := by
    have h1 : ∑ i ∈ I, max (Px (r i) (r (σ i)) ω) 0 ≤ RRt I r σ ω :=
      Finset.sum_le_sum (fun i _ => max_Px_le_RRx (hr i) (hr (σ i)) hω0)
    have h2 : ∑ i ∈ I, (max (Px (r i) (r (σ i)) x0) 0 - (x0 - ω))
        ≤ ∑ i ∈ I, max (Px (r i) (r (σ i)) ω) 0 :=
      Finset.sum_le_sum (fun i _ => max_Px_lip (hr i) (hr (σ i)) hω.2)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    have hsplit : ∑ i ∈ I, max (Px (r i) (r (σ i)) x0) 0
        = ∑ i ∈ I, max (-Px (r i) (r (σ i)) x0) 0 + ∑ i ∈ I, Px (r i) (r (σ i)) x0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases le_total 0 (Px (r i) (r (σ i)) x0) with hp | hp
      · rw [max_eq_left hp, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hp, max_eq_left (by linarith)]; ring
    have h3 := self_sum_le I T hTI r σ hr hself (le_refl x0) hM
    have h4 : S ≤ (T.card : ℝ) * (x0 - 2 * M) := by
      rw [hSdef]; exact mul_le_mul_of_nonneg_left (by linarith) hT0
    have h5 : (I.card : ℝ) * (x0 - ω) ≤ (I.card : ℝ) * h :=
      mul_le_mul_of_nonneg_left (by linarith [hω.1]) (Nat.cast_nonneg _)
    linarith
  exact le_min (by linarith) (by linarith)

/-- **(H1) failure is expensive, integrated over the window.** -/
theorem H1_integral (I T : Finset ι) (hTI : T ⊆ I) (r : ι → ℝ → ℝ) (σ : ι → ι)
    (hr : ∀ i, Col (r i)) (hself : ∀ i ∈ T, σ i = i) {x0 h M : ℝ}
    (hM : ∀ i ∈ T, Q (r i) x0 ≤ M) (hred : 0 ≤ ∑ i ∈ I, Px (r i) (r (σ i)) x0)
    (hh : 0 ≤ h) (hx : h ≤ x0)
    (hS : (I.card : ℝ) * h ≤ (T.card : ℝ) * (x0 - h - 2 * M) / 2) :
    h * ((T.card : ℝ) * (x0 - h - 2 * M) / 2)
      ≤ ∫ ω in (x0 - h)..x0, min (RRt I r σ ω) (BBt I r σ ω) := by
  have hpt := H1_pointwise I T hTI r σ hr hself hM hred hh hx hS
  have hmR : Measurable (RRt I r σ) := by
    unfold RRt
    exact Finset.measurable_sum I (fun i _ => measurable_RRx (hr i) (hr (σ i)))
  have hmB : Measurable (BBt I r σ) := by
    unfold BBt
    exact Finset.measurable_sum I (fun i _ => measurable_BBx (hr i) (hr (σ i)))
  have hI0 : 0 ≤ (I.card : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
  have hii : IntervalIntegrable (fun ω => min (RRt I r σ ω) (BBt I r σ ω)) volume (x0 - h) x0 := by
    apply ii_of_bound_on (hmR.min hmB) (C := (I.card : ℝ) * x0) (by linarith)
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have hlo := hpt ω hω
    have hup : RRt I r σ ω ≤ (I.card : ℝ) * x0 := by
      unfold RRt
      have : ∑ i ∈ I, RRx (r i) (r (σ i)) ω ≤ ∑ _i ∈ I, x0 :=
        Finset.sum_le_sum (fun i _ => (RRx_le (hr i) (hr (σ i)) hω0).trans hω.2)
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    rw [abs_le]
    constructor
    · have : 0 ≤ (I.card : ℝ) * x0 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    · exact (min_le_left _ _).trans hup
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ => (T.card : ℝ) * (x0 - h - 2 * M) / 2) volume (x0 - h) x0) hii hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hmono
  exact hmono

end AxayPair
