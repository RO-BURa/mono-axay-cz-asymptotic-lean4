/-
  AxayCZ.SOHbLink — the high-blue share `HB` of the ledger from T₁ (`γ ≥ 1/2`).

  `highBlue S q⁺ ω = Σ_S |[¾, ω] ∩ blue of q⁺|` (`0` for `ω ≤ ¾`) is the J₊ non-multiple blue
  that `T1_bad_hb` keeps as `Y_hb`. It is `≥ 0`, it equals `Σ topBlue q⁺` at `ω = 1`, and it
  grows at rate at most `k` (`|S| ≤ k`, densities `≤ 1`). So `hb_gain_lip` with `m = 1`
  (allowed when `1 ≤ 2γ`) gives
    `(Σ topBlue q⁺)²/(96k²) ≤ ∫_γ^1 min(2(1 − w)·highBlue(ω), (2γ − ω)/12)`,
  which is the input `HB ≥ Z²/(96k²)` of `ledger_odd_tb`, `ledger_even_tb`
  (`Z = (1 − 1/a)Σ topBlue q⁺ ≤ Σ topBlue q⁺`).
-/
import AxayCZ.SOLedgerTB
import AxayCZ.SOHbGain

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

/-- the `J₊` non-multiple blue on `[¾, ω]` -/
def highBlue {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (ω : ℝ) : ℝ :=
  ∑ j ∈ S, ((max ω (3 / 4) - 3 / 4) - (Q (qp j) (max ω (3 / 4)) - Q (qp j) (3 / 4)))

lemma highBlue_nonneg {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j))
    (ω : ℝ) : 0 ≤ highBlue S qp ω := by
  unfold highBlue
  apply Finset.sum_nonneg
  intro j _
  have := Q_lip (hqp j) (le_max_right ω (3 / 4))
  linarith

lemma highBlue_one {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) :
    highBlue S qp 1 = ∑ j ∈ S, AxaySO.topBlue (qp j) := by
  unfold highBlue AxaySO.topBlue
  rw [max_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1)]
  apply Finset.sum_congr rfl; intro j _; ring

lemma highBlue_lip {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j))
    {k : ℝ} (hcard : (S.card : ℝ) ≤ k) {ω : ℝ} (hω : ω ≤ 1) :
    highBlue S qp 1 - k * (1 - ω) ≤ highBlue S qp ω := by
  have h : highBlue S qp 1 - highBlue S qp ω ≤ ∑ j ∈ S, (1 - ω) := by
    unfold highBlue
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [max_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    have hω' : max ω (3 / 4) ≤ 1 := max_le hω (by norm_num)
    have := Q_mono (hqp j) hω'
    have := le_max_left ω (3 / 4)
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have h1 : 0 ≤ 1 - ω := by linarith
  nlinarith

lemma continuous_highBlue {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j)) :
    Continuous (highBlue S qp) := by
  unfold highBlue
  refine continuous_finsetSum _ (fun j _ => ?_)
  have hm : Continuous (fun ω : ℝ => max ω (3 / 4)) := continuous_id.max continuous_const
  exact ((hm.sub continuous_const).sub (((continuous_Q (hqp j)).comp hm).sub continuous_const))

/-- **the high-blue share** -/
theorem HB_link {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j))
    {k γ w : ℝ} (hk : 1 ≤ k) (hcard : (S.card : ℝ) ≤ k) (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 7 / 8)
    (hw : w ≤ 1 / 2) :
    (∑ j ∈ S, AxaySO.topBlue (qp j)) ^ 2 / (96 * k ^ 2)
      ≤ ∫ ω in γ..1, min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12) := by
  have hk0 : 0 < k := by linarith
  have hZm0 : 0 ≤ ∑ j ∈ S, AxaySO.topBlue (qp j) :=
    Finset.sum_nonneg (fun j _ => AxaySO.topBlue_nonneg (hqp j))
  have hZmk : ∑ j ∈ S, AxaySO.topBlue (qp j) ≤ k / 4 := by
    have h : ∀ j ∈ S, AxaySO.topBlue (qp j) ≤ 1 / 4 := by
      intro j _; unfold AxaySO.topBlue
      have := Q_mono (hqp j) (show (3 / 4 : ℝ) ≤ 1 by norm_num); linarith
    have := Finset.sum_le_sum h
    rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
  have hL : γ ≤ 1 - (∑ j ∈ S, AxaySO.topBlue (qp j)) / (2 * k) := by
    have : (∑ j ∈ S, AxaySO.topBlue (qp j)) / (2 * k) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hc : Continuous (fun ω => min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12)) :=
    (continuous_const.mul (continuous_highBlue S qp hqp)).min
      ((continuous_const.sub continuous_id).div_const 12)
  have h := AxaySO.hb_gain_lip (γ := γ) (m := 1) (w := w) (k := k)
    (Zm := ∑ j ∈ S, AxaySO.topBlue (qp j)) (Z := highBlue S qp) (by linarith) hw hZm0 hL
    (by linarith) (fun ω _ => highBlue_nonneg S qp hqp ω)
    (fun ω hω => by
      have := highBlue_lip S qp hqp hcard hω.2
      rw [highBlue_one] at this; exact this)
    (hc.intervalIntegrable _ _)
  exact h

/-- the ledger's `Z = (1 − 1/a)Σ topBlue q⁺` is covered by the same share -/
theorem HB_link_ledger {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j))
    {a k γ w : ℝ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hcard : (S.card : ℝ) ≤ k) (hγ : 1 / 2 ≤ γ)
    (hγ1 : γ ≤ 7 / 8) (hw : w ≤ 1 / 2) :
    ((1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j)) ^ 2 / (96 * k ^ 2)
      ≤ ∫ ω in γ..1, min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12) := by
  have h := HB_link S qp hqp hk hcard hγ hγ1 hw
  have hZm0 : 0 ≤ ∑ j ∈ S, AxaySO.topBlue (qp j) :=
    Finset.sum_nonneg (fun j _ => AxaySO.topBlue_nonneg (hqp j))
  have ha0 : (0:ℝ) < a := by linarith
  have h1 : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
    linarith
  have h1a : 0 ≤ 1 / a := by positivity
  have h2 : 1 - 1 / a ≤ 1 := by linarith
  have hsq : ((1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j)) ^ 2
      ≤ (∑ j ∈ S, AxaySO.topBlue (qp j)) ^ 2 := by
    have : (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j) ≤ ∑ j ∈ S, AxaySO.topBlue (qp j) := by
      nlinarith
    exact pow_le_pow_left₀ (mul_nonneg h1 hZm0) this 2
  have hk2 : 0 < 96 * k ^ 2 := by positivity
  have := div_le_div_of_nonneg_right hsq hk2.le
  linarith

end AxayCO
