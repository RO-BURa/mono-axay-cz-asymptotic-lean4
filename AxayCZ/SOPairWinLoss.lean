/-
  AxayCZ.SOPairWinLoss — the T₁ loss of one pair, with the high blue multiples kept apart.

  `pair_net_kept` pays the T₁ loss `∫₀^m r₋(ξ) K(m − ξ)` (K the kept blue of `+`) by the T₂ share
  `∫₀¹ r₋ (Q₊(L − ξ) − Q₊(u − ξ))` and a rest `∫ r₋ min((ξ* − ξ)₊, K(1))`, `ξ* = u − Q₊(1)`.
  Here the kept blue is split as `kl + kh`: `kl` the blue below 3/4 and `kh` the blue multiples
  above 3/4. Only `kl` enters the `min` rest; the `kh` part is returned exactly, as the window
  loss
    `∫₀^m kh(x) · Q₋cut(m − x) dx`,   `Q₋cut(s) = Q₋(min(s, ξ*))`,
  i.e. every high blue multiple at depth `s = m − x` loses the partner's red in `[0, min(s, ξ*)]`.
  * `kept_split_pay`: the pointwise form.
  * `pair_net_win`: the integrated form.
  * `win_fubini`: for `kh = winF (3/4) m (w·ν)`, the window loss is
    `w ∫₀^{m − 3/4} ν(m − s) Q₋cut(s) ds`, the form of the ledger's window term (G = Q₋cut ≤ s).
-/
import AxayCZ.SOPairKept
import AxayCZ.PairLedger

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {f g kl kh : ℝ → ℝ}

lemma Q_add_fun (hkl : Col kl) (hkh : Col kh) (t : ℝ) :
    Q (fun x => kl x + kh x) t = Q kl t + Q kh t := by
  unfold Q
  exact intervalIntegral.integral_add (ii_col hkl 0 t) (ii_col hkh 0 t)

lemma Col.add_le (hkl : Col kl) (hkh : Col kh) (hg : Col g) (hkg : ∀ x, kl x + kh x ≤ 1 - g x) :
    Col (fun x => kl x + kh x) :=
  ⟨hkl.meas.add hkh.meas, fun x => add_nonneg (hkl.nonneg x) (hkh.nonneg x),
    fun x => (hkg x).trans (by linarith [hg.nonneg x])⟩

/-- pointwise: the high multiples are kept apart and lose only the red below `ξ*` -/
lemma kept_split_pay (hf : Col f) (hkl : Col kl) (hkh : Col kh) (hg : Col g)
    (hkg : ∀ x, kl x + kh x ≤ 1 - g x) {m u L ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξm : ξ ≤ m) (hm1 : m ≤ 1) (h1u : 1 ≤ u) (huL : u ≤ L) (hL2 : 2 ≤ L) :
    f ξ * Q (fun x => kl x + kh x) (m - ξ)
      ≤ f ξ * (Q g (L - ξ) - Q g (u - ξ)) + f ξ * min (max (u - Q g 1 - ξ) 0) (Q kl 1)
        + cutF (u - Q g 1) f ξ * Q kh (m - ξ) := by
  have hk := Col.add_le hkl hkh hg hkg
  have base := kept_le_pay hk hg hkg hξ0 hξm hm1 h1u huL hL2
  simp only [Q_add_fun hkl hkh] at base ⊢
  have hP : 0 ≤ Q g (L - ξ) - Q g (u - ξ) := by
    have := Q_mono hg (by linarith : u - ξ ≤ L - ξ); linarith
  have hlo : Q kl (m - ξ) ≤ Q kl 1 := Q_mono hkl (by linarith)
  have hh0 : 0 ≤ Q kh (m - ξ) := Q_nonneg hkh (by linarith)
  have hl0 : 0 ≤ Q kl 1 := Q_nonneg hkl (by norm_num)
  have hf0 := hf.nonneg ξ
  have hmin_le := min_le_left (max (u - Q g 1 - ξ) 0) (Q kl 1 + Q kh 1)
  rcases le_total (u - Q g 1) ξ with h | h
  · -- beyond ξ*: no rest at all
    have hm0 : max (u - Q g 1 - ξ) 0 = 0 := max_eq_right (by linarith)
    rw [hm0] at base ⊢
    have hc : 0 ≤ cutF (u - Q g 1) f ξ * Q kh (m - ξ) :=
      mul_nonneg ((hf.cutF _).nonneg ξ) hh0
    have e0 : min (0:ℝ) (Q kl 1 + Q kh 1) = 0 := min_eq_left (by
      have := Q_nonneg hkh (show (0:ℝ) ≤ 1 by norm_num); linarith)
    have e0' : min (0:ℝ) (Q kl 1) = 0 := min_eq_left hl0
    rw [e0] at base; rw [e0']
    have := mul_le_mul_of_nonneg_left base hf0
    nlinarith
  · have hcut : cutF (u - Q g 1) f ξ = f ξ := by unfold cutF; rw [if_pos h]
    rw [hcut]
    have hX : Q kl (m - ξ) + Q kh (m - ξ) - (Q g (L - ξ) - Q g (u - ξ)) ≤ max (u - Q g 1 - ξ) 0 :=
      by linarith [min_le_left (max (u - Q g 1 - ξ) 0) (Q kl 1 + Q kh 1)]
    have hY : Q kl (m - ξ) + Q kh (m - ξ) - (Q g (L - ξ) - Q g (u - ξ)) ≤ Q kl 1 + Q kh (m - ξ) := by
      linarith
    have hM : min (max (u - Q g 1 - ξ) 0) (Q kl 1 + Q kh (m - ξ))
        ≤ min (max (u - Q g 1 - ξ) 0) (Q kl 1) + Q kh (m - ξ) := by
      rcases le_total (max (u - Q g 1 - ξ) 0) (Q kl 1) with h2 | h2
      · rw [min_eq_left h2]; have := min_le_left (max (u - Q g 1 - ξ) 0) (Q kl 1 + Q kh (m - ξ))
        linarith
      · rw [min_eq_right h2]; have := min_le_right (max (u - Q g 1 - ξ) 0) (Q kl 1 + Q kh (m - ξ))
        linarith
    have key : Q kl (m - ξ) + Q kh (m - ξ)
        ≤ (Q g (L - ξ) - Q g (u - ξ)) + min (max (u - Q g 1 - ξ) 0) (Q kl 1) + Q kh (m - ξ) := by
      have := le_min hX hY
      linarith
    have := mul_le_mul_of_nonneg_left key hf0
    nlinarith

/-- **one pair, high multiples kept apart, integrated.** -/
theorem pair_net_win (hf : Col f) (hkl : Col kl) (hkh : Col kh) (hg : Col g)
    (hkg : ∀ x, kl x + kh x ≤ 1 - g x)
    {m u L : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (h1u : 1 ≤ u) (huL : u ≤ L) (hL2 : 2 ≤ L) :
    ∫ ω in (0:ℝ)..m, RRx f (fun x => kl x + kh x) ω
      ≤ (∫ ξ in (0:ℝ)..1, f ξ * (Q g (L - ξ) - Q g (u - ξ)))
        + (∫ ξ in (0:ℝ)..1, f ξ * min (max (u - Q g 1 - ξ) 0) (Q kl 1))
        + ∫ x in (0:ℝ)..m, kh x * Q (cutF (u - Q g 1) f) (m - x) := by
  have hk := Col.add_le hkl hkh hg hkg
  have hfc := hf.cutF (u - Q g 1)
  rw [int_RRx_tri hf hk hm0]
  have cM : Continuous fun ξ : ℝ => min (max (u - Q g 1 - ξ) 0) (Q kl 1) := by fun_prop
  have cP : Continuous fun ξ : ℝ => Q g (L - ξ) - Q g (u - ξ) :=
    ((continuous_Q hg).comp (continuous_const.sub continuous_id)).sub
      ((continuous_Q hg).comp (continuous_const.sub continuous_id))
  have cB : Continuous fun ξ : ℝ => Q (fun x => kl x + kh x) (m - ξ) :=
    (continuous_Q hk).comp (continuous_const.sub continuous_id)
  have cH : Continuous fun ξ : ℝ => Q kh (m - ξ) :=
    (continuous_Q hkh).comp (continuous_const.sub continuous_id)
  have iP : ∀ p q : ℝ, IntervalIntegrable (fun ξ => f ξ * (Q g (L - ξ) - Q g (u - ξ))) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cP.continuousOn
  have iM : ∀ p q : ℝ, IntervalIntegrable
      (fun ξ => f ξ * min (max (u - Q g 1 - ξ) 0) (Q kl 1)) volume p q :=
    fun p q => (ii_col hf p q).mul_continuousOn cM.continuousOn
  have iH : IntervalIntegrable (fun ξ => cutF (u - Q g 1) f ξ * Q kh (m - ξ)) volume 0 m :=
    (ii_col hfc 0 m).mul_continuousOn cH.continuousOn
  have iB : IntervalIntegrable (fun ξ => f ξ * Q (fun x => kl x + kh x) (m - ξ)) volume 0 m :=
    (ii_col hf 0 m).mul_continuousOn cB.continuousOn
  have hM0 : ∀ ξ, 0 ≤ min (max (u - Q g 1 - ξ) 0) (Q kl 1) := fun ξ =>
    le_min (le_max_right _ _) (Q_nonneg hkl (by norm_num))
  have h1 : ∫ ξ in (0:ℝ)..m, f ξ * Q (fun x => kl x + kh x) (m - ξ)
      ≤ ∫ ξ in (0:ℝ)..m, (f ξ * (Q g (L - ξ) - Q g (u - ξ))
          + f ξ * min (max (u - Q g 1 - ξ) 0) (Q kl 1)
          + cutF (u - Q g 1) f ξ * Q kh (m - ξ)) := by
    apply intervalIntegral.integral_mono_on hm0 iB (((iP 0 m).add (iM 0 m)).add iH)
    intro ξ hξ
    exact kept_split_pay hf hkl hkh hg hkg hξ.1 hξ.2 hm1 h1u huL hL2
  rw [intervalIntegral.integral_add ((iP 0 m).add (iM 0 m)) iH,
    intervalIntegral.integral_add (iP 0 m) (iM 0 m)] at h1
  -- the high part, swapped
  have eH : ∫ ξ in (0:ℝ)..m, cutF (u - Q g 1) f ξ * Q kh (m - ξ)
      = ∫ x in (0:ℝ)..m, kh x * Q (cutF (u - Q g 1) f) (m - x) := by
    rw [← int_RRx_tri hfc hkh hm0, ← int_RRx_tri hkh hfc hm0]
    apply intervalIntegral.integral_congr
    intro ω _
    exact RRx_comm _ _ _
  rw [eH] at h1
  have e1 := intervalIntegral.integral_add_adjacent_intervals (iP 0 m) (iP m 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (iM 0 m) (iM m 1)
  have n1 : 0 ≤ ∫ ξ in m..1, f ξ * (Q g (L - ξ) - Q g (u - ξ)) := by
    apply intervalIntegral.integral_nonneg hm1
    intro ξ _
    have := Q_mono hg (by linarith : u - ξ ≤ L - ξ)
    exact mul_nonneg (hf.nonneg ξ) (by linarith)
  have n2 : 0 ≤ ∫ ξ in m..1, f ξ * min (max (u - Q g 1 - ξ) 0) (Q kl 1) := by
    apply intervalIntegral.integral_nonneg hm1
    intro ξ _
    exact mul_nonneg (hf.nonneg ξ) (hM0 ξ)
  linarith

/-- **the window loss in the window coordinate.** For the high blue multiples
  `kh = winF (3/4) m (w·ν)`, `∫₀^m kh(x) H(m − x) dx = w ∫₀^{m − 3/4} ν(m − s) H(s) ds`. -/
theorem win_fubini {ν H : ℝ → ℝ} (hν : Col ν) (hH : Continuous H) {w m : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (hm : 3 / 4 ≤ m) :
    ∫ x in (0:ℝ)..m, winF (3 / 4) m (fun y => w * ν y) x * H (m - x)
      = w * ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * H s := by
  have hm0 : (0:ℝ) ≤ 3 / 4 := by norm_num
  have i1 : ∀ p q : ℝ, IntervalIntegrable
      (fun x => winF (3 / 4) m (fun y => w * ν y) x * H (m - x)) volume p q := by
    intro p q
    have hcw : Col (fun y => w * ν y) :=
      ⟨measurable_const.mul hν.meas, fun y => mul_nonneg hw0 (hν.nonneg y),
        fun y => by have := hν.le_one y; have := hν.nonneg y; nlinarith⟩
    have hw : IntervalIntegrable (winF (3 / 4) m (fun y => w * ν y)) volume p q :=
      ii_col (hcw.winF _ _) p q
    exact hw.mul_continuousOn ((hH.comp (continuous_const.sub continuous_id)).continuousOn)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 0 (3 / 4)) (i1 (3 / 4) m)]
  have z : ∫ x in (0:ℝ)..(3 / 4), winF (3 / 4) m (fun y => w * ν y) x * H (m - x) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le hm0] at hx
    simp only [winF]; rw [if_neg (by intro h; linarith [h.1, hx.2])]; ring
  have e : ∫ x in (3 / 4 : ℝ)..m, winF (3 / 4) m (fun y => w * ν y) x * H (m - x)
      = ∫ x in (3 / 4 : ℝ)..m, w * (ν x * H (m - x)) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le hm] at hx
    simp only [winF]; rw [if_pos ⟨hx.1, hx.2⟩]; ring
  rw [z, zero_add, e, intervalIntegral.integral_const_mul]
  congr 1
  have := intervalIntegral.integral_comp_sub_left (a := 3 / 4) (b := m)
    (fun s => ν (m - s) * H s) m
  rw [sub_self] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  rw [show m - (m - x) = x by ring]

end AxaySO
