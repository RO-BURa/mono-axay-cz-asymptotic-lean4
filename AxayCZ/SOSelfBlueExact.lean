/-
  AxayCZ.SOSelfBlueExact — the two object bounds of the new route for the J₋ red near `0`.
  With `δ = ½ − γ`, `N_j(ω) = Q r_j ω + Q r_{c−j} ω − ω`, `A = Σ_j N_j(1)₊` (sum over the
  pairs `1 ≤ j ≤ h`):
  * `blue_keep`: the self blue term of `tot_ge_splitB` (with `e_B' = 2Σ N_j₊`) loses at most
    `(1/c)(2δ² − 2((δ − A)₊)²/c)` against `∫_{2γ}^1 ((1 − μ_c)/c)(−Pf r_c)₊`.
  * `T2_keep`: with `κ = 1 − 2/a`, `g = (1 − 1/a)∫_{2γ}^{Λ/2} q_c` and
    `B = max(min(A, κδ − g), 0)`, the part of T₂ on `[1, 5/4]` is at least `B²/h`.
-/
import AxayCZ.SOSelfSideLtQ
import AxayCZ.SOT3SplitB
import AxayCZ.SOPairSideW
import AxayCZ.SORampInt

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma card_pairs (h : ℕ) : ((Finset.Ico 1 (h + 1)).card : ℝ) = h := by simp

set_option maxHeartbeats 2000000 in
/-- **the self blue term with `e_B' = 2Σ N_j₊`.** -/
theorem blue_keep (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col : ℕ → Bool) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ) :
    (∫ ω in (2 * γ)..1, ((1 - muC a c c (c * m) col ((a:ℝ) / c * ω)) / c)
        * max (-Pf (rC a c c (c * m) col) ω) 0)
      - (1 / (c:ℝ)) * (2 * (1 / 2 - γ) ^ 2 - 2 * (max ((1 / 2 - γ)
          - ∑ j ∈ Finset.Ico 1 (h + 1), max (Q (rC a c j (c * m) col) 1
              + Q (rC a c (c - j) (c * m) col) 1 - 1) 0) 0) ^ 2 / c)
      ≤ ∫ ω in (2 * γ)..1, ((1 - muC a c c (c * m) col ((a:ℝ) / c * ω)) / c)
        * max (-Pf (rC a c c (c * m) col) ω - 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
            max (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω) 0) 0 := by
  have hc1N : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc1N
  have hcR : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  set S := Finset.Ico 1 (h + 1) with hS
  have cpair : ∀ j ∈ S, 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [hS, Finset.mem_Ico] at hj; omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hrj : ∀ j ∈ S, Col (rC a c j (c * m) col) := fun j hj =>
    col_rC hco (cpair j hj).1 (cpair j hj).2.1 hca ha2 _ col
  have hrk : ∀ j ∈ S, Col (rC a c (c - j) (c * m) col) := fun j hj =>
    col_rC hco (cpair j hj).2.2.1 (cpair j hj).2.2.2 hca ha2 _ col
  have hμ : Col (fun ω => muC a c c (c * m) col ((a:ℝ) / c * ω)) :=
    col_scale (col_muC a c c (c * m) col) _
  set k : ℝ → ℝ := fun ω => (1 - muC a c c (c * m) col ((a:ℝ) / c * ω)) / c with hk
  set x : ℝ → ℝ := fun ω => -Pf (rC a c c (c * m) col) ω with hx
  set e : ℝ → ℝ := fun ω => 2 * ∑ j ∈ S,
    max (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω) 0 with he
  set A : ℝ := ∑ j ∈ S, max (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0
    with hA
  set δ : ℝ := 1 / 2 - γ with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun j _ => le_max_right _ _)
  -- continuity
  have cx : Continuous x := by
    simp only [hx]; unfold Pf; exact ((continuous_const.mul (continuous_Q hrc)).sub continuous_id).neg
  have ce : Continuous e := continuous_const.mul (continuous_finsetSum _ (fun j hj =>
    (((continuous_Q (hrj j hj)).add (continuous_Q (hrk j hj))).sub continuous_id).max
      (continuous_const (y := (0:ℝ)))))
  have ik : IntervalIntegrable k volume (2 * γ) 1 := (ii_col hμ.compl _ _).div_const _
  have i1 : IntervalIntegrable (fun ω => k ω * max (x ω) 0) volume (2 * γ) 1 :=
    ik.mul_continuousOn (cx.max continuous_const).continuousOn
  have i2 : IntervalIntegrable (fun ω => k ω * max (x ω - e ω) 0) volume (2 * γ) 1 :=
    ik.mul_continuousOn ((cx.sub ce).max continuous_const).continuousOn
  have cm : Continuous fun ω => min (max (x ω) 0) (e ω) := (cx.max continuous_const).min ce
  have i3 : IntervalIntegrable (fun ω => (1 / (c:ℝ)) * min (max (x ω) 0) (e ω)) volume (2 * γ) 1 :=
    (cm.intervalIntegrable _ _).const_mul _
  have he0 : ∀ ω, 0 ≤ e ω := fun ω =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => le_max_right _ _))
  -- pointwise
  have hpt : ∀ ω ∈ Icc (2 * γ) 1,
      k ω * max (x ω) 0 - (1 / (c:ℝ)) * min (max (x ω) 0) (e ω) ≤ k ω * max (x ω - e ω) 0 := by
    intro ω _
    have hk0 : 0 ≤ k ω := by
      simp only [hk]; exact div_nonneg (by linarith [hμ.le_one ω]) hc0.le
    have hkc : k ω ≤ 1 / c := by
      simp only [hk]; exact div_le_div_of_nonneg_right (by linarith [hμ.nonneg ω]) hc0.le
    exact blue_pt hk0 hkc (he0 ω)
  have hint := intervalIntegral.integral_mono_on (by linarith) (i1.sub i3) i2 hpt
  rw [intervalIntegral.integral_sub i1 i3, intervalIntegral.integral_const_mul] at hint
  -- the min integral
  have hw : 2 * γ + 2 * δ = 1 := by rw [hδ]; ring
  have hmin := min_int_bound (F := fun ω => max (x ω) 0) (E := e) (v := 2 * γ) (δ := δ) (A := A)
    (c := c) hδ0 hA0 hc1 (by rw [hw]; exact cm.intervalIntegrable _ _)
    (fun ω hω => by
      rw [hw] at hω
      have hq := Q_mono hrc hω.1
      rw [hbal] at hq
      have : x ω ≤ ω - 2 * γ := by simp only [hx]; unfold Pf; linarith
      exact max_le this (by linarith [hω.1]))
    (fun ω hω => by
      rw [hw] at hω
      have hb : ∀ j ∈ S, max (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω) 0
          ≤ max (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0 + (1 - ω) := by
        intro j hj
        have q1 := Q_mono (hrj j hj) hω.2
        have q2 := Q_mono (hrk j hj) hω.2
        apply max_le
        · have := le_max_left (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0
          linarith
        · have := le_max_right (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0
          linarith [hω.2]
      have hs := Finset.sum_le_sum hb
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_pairs] at hs
      have : 2 * A + (c - 1) * (2 * γ + 2 * δ - ω) = 2 * (A + h * (1 - ω)) := by
        rw [hw, hcR]; ring
      rw [this]
      simp only [he]
      linarith)
  rw [hw] at hmin
  have hmin' := mul_le_mul_of_nonneg_left hmin (by positivity : (0:ℝ) ≤ 1 / c)
  simp only [hk, hx, he] at hint hmin'
  linarith

set_option maxHeartbeats 2000000 in
/-- **T₂ on `[1, 5/4]`.** -/
theorem T2_keep (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hh : 1 ≤ h) (col : ℕ → Bool) {γ : ℝ} (hγ14 : 1 / 4 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hΛ : 5 / 2 ≤ (a:ℝ) / c)
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ) :
    (max (min (∑ j ∈ Finset.Ico 1 (h + 1), max (Q (rC a c j (c * m) col) 1
          + Q (rC a c (c - j) (c * m) col) 1 - 1) 0)
        ((1 - 2 / (a:ℝ)) * (1 / 2 - γ)
          - (1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col s)) 0) ^ 2 / h
      ≤ ∫ ω in (1:ℝ)..(5 / 4 : ℝ),
          min (max (BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω) 0)
            (∑ j ∈ Finset.Ico 1 (h + 1),
              2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
  have hc1N : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have ha0 : (0:ℝ) < a := by have : (2:ℝ) ≤ a := by exact_mod_cast ha2
                             linarith
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have ha2R : (2:ℝ) ≤ a := by exact_mod_cast ha2
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0:ℝ) < h := by linarith
  set S := Finset.Ico 1 (h + 1) with hS
  have cpair : ∀ j ∈ S, 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [hS, Finset.mem_Ico] at hj; omega
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hμ0 : Col (muC a c c (c * m) col) := col_muC a c c (c * m) col
  have hq0 : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hrj : ∀ j ∈ S, Col (rC a c j (c * m) col) := fun j hj =>
    col_rC hco (cpair j hj).1 (cpair j hj).2.1 hca ha2 _ col
  have hrk : ∀ j ∈ S, Col (rC a c (c - j) (c * m) col) := fun j hj =>
    col_rC hco (cpair j hj).2.2.1 (cpair j hj).2.2.2 hca ha2 _ col
  set A : ℝ := ∑ j ∈ S, max (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0
    with hA
  set g : ℝ := (1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col s with hg
  set κ : ℝ := 1 - 2 / (a:ℝ) with hκ
  set δ : ℝ := 1 / 2 - γ with hδ
  set B : ℝ := max (min A (κ * δ - g)) 0 with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun j _ => le_max_right _ _)
  have hw1 : 0 ≤ 1 - 1 / (a:ℝ) := one_sub_inv_nonneg ha1
  have hg0 : 0 ≤ g := by
    have : 0 ≤ ∫ s in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq0.nonneg s)
    exact mul_nonneg hw1 this
  have hκ0 : 0 ≤ κ := by
    have : 2 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha2R
    linarith
  have hκ1 : κ ≤ 1 := by have : 0 ≤ 2 / (a:ℝ) := by positivity
                         linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBA : B ≤ A := max_le (min_le_left _ _) hA0
  have hBδ : B ≤ δ := max_le ((min_le_right _ _).trans (by nlinarith)) hδ0
  -- the integrand
  set φ : ℝ → ℝ := fun ω => min (max (BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω) 0)
    (∑ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) with hφ
  have hPm : Measurable (fun ω => BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω) := by
    have : Continuous (fun ω => -Pf (rC a c c (c * m) col) ω) := by
      unfold Pf; exact ((continuous_const.mul (continuous_Q hrc)).sub continuous_id).neg
    have e : (fun ω => BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω)
        = fun ω => -Pf (rC a c c (c * m) col) ω := by
      funext ω; have := RR_sub_BB hrc ω; unfold Pf; linarith
    rw [e]; exact this.measurable
  have hRm : Measurable (fun ω => ∑ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) :=
    Finset.measurable_sum _ (fun j hj => (measurable_RRx (hrj j hj) (hrk j hj)).const_mul 2)
  have hφm : Measurable φ := (hPm.max measurable_const).min hRm
  have hφ0 : ∀ ω, 0 ≤ ω → 0 ≤ φ ω := fun ω hω => le_min (le_max_right _ _)
    (Finset.sum_nonneg (fun j hj => mul_nonneg (by norm_num) (RRx_nonneg (hrj j hj) (hrk j hj) hω)))
  have hφle : ∀ ω, 0 ≤ ω → φ ω ≤ S.card * (2 * ω) := fun ω hω => by
    refine (min_le_right _ _).trans ?_
    have hh : ∀ j ∈ S, 2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω ≤ 2 * ω :=
      fun j hj => by have := RRx_le (hrj j hj) (hrk j hj) hω; linarith
    have := Finset.sum_le_sum hh
    rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
  have iφ : IntervalIntegrable φ volume 1 (5 / 4) :=
    ii_of_bound_on hφm (by norm_num) (C := S.card * (2 * (5 / 4))) (fun ω hω => by
      have hω0 : 0 ≤ ω := le_trans (by norm_num) hω.1
      rw [abs_of_nonneg (hφ0 ω hω0)]
      have := hφle ω hω0
      have : (S.card : ℝ) * (2 * ω) ≤ S.card * (2 * (5 / 4)) :=
        mul_le_mul_of_nonneg_left (by linarith [hω.2]) (Nat.cast_nonneg _)
      linarith)
  -- pointwise
  have hpt : ∀ ω ∈ Icc (1:ℝ) (5 / 4), 2 * (h:ℝ) * max ((1 + B / h) - ω) 0 ≤ φ ω := by
    intro ω hω
    have hω0 : 0 ≤ ω := le_trans (by norm_num) hω.1
    apply ramp_pt hh0 (hφ0 ω hω0)
    apply le_min
    · -- the self side
      have eP : BB (rC a c c (c * m) col) ω - RR (rC a c c (c * m) col) ω
          = ω - 2 * Q (rC a c c (c * m) col) ω := by have := RR_sub_BB hrc ω; linarith
      rw [eP]
      have hF := F_le hμ0 hq0 ha1 (u := 2 * γ) (U := ω) (V := (a:ℝ) / c / 2)
        (by linarith [hω.1]) (by linarith [hω.2])
      have er : rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) = rC a c c (c * m) col := rfl
      rw [er, hbal] at hF
      have hP : κ * (2 * δ + (ω - 1)) - 2 * g ≤ ω - 2 * Q (rC a c c (c * m) col) ω := by
        have e1 : (ω - 2 * γ) / (a:ℝ) * 2 = (2 / (a:ℝ)) * (2 * δ + (ω - 1)) := by
          rw [hδ]; field_simp; ring
        rw [hκ]; nlinarith
      rcases le_total (κ * δ - g) 0 with hn | hn
      · have : B = 0 := by
          rw [hB]; exact max_eq_right ((min_le_right _ _).trans hn)
        rw [this]
        have := le_max_right (ω - 2 * Q (rC a c c (c * m) col) ω) 0
        nlinarith [hω.1]
      · have hBk : B ≤ κ * δ - g := max_le (min_le_right _ _) hn
        have := le_max_left (ω - 2 * Q (rC a c c (c * m) col) ω) 0
        nlinarith [hω.1]
    · -- the pairs
      have hb : ∀ j ∈ S, max (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0
          - (ω - 1) ≤ RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
        intro j hj
        have q1 := Q_mono (hrj j hj) hω.1
        have q2 := Q_mono (hrk j hj) hω.1
        have e := RRx_sub_BBx (hrj j hj) (hrk j hj) ω
        have b0 : 0 ≤ BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω :=
          RRx_nonneg (hrj j hj).compl (hrk j hj).compl hω0
        have r0 := RRx_nonneg (hrj j hj) (hrk j hj) hω0
        rcases le_max_iff.mp (le_refl (max (Q (rC a c j (c * m) col) 1
            + Q (rC a c (c - j) (c * m) col) 1 - 1) 0)) with hm | hm
        · rcases max_choice (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0
            with hc | hc
          · rw [hc]; linarith
          · rw [hc]; linarith [hω.1]
        · rcases max_choice (Q (rC a c j (c * m) col) 1 + Q (rC a c (c - j) (c * m) col) 1 - 1) 0
            with hc | hc
          · rw [hc]; linarith
          · rw [hc]; linarith [hω.1]
      have hs := Finset.sum_le_sum hb
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_pairs] at hs
      rw [← Finset.mul_sum]
      nlinarith
  have hBk : B / h ≤ 1 / 4 := by
    rw [div_le_iff₀ hh0]; nlinarith
  exact ramp_int_ge hh0 hB0 hBk iφ hpt

end AxayCO
