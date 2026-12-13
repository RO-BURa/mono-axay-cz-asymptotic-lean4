/-
  AxayCZ.SOSelfSide — the self side joined to the pair side (odd c).
  * `rho_redlin`: with the balance `Q r(2γ) = γ` and `γ ≤ mm ≤ 2γ`,
    `∫_γ^mm (γ − Q r) ≤ ∫_γ^{2γ} r(s)(s − γ)`, so the `(4/3)∫ρ` cost of the pair side is at most `RedLin`.
  * `redlin_eq`: `RedLin a μ q γ = (4/3)∫_γ^{2γ} rd(s)(s − γ)`.
  * `eR_le_beta`, `eB_le_red`: the self T₃ errors in pair units.
  * `odd_total_ge`: odd c, `γ ≥ ½`: the whole lower bound
    `γ²/(a(2λ+1)) + ((c−1)/2)·c/(a(2a+c)) − (second order constant) ≤ JOC + ΣJPC`.
-/
import AxayCZ.SOPairSide
import AxayCZ.SOTotSplit
import AxayCZ.SOSelfErr
import AxayCZ.SOSelfG

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma rho_redlin {r : ℝ → ℝ} (hr : Col r) {γ mm : ℝ} (hγ0 : 0 ≤ γ) (hγm : γ ≤ mm)
    (hm2 : mm ≤ 2 * γ) (hbal : Q r (2 * γ) = γ) :
    (∫ ω in γ..mm, (γ - Q r ω)) ≤ ∫ s in γ..(2 * γ), r s * (s - γ) := by
  have cQ : Continuous (Q r) := continuous_Q hr
  have iF : ∀ u v : ℝ, IntervalIntegrable (fun ω => γ - Q r ω) volume u v := fun u v =>
    (continuous_const.sub cQ).intervalIntegrable u v
  have hA : (∫ ω in γ..mm, (γ - Q r ω)) ≤ ∫ ω in γ..(2 * γ), (γ - Q r ω) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF γ mm) (iF mm (2 * γ))]
    have : 0 ≤ ∫ ω in mm..(2 * γ), (γ - Q r ω) :=
      intervalIntegral.integral_nonneg hm2 (fun ω hω => by
        have := Q_mono hr hω.2; linarith)
    linarith
  have iQ : ∀ u v : ℝ, IntervalIntegrable (Q r) volume u v := fun u v => cQ.intervalIntegrable u v
  have ilin : ∀ (k : ℝ → ℝ), Continuous k → ∀ u v : ℝ,
      IntervalIntegrable (fun s => r s * k s) volume u v :=
    fun k hk u v => (ii_col hr u v).mul_continuousOn hk.continuousOn
  have h2γ : 0 ≤ 2 * γ := by linarith
  have q1 := int_Q hr h2γ
  have q2 := int_Q hr hγ0
  have eQ : (∫ t in γ..(2 * γ), Q r t)
      = (∫ t in (0:ℝ)..(2 * γ), Q r t) - ∫ t in (0:ℝ)..γ, Q r t :=
    (intervalIntegral.integral_interval_sub_left (iQ 0 _) (iQ 0 _)).symm
  have eF : (∫ ω in γ..(2 * γ), (γ - Q r ω)) = (2 * γ - γ) * γ - ∫ t in γ..(2 * γ), Q r t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (iQ _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  have eR : (∫ s in γ..(2 * γ), r s * (s - γ))
      = (∫ s in (0:ℝ)..(2 * γ), r s * (s - γ)) - ∫ s in (0:ℝ)..γ, r s * (s - γ) :=
    (intervalIntegral.integral_interval_sub_left (ilin _ (by fun_prop) 0 _)
      (ilin _ (by fun_prop) 0 _)).symm
  have e1 : (∫ s in (0:ℝ)..(2 * γ), r s * (2 * γ - s)) + (∫ s in (0:ℝ)..(2 * γ), r s * (s - γ))
      = γ * Q r (2 * γ) := by
    rw [← intervalIntegral.integral_add (ilin _ (by fun_prop) _ _) (ilin _ (by fun_prop) _ _)]
    unfold Q
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro s _; simp only; ring
  have e2 : (∫ s in (0:ℝ)..γ, r s * (γ - s)) + (∫ s in (0:ℝ)..γ, r s * (s - γ)) = 0 := by
    rw [← intervalIntegral.integral_add (ilin _ (by fun_prop) _ _) (ilin _ (by fun_prop) _ _)]
    rw [show (fun s => r s * (γ - s) + r s * (s - γ)) = fun _ => (0:ℝ) by funext s; ring]
    simp
  rw [hbal] at e1
  linarith

lemma redlin_eq {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (a γ : ℝ) :
    RedLin a μ q γ = (4 / 3) * ∫ s in γ..(2 * γ), rd a μ q s * (s - γ) := by
  have hπ : ∀ f : ℝ → ℝ, Col f → ∀ u v, IntervalIntegrable (fun s => f s * (s - γ)) volume u v :=
    fun f hf u v => (ii_col hf u v).mul_continuousOn
      (by fun_prop : Continuous fun s : ℝ => s - γ).continuousOn
  have e2 : ∫ s in γ..(2 * γ), rd a μ q s * (s - γ)
      = (1 / a) * (∫ s in γ..(2 * γ), μ s * (s - γ))
        + (1 - 1 / a) * ∫ s in γ..(2 * γ), q s * (s - γ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hπ μ hμ _ _).const_mul _) ((hπ q hq _ _).const_mul _)]
    apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring
  unfold RedLin; rw [e2]; ring

lemma min_le_pl (σ : ℕ → Bool) (j : ℕ) (F : ℕ → ℝ) :
    min (F j) (F (c - j)) ≤ F (plC c σ j) := by
  unfold plC; split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma min_le_mn (σ : ℕ → Bool) (j : ℕ) (F : ℕ → ℝ) :
    min (F j) (F (c - j)) ≤ F (mnC c σ j) := by
  unfold mnC; split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- the self red error in pair units: `e_R(u) ≤ 2Σβ` for `0 ≤ u ≤ ¾` -/
lemma eR_le_beta (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col σ : ℕ → Bool) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3 / 4) :
    2 * ∑ j ∈ Finset.Ico 1 (h + 1),
        min (u - Q (rC a c j (c * m) col) u) (u - Q (rC a c (c - j) (c * m) col) u)
      ≤ 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
        (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
          + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) := by
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro j hj
  have hpl := plC_mem hch σ hj
  have hr := col_rC hco hpl.1 hpl.2 hca ha2 (c * m) col
  refine le_trans (min_le_pl (c := c) σ j (fun i => u - Q (rC a c i (c * m) col) u)) ?_
  show u - Q (rC a c (plC c σ j) (c * m) col) u ≤ _
  rw [Q_cmp hr]
  have hμ : Col (μpC a c m col σ j) := col_muC a c _ _ col
  have hq : Col (qpC a c m col σ j) := col_qC hco hpl.1 hpl.2 hca ha2 _ col
  have e : Q (fun y => 1 - rC a c (plC c σ j) (c * m) col y) u
      = 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) u
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) u :=
    Q_one_sub_rd hμ hq _
  rw [e]
  have a1 := Q_mono hμ.compl hu
  have a2 := Q_mono hq.compl hu
  have : (0:ℝ) ≤ 1 / a := by positivity
  have : (0:ℝ) ≤ 1 - 1 / a := one_sub_inv_nonneg ha1 |>.trans_eq (by ring)
  nlinarith

/-- the self blue error in pair units: `e_B(ω) ≤ 2ΣQ₋(ω)` -/
lemma eB_le_red (σ col : ℕ → Bool) (ω : ℝ) :
    2 * ∑ j ∈ Finset.Ico 1 (h + 1),
        min (Q (rC a c j (c * m) col) ω) (Q (rC a c (c - j) (c * m) col) ω)
      ≤ 2 * ∑ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) ω := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro j _
  exact min_le_mn (c := c) σ j (fun i => Q (rC a c i (c * m) col) ω)

set_option maxHeartbeats 4000000 in
/-- **odd c, γ ≥ ½: the whole lower bound.** Self side (`self_G_ge_link_g`) + pair side
  (`pair_side_odd` with window top `mm = 1`) inside `tot_ge_split` (switches `u = γ/λ`, `v = 1`). -/
theorem odd_total_ge (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ : ℝ}
    (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 1)
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rC a c c (c * m) col) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col s) ≤ γ / 8)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) 1 ω ≤ Pf (rC a c c (c * m) col) ω)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 (h + 1), (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1
        ≤ -Pf (rC a c c (c * m) col) ω) :
    γ ^ 2 / ((a:ℝ) * (2 * ((a:ℝ) / c) + 1))
        + ((c:ℝ) - 1) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (2 * a + c)))
        - (h:ℝ) * ((c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * 1 / (2 * a + c)
            + 64 * h * ((c:ℝ) * 1 / (2 * a + c)) / c) ^ 2 / 2))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc1N : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc1N
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hμ0 : Col (muC a c c (c * m) col) := col_muC a c _ _ col
  have hq0 : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛ200 : 200 ≤ Λ := by rw [hΛ, le_div_iff₀ hc0]; linarith
  have hΛa : Λ ≤ a := by rw [hΛ, div_le_iff₀ hc0]; nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛa' : Λ / a = 1 / c := by rw [hΛ]; field_simp
  set u : ℝ := γ / Λ with hu
  have hu0 : 0 ≤ u := by positivity
  have huc : u / c = γ / a := by rw [hu, hΛ]; field_simp
  have hu34 : u ≤ 3 / 4 := by
    rw [hu, div_le_iff₀ hΛ0]; nlinarith
  have hu1 : u ≤ 1 := by linarith
  -- the split
  have T := tot_ge_split (m := m) hco hch hca ha2 hm col hu0 hu1 le_rfl
  dsimp only at T
  rw [intervalIntegral.integral_same, add_zero] at T
  have E1 := (self_err (m := m) hco hch hca ha2 col hu0 (by norm_num : (0:ℝ) ≤ 1) le_rfl).1
  dsimp only at E1
  -- integrability on [0, u]
  have cP : Continuous fun ω => max (Pf (rC a c c (c * m) col) ω) 0 := by
    unfold Pf; exact ((continuous_const.mul (continuous_Q hrc)).sub continuous_id).max continuous_const
  have cpair : ∀ j ∈ Finset.Ico 1 (h + 1), 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have ceR : Continuous fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω) :=
    continuous_const.mul (continuous_finsetSum _ (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact (continuous_id.sub (continuous_Q (col_rC hco h1 h2 hca ha2 (c * m) col))).min
        (continuous_id.sub (continuous_Q (col_rC hco h3 h4 hca ha2 (c * m) col)))))
  have iμ : IntervalIntegrable (fun ω => muC a c c (c * m) col (Λ * ω) / c) volume 0 u :=
    (ii_col (col_scale hμ0 Λ) 0 u).div_const _
  have i1 := iμ.mul_continuousOn cP.continuousOn
  have i2 := iμ.mul_continuousOn ceR.continuousOn
  have eSplit : (∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c)
        * (max (Pf (rC a c c (c * m) col) ω) 0 - 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)))
      = (∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c) * max (Pf (rC a c c (c * m) col) ω) 0)
        - ∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c) * (2 * ∑ j ∈ Finset.Ico 1 (h + 1),
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  rw [eSplit] at T
  -- the self side
  have hS : γ ^ 2 / ((a:ℝ) * (2 * Λ + 1)) + RedLin (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) γ
        + BlueOne (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
        + γ * ((1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..(Λ / 2), qC a c c (c * m) col s)
      ≤ E Λ (rC a c c (c * m) col)
        + (Λ / a) * ∫ ω in (0:ℝ)..(γ / Λ),
            muC a c c (c * m) col (Λ * ω) * max (Pf (rC a c c (c * m) col) ω) 0 :=
    Asym.self_G_ge_link_g hμ0 hq0 (by linarith) (by linarith) hΛa (by linarith) hbal hY hβs hg
  have eS : (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ),
        muC a c c (c * m) col (Λ * ω) * max (Pf (rC a c c (c * m) col) ω) 0)
      = ∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c) * max (Pf (rC a c c (c * m) col) ω) 0 := by
    rw [hΛa', ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  have hg0 : 0 ≤ γ * ((1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..(Λ / 2), qC a c c (c * m) col s) := by
    have : 0 ≤ ∫ s in (2 * γ)..(Λ / 2), qC a c c (c * m) col s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq0.nonneg s)
    have : (0:ℝ) ≤ 1 - 1 / a := by
      have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
      linarith
    positivity
  have hRL : RedLin (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) γ
      = (4 / 3) * ∫ s in γ..(2 * γ), rC a c c (c * m) col s * (s - γ) :=
    redlin_eq hμ0 hq0 _ _
  have hBO : BlueOne (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
      = 2 * (1 / Λ) * (1 / Λ - Q (rC a c c (c * m) col) (1 / Λ)) := rfl
  -- the self red error
  set B : ℝ := ∑ j ∈ Finset.Ico 1 (h + 1), (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j hj => by
    have hpl := plC_mem hch σ hj
    have := Q_nonneg (col_muC a c (plC c σ j) (c * m) col).compl (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (col_qC hco hpl.1 hpl.2 hca ha2 (c * m) col).compl
      (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have : (0:ℝ) ≤ 1 - 1 / a := by
      have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
      linarith
    show 0 ≤ 1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qC a c (plC c σ j) (c * m) col x) (3 / 4)
    positivity)
  have heR := eR_le_beta (m := m) hco hch hca ha2 col σ hu0 hu34
  rw [← hB] at heR
  have hE1 : (u / c) * (2 * ∑ j ∈ Finset.Ico 1 (h + 1),
        min (u - Q (rC a c j (c * m) col) u) (u - Q (rC a c (c - j) (c * m) col) u))
      ≤ 1 / 100 * B := by
    have hu' : 0 ≤ u / c := by positivity
    have s1 := mul_le_mul_of_nonneg_left heR hu'
    have hγa : γ / a ≤ 1 / 200 := by
      rw [div_le_iff₀ ha0]; nlinarith
    rw [huc] at s1 ⊢
    have s2 := mul_le_mul_of_nonneg_right hγa (by positivity : (0:ℝ) ≤ 2 * B)
    linarith
  -- the pair side
  have hP : ∀ ω ∈ Icc γ (1:ℝ), Pf (rC a c c (c * m) col) ω
      = (2 * γ - ω) - 2 * (γ - Q (rC a c c (c * m) col) ω) := fun ω _ => by unfold Pf; ring
  have hρ0 : ∀ ω ∈ Icc γ (1:ℝ), 0 ≤ γ - Q (rC a c c (c * m) col) ω := fun ω hω => by
    have := Q_mono hrc (show ω ≤ 2 * γ by linarith [hω.2]); linarith
  have hρD : ∀ ω ∈ Icc γ (1:ℝ), γ - Q (rC a c c (c * m) col) ω ≤ 2 * γ - ω := fun ω hω => by
    have := Q_lip hrc (show ω ≤ 2 * γ by linarith [hω.2]); linarith
  have iρ : IntervalIntegrable (fun ω => γ - Q (rC a c c (c * m) col) ω) volume γ 1 :=
    (continuous_const.sub (continuous_Q hrc)).intervalIntegrable _ _
  have PS := pair_side_odd (m := m) hco hch hca ha2 hm hh (by linarith) col σ
    (ρ := fun ω => γ - Q (rC a c c (c * m) col) ω) (γ := γ) (mm := 1) (x₁ := x₁)
    (by norm_num) le_rfl hx₁0 hx₁ (by linarith) hγ1 (by linarith) iρ hlow hP hρ0 hρD hε hQf hX2
  beta_reduce at PS
  rw [← hB] at PS
  have hrho := rho_redlin hrc (by linarith) hγ1 (by linarith) hbal
  rw [← hΛ] at T E1 PS
  linarith only [T, E1, hE1, hS, eS, hg0, hRL, hBO, PS, hrho]

end AxayCO
