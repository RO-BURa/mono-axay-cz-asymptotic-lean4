/-
  AxayCZ.SOSelfSideLtQ — odd c, the case `γ < ½`, with no hypothesis on the far J₊ colour.
  * `odd_total_lt_q`: as `odd_total_lt`, but the self blue error `((1 − 2γ)/c)·R`
    (`R = 2ΣQ₋(1)`, the J₋ red mass on `[0, 1]`) is split by AM–GM into half the self deficit
    and `2R²/c`. The far part of T₂ is not used.
-/
import AxayCZ.SOSelfSideLt

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
/-- **odd c, γ < ½, with no far hypothesis.** The self blue error `((1 − 2γ)/c)·R`,
  `R = 2ΣQ₋(1)` (the J₋ red mass on `[0, 1]`), is split by AM–GM into half the self deficit
  and `2R²/c`. -/
theorem odd_total_lt_q (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ : ℝ}
    (hγ0 : 2 / 5 ≤ γ) (hγ : γ < 1 / 2) (hδ : 1 / 2 - γ ≤ γ / 12)
    (hbal : Q (rC a c c (c * m) col) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rC a c c (c * m) col) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2), qC a c c (c * m) col s) ≤ γ / 8)
    (hG : Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) ≤ γ + 1)
    (hE : E ((a:ℝ) / c) (rC a c c (c * m) col) ≤ 1)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (μpC a c m col σ) (2 * γ) ω ≤ Pf (rC a c c (c * m) col) ω)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 (h + 1), (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1
        ≤ -Pf (rC a c c (c * m) col) ω)
    :
    γ ^ 2 / ((a:ℝ) * (2 * ((a:ℝ) / c) + 1))
        + 1 / 2 * (((a:ℝ) / c / a) * ((1 - 2 / (a:ℝ)) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / ((a:ℝ) / c)) ^ 2 / 2))
        + ((c:ℝ) - 1) / 2 * ((c:ℝ) * (2 * γ) ^ 2 / ((a:ℝ) * (2 * a + c)))
        - (h:ℝ) * ((c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * (2 * γ) / (2 * a + c)
            + 64 * h * ((c:ℝ) * (2 * γ) / (2 * a + c)) / c) ^ 2 / 2))
        - 2 * (2 * ∑ j ∈ Finset.Ico 1 (h + 1), Q (fmC a c m col σ j) 1) ^ 2 / c
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc1N : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc1N
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hμ0 : Col (muC a c c (c * m) col) := col_muC a c _ _ col
  have hq0 : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hγ613 : 6 / 13 ≤ γ := by linarith
  set S := Finset.Ico 1 (h + 1) with hS
  have hf : ∀ j ∈ S, Col (fmC a c m col σ j) := fun j hj =>
    col_rC hco (mnC_mem hch σ hj).1 (mnC_mem hch σ hj).2 hca ha2 _ col
  have hfp : ∀ j ∈ S, Col (rd a (μpC a c m col σ j) (qpC a c m col σ j)) := fun j hj =>
    Col.rd ha1 (col_muC a c _ _ col) (col_qC hco (plC_mem hch σ hj).1 (plC_mem hch σ hj).2 hca ha2 _ col)
  have hPm : Measurable (Pf (rC a c c (c * m) col)) := by
    have : Continuous (Pf (rC a c c (c * m) col)) := by
      unfold Pf; exact (continuous_const.mul (continuous_Q hrc)).sub continuous_id
    exact this.measurable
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
  have hu2 : u ≤ 2 * γ := by
    rw [hu, div_le_iff₀ hΛ0]; nlinarith
  -- the split
  have T := tot_ge_split (m := m) hco hch hca ha2 hm col hu0 hu2 (by linarith)
  dsimp only at T
  have E1 := self_err (m := m) hco hch hca ha2 col hu0 (by linarith : (0:ℝ) ≤ 2 * γ) (by linarith)
  dsimp only at E1
  obtain ⟨E1a, E1b⟩ := E1
  -- integrability
  have cP : Continuous fun ω => max (Pf (rC a c c (c * m) col) ω) 0 := by
    unfold Pf; exact ((continuous_const.mul (continuous_Q hrc)).sub continuous_id).max continuous_const
  have cN : Continuous fun ω => max (-Pf (rC a c c (c * m) col) ω) 0 := by
    unfold Pf
    exact (((continuous_const.mul (continuous_Q hrc)).sub continuous_id).neg).max continuous_const
  have cpair : ∀ j ∈ Finset.Ico 1 (h + 1), 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have ceR : Continuous fun ω => 2 * ∑ j ∈ S,
      min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω) :=
    continuous_const.mul (continuous_finsetSum _ (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact (continuous_id.sub (continuous_Q (col_rC hco h1 h2 hca ha2 (c * m) col))).min
        (continuous_id.sub (continuous_Q (col_rC hco h3 h4 hca ha2 (c * m) col)))))
  have ceB : Continuous fun ω => 2 * ∑ j ∈ S,
      min (Q (rC a c j (c * m) col) ω) (Q (rC a c (c - j) (c * m) col) ω) :=
    continuous_const.mul (continuous_finsetSum _ (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact (continuous_Q (col_rC hco h1 h2 hca ha2 (c * m) col)).min
        (continuous_Q (col_rC hco h3 h4 hca ha2 (c * m) col))))
  have iμ : IntervalIntegrable (fun ω => muC a c c (c * m) col (Λ * ω) / c) volume 0 u :=
    (ii_col (col_scale hμ0 Λ) 0 u).div_const _
  have iμ' : IntervalIntegrable (fun ω => (1 - muC a c c (c * m) col (Λ * ω)) / c) volume (2 * γ) 1 :=
    (ii_col (col_scale hμ0 Λ).compl (2 * γ) 1).div_const _
  have i1 := iμ.mul_continuousOn cP.continuousOn
  have i2 := iμ.mul_continuousOn ceR.continuousOn
  have i3 := iμ'.mul_continuousOn cN.continuousOn
  have i4 := iμ'.mul_continuousOn ceB.continuousOn
  have eSplit : (∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c)
        * (max (Pf (rC a c c (c * m) col) ω) 0 - 2 * ∑ j ∈ S,
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)))
      = (∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c) * max (Pf (rC a c c (c * m) col) ω) 0)
        - ∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c) * (2 * ∑ j ∈ S,
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  have eSplit2 : (∫ ω in (2 * γ)..1, ((1 - muC a c c (c * m) col (Λ * ω)) / c)
        * (max (-Pf (rC a c c (c * m) col) ω) 0 - 2 * ∑ j ∈ S,
          min (Q (rC a c j (c * m) col) ω) (Q (rC a c (c - j) (c * m) col) ω)))
      = (∫ ω in (2 * γ)..1, ((1 - muC a c c (c * m) col (Λ * ω)) / c)
          * max (-Pf (rC a c c (c * m) col) ω) 0)
        - ∫ ω in (2 * γ)..1, ((1 - muC a c c (c * m) col (Λ * ω)) / c) * (2 * ∑ j ∈ S,
          min (Q (rC a c j (c * m) col) ω) (Q (rC a c (c - j) (c * m) col) ω)) := by
    rw [← intervalIntegral.integral_sub i3 i4]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  rw [eSplit, eSplit2] at T
  -- the self side
  have hS' : γ ^ 2 / ((a:ℝ) * (2 * Λ + 1))
        + (Λ / a) * ((1 - 2 / (a:ℝ)) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / Λ) ^ 2 / 2)
        + RedLin (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) γ
        + BlueOne (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
        + (γ / 2) * ((1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..(Λ / 2), qC a c c (c * m) col s)
      ≤ E Λ (rC a c c (c * m) col)
        + (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ),
            muC a c c (c * m) col (Λ * ω) * max (Pf (rC a c c (c * m) col) ω) 0)
        + (Λ / a) * ∫ ω in (2 * γ)..1,
            (1 - muC a c c (c * m) col (Λ * ω)) * max (-Pf (rC a c c (c * m) col) ω) 0 :=
    Asym.self_G_lt_link_g hμ0 hq0 (by linarith) hΛ200 hΛa hγ0 hγ hδ hbal hY hβs hg hG hE
  have eS : (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ),
        muC a c c (c * m) col (Λ * ω) * max (Pf (rC a c c (c * m) col) ω) 0)
      = ∫ ω in (0:ℝ)..u, (muC a c c (c * m) col (Λ * ω) / c) * max (Pf (rC a c c (c * m) col) ω) 0 := by
    rw [hΛa', ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  have eS2 : (Λ / a) * (∫ ω in (2 * γ)..1,
        (1 - muC a c c (c * m) col (Λ * ω)) * max (-Pf (rC a c c (c * m) col) ω) 0)
      = ∫ ω in (2 * γ)..1, ((1 - muC a c c (c * m) col (Λ * ω)) / c)
          * max (-Pf (rC a c c (c * m) col) ω) 0 := by
    rw [hΛa', ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  have hg0 : 0 ≤ (γ / 2) * ((1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..(Λ / 2), qC a c c (c * m) col s) := by
    have : 0 ≤ ∫ s in (2 * γ)..(Λ / 2), qC a c c (c * m) col s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq0.nonneg s)
    have : (0:ℝ) ≤ 1 - 1 / a := by
      have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
      linarith
    have : 0 ≤ γ / 2 := by linarith
    positivity
  have hRL : RedLin (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) γ
      = (4 / 3) * ∫ s in γ..(2 * γ), rC a c c (c * m) col s * (s - γ) :=
    redlin_eq hμ0 hq0 _ _
  have hBO : BlueOne (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
      = 2 * (1 / Λ) * (1 / Λ - Q (rC a c c (c * m) col) (1 / Λ)) := rfl
  -- the self red error
  set B : ℝ := ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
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
  rw [← hS, ← hB] at heR
  have hE1 : (u / c) * (2 * ∑ j ∈ S,
        min (u - Q (rC a c j (c * m) col) u) (u - Q (rC a c (c - j) (c * m) col) u))
      ≤ 1 / 100 * B := by
    have hu' : 0 ≤ u / c := by positivity
    have s1 := mul_le_mul_of_nonneg_left heR hu'
    have hγa : γ / a ≤ 1 / 200 := by
      rw [div_le_iff₀ ha0]; nlinarith
    rw [huc] at s1 ⊢
    have s2 := mul_le_mul_of_nonneg_right hγa (by positivity : (0:ℝ) ≤ 2 * B)
    linarith
  -- the self blue error, paid by the far part of T₂
  set R : ℝ := 2 * ∑ j ∈ S, Q (fmC a c m col σ j) 1 with hR
  have heB := eB_le_red (m := m) (c := c) (h := h) (a := a) σ col 1
  rw [← hS, ← hR] at heB
  have hk0 : 0 ≤ (1 - 2 * γ) / c := by
    have : 0 ≤ 1 - 2 * γ := by linarith
    positivity
  have hEB : ((1 - 2 * γ) / c) * (2 * ∑ j ∈ S,
        min (Q (rC a c j (c * m) col) 1) (Q (rC a c (c - j) (c * m) col) 1))
      ≤ ((1 - 2 * γ) / c) * R := mul_le_mul_of_nonneg_left heB hk0
  -- AM–GM against half the deficit
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj =>
      Q_nonneg (hf j hj) (show (0:ℝ) ≤ 1 by norm_num)))
  have hAM : ((1 - 2 * γ) / c) * R
      ≤ 1 / 2 * ((Λ / a) * ((1 - 2 / (a:ℝ)) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / Λ) ^ 2 / 2))
        + 2 * R ^ 2 / c := by
    rw [hΛa']
    set δ := 1 / 2 - γ with hδdef
    have hδ0 : 0 ≤ δ := by linarith
    have e1 : 2 * (1 / 2 - γ) - (1 / 2 - γ) / Λ = δ * (2 - 1 / Λ) := by rw [← hδdef]; ring
    have e2 : 1 - 2 * γ = 2 * δ := by rw [hδdef]; ring
    rw [e1, e2]
    have hiΛ : 1 / Λ ≤ 1 / 200 := by
      rw [div_le_div_iff₀ hΛ0 (by norm_num)]; linarith
    have hiΛ0 : 0 ≤ 1 / Λ := by positivity
    have h2a : 2 / (a:ℝ) ≤ 1 / 100 := by rw [div_le_iff₀ ha0]; linarith
    have hK : 2 ≤ (1 - 2 / (a:ℝ)) * (2 - 1 / Λ) ^ 2 := by
      have k1 : (2 - 1 / 200 : ℝ) ^ 2 ≤ (2 - 1 / Λ) ^ 2 := by
        apply pow_le_pow_left₀ (by norm_num); linarith
      have k2 : (1 - 1 / 100 : ℝ) * (2 - 1 / 200) ^ 2 ≤ (1 - 2 / (a:ℝ)) * (2 - 1 / Λ) ^ 2 :=
        mul_le_mul (by linarith) k1 (by positivity) (by linarith)
      norm_num at k2 ⊢; linarith
    have hsq : 2 * δ * R ≤ δ ^ 2 / 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (δ - 2 * R)]
    have hD : δ ^ 2 / 2 ≤ 1 / 2 * ((1 - 2 / (a:ℝ)) * (δ * (2 - 1 / Λ)) ^ 2 / 2) := by
      have : (1 - 2 / (a:ℝ)) * (δ * (2 - 1 / Λ)) ^ 2 = ((1 - 2 / (a:ℝ)) * (2 - 1 / Λ) ^ 2) * δ ^ 2 := by
        ring
      rw [this]; nlinarith [sq_nonneg δ]
    have hc0' : 0 < (c:ℝ) := hc0
    have l : (2 * δ / c) * R = (2 * δ * R) / c := by ring
    have r : 1 / 2 * (1 / (c:ℝ) * ((1 - 2 / (a:ℝ)) * (δ * (2 - 1 / Λ)) ^ 2 / 2)) + 2 * R ^ 2 / c
        = (1 / 2 * ((1 - 2 / (a:ℝ)) * (δ * (2 - 1 / Λ)) ^ 2 / 2) + 2 * R ^ 2) / c := by ring
    rw [l, r]
    apply div_le_div_of_nonneg_right _ hc0'.le
    linarith
  -- the pair side
  have hP : ∀ ω ∈ Icc γ (2 * γ), Pf (rC a c c (c * m) col) ω
      = (2 * γ - ω) - 2 * (γ - Q (rC a c c (c * m) col) ω) := fun ω _ => by unfold Pf; ring
  have hρ0 : ∀ ω ∈ Icc γ (2 * γ), 0 ≤ γ - Q (rC a c c (c * m) col) ω := fun ω hω => by
    have := Q_mono hrc hω.2; linarith
  have hρD : ∀ ω ∈ Icc γ (2 * γ), γ - Q (rC a c c (c * m) col) ω ≤ 2 * γ - ω := fun ω hω => by
    have := Q_lip hrc hω.2; linarith
  have iρ : IntervalIntegrable (fun ω => γ - Q (rC a c c (c * m) col) ω) volume γ (2 * γ) :=
    (continuous_const.sub (continuous_Q hrc)).intervalIntegrable _ _
  have PS := pair_side_odd (m := m) hco hch hca ha2 hm hh (by linarith) col σ
    (ρ := fun ω => γ - Q (rC a c c (c * m) col) ω) (γ := γ) (mm := 2 * γ) (x₁ := x₁)
    (by linarith) (by linarith) hx₁0 hx₁ (by linarith) (by linarith) le_rfl iρ hlow hP hρ0 hρD
    hε hQf hX2
  beta_reduce at PS
  rw [← hB] at PS
  have hrho := rho_redlin hrc (by linarith) (by linarith) le_rfl hbal
  rw [← hΛ] at T E1a E1b PS
  rw [← hS] at PS
  linarith only [T, E1a, E1b, hE1, hS', eS, eS2, hg0, hRL, hBO, PS, hrho, hEB, hAM]

end AxayCO
