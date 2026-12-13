/-
  AxayCZ.SOEvenH1b — the even chain for every `h ≥ 1` (so every even `c ≥ 2`, `c = 2` included):
  `even_total_ge'`, `even_total_lt'` are `even_total_ge`, `even_total_lt` with the pair side
  `pair_side_even_ge'`, `pair_side_even_lt'` (`SOEvenH1`), which also cover `h = 1`.
-/
import AxayCZ.SOEvenH1
import AxayCZ.SOEvenMin4

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
theorem even_total_ge' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hhh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (ha800 : (800:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
    (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hbal : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2),
        avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) ≤ γ / 8)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) 1 ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6),
        2 * (t - ε₁) ≤ -(Pf (rC a c c (c * m) col) (1 + t) + Pf (rC a c h (c * m) col) (1 + t))) :
    2 * γ ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c))
        + ((c:ℝ) - 2) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (a + c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) / (a + c)) / c) ^ 2 / 2))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hh : 1 ≤ h := by omega
  have hc1N : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc1N
  have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh2R : (1:ℝ) ≤ h := by exact_mod_cast hhh
  have hc4 : (2:ℝ) ≤ c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 _ col
  have hμ0 : Col (muC a c c (c * m) col) := col_muC a c _ _ col
  have hq0 : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hμ1 : Col (muC a c h (c * m) col) := col_muC a c _ _ col
  have hq1 : Col (qC a c h (c * m) col) := col_qC hco hh (by omega) hca ha2 _ col
  set rb := rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) with hrb
  have hrb' : rb = avg (rC a c c (c * m) col) (rC a c h (c * m) col) := by
    rw [hrb, AxayC2.rd_avg]; rfl
  have hrbC : Col rb := Col.rd ha1 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1)
  have hQb : ∀ ω, Q rb ω = (Q (rC a c c (c * m) col) ω + Q (rC a c h (c * m) col) ω) / 2 :=
    fun ω => by rw [hrb']; exact Q_avg hrc hrh ω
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
  have T := tot_ge_splitA2E (m := m) hco hch hh hca ha2 hm col hu0 hu1 le_rfl
  dsimp only at T
  rw [intervalIntegral.integral_same, add_zero] at T
  have E1 := self_errE (m := m) hco hch hh hca ha2 col hu0
  dsimp only at E1
  -- integrability on [0, u]
  set Ps : ℝ → ℝ := fun ω => (2 * Q (rC a c c (c * m) col) ω - ω)
      + (2 * Q (rC a c h (c * m) col) ω - ω) with hPs
  have cP : Continuous fun ω => max (Ps ω) 0 :=
    ((((continuous_const.mul (continuous_Q hrc)).sub continuous_id).add
      ((continuous_const.mul (continuous_Q hrh)).sub continuous_id))).max continuous_const
  have cpair : ∀ j ∈ Finset.Ico 1 h, 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have ceR : Continuous fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω) :=
    continuous_const.mul (continuous_finsetSum _ (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact (continuous_id.sub (continuous_Q (col_rC hco h1 h2 hca ha2 (c * m) col))).min
        (continuous_id.sub (continuous_Q (col_rC hco h3 h4 hca ha2 (c * m) col)))))
  have iμ : IntervalIntegrable (fun ω => (muC a c c (c * m) col (Λ * ω)
      + muC a c h (c * m) col (Λ * ω)) / c) volume 0 u :=
    ((ii_col (col_scale hμ0 Λ) 0 u).add (ii_col (col_scale hμ1 Λ) 0 u)).div_const _
  have i1 := iμ.mul_continuousOn cP.continuousOn
  have i2 := iμ.mul_continuousOn ceR.continuousOn
  have eSplit : (∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c)
        * (max (Ps ω) 0 - 2 * ∑ j ∈ Finset.Ico 1 h,
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)))
      = (∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c) * max (Ps ω) 0)
        - ∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c) * (2 * ∑ j ∈ Finset.Ico 1 h,
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  rw [eSplit] at T
  -- the self side (weight 2)
  have hS := AxayC2.self_G_ge_link_evenK_g hμ0 hq0 hμ1 hq1 (a := (a:ℝ)) (L := Λ) (k := 2)
    (by linarith) (by linarith) (by norm_num) le_rfl hΛa (by linarith) hbal hY hβs hg
  rw [← hrb] at hS
  have eE2 : E2 Λ (rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col))
      (rd (a:ℝ) (muC a c h (c * m) col) (qC a c h (c * m) col))
      = E2 Λ (rC a c c (c * m) col) (rC a c h (c * m) col) := rfl
  rw [eE2] at hS
  have eS : 2 * (2 * (Λ / a) * ∫ ω in (0:ℝ)..(γ / Λ),
        avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω) * max (Pf rb ω) 0)
      = ∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c) * max (Ps ω) 0 := by
    rw [hΛa', ← hu, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro ω _
    have eP : Pf rb ω = Ps ω / 2 := by
      unfold Pf; rw [hQb]; simp only [hPs]; ring
    have eM : max (Ps ω / 2) 0 = max (Ps ω) 0 / 2 := by
      rcases le_total 0 (Ps ω) with hp | hp
      · rw [max_eq_left (by linarith), max_eq_left hp]
      · rw [max_eq_right (by linarith), max_eq_right hp]; ring
    simp only [avg]
    rw [eP, eM]; field_simp
  have hg0 : 0 ≤ γ * ((1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..(Λ / 2),
      avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) := by
    have h2γ : 2 * γ ≤ Λ / 2 := by linarith
    have : 0 ≤ ∫ s in (2 * γ)..(Λ / 2), avg (qC a c c (c * m) col) (qC a c h (c * m) col) s :=
      intervalIntegral.integral_nonneg h2γ (fun s _ => (Col.avg hq0 hq1).nonneg s)
    have : (0:ℝ) ≤ 1 - 1 / a := by
      have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
      linarith
    have : 0 ≤ γ := by linarith
    positivity
  have hRL : RedLin (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) γ
      = (4 / 3) * ∫ s in γ..(2 * γ), rb s * (s - γ) :=
    redlin_eq (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) _ _
  have hBO : 2 * BlueOne (a:ℝ) Λ (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col))
      = 2 * (1 / Λ) * (1 / Λ - Q (rC a c c (c * m) col) (1 / Λ))
        + 2 * (1 / Λ) * (1 / Λ - Q (rC a c h (c * m) col) (1 / Λ)) := by
    show 2 * (2 * (1 / Λ) * (1 / Λ - Q rb (1 / Λ))) = _
    rw [hQb]; ring
  have hconst := self_const_even (γ := γ) ha0 hc0
  rw [← hΛ] at hconst
  -- the self red error
  set B : ℝ := ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j hj => by
    have hpl := plC_memE hch σ hj
    have := Q_nonneg (col_muC a c (plC c σ j) (c * m) col).compl (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (col_qC hco hpl.1 hpl.2 hca ha2 (c * m) col).compl
      (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have : (0:ℝ) ≤ 1 - 1 / a := by
      have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
      linarith
    show 0 ≤ 1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qC a c (plC c σ j) (c * m) col x) (3 / 4)
    positivity)
  have heR := eR_le_betaE (m := m) hco hch hca ha2 col σ hu34
  rw [← hB] at heR
  have hE1 : (2 * u / c) * (2 * ∑ j ∈ Finset.Ico 1 h,
        min (u - Q (rC a c j (c * m) col) u) (u - Q (rC a c (c - j) (c * m) col) u))
      ≤ 1 / 100 * B := by
    have hu' : 0 ≤ 2 * u / c := by positivity
    have s1 := mul_le_mul_of_nonneg_left heR hu'
    have e2 : 2 * u / c = 2 * (γ / a) := by rw [← huc]; ring
    have hγa : γ / a ≤ 1 / 800 := by
      rw [div_le_iff₀ ha0]; nlinarith
    rw [e2] at s1
    have s2 := mul_le_mul_of_nonneg_right hγa (by positivity : (0:ℝ) ≤ 4 * B)
    nlinarith
  -- ρ and the pair side
  set ρ : ℝ → ℝ := fun ω => γ - Q rb ω with hρd
  have hP : ∀ ω ∈ Icc γ (1:ℝ), (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
      = (2 * γ - ω) - 2 * ρ ω := fun ω _ => by
    simp only [hρd]; unfold Pf; rw [hQb]; ring
  have hρ0 : ∀ ω ∈ Icc γ (1:ℝ), 0 ≤ ρ ω := fun ω hω => by
    have := Q_mono hrbC (show ω ≤ 2 * γ by linarith [hω.2]); simp only [hρd]; linarith
  have hρD : ∀ ω ∈ Icc γ (1:ℝ), ρ ω ≤ 2 * γ - ω := fun ω hω => by
    have := Q_lip hrbC (show ω ≤ 2 * γ by linarith [hω.2]); simp only [hρd]; linarith
  have cρ : Continuous ρ := continuous_const.sub (continuous_Q hrbC)
  have iρ : IntervalIntegrable ρ volume γ 1 := cρ.intervalIntegrable _ _
  have PS := pair_side_even_ge' (m := m) hco hch hca ha2 hhh ha200 col σ (ρ := ρ)
    hx₁0 hx₁ hx₁γ hγ hγ1 iρ hlow hP hρ0 hρD hε hQf hX2 hε₁0 hε₁ hXr
  rw [← hB] at PS
  have hrho := rho_redlin hrbC (by linarith) (by linarith : γ ≤ 1) (by linarith) hbal
  have ht0 : (c:ℝ) / (a + c) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have htail := rho_tail (γ := γ) (t := (c:ℝ) / (a + c)) cρ hρ0
    (fun x y hx hxy hy => by
      have := Q_mono hrbC hxy; simp only [hρd]; linarith)
    (by positivity) (by linarith)
  rw [← hΛ] at T E1 PS
  linarith only [T, E1, hE1, hS, eS, hg0, hRL, hBO, PS, hrho, htail, hconst]


set_option maxHeartbeats 8000000 in
theorem even_total_lt' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hhh : h = 1 ∨ 3 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (ha800 : (800:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
    (hγ0 : 2 / 5 ≤ γ) (hγ : γ < 1 / 2) (hδ : 1 / 2 - γ ≤ γ / 12)
    (hbal : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2),
        avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) ≤ γ / 8)
    (hG : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) ≤ γ + 1)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) (2 * γ) ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - ε₁)
        ≤ -(Pf (rC a c c (c * m) col) (2 * γ + t) + Pf (rC a c h (c * m) col) (2 * γ + t)))
    (hneg : ∀ ω ∈ Icc (2 * γ) 1, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0) :
    2 * γ ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c))
        + 2 * (((a:ℝ) / c / a) * ((1 - 2 / (a:ℝ)) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / ((a:ℝ) / c)) ^ 2 / 2))
        + ((c:ℝ) - 2) / 2 * ((c:ℝ) * (2 * γ) ^ 2 / ((a:ℝ) * (a + c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * (2 * γ) / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) * (2 * γ) / (a + c)) / c) ^ 2 / 2))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hh : 1 ≤ h := by omega
  have hc1N : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc1N
  have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh2R : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hc4 : (2:ℝ) ≤ c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 _ col
  have hμ0 : Col (muC a c c (c * m) col) := col_muC a c _ _ col
  have hq0 : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hμ1 : Col (muC a c h (c * m) col) := col_muC a c _ _ col
  have hq1 : Col (qC a c h (c * m) col) := col_qC hco hh (by omega) hca ha2 _ col
  set rb := rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) with hrb
  have hrb' : rb = avg (rC a c c (c * m) col) (rC a c h (c * m) col) := by
    rw [hrb, AxayC2.rd_avg]; rfl
  have hrbC : Col rb := Col.rd ha1 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1)
  have hQb : ∀ ω, Q rb ω = (Q (rC a c c (c * m) col) ω + Q (rC a c h (c * m) col) ω) / 2 :=
    fun ω => by rw [hrb']; exact Q_avg hrc hrh ω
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
  have hu2 : u ≤ 2 * γ := by linarith
  -- the split, cut at `2γ`
  have T := tot_ge_splitA3E (m := m) hco hch hh hca ha2 hm col hu0 hu2 (by linarith : 2 * γ ≤ 1)
    (v0 := 2 * γ) (by linarith) (by linarith)
  dsimp only at T
  have E1 := self_errE (m := m) hco hch hh hca ha2 col hu0
  dsimp only at E1
  -- integrability on [0, u]
  set Ps : ℝ → ℝ := fun ω => (2 * Q (rC a c c (c * m) col) ω - ω)
      + (2 * Q (rC a c h (c * m) col) ω - ω) with hPs
  have cP : Continuous fun ω => max (Ps ω) 0 :=
    ((((continuous_const.mul (continuous_Q hrc)).sub continuous_id).add
      ((continuous_const.mul (continuous_Q hrh)).sub continuous_id))).max continuous_const
  have cpair : ∀ j ∈ Finset.Ico 1 h, 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have ceR : Continuous fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω) :=
    continuous_const.mul (continuous_finsetSum _ (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact (continuous_id.sub (continuous_Q (col_rC hco h1 h2 hca ha2 (c * m) col))).min
        (continuous_id.sub (continuous_Q (col_rC hco h3 h4 hca ha2 (c * m) col)))))
  have iμ : IntervalIntegrable (fun ω => (muC a c c (c * m) col (Λ * ω)
      + muC a c h (c * m) col (Λ * ω)) / c) volume 0 u :=
    ((ii_col (col_scale hμ0 Λ) 0 u).add (ii_col (col_scale hμ1 Λ) 0 u)).div_const _
  have i1 := iμ.mul_continuousOn cP.continuousOn
  have i2 := iμ.mul_continuousOn ceR.continuousOn
  have eSplit : (∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c)
        * (max (Ps ω) 0 - 2 * ∑ j ∈ Finset.Ico 1 h,
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)))
      = (∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c) * max (Ps ω) 0)
        - ∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c) * (2 * ∑ j ∈ Finset.Ico 1 h,
          min (ω - Q (rC a c j (c * m) col) ω) (ω - Q (rC a c (c - j) (c * m) col) ω)) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    apply intervalIntegral.integral_congr; intro ω _; simp only; ring
  rw [eSplit] at T
  -- the self side (weight 2), with the deficit
  have hS := AxayC2.self_G_lt_link_evenK_gE hμ0 hq0 hμ1 hq1 (a := (a:ℝ)) (L := Λ) (k := 2)
    (by linarith) hΛ200 (by norm_num) le_rfl hΛa hγ0 hγ hδ hbal hY hβs hg hG
  rw [← hrb] at hS
  have eE2 : E2 Λ (rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col))
      (rd (a:ℝ) (muC a c h (c * m) col) (qC a c h (c * m) col))
      = E2 Λ (rC a c c (c * m) col) (rC a c h (c * m) col) := rfl
  rw [eE2] at hS
  have eS : 2 * (2 * (Λ / a) * ∫ ω in (0:ℝ)..(γ / Λ),
        avg (muC a c c (c * m) col) (muC a c h (c * m) col) (Λ * ω) * max (Pf rb ω) 0)
      = ∫ ω in (0:ℝ)..u, ((muC a c c (c * m) col (Λ * ω)
          + muC a c h (c * m) col (Λ * ω)) / c) * max (Ps ω) 0 := by
    rw [hΛa', ← hu, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro ω _
    have eP : Pf rb ω = Ps ω / 2 := by
      unfold Pf; rw [hQb]; simp only [hPs]; ring
    have eM : max (Ps ω / 2) 0 = max (Ps ω) 0 / 2 := by
      rcases le_total 0 (Ps ω) with hp | hp
      · rw [max_eq_left (by linarith), max_eq_left hp]
      · rw [max_eq_right (by linarith), max_eq_right hp]; ring
    simp only [avg]
    rw [eP, eM]; field_simp
  -- the self blue term on [2γ, 1]
  set eB : ℝ → ℝ := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      max (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω) 0 with heB
  set RP : ℝ → ℝ := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω with hRP
  set Yb : ℝ → ℝ := fun ω => (BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω)
      - (RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω) with hYb
  have eYb : ∀ ω, Yb ω = -Ps ω := by
    intro ω
    have h1 := RR_sub_BB hrc ω
    have h2 := RR_sub_BB hrh ω
    simp only [hYb, hPs]; unfold Pf at h1 h2; linarith
  have ceB : Continuous eB := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact ((continuous_Q (col_rC hco h1 h2 hca ha2 (c * m) col)).add
        (continuous_Q (col_rC hco h3 h4 hca ha2 (c * m) col)) |>.sub continuous_id).max
          (continuous_const (y := (0:ℝ)))))
  have cPs : Continuous Ps :=
    (((continuous_const.mul (continuous_Q hrc)).sub continuous_id).add
      ((continuous_const.mul (continuous_Q hrh)).sub continuous_id))
  have mRP : Measurable RP := Finset.measurable_sum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (measurable_RRx (col_rC hco h1 h2 hca ha2 (c * m) col)
      (col_rC hco h3 h4 hca ha2 (c * m) col)).const_mul 2)
  have heRP : ∀ ω, 0 ≤ ω → 0 ≤ eB ω ∧ eB ω ≤ RP ω := by
    intro ω hω
    constructor
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => le_max_right _ _))
    · simp only [heB, hRP]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      have k1 := RRx_ge (col_rC hco h1 h2 hca ha2 (c * m) col) (col_rC hco h3 h4 hca ha2 (c * m) col) hω
      have k2 := RRx_nonneg (col_rC hco h1 h2 hca ha2 (c * m) col) (col_rC hco h3 h4 hca ha2 (c * m) col) hω
      have : max (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω) 0
          ≤ RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := max_le k1 k2
      linarith
  have i2γ : (2 * γ) ≤ 1 := by linarith
  have iB1 : IntervalIntegrable (fun ω => ((2 - muC a c c (c * m) col (Λ * ω)
      - muC a c h (c * m) col (Λ * ω)) / c) * max (-Ps ω - eB ω) 0) volume (2 * γ) 1 := by
    have iw : IntervalIntegrable (fun ω => (2 - muC a c c (c * m) col (Λ * ω)
        - muC a c h (c * m) col (Λ * ω)) / c) volume (2 * γ) 1 :=
      ((intervalIntegrable_const.sub (ii_col (col_scale hμ0 Λ) _ _)).sub
        (ii_col (col_scale hμ1 Λ) _ _)).div_const _
    exact iw.mul_continuousOn ((cPs.neg.sub ceB).max continuous_const).continuousOn
  have iB2 : IntervalIntegrable (fun ω => min (max (Yb ω) 0) (RP ω)) volume (2 * γ) 1 := by
    have mYb : Measurable Yb := by
      have : Yb = fun ω => -Ps ω := funext eYb
      rw [this]; exact cPs.neg.measurable
    refine ii_of_bound_on ((mYb.max measurable_const).min mRP) i2γ (C := 2) (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have k0 : 0 ≤ min (max (Yb ω) 0) (RP ω) :=
      le_min (le_max_right _ _) ((heRP ω hω0).1.trans (heRP ω hω0).2)
    rw [abs_of_nonneg k0]
    refine (min_le_left _ _).trans (max_le ?_ (by norm_num))
    rw [eYb]; simp only [hPs]
    have := Q_nonneg hrc hω0; have := Q_nonneg hrh hω0
    linarith [hω.2]
  have iBL : IntervalIntegrable (fun ω => 2 * (Λ / a) * ((1 - avg (muC a c c (c * m) col)
      (muC a c h (c * m) col) (Λ * ω)) * max (-Pf rb ω) 0)) volume (2 * γ) 1 := by
    have cPf : Continuous fun ω => max (-Pf rb ω) 0 := by
      unfold Pf; exact (((continuous_const.mul (continuous_Q hrbC)).sub continuous_id).neg).max
        continuous_const
    exact ((ii_col (col_scale (Col.avg hμ0 hμ1) Λ).compl _ _).mul_continuousOn
      cPf.continuousOn).const_mul _
  have hblue : 2 * ((Λ / a) * ∫ ω in (2 * γ)..1, (1 - avg (muC a c c (c * m) col)
        (muC a c h (c * m) col) (Λ * ω)) * max (-Pf rb ω) 0)
      ≤ (∫ ω in (2 * γ)..1, ((2 - muC a c c (c * m) col (Λ * ω)
          - muC a c h (c * m) col (Λ * ω)) / c) * max (-Ps ω - eB ω) 0)
        + 1 / (h:ℝ) * ∫ ω in (2 * γ)..1, min (max (Yb ω) 0) (RP ω) := by
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add iB1 (iB2.const_mul _)]
    apply intervalIntegral.integral_mono_on i2γ iBL (iB1.add (iB2.const_mul _))
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have hM0 := (col_muC a c c (c * m) col).nonneg (Λ * ω)
    have hM1 := (col_muC a c c (c * m) col).le_one (Λ * ω)
    have hH0 := (col_muC a c h (c * m) col).nonneg (Λ * ω)
    have hH1 := (col_muC a c h (c * m) col).le_one (Λ * ω)
    have hw0 : 0 ≤ (2 - muC a c c (c * m) col (Λ * ω) - muC a c h (c * m) col (Λ * ω)) / c := by
      apply div_nonneg _ hc0.le; linarith
    have hwK : (2 - muC a c c (c * m) col (Λ * ω) - muC a c h (c * m) col (Λ * ω)) / c
        ≤ 1 / (h:ℝ) := by
      rw [div_le_div_iff₀ hc0 (by linarith), hcR]; nlinarith
    have k := blue_pt_even (P := Ps ω) hw0 hwK (heRP ω hω0).1 (heRP ω hω0).2
    have eP : Pf rb ω = Ps ω / 2 := by
      unfold Pf; rw [hQb]; simp only [hPs]; ring
    have eM : max (-(Ps ω / 2)) 0 = max (-Ps ω) 0 / 2 := by
      rcases le_total 0 (-Ps ω) with hp | hp
      · rw [max_eq_left (by linarith), max_eq_left hp]; ring
      · rw [max_eq_right (by linarith), max_eq_right hp]; ring
    have eL : 2 * (Λ / a) * ((1 - avg (muC a c c (c * m) col)
        (muC a c h (c * m) col) (Λ * ω)) * max (-Pf rb ω) 0)
        = (2 - muC a c c (c * m) col (Λ * ω) - muC a c h (c * m) col (Λ * ω)) / c
          * (max (-Ps ω) 0 / 2) := by
      rw [eP, eM, hΛa']; simp only [avg]; field_simp; ring
    rw [eL, eYb]
    exact k
  have hg0 : 0 ≤ γ * ((1 - 1 / (a:ℝ)) * ∫ s in (2 * γ)..(Λ / 2),
      avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) := by
    have h2γ : 2 * γ ≤ Λ / 2 := by linarith
    have : 0 ≤ ∫ s in (2 * γ)..(Λ / 2), avg (qC a c c (c * m) col) (qC a c h (c * m) col) s :=
      intervalIntegral.integral_nonneg h2γ (fun s _ => (Col.avg hq0 hq1).nonneg s)
    have : (0:ℝ) ≤ 1 - 1 / a := by
      have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
      linarith
    have : 0 ≤ γ := by linarith
    positivity
  have hRL : RedLin (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) γ
      = (4 / 3) * ∫ s in γ..(2 * γ), rb s * (s - γ) :=
    redlin_eq (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) _ _
  have hBO : 2 * BlueOne (a:ℝ) Λ (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col))
      = 2 * (1 / Λ) * (1 / Λ - Q (rC a c c (c * m) col) (1 / Λ))
        + 2 * (1 / Λ) * (1 / Λ - Q (rC a c h (c * m) col) (1 / Λ)) := by
    show 2 * (2 * (1 / Λ) * (1 / Λ - Q rb (1 / Λ))) = _
    rw [hQb]; ring
  have hconst := self_const_even (γ := γ) ha0 hc0
  rw [← hΛ] at hconst
  -- the self red error
  set B : ℝ := ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j hj => by
    have hpl := plC_memE hch σ hj
    have := Q_nonneg (col_muC a c (plC c σ j) (c * m) col).compl (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have := Q_nonneg (col_qC hco hpl.1 hpl.2 hca ha2 (c * m) col).compl
      (show (0:ℝ) ≤ 3 / 4 by norm_num)
    have : (0:ℝ) ≤ 1 - 1 / a := by
      have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
      linarith
    show 0 ≤ 1 / (a:ℝ) * Q (fun x => 1 - muC a c (plC c σ j) (c * m) col x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qC a c (plC c σ j) (c * m) col x) (3 / 4)
    positivity)
  have heR := eR_le_betaE (m := m) hco hch hca ha2 col σ hu34
  rw [← hB] at heR
  have hE1 : (2 * u / c) * (2 * ∑ j ∈ Finset.Ico 1 h,
        min (u - Q (rC a c j (c * m) col) u) (u - Q (rC a c (c - j) (c * m) col) u))
      ≤ 1 / 100 * B := by
    have hu' : 0 ≤ 2 * u / c := by positivity
    have s1 := mul_le_mul_of_nonneg_left heR hu'
    have e2 : 2 * u / c = 2 * (γ / a) := by rw [← huc]; ring
    have hγa : γ / a ≤ 1 / 800 := by
      rw [div_le_iff₀ ha0]; nlinarith
    rw [e2] at s1
    have s2 := mul_le_mul_of_nonneg_right hγa (by positivity : (0:ℝ) ≤ 4 * B)
    nlinarith
  -- ρ and the pair side
  set ρ : ℝ → ℝ := fun ω => γ - Q rb ω with hρd
  have hP : ∀ ω ∈ Icc γ (2 * γ), (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2
      = (2 * γ - ω) - 2 * ρ ω := fun ω _ => by
    simp only [hρd]; unfold Pf; rw [hQb]; ring
  have hρ0 : ∀ ω ∈ Icc γ (2 * γ), 0 ≤ ρ ω := fun ω hω => by
    have := Q_mono hrbC hω.2; simp only [hρd]; linarith
  have hρD : ∀ ω ∈ Icc γ (2 * γ), ρ ω ≤ 2 * γ - ω := fun ω hω => by
    have := Q_lip hrbC hω.2; simp only [hρd]; linarith
  have cρ : Continuous ρ := continuous_const.sub (continuous_Q hrbC)
  have iρ : IntervalIntegrable ρ volume γ (2 * γ) := cρ.intervalIntegrable _ _
  have PS := pair_side_even_lt' (m := m) hco hch hca ha2 hhh ha200 col σ (ρ := ρ)
    hx₁0 hx₁ hx₁γ (by linarith) le_rfl (by linarith) (by linarith) (by linarith) iρ hlow hP hρ0 hρD
    hneg hε hQf hX2 hε₁0 hε₁ hXr
  rw [← hB] at PS
  have hrho := rho_redlin hrbC (by linarith) (by linarith : γ ≤ 2 * γ) le_rfl hbal
  have ht0 : (c:ℝ) * (2 * γ) / (a + c) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have htail := rho_tailM (γ := γ) (mm := 2 * γ) (t := (c:ℝ) * (2 * γ) / (a + c)) cρ hρ0
    (fun x y hx hxy hy => by
      have := Q_mono hrbC hxy; simp only [hρd]; linarith)
    (by positivity) (by linarith)
  rw [← hΛ] at T E1 PS
  linarith only [T, E1, hE1, hS, eS, hblue, hg0, hRL, hBO, PS, hrho, htail, hconst]


theorem even_final_ge' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hhh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (ha800 : (800:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
    (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hbal : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2),
        avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) ≤ γ / 8)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) 1 ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6),
        2 * (t - ε₁) ≤ -(Pf (rC a c c (c * m) col) (1 + t) + Pf (rC a c h (c * m) col) (1 + t))) :
    ((c:ℝ) - 1) * c / (2 * a * (a + c)) - 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have h1 := even_total_ge' hco hch hca ha2 hm hhh ha200 ha800 col σ hγ hγ1 hbal hY hβs hg hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr
  have h2 := evenGE_ge (a := a) hch (by omega) hca hγ
  linarith


theorem even_final_lt_all' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hhh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (ha800 : (800:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
    (hγ0 : 2 / 5 ≤ γ) (hγ : γ < 1 / 2) (hδ : 1 / 2 - γ ≤ γ / 12)
    (hbal : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2),
        avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) ≤ γ / 8)
    (hG : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) ≤ γ + 1)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) (2 * γ) ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - ε₁)
        ≤ -(Pf (rC a c c (c * m) col) (2 * γ + t) + Pf (rC a c h (c * m) col) (2 * γ + t)))
    (hneg : ∀ ω ∈ Icc (2 * γ) 1, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0) :
    ((c:ℝ) - 1) * c / (2 * a * (a + c)) - (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) - 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have k1 := even_total_lt' hco hch hca ha2 hm (Or.inl (by omega)) ha200 ha800 col σ hγ0 hγ hδ hbal hY hβs hg hG hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr hneg
    have k2 := evenLT_ge (a := a) hch hhh ha200 (by linarith) hγ.le
    linarith
  · exact even_final_lt_all hco hch hca ha2 hm h2 ha200 col σ hγ0 hγ hδ hbal hY hβs hg hG hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr hneg

end AxayCO
