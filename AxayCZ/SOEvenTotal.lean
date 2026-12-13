/-
  AxayCZ.SOEvenTotal — the whole lower bound for even `c = 2h` (`h ≥ 2`), balance point `γ ≥ ½`.
  * `tot_ge_splitA2E`: decomposition (A) with the pair blue kept on `[1, Λ]` together with the
    even T₃ split.
  * `self_errE`, `eR_le_betaE`: the self red error in pair units (even c).
  * `rho_tail`: `2∫_{1−t₀}^1 ρ ≤ (4/3)∫_γ^1 ρ` for a nonnegative nonincreasing `ρ`.
  * `even_total_ge`: twice the weight-2 self chain (`self_G_ge_link_evenK_g`, `k = 2`, `L = Λ`)
    and the even pair side (`pair_side_even_ge`) give
      `2γ²c/(a(a+c)) + ((c−2)/2)·c/(a(a+c)) − (second order) ≤ JOC + ΣJPC`.
-/
import AxayCZ.SOPairSideE
import AxayCZ.SOEvenK
import AxayCZ.SOSelfSide
import AxayCZ.SODecompE2
import AxayCZ.SODecompE3

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

theorem tot_ge_splitA2E (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let rc := rC a c c M col
    let rh := rC a c h M col
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let RS := fun ω => RR rc ω + RR rh ω
    let BS := fun ω => BB rc ω + BB rh ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let Ps := fun ω => (2 * Q rc ω - ω) + (2 * Q rh ω - ω)
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    2 * E2 Λ rc rh
      + (∫ ω in (0:ℝ)..1, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω))
      + (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * (max (Ps ω) 0 - eR ω))
      + (∫ ω in v..1, ((2 - μ c ω - μ h ω) / c) * (max (-Ps ω) 0 - eB ω))
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  intro M Λ rc rh μ RS BS RP BP X Ps eR eB
  have D := tot_ge_decompA2E (m := m) hco hch hh hca ha2 col
  have T := T3_intE hco hch hh hca ha2 hm col hu huv hv
  simp only at D T
  have hRB : ∀ ω, RS ω + RP ω - (BS ω + BP ω) = X ω := fun ω => by
    show RR rc ω + RR rh ω + RP ω - (BB rc ω + BB rh ω + BP ω)
      = RRall a c M col ω - BBall a c M col ω
    rw [RRall_pairsE hch hh, BBall_pairsE hch hh]
  have e3 : (∫ ω in (0:ℝ)..1, (ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      = ∫ ω in (0:ℝ)..1, (ccG a c m col ω * max (X ω) 0
        + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_congr; intro ω _
    show ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0
      = ccG a c m col ω * max (X ω) 0 + (1 - ccG a c m col ω) * max (-X ω) 0
    rw [← hRB, neg_sub]
  have eE : 2 * E2 Λ rc rh = ∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω) := (int_min_S rc rh Λ).symm
  rw [eE]
  linarith

/-- the even self red error: `∫₀^u ((μ_c + μ_h)/c)·e_R ≤ (2u/c)·e_R(u)` -/
theorem self_errE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col : ℕ → Bool) {u : ℝ} (hu : 0 ≤ u) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * eR ω) ≤ (2 * u / c) * eR u := by
  intro M Λ μ eR
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hμ : ∀ i, Col (μ i) := fun i => col_scale (col_muC a c i M col) Λ
  have cpair : ∀ j ∈ Finset.Ico 1 h, 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have cQ : ∀ i, 1 ≤ i → i ≤ c → Continuous (Q (rC a c i M col)) := fun i h1 h2 =>
    continuous_Q (hrc i h1 h2)
  have ceR : Continuous eR := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (continuous_id.sub (cQ j h1 h2)).min (continuous_id.sub (cQ (c - j) h3 h4))))
  have mR : ∀ {x y : ℝ}, x ≤ y → eR x ≤ eR y := by
    intro x y hxy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact eR_mono (hrc j h1 h2) (hrc (c - j) h3 h4) hxy)
  have eR0 : ∀ ω, 0 ≤ ω → 0 ≤ eR ω := fun ω hω => mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact le_min (by linarith [Q_le (hrc j h1 h2) hω]) (by linarith [Q_le (hrc (c - j) h3 h4) hω])))
  have i1 : IntervalIntegrable (fun ω => ((μ c ω + μ h ω) / c) * eR ω) volume 0 u :=
    (((ii_col (hμ c) 0 u).add (ii_col (hμ h) 0 u)).div_const _).mul_continuousOn ceR.continuousOn
  have hb := intervalIntegral.integral_mono_on hu i1
    (intervalIntegrable_const (c := (2 / (c:ℝ)) * eR u)) (fun ω hω => by
      have a0 := (hμ c).nonneg ω; have a1 := (hμ c).le_one ω
      have a2 := (hμ h).nonneg ω; have a3 := (hμ h).le_one ω
      have b0 := eR0 ω hω.1; have b1 := mR hω.2
      have : (μ c ω + μ h ω) / c ≤ 2 / c := div_le_div_of_nonneg_right (by linarith) hc0.le
      have : 0 ≤ (μ c ω + μ h ω) / c := div_nonneg (by linarith) hc0.le
      have : 0 ≤ 2 / (c:ℝ) := by positivity
      nlinarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hb
  have e : u * (2 / (c:ℝ) * eR u) = 2 * u / c * eR u := by ring
  linarith

/-- the self red error in pair units (even c): `e_R(u) ≤ 2Σβ` for `0 ≤ u ≤ ¾` -/
lemma eR_le_betaE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col σ : ℕ → Bool) {u : ℝ} (hu : u ≤ 3 / 4) :
    2 * ∑ j ∈ Finset.Ico 1 h,
        min (u - Q (rC a c j (c * m) col) u) (u - Q (rC a c (c - j) (c * m) col) u)
      ≤ 2 * ∑ j ∈ Finset.Ico 1 h,
        (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
          + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) := by
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro j hj
  have hpl := plC_memE hch σ hj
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

/-- a nonnegative nonincreasing `ρ` on `[γ, 1]`: the top piece is small -/
lemma rho_tail {ρ : ℝ → ℝ} {γ t : ℝ} (hρc : Continuous ρ)
    (hρ0 : ∀ ω ∈ Icc γ 1, 0 ≤ ρ ω)
    (hanti : ∀ x y, γ ≤ x → x ≤ y → y ≤ 1 → ρ y ≤ ρ x)
    (ht0 : 0 ≤ t) (ht : t ≤ (2 / 3) * (1 - γ - t)) :
    2 * (∫ ω in (1 - t)..1, ρ ω) ≤ (4 / 3) * ∫ ω in γ..1, ρ ω := by
  have hγt : γ ≤ 1 - t := by nlinarith
  have i := fun x y => hρc.intervalIntegrable (μ := volume) x y
  have h1 : (∫ ω in (1 - t)..1, ρ ω) ≤ t * ρ (1 - t) := by
    have := intervalIntegral.integral_mono_on (by linarith) (i (1 - t) 1)
      (intervalIntegrable_const (c := ρ (1 - t))) (fun ω hω => hanti (1 - t) ω hγt hω.1 hω.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h2 : (1 - t - γ) * ρ (1 - t) ≤ ∫ ω in γ..(1 - t), ρ ω := by
    have := intervalIntegral.integral_mono_on hγt (intervalIntegrable_const (c := ρ (1 - t)))
      (i γ (1 - t)) (fun ω hω => hanti ω (1 - t) hω.1 hω.2 (by linarith))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h3 : 0 ≤ ∫ ω in (1 - t)..1, ρ ω :=
    intervalIntegral.integral_nonneg (by linarith) (fun ω hω => hρ0 ω ⟨by linarith [hω.1], hω.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (i γ (1 - t)) (i (1 - t) 1)
  have hρt : 0 ≤ ρ (1 - t) := hρ0 _ ⟨hγt, by linarith⟩
  have h4 : 2 * t * ρ (1 - t) ≤ (4 / 3) * ((1 - t - γ) * ρ (1 - t)) := by nlinarith
  linarith

lemma self_const_even {a c γ : ℝ} (ha : 0 < a) (hc : 0 < c) :
    2 * (2 * γ ^ 2 / (a * (2 * (a / c) + 2))) = 2 * γ ^ 2 * c / (a * (a + c)) := by
  field_simp

set_option maxHeartbeats 4000000 in
/-- **even c = 2h (h ≥ 2), γ ≥ ½: the whole lower bound.** Twice the weight-2 self chain
  (`self_G_ge_link_evenK_g`, `k = 2`, `L = Λ`) and the even pair side (`pair_side_even_ge`)
  inside `tot_ge_splitA2E` (switches `u = γ/Λ`, `v = 1`). -/
theorem even_total_ge (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh2 : 2 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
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
  have hh2R : (2:ℝ) ≤ h := by exact_mod_cast hh2
  have hc4 : (4:ℝ) ≤ c := by linarith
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
  have PS := pair_side_even_ge (m := m) hco hch hca ha2 hh2 ha200 col σ (ρ := ρ)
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

end AxayCO
