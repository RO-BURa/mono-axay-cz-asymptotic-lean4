/-
  AxayCZ.EvenH1 — (H1) for even c = 2h in the Lean ledger of the class model.

  On the free sums ω > 1 the even ledger density (2/h)·costK + Σ_pairs (costPe + exE) equals
  ν·RRall + (1 − ν)·BBall (`ledger_free_pointE`), so the ledger (2/h)·JK + Σ LPe2 dominates
  ∫ᵤᵛ min(RRall, BBall) on every window 1 < u ≤ v ≤ Λ (`ledger_ge_windowE`).
  The two self classes c and h are controlled through their mean: `AxayC2.far_red_small_even`
  bounds Q(avg r_c r_h) on (Λ/2, Λ], and `AxayPair.H1_integral_sum` needs only that mean.

  `even_H1`: if BBall(x0) ≤ RRall(x0) then the ledger is at least w·(x0 − w − 2M), M = 3/2 + Λ/8.
  `even_H1_window`: from the red-first threshold of the mean self class (`RedFirst` of
  avg(q_c, q_h) at Λ/2 with 0.48 ≤ b ≤ 0.53, as in the first branch of `even_near_full`),
  e + 1/a ≤ 1/25, Λ ≥ 200 and ledger ≤ 1/c, one gets RRall(x0) < BBall(x0) on all of [Λ/2, Λ].
  Prepared with an AI Assistant.
-/
import AxayCZ.OddH1b
import AxayCZ.PairH1Sum
import AxayCZ.PairLedgerE2
import AxayCZ.SOEvenH
import AxayCZ.C2X1

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma sum_mix (s : Finset ℕ) (n K L : ℝ) (f g : ℕ → ℝ) :
    ∑ j ∈ s, (n * (K + f j) + (1 - n) * (L + g j))
      = n * ((s.card : ℝ) * K + ∑ j ∈ s, f j) + (1 - n) * ((s.card : ℝ) * L + ∑ j ∈ s, g j) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

/-- the free-sum density of the even ledger is a ν-mixture of the totals -/
lemma ledger_free_pointE (hch : c = 2 * h) (hh : 1 ≤ h) (M : ℕ) (col : ℕ → Bool) (Λ : ℝ)
    {ν : ℝ → ℝ} (hν : Col ν) {ω : ℝ} (hω : 1 < ω) :
    min (RRall a c M col ω) (BBall a c M col ω)
      ≤ (2 / (h:ℝ)) * AxayCK.costK Λ (avg (muC a c c M col) (muC a c h M col)) ν
          (rC a c c M col) (rC a c h M col) ω
        + ∑ j ∈ Finset.Ico 1 h, (costPe Λ c (muC a c j M col) (muC a c (c - j) M col) ν
          (rC a c c M col) (rC a c h M col) (rC a c j M col) (rC a c (c - j) M col) ω
          + exE Λ c (muC a c c M col) (muC a c h M col) (rC a c j M col) (rC a c (c - j) M col) ω) := by
  have eR := RRall_pairsE (a := a) hch hh M col ω
  have eB := BBall_pairsE (a := a) hch hh M col ω
  have hne : ¬ ω ≤ 1 := not_le.mpr hω
  unfold AxayCK.costK costPe exE
  simp only [hne, ite_false, add_zero]
  rw [sum_mix]
  have hcard : ((Finset.Ico 1 h).card : ℝ) = (h:ℝ) - 1 := by
    rw [Nat.card_Ico, Nat.cast_sub hh, Nat.cast_one]
  rw [hcard]
  have hc : (c:ℝ) = 2 * h := by rw [hch]; push_cast; ring
  have hh0 : (h:ℝ) ≠ 0 := by
    have : (1:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  calc min (RRall a c M col ω) (BBall a c M col ω)
      ≤ ν ω * RRall a c M col ω + (1 - ν ω) * BBall a c M col ω :=
        mix_ge_min (hν.nonneg ω) (hν.le_one ω)
    _ = _ := by
        rw [eR, eB, hc]
        unfold RR2 BB2
        field_simp
        ring

/-- the even ledger dominates the free cost of any window in `(1, Λ]` -/
theorem ledger_ge_windowE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {u v : ℝ} (hu : 1 < u) (huv : u ≤ v)
    (hv : v ≤ (a:ℝ) / c) :
    ∫ ω in u..v, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω)
      ≤ (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hX0 : (0:ℝ) ≤ Λ := by positivity
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  have hhh := hrc h hh (by omega)
  set G : ℕ → ℝ → ℝ := fun j ω => costPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
      (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col) ω
    + exE Λ c (muC a c c (c * m) col) (muC a c h (c * m) col) (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col) ω with hG
  set K : ℝ → ℝ := AxayCK.costK Λ (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) with hK
  set F : ℝ → ℝ := fun ω => (2 / (h:ℝ)) * K ω + ∑ j ∈ Finset.Ico 1 h, G j ω with hF
  have iK : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable K volume x y := fun x y hx hxy =>
    AxayCK.ii_cost2K (Col.avg (hμ c) (hμ h)) hν hcc hhh hx hxy
  have iG : ∀ x y, 0 ≤ x → x ≤ y → ∀ j ∈ Finset.Ico 1 h, IntervalIntegrable (G j) volume x y := by
    intro x y hx hxy j hj; simp only [Finset.mem_Ico] at hj
    exact (ii_costPe hc1 (hμ j) (hμ (c - j)) hν hcc hhh (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) hx hxy).add
      (ii_exE hc1 (hμ c) (hμ h) (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega))
        hx hxy)
  have iS : ∀ x y, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 h, G j ω) volume x y := by
    intro x y hx hxy
    have := IntervalIntegrable.sum (Finset.Ico 1 h) (iG x y hx hxy)
    simpa [Finset.sum_fn] using this
  have iF : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable F volume x y := by
    intro x y hx hxy
    exact ((iK x y hx hxy).const_mul (2 / (h:ℝ))).add (iS x y hx hxy)
  have hGnn : ∀ j ∈ Finset.Ico 1 h, ∀ ω, 0 ≤ ω → 0 ≤ G j ω := by
    intro j hj ω hω; simp only [Finset.mem_Ico] at hj
    exact add_nonneg (costPe_nonneg hc1 (hμ j) (hμ (c - j)) hν hcc hhh
      (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω)
      (exE_nonneg hc1 (hμ c) (hμ h) (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω)
  have hGle : ∀ j ∈ Finset.Ico 1 h, ∀ ω, 0 ≤ ω → G j ω ≤ 24 * ω := by
    intro j hj ω hω; simp only [Finset.mem_Ico] at hj
    have h1 := costPe_le (Λ := Λ) hc1 (hμ j) (hμ (c - j)) hν hcc hhh
      (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω
    have h2 := exE_le (Λ := Λ) hc1 (hμ c) (hμ h) (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) hω
    simp only [hG]; linarith
  have hFnn : ∀ ω, 0 ≤ ω → 0 ≤ F ω := by
    intro ω hω
    have k := AxayCK.cost2_nonnegK (Λ := Λ) (Col.avg (hμ c) (hμ h)) hν hcc hhh hω
    have p : 0 ≤ ∑ j ∈ Finset.Ico 1 h, G j ω :=
      Finset.sum_nonneg (fun j hj => hGnn j hj ω hω)
    simp only [hF]; exact add_nonneg (mul_nonneg (by positivity) k) p
  have hLed : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) = ∫ ω in (0:ℝ)..Λ, F ω := by
    have e1 : AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col) = ∫ ω in (0:ℝ)..Λ, K ω := rfl
    have e2 : ∀ j, LPe2 Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) = ∫ ω in (0:ℝ)..Λ, G j ω := fun j => rfl
    simp only [e1, e2]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum (iG 0 Λ le_rfl hX0),
      ← intervalIntegral.integral_add ((iK 0 Λ le_rfl hX0).const_mul _) (iS 0 Λ le_rfl hX0)]
  rw [hLed]
  have hu0 : 0 ≤ u := by linarith
  have hmin : IntervalIntegrable (fun ω => min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω))
      volume u v := by
    have hmR : Measurable (RRall a c (c * m) col) := by
      unfold RRall
      exact (measurable_RR hcc).add (Finset.measurable_sum _ (fun j hj => by
        simp only [Finset.mem_Ico] at hj
        exact measurable_RRx (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega))))
    have hmB : Measurable (BBall a c (c * m) col) := by
      unfold BBall
      exact (measurable_BB hcc).add (Finset.measurable_sum _ (fun j hj => by
        simp only [Finset.mem_Ico] at hj
        exact measurable_BBx (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega))))
    apply ii_of_bound_on (hmR.min hmB) huv (C := 24 * h * v + 2 * v)
    intro ω hω
    have hω0 : 0 ≤ ω := le_trans hu0 hω.1
    have hmF := ledger_free_pointE (a := a) hch hh (c * m) col Λ hν (lt_of_lt_of_le hu hω.1)
    have hRn : 0 ≤ RRall a c (c * m) col ω := by
      unfold RRall
      exact add_nonneg (RR_nonneg hcc hω0) (Finset.sum_nonneg (fun j hj => by
        simp only [Finset.mem_Ico] at hj
        exact RRx_nonneg (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω0))
    have hBn : 0 ≤ BBall a c (c * m) col ω := by
      unfold BBall
      exact add_nonneg (BB_nonneg hcc hω0) (Finset.sum_nonneg (fun j hj => by
        simp only [Finset.mem_Ico] at hj
        exact BBx_nonneg (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) hω0))
    have hFup : F ω ≤ 24 * h * v + 2 * v := by
      have k := AxayCK.cost2_leK (Λ := Λ) (Col.avg (hμ c) (hμ h)) hν hcc hhh hω0
      have k0 := AxayCK.cost2_nonnegK (Λ := Λ) (Col.avg (hμ c) (hμ h)) hν hcc hhh hω0
      have p : ∑ j ∈ Finset.Ico 1 h, G j ω ≤ ∑ _j ∈ Finset.Ico 1 h, 24 * v :=
        Finset.sum_le_sum (fun j hj => (hGle j hj ω hω0).trans (by linarith [hω.2]))
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hh, Nat.cast_one] at p
      have hih : 2 / (h:ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have e1 : 2 / (h:ℝ) * K ω ≤ 2 * v := by
        calc _ ≤ 2 * K ω := mul_le_mul_of_nonneg_right hih k0
          _ ≤ 2 * v := by linarith [hω.2]
      have hv0 : 0 ≤ v := by linarith
      simp only [hF]
      nlinarith
    rw [abs_le]
    constructor
    · have : 0 ≤ 24 * (h:ℝ) * v + 2 * v := by
        have : 0 ≤ v := by linarith
        positivity
      linarith [le_min hRn hBn]
    · exact hmF.trans hFup
  have step1 : ∫ ω in u..v, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω)
      ≤ ∫ ω in u..v, F ω :=
    intervalIntegral.integral_mono_on huv hmin (iF u v hu0 huv)
      (fun ω hω => ledger_free_pointE (a := a) hch hh (c * m) col Λ hν (lt_of_lt_of_le hu hω.1))
  have e1 := intervalIntegral.integral_add_adjacent_intervals (iF 0 u le_rfl hu0) (iF u Λ hu0 (huv.trans hv))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (iF u v hu0 huv) (iF v Λ (hu0.trans huv) hv)
  have n1 : 0 ≤ ∫ ω in (0:ℝ)..u, F ω :=
    intervalIntegral.integral_nonneg hu0 (fun ω hω => hFnn ω hω.1)
  have n2 : 0 ≤ ∫ ω in v..Λ, F ω :=
    intervalIntegral.integral_nonneg hv (fun ω hω => hFnn ω (le_trans (hu0.trans huv) hω.1))
  linarith

end AxayCO
