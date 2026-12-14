/-
  AxayCZ.OddH1 — (H1) for odd c in the Lean ledger of the class model.

  On the free sums ω > 1 the ledger density (1/c)·costK + Σ_pairs costP equals
  ν·RRall + (1 − ν)·BBall (ν = ccG), hence is ≥ min(RRall, BBall) (`ledger_free_point`); so the
  ledger is ≥ ∫ᵤᵛ min(RRall, BBall) on any window 1 < u ≤ v ≤ Λ (`ledger_ge_window`).
  RRall, BBall are the class sums RRt, BBt of `AxayPair` for the involution i ↦ c − i (self class c)
  (`RRall_eq_RRt`, `BBall_eq_BBt`).  With `AxayPair.H1_integral_far` (self red mass from
  `Asym.far_red_small`, used at γ = 1/2):

  `odd_H1`: if BBall(x0) ≤ RRall(x0) (i.e. (H1) fails at x0) then the ledger is at least
  h·(x0 − h − 2(3/2 + Λ/8))/2.  `odd_H1_holds` turns this into RRall(x0) < BBall(x0) whenever the
  ledger is below that number.
  Prepared with an AI Assistant.
-/
import AxayCZ.PairH1Far
import AxayCZ.PairLedger

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the free-sum density of the ledger is a ν-mixture of the totals -/
lemma ledger_free_point (hch : c = 2 * h + 1) (M : ℕ) (col : ℕ → Bool) (Λ : ℝ)
    {ν : ℝ → ℝ} (hν : Col ν) {ω : ℝ} (hω : 1 < ω) :
    min (RRall a c M col ω) (BBall a c M col ω)
      ≤ (1 / (c:ℝ)) * AxayCK.costK Λ (avg (muC a c c M col) (muC a c c M col)) ν
          (rC a c c M col) (rC a c c M col) ω
        + ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j M col) (muC a c (c - j) M col) ν
          (rC a c c M col) (rC a c j M col) (rC a c (c - j) M col) ω := by
  have eR := RRall_pairs (a := a) hch M col ω
  have eB := BBall_pairs (a := a) hch M col ω
  have hne : ¬ ω ≤ 1 := not_le.mpr hω
  unfold AxayCK.costK costP
  simp only [avg_self, RR2_self, BB2_self, hne, ite_false]
  set R0 := RR (rC a c c M col) ω
  set B0 := BB (rC a c c M col) ω
  set n := ν ω
  have hsum : ∑ j ∈ Finset.Ico 1 (h + 1),
      (n * (2 / (c:ℝ) * R0 + 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω)
        + (1 - n) * (2 / (c:ℝ) * B0 + 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω))
      = n * ((h:ℝ) * (2 / (c:ℝ) * R0)
          + ∑ j ∈ Finset.Ico 1 (h + 1), 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω)
        + (1 - n) * ((h:ℝ) * (2 / (c:ℝ) * B0)
          + ∑ j ∈ Finset.Ico 1 (h + 1), 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
  rw [hsum]
  have hc : (c:ℝ) = 2 * h + 1 := by rw [hch]; push_cast; ring
  have hc0 : (0:ℝ) < c := by rw [hc]; positivity
  have key : 1 / (c:ℝ) * (n * R0 + (1 - n) * B0)
      + (n * ((h:ℝ) * (2 / (c:ℝ) * R0)
          + ∑ j ∈ Finset.Ico 1 (h + 1), 2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω)
        + (1 - n) * ((h:ℝ) * (2 / (c:ℝ) * B0)
          + ∑ j ∈ Finset.Ico 1 (h + 1), 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω))
      = n * RRall a c M col ω + (1 - n) * BBall a c M col ω := by
    rw [eR, eB]
    have e1 : 1 / (c:ℝ) + (h:ℝ) * (2 / (c:ℝ)) = 1 := by
      field_simp; rw [hc]; ring
    linear_combination (n * R0 + (1 - n) * B0) * e1
  rw [key]
  exact mix_ge_min (hν.nonneg ω) (hν.le_one ω)

/-- the ledger dominates the free cost of any window in `(1, Λ]` -/
theorem ledger_ge_window (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {u v : ℝ} (hu : 1 < u) (huv : u ≤ v)
    (hv : v ≤ (a:ℝ) / c) :
    ∫ ω in u..v, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω)
      ≤ (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
  have hc : 1 ≤ c := by omega
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hX0 : (0:ℝ) ≤ Λ := by positivity
  have hν := col_ccG a c m col
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hμ : ∀ i, Col (muC a c i (c * m) col) := fun i => col_muC a c i (c * m) col
  have hcc := hrc c hc le_rfl
  set F : ℝ → ℝ := fun ω => (1 / (c:ℝ)) * AxayCK.costK Λ (avg (muC a c c (c * m) col)
      (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω
    + ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
        (ccG a c m col) (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    with hF
  have iK : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable (AxayCK.costK Λ (avg (muC a c c (c * m) col)
      (muC a c c (c * m) col)) (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col))
      volume x y := fun x y hx hxy =>
    AxayCK.ii_cost2K (Col.avg (hμ c) (hμ c)) hν hcc hcc hx hxy
  have iP : ∀ x y, 0 ≤ x → x ≤ y → ∀ j ∈ Finset.Ico 1 (h + 1), IntervalIntegrable (costP Λ c
      (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
      (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) volume x y := by
    intro x y hx hxy j hj; simp only [Finset.mem_Ico] at hj
    have hjk := ii_costP (Λ := Λ) hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
      (hrc (c - j) (by omega) (by omega)) (le_trans hx hxy)
    exact hjk.mono_set (by
      rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (le_trans hx hxy)]
      exact Set.Icc_subset_Icc hx le_rfl)
  have iF : ∀ x y, 0 ≤ x → x ≤ y → IntervalIntegrable F volume x y := by
    intro x y hx hxy
    have h1 := (iK x y hx hxy).const_mul (1 / (c:ℝ))
    have h2 : IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c
        (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
        (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) volume x y := by
      have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (iP x y hx hxy)
      simpa [Finset.sum_fn] using this
    exact h1.add h2
  have hFnn : ∀ ω, 0 ≤ ω → 0 ≤ F ω := by
    intro ω hω
    have k := AxayCK.cost2_nonnegK (Λ := Λ) (Col.avg (hμ c) (hμ c)) hν hcc hcc hω
    have p : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j (c * m) col)
        (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
        (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω := by
      apply Finset.sum_nonneg; intro j hj; simp only [Finset.mem_Ico] at hj
      exact costP_nonneg hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω
    simp only [hF]; exact add_nonneg (mul_nonneg (by positivity) k) p
  -- the ledger is ∫₀^Λ F
  have hLed : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) = ∫ ω in (0:ℝ)..Λ, F ω := by
    unfold AxayCK.JK LP
    have erd : rd (a:ℝ) (muC a c c (c * m) col) (qC a c c (c * m) col) = rC a c c (c * m) col := rfl
    rw [erd, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum (iP 0 Λ le_rfl hX0),
      ← intervalIntegral.integral_add ((iK 0 Λ le_rfl hX0).const_mul _)
        (by
          have := IntervalIntegrable.sum (Finset.Ico 1 (h + 1)) (iP 0 Λ le_rfl hX0)
          simpa [Finset.sum_fn] using this)]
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
    apply ii_of_bound_on (hmR.min hmB) huv (C := 12 * (h + 1) * v + v)
    intro ω hω
    have hω0 : 0 ≤ ω := le_trans hu0 hω.1
    have hmF := ledger_free_point (a := a) hch (c * m) col Λ hν (lt_of_lt_of_le hu hω.1)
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
    have hFup : F ω ≤ 12 * (h + 1) * v + v := by
      have k := AxayCK.cost2_leK (Λ := Λ) (Col.avg (hμ c) (hμ c)) hν hcc hcc hω0
      have p : ∑ j ∈ Finset.Ico 1 (h + 1), costP Λ c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω ≤ ∑ _j ∈ Finset.Ico 1 (h + 1), 12 * v := by
        apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Ico] at hj
        exact (costP_le hc1 (hμ j) (hμ (c - j)) hν hcc (hrc j (by omega) (by omega))
          (hrc (c - j) (by omega) (by omega)) hω0).trans (by linarith [hω.2])
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at p
      simp only [Nat.add_sub_cancel] at p
      have hk0 := AxayCK.cost2_nonnegK (Λ := Λ) (Col.avg (hμ c) (hμ c)) hν hcc hcc hω0
      have hic : 1 / (c:ℝ) ≤ 1 := by rw [div_le_one hc0]; exact hc1
      have e1 : 1 / (c:ℝ) * AxayCK.costK Λ (avg (muC a c c (c * m) col) (muC a c c (c * m) col))
          (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω ≤ v := by
        calc _ ≤ 1 * AxayCK.costK Λ (avg (muC a c c (c * m) col) (muC a c c (c * m) col))
              (ccG a c m col) (rC a c c (c * m) col) (rC a c c (c * m) col) ω :=
              mul_le_mul_of_nonneg_right hic hk0
          _ ≤ v := by linarith [hω.2]
      have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
      simp only [hF]
      nlinarith
    rw [abs_le]
    constructor
    · have := le_min hRn hBn
      have : 0 ≤ 12 * ((h:ℝ) + 1) * v + v := by
        have : 0 ≤ v := by linarith
        positivity
      linarith [le_min hRn hBn]
    · exact hmF.trans hFup
  have step1 : ∫ ω in u..v, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω)
      ≤ ∫ ω in u..v, F ω :=
    intervalIntegral.integral_mono_on huv hmin (iF u v hu0 huv)
      (fun ω hω => ledger_free_point (a := a) hch (c * m) col Λ hν (lt_of_lt_of_le hu hω.1))
  have e1 := intervalIntegral.integral_add_adjacent_intervals (iF 0 u le_rfl hu0) (iF u Λ hu0 (huv.trans hv))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (iF u v hu0 huv) (iF v Λ (hu0.trans huv) hv)
  have n1 : 0 ≤ ∫ ω in (0:ℝ)..u, F ω :=
    intervalIntegral.integral_nonneg hu0 (fun ω hω => hFnn ω hω.1)
  have n2 : 0 ≤ ∫ ω in v..Λ, F ω :=
    intervalIntegral.integral_nonneg hv (fun ω hω => hFnn ω (le_trans (hu0.trans huv) hω.1))
  linarith

/-- classes `1..c` with the self class clamped in, and the involution `i ↦ c − i` fixing `c` -/
def rI (a c M : ℕ) (col : ℕ → Bool) (i : ℕ) : ℝ → ℝ := rC a c (min (max i 1) c) M col

def sI (c : ℕ) (i : ℕ) : ℕ := if i = c then c else c - i

lemma rI_of {i : ℕ} (hi1 : 1 ≤ i) (hic : i ≤ c) (M : ℕ) (col : ℕ → Bool) :
    rI a c M col i = rC a c i M col := by
  unfold rI; rw [max_eq_left hi1, min_eq_left hic]

lemma col_rI (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (M : ℕ)
    (col : ℕ → Bool) (i : ℕ) : Col (rI a c M col i) :=
  col_rC hco (le_min (le_max_right i 1) hc) (min_le_right _ _) hca ha2 M col

lemma RRall_eq_RRt (hc : 1 ≤ c) (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    RRt (Finset.Ico 1 (c + 1)) (rI a c M col) (sI c) ω = RRall a c M col ω := by
  unfold RRt RRall
  rw [Finset.sum_Ico_succ_top hc, add_comm]
  congr 1
  · unfold sI; rw [if_pos rfl, rI_of hc le_rfl]; rfl
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    unfold sI
    rw [if_neg (by omega), rI_of hi.1 (by omega), rI_of (by omega) (by omega)]
    rfl

lemma BBall_eq_BBt (hc : 1 ≤ c) (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    BBt (Finset.Ico 1 (c + 1)) (rI a c M col) (sI c) ω = BBall a c M col ω := by
  unfold BBt BBall
  have h1 : AxayPair.BBx (rI a c M col c) (rI a c M col (sI c c)) ω = BB (rC a c c M col) ω := by
    have e : sI c c = c := by unfold sI; rw [if_pos rfl]
    rw [e, rI_of hc le_rfl]
    rfl
  have h2 : ∑ i ∈ Finset.Ico 1 c, AxayPair.BBx (rI a c M col i) (rI a c M col (sI c i)) ω
      = ∑ j ∈ Finset.Ico 1 c, AxayCO.BBx (rC a c j M col) (rC a c (c - j) M col) ω := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have e : sI c i = c - i := by unfold sI; rw [if_neg (by omega)]
    rw [e, rI_of hi.1 (by omega), rI_of (by omega) (by omega)]
    rfl
  rw [Finset.sum_Ico_succ_top hc, h1, h2, add_comm]

/-- **(H1) for odd c: a failure at `x0` costs the ledger at least `h·S/2`.** -/
theorem odd_H1 (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (m : ℕ) (col : ℕ → Bool) {x0 w : ℝ} (hΛ : 200 ≤ (a:ℝ) / c)
    (hβ : 1 / 2 - Q (rC a c c (c * m) col) (1 / 2) ≤ (1 / 2) / 8)
    (hG : Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) ≤ 1 / 2 + 1)
    (hE : E ((a:ℝ) / c) (rC a c c (c * m) col) ≤ 1) (hx0 : x0 ≤ (a:ℝ) / c)
    (hfail : BBall a c (c * m) col x0 ≤ RRall a c (c * m) col x0)
    (hw : 0 ≤ w) (hu : 1 < x0 - w)
    (hS : (c:ℝ) * w ≤ (x0 - w - 2 * (1 / 2 + 1 + (a:ℝ) / c / 8)) / 2) :
    w * ((x0 - w - 2 * (1 / 2 + 1 + (a:ℝ) / c / 8)) / 2)
      ≤ (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
  have hc : 1 ≤ c := by omega
  set I := Finset.Ico 1 (c + 1) with hI
  set T : Finset ℕ := {c} with hT
  have hTI : T ⊆ I := by
    intro i hi; rw [hT, Finset.mem_singleton] at hi; rw [hI, Finset.mem_Ico]; omega
  have hr : ∀ i, Col (rI a c (c * m) col i) := col_rI hco hc hca ha2 (c * m) col
  have hself : ∀ i ∈ T, sI c i = i := by
    intro i hi; rw [hT, Finset.mem_singleton] at hi; subst hi; unfold sI; rw [if_pos rfl]
  have hrc : rI a c (c * m) col c = rC a c c (c * m) col := rI_of hc le_rfl (c * m) col
  have hIc : (I.card : ℝ) = c := by rw [hI, Nat.card_Ico]; simp
  have hTc : (T.card : ℝ) = 1 := by rw [hT, Finset.card_singleton]; simp
  have hred : 0 ≤ ∑ i ∈ I, Px (rI a c (c * m) col i) (rI a c (c * m) col (sI c i)) x0 := by
    have e : ∑ i ∈ I, Px (rI a c (c * m) col i) (rI a c (c * m) col (sI c i)) x0
        = RRt I (rI a c (c * m) col) (sI c) x0 - BBt I (rI a c (c * m) col) (sI c) x0 := by
      unfold RRt BBt
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (RRx_sub_BBx (hr i) (hr (sI c i)) x0).symm
    rw [e, RRall_eq_RRt hc, BBall_eq_BBt hc]
    linarith
  have hmain := H1_integral_far I T hTI (rI a c (c * m) col) (sI c) hr hself
    (Λ := (a:ℝ) / c) (γ := 1 / 2) (x0 := x0) (h := w) hΛ (by norm_num) (le_refl _)
    (fun i hi => by rw [hT, Finset.mem_singleton] at hi; subst hi; rw [hrc]; exact hβ)
    (fun i hi => by rw [hT, Finset.mem_singleton] at hi; subst hi; rw [hrc]; exact hG)
    (fun i hi => by rw [hT, Finset.mem_singleton] at hi; subst hi; rw [hrc]; exact hE)
    hx0 hred hw (by linarith) (by rw [hIc, hTc, one_mul]; exact hS)
  rw [hTc, one_mul] at hmain
  have hwin := ledger_ge_window hco hch hca ha2 m col hu (by linarith) hx0
  have heq : (∫ ω in (x0 - w)..x0, min (RRt I (rI a c (c * m) col) (sI c) ω)
      (BBt I (rI a c (c * m) col) (sI c) ω))
      = ∫ ω in (x0 - w)..x0, min (RRall a c (c * m) col ω) (BBall a c (c * m) col ω) := by
    congr 1; ext ω; rw [RRall_eq_RRt hc, BBall_eq_BBt hc]
  linarith

/-- **(H1) holds** at every `x0` where the ledger is below the failure cost. -/
theorem odd_H1_holds (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (m : ℕ) (col : ℕ → Bool) {x0 w : ℝ} (hΛ : 200 ≤ (a:ℝ) / c)
    (hβ : 1 / 2 - Q (rC a c c (c * m) col) (1 / 2) ≤ (1 / 2) / 8)
    (hG : Q (rC a c c (c * m) col) ((a:ℝ) / c / 2) ≤ 1 / 2 + 1)
    (hE : E ((a:ℝ) / c) (rC a c c (c * m) col) ≤ 1) (hx0 : x0 ≤ (a:ℝ) / c)
    (hw : 0 ≤ w) (hu : 1 < x0 - w)
    (hS : (c:ℝ) * w ≤ (x0 - w - 2 * (1 / 2 + 1 + (a:ℝ) / c / 8)) / 2)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        < w * ((x0 - w - 2 * (1 / 2 + 1 + (a:ℝ) / c / 8)) / 2)) :
    RRall a c (c * m) col x0 < BBall a c (c * m) col x0 := by
  by_contra hcon
  rw [not_lt] at hcon
  have := odd_H1 hco hch hca ha2 m col hΛ hβ hG hE hx0 hcon hw hu hS
  linarith

end AxayCO
