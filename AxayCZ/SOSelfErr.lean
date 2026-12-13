/-
  AxayCZ.SOSelfErr — the two error terms of the self-class T₃ share (odd c):
    (1/c)∫₀^u μ_c(Λω) e_R(ω) dω ≤ (u/c)·e_R(u)    (e_R = 2Σ min(β_j, β_{c−j}) is nondecreasing),
    (1/c)∫_v^1 (1 − μ_c(Λω)) e_B(ω) dω ≤ ((1 − v)/c)·e_B(1)   (e_B = 2Σ min(Q_j, Q_{c−j}) too),
  and the self shares rewritten in the self ledger's form (Λ/a = 1/c).
-/
import AxayCZ.SOTotSplit

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

lemma min_mono2 {p q p' q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') : min p q ≤ min p' q' :=
  le_min ((min_le_left _ _).trans hp) ((min_le_right _ _).trans hq)

/-- the red error is nondecreasing -/
lemma eR_mono {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) {x y : ℝ} (hxy : x ≤ y) :
    min (x - Q r x) (x - Q s x) ≤ min (y - Q r y) (y - Q s y) :=
  min_mono2 (by linarith [Q_lip hr hxy]) (by linarith [Q_lip hs hxy])

lemma eB_mono {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) {x y : ℝ} (hxy : x ≤ y) :
    min (Q r x) (Q s x) ≤ min (Q r y) (Q s y) :=
  min_mono2 (Q_mono hr hxy) (Q_mono hs hxy)

theorem self_err (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    (∫ ω in (0:ℝ)..u, (μ c ω / c) * eR ω) ≤ (u / c) * eR u
      ∧ (∫ ω in v..1, ((1 - μ c ω) / c) * eB ω) ≤ ((1 - v) / c) * eB 1 := by
  intro M Λ μ eR eB
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hμ : ∀ i, Col (μ i) := fun i => col_scale (col_muC a c i M col) Λ
  have cpair : ∀ j ∈ Finset.Ico 1 (h + 1), 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have cQ : ∀ i, 1 ≤ i → i ≤ c → Continuous (Q (rC a c i M col)) := fun i h1 h2 =>
    continuous_Q (hrc i h1 h2)
  have ceR : Continuous eR := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (continuous_id.sub (cQ j h1 h2)).min (continuous_id.sub (cQ (c - j) h3 h4))))
  have ceB : Continuous eB := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (cQ j h1 h2).min (cQ (c - j) h3 h4)))
  have mR : ∀ {x y : ℝ}, x ≤ y → eR x ≤ eR y := by
    intro x y hxy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact eR_mono (hrc j h1 h2) (hrc (c - j) h3 h4) hxy)
  have mB : ∀ {x y : ℝ}, x ≤ y → eB x ≤ eB y := by
    intro x y hxy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact eB_mono (hrc j h1 h2) (hrc (c - j) h3 h4) hxy)
  have eR0 : ∀ ω, 0 ≤ ω → 0 ≤ eR ω := fun ω hω => mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
      exact le_min (by linarith [Q_le (hrc j h1 h2) hω]) (by linarith [Q_le (hrc (c - j) h3 h4) hω])))
  refine ⟨?_, ?_⟩
  · have i1 : IntervalIntegrable (fun ω => (μ c ω / c) * eR ω) volume 0 u :=
      ((ii_col (hμ c) 0 u).div_const _).mul_continuousOn ceR.continuousOn
    have h := intervalIntegral.integral_mono_on hu i1
      (intervalIntegrable_const (c := (1 / (c:ℝ)) * eR u)) (fun ω hω => by
        have a0 := (hμ c).nonneg ω; have a1 := (hμ c).le_one ω
        have b0 := eR0 ω hω.1; have b1 := mR hω.2
        have : μ c ω / c ≤ 1 / c := div_le_div_of_nonneg_right a1 hc0.le
        have : 0 ≤ μ c ω / c := div_nonneg a0 hc0.le
        calc (μ c ω / c) * eR ω ≤ (1 / c) * eR u := mul_le_mul ‹_› b1 b0 (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc _ ≤ (u - 0) * ((1 / (c:ℝ)) * eR u) := h
      _ = (u / c) * eR u := by ring
  · have i1 : IntervalIntegrable (fun ω => ((1 - μ c ω) / c) * eB ω) volume v 1 :=
      ((ii_col (hμ c).compl v 1).div_const _).mul_continuousOn ceB.continuousOn
    have eB0 : ∀ ω, 0 ≤ ω → 0 ≤ eB ω := fun ω hω => mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun j hj => by
        obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
        exact le_min (Q_nonneg (hrc j h1 h2) hω) (Q_nonneg (hrc (c - j) h3 h4) hω)))
    have h := intervalIntegral.integral_mono_on hv i1
      (intervalIntegrable_const (c := (1 / (c:ℝ)) * eB 1)) (fun ω hω => by
        have a0 := (hμ c).nonneg ω; have a1 := (hμ c).le_one ω
        have b0 := eB0 ω (hv0.trans hω.1); have b1 := mB hω.2
        have : (1 - μ c ω) / c ≤ 1 / c := div_le_div_of_nonneg_right (by linarith) hc0.le
        have : 0 ≤ (1 - μ c ω) / c := div_nonneg (by linarith) hc0.le
        calc ((1 - μ c ω) / c) * eB ω ≤ (1 / c) * eB 1 := mul_le_mul ‹_› b1 b0 (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc _ ≤ (1 - v) * ((1 / (c:ℝ)) * eB 1) := h
      _ = ((1 - v) / c) * eB 1 := by ring

end AxayCO
