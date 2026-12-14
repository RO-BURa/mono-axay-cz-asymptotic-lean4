/-
  AxayCZ.C2StarJ — the c = 2 continuum model at the three-breakpoint colouring.

  With both parity classes coloured alike (μ₀ = μ₁ = μ, q₀ = q₁ = q), the functional `J2` is the
  c = 1 functional with the scale `a` of the coupled colour replaced by `l = a/2` while the weight
  `1/a` of the multiples stays the same:

      J2 a μ q μ q ρ = ∫₀^{a/2} cost (a/2) μ ρ (rd a μ q).

  For the colouring `g*` (multiples red below `A` and from `T₀ = l(1 − τ)` on, non-multiples red
  below `B`, free sums red) the bound of `Asym.J_star` carries over with `l` in place of the scale.
  At `A = a³/(2D₂)`, `B = (a³ + 2a²)/(2D₂)`, `τ = 2/D₂`, `D₂ = a³ + 2a² − a + 2`, the total is
  exactly `a/(2D₂)`:  the c = 2 continuum minimum is at most `a/(2D₂)`.
-/
import AxayCZ.C2Defs
import Asym.Bal16

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {a A B : ℝ}

/-- **the red-tail colouring at scale `l`** (weight `1/a` kept separate) -/
theorem J_star_L (ha : 2 ≤ a) {l : ℝ} (hl : 1 ≤ l) (hA : 0 < A) (hAB : A < B) {τ : ℝ}
    (hτ : 0 ≤ τ) (hABτ : A + B ≤ 1 - τ) (h2B : 1 ≤ 2 * B) (h2BT : 2 * B ≤ l * (1 - τ))
    (hT2 : l ≤ 2 * (l * (1 - τ))) :
    ∫ ω in (0:ℝ)..l, cost l (muT A (l * (1 - τ))) (fun _ => 1)
        (rd a (muT A (l * (1 - τ))) (lowInd B)) ω
      ≤ A ^ 2 / (2 * l ^ 2) + (B - A) ^ 2 / (2 * a ^ 2) + (1 - τ - A - B) ^ 2 / a
        + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2)
        + (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 + l ^ 2 * τ ^ 2 / a := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hl0 : 0 < l := by linarith
  set T₀ := l * (1 - τ) with hT₀
  set r := rd a (muT A T₀) (lowInd B) with hrdef
  set r₂ := rd a (lowInd A) (lowInd B) with hr₂def
  have hr : Col r := Col.rd ha1 (Col_muT _ _) (Col_lowInd _)
  have hr₂ : Col r₂ := Col.rd ha1 (Col_lowInd _) (Col_lowInd _)
  have rlo : ∀ {x : ℝ}, x < A → r₂ x = 1 := fun hx => r2_lo ha1 hAB hx
  have rhi : ∀ {x : ℝ}, B ≤ x → r₂ x = 0 := fun hx => r2_hi hAB hx
  have hμ := Col_muT A T₀
  have hρ := Col_one
  have heq : ∀ x, 0 ≤ x → x < T₀ → r x = r₂ x := fun x _ hx => rT_lt hx
  have hAa : 0 ≤ A / l := by positivity
  have hA2A : A / l ≤ 2 * A := by rw [div_le_iff₀ hl0]; nlinarith
  have hT₀a : T₀ ≤ l := by rw [hT₀]; nlinarith
  have hτ1 : τ ≤ 1 := by linarith
  have h1T : 1 - τ ≤ T₀ := by rw [hT₀]; nlinarith
  have ii : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (cost l (muT A T₀) (fun _ => 1) r) volume u v :=
    fun u v hu huv => ii_cost hμ hρ hr hu huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (A / l) le_rfl hAa)
      (ii (A / l) l hAa (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (A / l) (2 * A) hAa hA2A)
      (ii (2 * A) l (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (2 * A) (A + B) (by linarith) (by linarith))
      (ii (A + B) l (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (A + B) (1 - τ) (by linarith) hABτ)
      (ii (1 - τ) l (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (1 - τ) (2 * B) (by linarith) (by linarith))
      (ii (2 * B) l (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (2 * B) T₀ (by linarith) h2BT)
      (ii T₀ l (by linarith) hT₀a)]
  -- the colour of a coupled sum
  have hμ0 : ∀ ω, A / l ≤ ω → ω < 1 - τ → muT A T₀ (l * ω) = 0 := by
    intro ω h1 h2
    have k : A ≤ l * ω := by rw [mul_comm]; exact (div_le_iff₀ hl0).mp h1
    have k2 : l * ω < T₀ := by rw [hT₀]; exact mul_lt_mul_of_pos_left h2 hl0
    unfold muT; rw [if_neg (by rintro (h | h) <;> linarith)]
  have hμ1 : ∀ ω, 1 - τ ≤ ω → muT A T₀ (l * ω) = 1 := by
    intro ω h1
    have k : T₀ ≤ l * ω := by rw [hT₀]; exact mul_le_mul_of_nonneg_left h1 hl0.le
    unfold muT; rw [if_pos (Or.inr k)]
  have hcostB : ∀ ω, A / l ≤ ω → ω < 1 - τ → cost l (muT A T₀) (fun _ => 1) r ω = BB r ω := by
    intro ω h1 h2
    unfold cost; rw [if_pos (by linarith), hμ0 ω h1 h2]; ring
  have hcostR : ∀ ω, 1 - τ ≤ ω → cost l (muT A T₀) (fun _ => 1) r ω = RR r ω := by
    intro ω h1
    unfold cost
    split_ifs
    · rw [hμ1 ω h1]; ring
    · ring
  -- I1: tiny sums, cost ≤ ω
  have I1 : ∫ ω in (0:ℝ)..(A / l), cost l (muT A T₀) (fun _ => 1) r ω ≤ (A / l) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on hAa (ii 0 (A / l) le_rfl hAa)
      intervalIntegral.intervalIntegrable_id (fun ω hω => cost_le hμ hρ hr hω.1)
    rw [integral_id] at h; linarith
  -- I2: no blue pairs below `2A`
  have I2 : ∫ ω in (A / l)..(2 * A), cost l (muT A T₀) (fun _ => 1) r ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hA2A (ii _ _ hAa hA2A)
      (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        rw [hcostB ω hω.1.le (by linarith [hω.2]),
          BB_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have hBB : BB r₂ ω = 0 := by
          unfold BB RR
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
          · simp
          intro ξ _
          simp only
          rcases lt_or_ge ξ A with h | h
          · rw [rlo h]; ring
          · rw [rlo (show ω - ξ < A by linarith [hω.2])]; ring
        rw [hBB])
    simpa using h
  -- I3: `[2A, A + B]`
  have I3 : ∫ ω in (2 * A)..(A + B), cost l (muT A T₀) (fun _ => 1) r ω
      ≤ (B - A) ^ 2 / (2 * a ^ 2) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : 2 * A ≤ A + B)
      (ii _ _ (by linarith) (by linarith))
      ((by fun_prop : Continuous fun ω : ℝ => 1 / a ^ 2 * ω + (-(2 * A) / a ^ 2)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostB ω (by linarith [hω.1]) (by linarith [hω.2]),
          BB_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have := BB2_lo ha1 hA hAB hω.1.le hω.2.le
        have e : (ω - 2 * A) / a ^ 2 = 1 / a ^ 2 * ω + (-(2 * A) / a ^ 2) := by ring
        linarith)
    rw [int_affine] at h
    have e : 1 / a ^ 2 * ((A + B) ^ 2 - (2 * A) ^ 2) / 2 + -(2 * A) / a ^ 2 * (A + B - 2 * A)
        = (B - A) ^ 2 / (2 * a ^ 2) := by field_simp; ring
    linarith
  -- I4: `[A + B, 1 − τ]`, blue sums
  have I4 : ∫ ω in (A + B)..(1 - τ), cost l (muT A T₀) (fun _ => 1) r ω
      ≤ (1 - τ - A - B) ^ 2 / a + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hABτ (ii _ _ (by linarith) hABτ)
      ((by fun_prop : Continuous fun ω : ℝ =>
        (2 / a - 1 / a ^ 2) * ω + (-(2 / a) * (A + B) + 2 * B / a ^ 2)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostB ω (by linarith [hω.1]) hω.2,
          BB_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have := BB2_mid ha1 hA hAB hω.1.le (by linarith [hω.2])
        have e : 2 / a * (ω - A - B) + (2 * B - ω) / a ^ 2
            = (2 / a - 1 / a ^ 2) * ω + (-(2 / a) * (A + B) + 2 * B / a ^ 2) := by ring
        linarith)
    rw [int_affine] at h
    have e : (2 / a - 1 / a ^ 2) * ((1 - τ) ^ 2 - (A + B) ^ 2) / 2
        + (-(2 / a) * (A + B) + 2 * B / a ^ 2) * (1 - τ - (A + B))
        = (1 - τ - A - B) ^ 2 / a + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2) := by
      field_simp; ring
    linarith
  -- I5: `[1 − τ, 2B]`, red sums (the tail turns `[1 − τ, 1]` red)
  have I5 : ∫ ω in (1 - τ)..(2 * B), cost l (muT A T₀) (fun _ => 1) r ω
      ≤ (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : 1 - τ ≤ 2 * B)
      (ii _ _ (by linarith) (by linarith))
      ((by fun_prop : Continuous fun ω : ℝ =>
        (-(1 - 1 / a) ^ 2) * ω + (1 - 1 / a) ^ 2 * (2 * B)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostR ω hω.1.le, RR_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have := RR2_hi ha1 hA hAB (ω := ω) (by linarith [hω.1]) hω.2.le
        have e : (1 - 1 / a) ^ 2 * (2 * B - ω) = (-(1 - 1 / a) ^ 2) * ω + (1 - 1 / a) ^ 2 * (2 * B) := by
          ring
        linarith)
    rw [int_affine] at h
    have e : (-(1 - 1 / a) ^ 2) * ((2 * B) ^ 2 - (1 - τ) ^ 2) / 2 + (1 - 1 / a) ^ 2 * (2 * B) * (2 * B - (1 - τ))
        = (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 := by ring
    linarith
  -- I6: no red pairs in `(2B, T₀)`
  have I6 : ∫ ω in (2 * B)..T₀, cost l (muT A T₀) (fun _ => 1) r ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo h2BT (ii _ _ (by linarith) h2BT)
      (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        rw [hcostR ω (by linarith [hω.1]), RR_congr_lt (by linarith [hω.1]) hω.2 heq]
        have hRR : RR r₂ ω = 0 := by
          unfold RR
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
          · simp
          intro ξ _
          simp only
          rcases lt_or_ge ξ B with h | h
          · rw [rhi (show B ≤ ω - ξ by linarith [hω.1])]; ring
          · rw [rhi h]; ring
        rw [hRR])
    simpa using h
  -- I7: the outer red pairs through the tail
  have I7 : ∫ ω in T₀..l, cost l (muT A T₀) (fun _ => 1) r ω ≤ l ^ 2 * τ ^ 2 / a := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hT₀a (ii _ _ (by linarith) hT₀a)
      ((by fun_prop : Continuous fun ω : ℝ => 2 / a * ω + (-(2 / a) * T₀)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostR ω (by linarith [hω.1])]
        have := RRT_tail ha1 hAB (T₀ := T₀) h2BT hω.1.le (by linarith [hω.2])
        have e : 2 / a * (ω - T₀) = 2 / a * ω + (-(2 / a) * T₀) := by ring
        linarith)
    rw [int_affine] at h
    have e : 2 / a * (l ^ 2 - T₀ ^ 2) / 2 + -(2 / a) * T₀ * (l - T₀) = l ^ 2 * τ ^ 2 / a := by
      rw [hT₀]; field_simp; ring
    linarith
  have e1 : (A / l) ^ 2 / 2 = A ^ 2 / (2 * l ^ 2) := by field_simp
  linarith

/-- `D₂ = a³ + 2a² − a + 2` -/
def D2 (a : ℝ) : ℝ := a ^ 3 + 2 * a ^ 2 - a + 2

/-- **`g*` at scale `a/2` attains `a/(2D₂)`** -/
theorem J_star_L_opt (ha : 4 ≤ a) :
    ∫ ω in (0:ℝ)..(a / 2), cost (a / 2) (muT (a ^ 3 / (2 * D2 a)) (a / 2 * (1 - 2 / D2 a)))
        (fun _ => 1)
        (rd a (muT (a ^ 3 / (2 * D2 a)) (a / 2 * (1 - 2 / D2 a)))
          (lowInd ((a ^ 3 + 2 * a ^ 2) / (2 * D2 a)))) ω
      ≤ a / (2 * D2 a) := by
  have ha0 : 0 < a := by linarith
  have hDv : D2 a = a ^ 3 + 2 * a ^ 2 - a + 2 := rfl
  generalize D2 a = D at hDv ⊢
  have hD : 0 < D := by rw [hDv]; nlinarith
  have hD8 : 8 ≤ D := by rw [hDv]; nlinarith
  set A := a ^ 3 / (2 * D) with hA
  set B := (a ^ 3 + 2 * a ^ 2) / (2 * D) with hB
  set τ := 2 / D with hτ
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAB : A < B := by rw [hA, hB]; exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hABτ : A + B ≤ 1 - τ := by
    have e : A + B + τ = (2 * a ^ 3 + 2 * a ^ 2 + 4) / (2 * D) := by
      rw [hA, hB, hτ]; field_simp; ring
    have h : (2 * a ^ 3 + 2 * a ^ 2 + 4) / (2 * D) ≤ 1 := by
      rw [div_le_one (by positivity), hDv]; nlinarith
    linarith
  have h2B : 1 ≤ 2 * B := by
    rw [hB, mul_div_assoc', le_div_iff₀ (by positivity), hDv]; nlinarith
  have hτ4 : τ ≤ 1 / 4 := by
    rw [hτ, div_le_div_iff₀ hD (by norm_num)]; linarith
  have hB1 : 2 * B ≤ 5 / 4 := by
    rw [hB, mul_div_assoc', div_le_iff₀ (by positivity), hDv]; nlinarith
  have hl : 1 ≤ a / 2 := by linarith
  have h2BT : 2 * B ≤ a / 2 * (1 - τ) := by
    have : 3 / 2 ≤ a / 2 * (1 - τ) := by nlinarith
    linarith
  have hT2 : a / 2 ≤ 2 * (a / 2 * (1 - τ)) := by nlinarith
  have h := J_star_L (by linarith : (2:ℝ) ≤ a) hl hA0 hAB hτ0 hABτ h2B h2BT hT2
  have e : A ^ 2 / (2 * (a / 2) ^ 2) + (B - A) ^ 2 / (2 * a ^ 2) + (1 - τ - A - B) ^ 2 / a
        + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2)
        + (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 + (a / 2) ^ 2 * τ ^ 2 / a = a / (2 * D) := by
    have hDne := hD.ne'
    rw [hA, hB, hτ]; field_simp; rw [hDv]; ring
  rw [e] at h
  exact h

/-- with both classes coloured alike, `J2` is the c = 1 integrand at scale `a/2` -/
theorem J2_same (μ q ρ : ℝ → ℝ) :
    J2 a μ q μ q ρ = ∫ ω in (0:ℝ)..(a / 2), cost (a / 2) μ ρ (rd a μ q) ω := by
  unfold J2
  apply intervalIntegral.integral_congr
  intro ω _
  have hav : avg μ μ = μ := funext fun x => by unfold avg; ring
  simp only [cost2, cost, RR2, BB2, hav]
  split_ifs <;> ring

/-- **the c = 2 continuum value at `g*`**: `J2(g*) ≤ a/(2D₂)` for every real `a ≥ 4` -/
theorem J2_star_opt (ha : 4 ≤ a) :
    J2 a (muT (a ^ 3 / (2 * D2 a)) (a / 2 * (1 - 2 / D2 a)))
        (lowInd ((a ^ 3 + 2 * a ^ 2) / (2 * D2 a)))
        (muT (a ^ 3 / (2 * D2 a)) (a / 2 * (1 - 2 / D2 a)))
        (lowInd ((a ^ 3 + 2 * a ^ 2) / (2 * D2 a))) (fun _ => 1)
      ≤ a / (2 * D2 a) := by
  rw [J2_same]; exact J_star_L_opt ha

end AxayC2
