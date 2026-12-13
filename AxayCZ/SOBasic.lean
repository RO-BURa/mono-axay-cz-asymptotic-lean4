/-
  AxayCZ.SOBasic — elementary lemmas for the second-order lower bound for all c
  (document `proof_c_general_second_order.md`, §1–§2):
    * `mix_split`, `min_split`, `decompA_point` — the exact decomposition (A), pointwise;
    * `pair_tiny`  — lemma L1 for one residue pair;
    * `BBx_ge_blue` — lemma L2 (pair blue mass);
    * `int_min_tri`, `trade_off` — lemma L3 (class-by-class trade-off);
    * `deficit_quad` — lemma L4.
-/
import AxayCZ.PairSplit
import AxayCZ.PairBits

open MeasureTheory Set Asym AxayCO

noncomputable section

namespace AxaySO

variable {μ q s r : ℝ → ℝ} {a ω : ℝ}

/-- a mixture of two costs splits into their minimum and the two one-sided excesses -/
lemma mix_split (χ R B : ℝ) :
    χ * R + (1 - χ) * B = min R B + χ * max (R - B) 0 + (1 - χ) * max (B - R) 0 := by
  rcases le_total R B with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- the self/pair split of a minimum (the pair red part `RP ≥ 0` is dropped) -/
lemma min_split {RS BS RP BP : ℝ} (hRP : 0 ≤ RP) (hBP : 0 ≤ BP) :
    min RS BS + min (max (RS - BS) 0) BP ≤ min (RS + RP) (BS + BP) := by
  rcases le_total BS RS with h | h
  · rw [min_eq_right h, max_eq_left (by linarith)]
    apply le_min
    · have := min_le_left (RS - BS) BP; linarith
    · have := min_le_right (RS - BS) BP; linarith
  · rw [min_eq_left h, max_eq_right (by linarith), min_eq_left hBP]
    apply le_min <;> linarith

/-- **decomposition (A), pointwise**: for a sum colour `χ ∈ [0,1]` -/
theorem decompA_point {χ RS BS RP BP : ℝ} (_hχ0 : 0 ≤ χ) (_hχ1 : χ ≤ 1)
    (hRP : 0 ≤ RP) (hBP : 0 ≤ BP) :
    min RS BS + min (max (RS - BS) 0) BP
        + χ * max ((RS + RP) - (BS + BP)) 0 + (1 - χ) * max ((BS + BP) - (RS + RP)) 0
      ≤ χ * (RS + RP) + (1 - χ) * (BS + BP) := by
  rw [mix_split χ (RS + RP) (BS + BP)]
  have := min_split (RS := RS) (BS := BS) hRP hBP
  linarith

/-- the same with the roles of red and blue exchanged (used on free sums `ω > 1`) -/
theorem decompA_point' {RS BS RP BP : ℝ} (hRP : 0 ≤ RP) (hBP : 0 ≤ BP) :
    min RS BS + min (max (BS - RS) 0) RP ≤ min (RS + RP) (BS + BP) := by
  have := min_split (RS := BS) (BS := RS) hBP hRP
  rw [min_comm BS RS, min_comm (BS + BP) (RS + RP)] at this
  exact this

/-- **lemma L1 for one pair**: `Q_j + Q_k − ω ≥ −(ω − Q_j)` (blue mass of either member) -/
lemma pair_tiny (hs : Col s) (hω : 0 ≤ ω) (r : ℝ → ℝ) :
    -(ω - Q r ω) ≤ Q r ω + Q s ω - ω := by
  have := Q_nonneg hs hω; linarith

/-- **lemma L2**: blue multiples of one pair member against the other member:
  `b_j ∗ b_k (ω) ≥ (1/a) ∫₀^ω (1 − μ_j) − Q_k(ω)` -/
theorem BBx_ge_blue (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (hs : Col s) (hω : 0 ≤ ω) :
    (1 / a) * (∫ ξ in (0:ℝ)..ω, (1 - μ ξ)) - Q s ω ≤ BBx (rd a μ q) s ω := by
  have ha0 : 0 < a := by linarith
  have hia : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hν : Col (fun x => 1 - μ x) := hμ.compl
  have hνa : Col (fun x => (1 / a) * (1 - μ x)) :=
    ⟨measurable_const.mul hν.meas, fun x => mul_nonneg (by positivity) (hν.nonneg x),
      fun x => by have := hν.le_one x; have := hν.nonneg x; nlinarith⟩
  have hb : Col (fun x => 1 - rd a μ q x) := (Col.rd ha hμ hq).compl
  have hsc : Col (fun x => 1 - s x) := hs.compl
  -- (1/a)(1 − μ) ≤ 1 − rd a μ q pointwise
  have hpt : ∀ x, (1 / a) * (1 - μ x) ≤ 1 - rd a μ q x := by
    intro x; unfold rd
    have := hq.le_one x; have := hμ.le_one x
    have h1a : 0 ≤ 1 - 1 / a := by linarith
    have : (1 - 1 / a) * q x ≤ 1 - 1 / a := by nlinarith
    have e : μ x / a = (1 / a) * μ x := by ring
    rw [e]; linarith
  have hmono := RRx_mono hνa hb hsc hsc hpt (fun x => le_rfl) hω
  -- RRx ((1/a) ν) (1 − s) = (1/a) * RRx ν (1 − s)
  have hsm : RRx (fun x => (1 / a) * (1 - μ x)) (fun x => 1 - s x) ω
      = (1 / a) * RRx (fun x => 1 - μ x) (fun x => 1 - s x) ω := by
    have := RRx_smul (1 / a) 1 (fun x => 1 - μ x) (fun x => 1 - s x) ω
    simp only [one_mul, mul_one] at this; exact this
  -- RRx ν (1 − s) = N − RRx ν s ≥ N − Q s
  have hsplit : RRx (fun x => 1 - μ x) (fun x => 1 - s x) ω
      = (∫ ξ in (0:ℝ)..ω, (1 - μ ξ)) - RRx (fun x => 1 - μ x) s ω := by
    unfold RRx
    rw [← intervalIntegral.integral_sub (ii_col hν 0 ω) (ii_prod hν hs ω 0 ω)]
    congr 1; funext ξ; ring
  have hle : RRx (fun x => 1 - μ x) s ω ≤ Q s ω := by
    rw [RRx_comm]; exact RRx_le_Q hs hν hω
  have hQ := Q_nonneg hs hω
  have hN : 0 ≤ ∫ ξ in (0:ℝ)..ω, (1 - μ ξ) :=
    intervalIntegral.integral_nonneg hω (fun x _ => hν.nonneg x)
  unfold BBx
  have hia0 : 0 ≤ 1 / a := by positivity
  have k : (1 / a) * Q s ω ≤ Q s ω := by nlinarith
  have k2 : (1 / a) * (RRx (fun x => 1 - μ x) s ω) ≤ (1 / a) * Q s ω :=
    mul_le_mul_of_nonneg_left hle hia0
  rw [hsm, hsplit] at hmono
  nlinarith

/-- the triangle integral `∫₀^D min(αζ, κ(D − ζ)) = ακD²/(2(α + κ))` -/
lemma int_min_tri {α κ D : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hD : 0 ≤ D) :
    ∫ ζ in (0:ℝ)..D, min (α * ζ) (κ * (D - ζ)) = α * κ * D ^ 2 / (2 * (α + κ)) := by
  have hak : 0 < α + κ := by linarith
  set ts := κ * D / (α + κ) with hts
  have hts0 : 0 ≤ ts := by positivity
  have htsD : ts ≤ D := by rw [hts, div_le_iff₀ hak]; nlinarith
  have hcont : Continuous (fun ζ : ℝ => min (α * ζ) (κ * (D - ζ))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 ts)
    (hcont.intervalIntegrable ts D)]
  have l1 : ∫ ζ in (0:ℝ)..ts, min (α * ζ) (κ * (D - ζ)) = ∫ ζ in (0:ℝ)..ts, α * ζ := by
    apply intervalIntegral.integral_congr
    intro ζ hζ
    rw [uIcc_of_le hts0] at hζ
    simp only
    have h2 : ζ * (α + κ) ≤ κ * D := by
      have := hζ.2; rw [hts, le_div_iff₀ hak] at this; linarith
    rw [min_eq_left (by nlinarith)]
  have l2 : ∫ ζ in ts..D, min (α * ζ) (κ * (D - ζ)) = ∫ ζ in ts..D, κ * (D - ζ) := by
    apply intervalIntegral.integral_congr
    intro ζ hζ
    rw [uIcc_of_le htsD] at hζ
    simp only
    have h2 : κ * D ≤ ζ * (α + κ) := by
      have := hζ.1; rw [hts, div_le_iff₀ hak] at this; linarith
    rw [min_eq_right (by nlinarith)]
  rw [l1, l2]
  have i1 : ∫ ζ in (0:ℝ)..ts, α * ζ = α * (ts ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have i2 : ∫ ζ in ts..D, κ * (D - ζ) = κ * ((D - ts) ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_sub (μ := volume) (a := ts) (b := D)
      (f := fun _ : ℝ => D) (g := fun x : ℝ => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _)
    rw [this, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]; ring
  rw [i1, i2, hts]
  field_simp
  ring

/-- **lemma L3 (trade-off)**: a red multiple at `ζ` costs `αζ`, a blue one `κ(D − ζ)`;
  whatever the colour `μ`, the total is at least `ακD²/(2(α+κ))` -/
theorem trade_off (hμ : Col μ) {α κ D : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hD : 0 ≤ D) :
    α * κ * D ^ 2 / (2 * (α + κ))
      ≤ ∫ ζ in (0:ℝ)..D, (α * ζ * μ ζ + κ * (D - ζ) * (1 - μ ζ)) := by
  rw [← int_min_tri hα hκ hD]
  apply intervalIntegral.integral_mono_on hD
  · exact (by fun_prop : Continuous (fun ζ : ℝ => min (α * ζ) (κ * (D - ζ)))).intervalIntegrable _ _
  · have h1 : IntervalIntegrable (fun ζ => α * ζ * μ ζ) volume 0 D :=
      (ii_col hμ 0 D).continuousOn_mul (by fun_prop : Continuous fun ζ : ℝ => α * ζ).continuousOn
    have h2 : IntervalIntegrable (fun ζ => κ * (D - ζ) * (1 - μ ζ)) volume 0 D :=
      (ii_col hμ.compl 0 D).continuousOn_mul
        (by fun_prop : Continuous fun ζ : ℝ => κ * (D - ζ)).continuousOn
    exact h1.add h2
  · intro ζ hζ
    have hm0 := hμ.nonneg ζ; have hm1 := hμ.le_one ζ
    have e : α * ζ * μ ζ + κ * (D - ζ) * (1 - μ ζ)
        = μ ζ * (α * ζ) + (1 - μ ζ) * (κ * (D - ζ)) := by ring
    rw [e]
    have := min_le_left (α * ζ) (κ * (D - ζ)); have := min_le_right (α * ζ) (κ * (D - ζ))
    nlinarith

/-- **lemma L4**: `θ(1 − 2δ)² + Hδ² ≥ θ − 4θ²/H` -/
lemma deficit_quad {θ H δ : ℝ} (hθ : 0 ≤ θ) (hH : 0 < H) :
    θ - 4 * θ ^ 2 / H ≤ θ * (1 - 2 * δ) ^ 2 + H * δ ^ 2 := by
  have e : θ - 4 * θ ^ 2 / H = (θ * H - 4 * θ ^ 2) / H := by field_simp
  rw [e, div_le_iff₀ hH]
  nlinarith [sq_nonneg (H * δ - 2 * θ), mul_nonneg (mul_nonneg hθ hH.le) (sq_nonneg δ)]

end AxaySO
