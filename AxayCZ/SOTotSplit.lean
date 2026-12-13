/-
  AxayCZ.SOTotSplit — the total cost of a x + a y = c z (odd c) split into the pieces the
  ledgers read:
    JOC + Σ JPC ≥ E_Λ(r_c) + T₁ + T₂
      + (1/c)∫₀^u μ_c(Λω)(P_c₊ − e_R) + (1/c)∫_v^1 (1 − μ_c(Λω))(P_c₋ − e_B)
      + ∫₀^1 Σ_pairs [((μ_j + μ_{c−j})/c) X₊ + ((2 − μ_j − μ_{c−j})/c) X₋]
  (0 ≤ u ≤ v ≤ 1), where E_Λ(r_c) = ∫₀^Λ min(RR r_c, BB r_c) is the self-class energy.
-/
import AxayCZ.SODecompInt
import AxayCZ.SOT3Int

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

theorem tot_ge_split (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let rc := rC a c c M col
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let RS := fun ω => RR rc ω
    let BS := fun ω => BB rc ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
      2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
      2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 (h + 1),
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    E Λ rc
      + (∫ ω in (0:ℝ)..1, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in (0:ℝ)..u, (μ c ω / c) * (max (Pf rc ω) 0 - eR ω))
      + (∫ ω in v..1, ((1 - μ c ω) / c) * (max (-Pf rc ω) 0 - eB ω))
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 (h + 1),
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  intro M Λ rc μ RS BS RP BP X eR eB
  have D := tot_ge_decompA (m := m) hco hch hca ha2 col
  have T := T3_int hco hch hca ha2 hm col hu huv hv
  simp only at D T
  have hRB : ∀ ω, RS ω + RP ω - (BS ω + BP ω) = X ω := fun ω => by
    show RR rc ω + RP ω - (BB rc ω + BP ω) = RRall a c M col ω - BBall a c M col ω
    rw [RRall_pairs hch, BBall_pairs hch]
  have e3 : (∫ ω in (0:ℝ)..1, (ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      = ∫ ω in (0:ℝ)..1, (ccG a c m col ω * max (X ω) 0
        + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_congr; intro ω _
    show ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0
      = ccG a c m col ω * max (X ω) 0 + (1 - ccG a c m col ω) * max (-X ω) 0
    rw [← hRB, neg_sub]
  have eE : E Λ rc = ∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω) := rfl
  have ePf : ∀ ω, Pf rc ω = 2 * Q rc ω - ω := fun ω => rfl
  simp only [ePf]
  rw [eE]
  linarith

end AxayCO
