/-
  AxayCZ.SOT1Tot — `T1_pairs` on the actual object (odd c = 2h + 1).

  Each pair `{j, c − j}` (`1 ≤ j ≤ h`) is oriented by `σ j`: the `+` member is `pl j`
  (`j` if `σ j`, else `c − j`) and the `−` member is `mn j`. Since `BBx` is symmetric, the
  T₁ integrand of `tot_ge_split`, `min((RR r_c − BB r_c)₊, Σ 2 BBx(r_j, r_{c−j}))`, equals
  `min((Pf r_c)₊, BPC)` with `r₊ = rd a μ_{pl j} q_{pl j}`, `r₋ = r_{mn j}`. So `T1_pairs`
  bounds the T₁ term of `tot_ge_split` from below.
-/
import AxayCZ.SOT1Pairs
import AxayCZ.SOTotSplit

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the `+` member of pair `j` -/
def plC (c : ℕ) (σ : ℕ → Bool) (j : ℕ) : ℕ := if σ j then j else c - j
/-- the `−` member of pair `j` -/
def mnC (c : ℕ) (σ : ℕ → Bool) (j : ℕ) : ℕ := if σ j then c - j else j

variable {a c h m : ℕ}

lemma plC_mem (hch : c = 2 * h + 1) (σ : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 (h + 1)) :
    1 ≤ plC c σ j ∧ plC c σ j ≤ c := by
  simp only [Finset.mem_Ico] at hj
  unfold plC; split_ifs <;> omega

lemma mnC_mem (hch : c = 2 * h + 1) (σ : ℕ → Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 (h + 1)) :
    1 ≤ mnC c σ j ∧ mnC c σ j ≤ c := by
  simp only [Finset.mem_Ico] at hj
  unfold mnC; split_ifs <;> omega

lemma BBx_orient (M : ℕ) (col : ℕ → Bool) (σ : ℕ → Bool) (j : ℕ) (ω : ℝ) :
    BBx (rC a c j M col) (rC a c (c - j) M col) ω
      = BBx (rd a (muC a c (plC c σ j) M col) (qC a c (plC c σ j) M col))
          (rC a c (mnC c σ j) M col) ω := by
  unfold plC mnC
  by_cases hσ : σ j = true
  · simp only [hσ, if_true]; rfl
  · simp only [hσ, Bool.false_eq_true, if_false]
    rw [BBx_comm]; rfl

/-- **T₁ of the actual object, from below.** -/
theorem T1_tot (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col σ : ℕ → Bool) {ρ : ℝ → ℝ} {γ mm x₁ ε Yh Yx : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ mm) (hm2 : mm ≤ 2 * γ) (hm1 : mm ≤ 1)
    (iρ : IntervalIntegrable ρ volume γ mm)
    (hYx : ∀ ω ∈ Icc 0 x₁,
      YloC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col)
          (fun j => qC a c (plC c σ j) (c * m) col) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col) mm ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ,
      YloC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col)
          (fun j => qC a c (plC c σ j) (c * m) col) ω
        + YhiC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col) mm ω
        ≤ Pf (rC a c c (c * m) col) ω)
    (hYlo : ∀ ω ∈ Icc γ mm,
      YloC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col)
          (fun j => qC a c (plC c σ j) (c * m) col) ω ≤ ε)
    (hYhi : ∀ ω ∈ Icc γ mm,
      YhiC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col) mm ω ≤ Yh)
    (hP : ∀ ω ∈ Icc γ mm, Pf (rC a c c (c * m) col) ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ mm, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ mm, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..mm,
        (YloC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col)
            (fun j => qC a c (plC c σ j) (c * m) col) ω
          + YhiC (Finset.Ico 1 (h + 1)) a (fun j => muC a c (plC c σ j) (c * m) col) mm ω))
        - (∫ ω in (0:ℝ)..mm, QmC (Finset.Ico 1 (h + 1)) a
            (fun j => muC a c (plC c σ j) (c * m) col) (fun j => qC a c (plC c σ j) (c * m) col)
            (fun j => rC a c (mnC c σ j) (c * m) col) mm ω)
        - x₁ * Yx - 8 * (max (ε - (2 * γ - mm) / 8) 0) ^ 2 - 8 * (max (Yh - (2 * γ - mm) / 8) 0) ^ 2
        - (4 / 3) * (∫ ω in γ..mm, ρ ω)
        + (∫ ω in γ..mm, min (YhbC (Finset.Ico 1 (h + 1)) a
            (fun j => qC a c (plC c σ j) (c * m) col) (fun j => rC a c (mnC c σ j) (c * m) col)
            mm ω) ((2 * γ - ω) / 12))
      ≤ ∫ ω in (0:ℝ)..1, min (max (RR (rC a c c (c * m) col) ω - BB (rC a c c (c * m) col) ω) 0)
          (∑ j ∈ Finset.Ico 1 (h + 1), 2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hc : 1 ≤ c := by omega
  set S := Finset.Ico 1 (h + 1)
  have hμ : ∀ j ∈ S, Col ((fun j => muC a c (plC c σ j) (c * m) col) j) := fun j _ =>
    col_muC a c _ _ col
  have hq : ∀ j ∈ S, Col ((fun j => qC a c (plC c σ j) (c * m) col) j) := fun j hj =>
    col_qC hco (plC_mem hch σ hj).1 (plC_mem hch σ hj).2 hca ha2 _ col
  have hf : ∀ j ∈ S, Col ((fun j => rC a c (mnC c σ j) (c * m) col) j) := fun j hj =>
    col_rC hco (mnC_mem hch σ hj).1 (mnC_mem hch σ hj).2 hca ha2 _ col
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 _ col
  have hPm : Measurable (Pf (rC a c c (c * m) col)) := by
    have : Continuous (Pf (rC a c c (c * m) col)) := by
      unfold Pf; exact (continuous_const.mul (continuous_Q hrc)).sub continuous_id
    exact this.measurable
  have main := T1_pairs S _ _ _ ha1 hμ hq hf hPm hx₁0 hx₁γ hγm hm2 hm1 iρ hYx hlow hYlo hYhi
    hP hρ0 hρD
  refine le_trans main (le_of_eq ?_)
  apply intervalIntegral.integral_congr
  intro ω _
  simp only
  have e1 : RR (rC a c c (c * m) col) ω - BB (rC a c c (c * m) col) ω
      = Pf (rC a c c (c * m) col) ω := by
    rw [RR_sub_BB hrc ω]; rfl
  rw [e1]
  congr 1
  unfold BPC
  apply Finset.sum_congr rfl
  intro j _
  rw [BBx_orient (c * m) col σ j ω]

end AxayCO
