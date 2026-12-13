/-
  AxayCZ.SOSwapC — swapping the two colours (`col ↦ !col`) turns every class density `r` into
  `1 − r` and the z-density `ν` into `1 − ν`, and leaves the class costs `JOC`, `JPC` unchanged.
-/
import AxayCZ.PairMul
import Asym.Swap
import AxayCZ.PairSplit

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

lemma fr_not (col : ℕ → Bool) (k : ℕ) : fr (fun n => !col n) k = 1 - fr col k := by
  unfold fr; cases h : col k <;> simp [h]

lemma muC_not (a c i M : ℕ) (col : ℕ → Bool) (ξ : ℝ) :
    muC a c i M (fun n => !col n) ξ = 1 - muC a c i M col ξ := by
  unfold muC; exact fr_not col _

lemma rb_not {A : ℕ} (hA : A ≠ 0) (col : ℕ → Bool) (k : ℕ) :
    rb A (fun n => !col n) k = 1 - rb A col k := by
  unfold rb
  simp only [fr_not, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  have : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  field_simp

lemma colC_not (c i : ℕ) (col : ℕ → Bool) :
    colC c i (fun n => !col n) = fun u => !colC c i col u := rfl

lemma qC_not {a : ℕ} (ha : 2 ≤ a) (c i M : ℕ) (col : ℕ → Bool) (ξ : ℝ) :
    qC a c i M (fun n => !col n) ξ = 1 - qC a c i M col ξ := by
  unfold qC
  rw [colC_not, rb_not (by omega), muC_not]
  have : (a:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  field_simp; ring

lemma rC_not {a : ℕ} (ha : 2 ≤ a) (c i M : ℕ) (col : ℕ → Bool) :
    rC a c i M (fun n => !col n) = fun x => 1 - rC a c i M col x := by
  funext x
  have ha0 : (a:ℝ) ≠ 0 := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have e1 : muC a c i M (fun n => !col n) = fun y => 1 - muC a c i M col y :=
    funext (muC_not a c i M col)
  have e2 : qC a c i M (fun n => !col n) = fun y => 1 - qC a c i M col y :=
    funext (qC_not ha c i M col)
  unfold rC; rw [e1, e2]; exact rd_swap _ _ ha0 x

lemma rC_not_rd {a : ℕ} (ha : 2 ≤ a) (c i M : ℕ) (col : ℕ → Bool) :
    rC a c i M (fun n => !col n)
      = rd a (fun x => 1 - muC a c i M col x) (fun x => 1 - qC a c i M col x) := by
  have e1 : muC a c i M (fun n => !col n) = fun y => 1 - muC a c i M col y :=
    funext (muC_not a c i M col)
  have e2 : qC a c i M (fun n => !col n) = fun y => 1 - qC a c i M col y :=
    funext (qC_not ha c i M col)
  unfold rC; rw [e1, e2]

lemma nuG_not {c : ℕ} (hc : c ≠ 0) (a : ℕ) (col : ℕ → Bool) (k : ℕ) :
    nuG a c (fun n => !col n) k = 1 - nuG a c col k := by
  unfold nuG
  simp only [fr_not, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  have : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  field_simp

lemma ccG_not {c : ℕ} (hc : c ≠ 0) (a m : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    ccG a c m (fun n => !col n) ω = 1 - ccG a c m col ω := by
  unfold ccG
  split_ifs
  · exact nuG_not hc a col _
  · unfold rhoS; exact fr_not col _

lemma RRx_compl (r s : ℝ → ℝ) (ω : ℝ) :
    RRx (fun x => 1 - r x) (fun x => 1 - s x) ω = BBx r s ω := rfl

lemma BBx_compl (r s : ℝ → ℝ) (ω : ℝ) :
    BBx (fun x => 1 - r x) (fun x => 1 - s x) ω = RRx r s ω := by
  unfold BBx RRx
  apply intervalIntegral.integral_congr; intro ξ _; simp only; ring

variable {a c m j : ℕ}

theorem JOC_not (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col : ℕ → Bool) : JOC a c m (fun n => !col n) = JOC a c m col := by
  unfold JOC
  have hr : Col (rC a c c (c * m) col) := col_rC hco hc le_rfl hca ha2 (c * m) col
  rw [rC_not ha2]
  apply intervalIntegral.integral_congr; intro ω _
  simp only
  rw [ccG_not (by omega), BB_compl, Asym.Q_compl _ hr]
  have := RR_sub_BB hr ω
  linarith

theorem JPC_not (hco : Nat.Coprime a c) (hj1 : 1 ≤ j) (hjc : j < c) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col : ℕ → Bool) : JPC a c m j (fun n => !col n) = JPC a c m j col := by
  unfold JPC
  have hr : Col (rC a c j (c * m) col) := col_rC hco hj1 hjc.le hca ha2 (c * m) col
  have hs : Col (rC a c (c - j) (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  rw [rC_not ha2, rC_not ha2]
  apply intervalIntegral.integral_congr; intro ω _
  simp only
  rw [ccG_not (by omega), BBx_compl, Asym.Q_compl _ hr, Asym.Q_compl _ hs]
  have := RRx_sub_BBx hr hs ω
  linarith

end AxayCO
