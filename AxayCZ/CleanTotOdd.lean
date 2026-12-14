/-
Prepared with an AI Assistant.

Cleaning lowers the true total cost, odd `c`.

The certified brackets (`odd_bracket_near`, `odd_bracketB_near`, `odd_plus_bracket_near`,
`odd_plus_bracketB_near`) are turned into statements about the true total cost `TotF`:
raising the self class `c` near `0` by a small red mass, or raising one class of a `J₊`
pair near `0` by any red mass supported in `[0, 4/5]`, does not increase `TotF`; and the
same with blue in place of red in the blue-first branches.
-/
import AxayCZ.CleanTot
import AxayCZ.CleanPair
import Asym.Swap

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h : ℕ}

/-! ## The bracket in the form used by the certified bounds -/

lemma Brk_eq {κ : ℝ → ℝ} (hκ : Col κ) (r : ℝ → ℝ) (Λ x : ℝ) :
    AxayBath.Brk κ r Λ x = (1 - x) - (∫ ω in x..1, κ ω) - Q r (Λ - x)
      + ∫ ω in (1:ℝ)..Λ, (1 - κ ω) := by
  unfold AxayBath.Brk
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hκ x 1) (ii_col hκ 1 Λ),
    intervalIntegral.integral_sub intervalIntegrable_const (ii_col hκ 1 Λ)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma sum_Icc_pairsT (hch : c = 2 * h + 1) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 c, f i = f c + ∑ j ∈ Finset.Ico 1 (h + 1), (f j + f (c - j)) := by
  have hc : 1 ≤ c := by omega
  rw [← Finset.insert_right_Ico hc, Finset.sum_insert (by simp)]
  congr 1
  subst hch
  exact sum_pairs h f

lemma ccG_eq_ccOdd (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (ha : 1 ≤ a) {m : ℕ}
    (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω1 : ω ≤ 1) :
    ccG a c m col ω = ccOdd a c h m col ω := by
  rw [ccG_split hco (by omega) ha hm col hω1, sum_Icc_pairsT hch]
  unfold ccOdd
  ring

lemma int_ccG_ccOdd (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (ha : 1 ≤ a) {m : ℕ}
    (hm : 1 ≤ m) (col : ℕ → Bool) {x : ℝ} (hx1 : x ≤ 1) (F : ℝ → ℝ) :
    (∫ ω in x..1, F (ccG a c m col ω)) = ∫ ω in x..1, F (ccOdd a c h m col ω) := by
  apply intervalIntegral.integral_congr
  intro ω hω
  rw [uIcc_of_le hx1] at hω
  simp only []; rw [ccG_eq_ccOdd hco hch ha hm col hω.2]

/-- a colour bump supported in `[0, ℓ]` has mass at most `ℓ` -/
lemma mass_le {e : ℝ → ℝ} (he : Col e) {ℓ Λ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓΛ : ℓ ≤ Λ)
    (hsupp : ∀ x, ℓ < x → e x = 0) : Q e Λ ≤ ℓ := by
  unfold Q
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col he 0 ℓ) (ii_col he ℓ Λ)]
  have h2 : (∫ x in ℓ..Λ, e x) = ∫ _x in ℓ..Λ, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [uIoc_of_le hℓΛ] at hx
    exact hsupp x hx.1
  have h1 : (∫ x in (0:ℝ)..ℓ, e x) ≤ ∫ _x in (0:ℝ)..ℓ, (1:ℝ) :=
    intervalIntegral.integral_mono_on hℓ0 (ii_col he 0 ℓ) intervalIntegrable_const
      (fun x _ => he.le_one x)
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero] at h1 h2
  rw [h2]; linarith

/-! ## Colour swap of the total cost -/

lemma BBx_compl2 (r s : ℝ → ℝ) (ω : ℝ) :
    BBx (fun x => 1 - r x) (fun x => 1 - s x) ω = RRx r s ω := by
  unfold BBx RRx
  apply intervalIntegral.integral_congr; intro ξ _; simp only; ring

lemma totI_swap (c : ℕ) (ν : ℝ → ℝ) (r : ℕ → ℝ → ℝ) (ω : ℝ) :
    totI c (fun ω => 1 - ν ω) (fun i x => 1 - r i x) ω = totI c ν r ω := by
  dsimp only [totI]
  have h1 : RR (fun x => 1 - r c x) ω = BB (r c) ω := rfl
  have h2 : BB (fun x => 1 - r c x) ω = RR (r c) ω := BB_compl _ _
  have h3 : ∑ j ∈ Finset.Ico 1 c, RRx (fun x => 1 - r j x) (fun x => 1 - r (c - j) x) ω
      = ∑ j ∈ Finset.Ico 1 c, BBx (r j) (r (c - j)) ω := rfl
  have h4 : ∑ j ∈ Finset.Ico 1 c, BBx (fun x => 1 - r j x) (fun x => 1 - r (c - j) x) ω
      = ∑ j ∈ Finset.Ico 1 c, RRx (r j) (r (c - j)) ω :=
    Finset.sum_congr rfl (fun j _ => BBx_compl2 _ _ _)
  rw [h1, h2, h3, h4]; ring

lemma TotF_swap (Λ : ℝ) (c : ℕ) (ν : ℝ → ℝ) (r : ℕ → ℝ → ℝ) :
    TotF Λ c (fun ω => 1 - ν ω) (fun i x => 1 - r i x) = TotF Λ c ν r := by
  unfold TotF
  apply intervalIntegral.integral_congr; intro ω _; exact totI_swap c ν r ω

lemma compl_upd (r : ℕ → ℝ → ℝ) (i0 : ℕ) (e : ℝ → ℝ) :
    (fun i x => 1 - Function.update r i0 (fun x => r i0 x - e x) i x)
      = Function.update (fun i x => 1 - r i x) i0 (fun x => (1 - r i0 x) + e x) := by
  funext i x
  by_cases hi : i = i0
  · subst hi; simp only [Function.update_self]; ring
  · simp only [Function.update_of_ne hi]

variable {ν e : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **blue cleaning of the self class `c`** -/
theorem clean_tot_selfB (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c)
    (he : Col e) (hre : Col (fun x => r c x - e x)) {Λ ℓ κ0 : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x, ℓ < x → e x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, κ0 ≤ AxayBath.Brk (fun ω => 1 - ν ω) (fun y => 1 - r c y) Λ x)
    (hm : Q e Λ ≤ 2 * κ0) :
    TotF Λ c ν (Function.update r c (fun x => r c x - e x)) ≤ TotF Λ c ν r := by
  rw [← TotF_swap Λ c ν (Function.update r c _), ← TotF_swap Λ c ν r, compl_upd]
  have hre' : Col (fun x => (1 - r c x) + e x) := by
    have := hre.compl
    convert this using 1; funext x; ring
  exact clean_tot_self (r := fun i x => 1 - r i x) hν.compl (fun i h1 h2 => (hr i h1 h2).compl)
    hc he hre' hΛ hsupp hBr hm

/-- **blue cleaning of one class of a pair** -/
theorem clean_tot_crossB {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (he : Col e)
    (hre : Col (fun x => r j0 x - e x)) {Λ ℓ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x, ℓ < x → e x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ,
      0 ≤ AxayBath.Brk (fun ω => 1 - ν ω) (fun y => 1 - r (c - j0) y) Λ x) :
    TotF Λ c ν (Function.update r j0 (fun x => r j0 x - e x)) ≤ TotF Λ c ν r := by
  rw [← TotF_swap Λ c ν (Function.update r j0 _), ← TotF_swap Λ c ν r, compl_upd]
  have hre' : Col (fun x => (1 - r j0 x) + e x) := by
    have := hre.compl
    convert this using 1; funext x; ring
  exact clean_tot_cross (r := fun i x => 1 - r i x) hj1 hjc hjj hν.compl
    (fun i h1 h2 => (hr i h1 h2).compl) he hre' hΛ hsupp hBr


/-! ## The J₊ bracket with the branch chosen once for all `x` -/

/-- the red-first `J₊` bracket bound, with the branch independent of `x` -/
theorem odd_plus_unif (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b ε L B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (qC a c c (c * m) col) Y b ε) (hb : 12 / 25 ≤ b)
    (hε : b / a + ε ≤ 1 / 2000) (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) :
    (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
        - Q (rC a c (c - j) (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω))
    ∨ (3 / 4 - Q (rC a c (c - j) (c * m) col) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccOdd a c h m col ω)
        - Q (rC a c j (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω)) := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hjj : Col (rC a c j (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hkk : Col (rC a c (c - j) (c * m) col) :=
    col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hcc := odd_cc_total hco hch hca ha2 m col hRF hb hε hL hL5
  have hfi : IntervalIntegrable (ccOdd a c h m col) volume 0 1 :=
    ii_of_bound_on (measurable_ccOdd col) zero_le_one (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccOdd_nonneg col ω)]; exact ccOdd_le_one hch col ω)
  have hsplit : ∀ x, 0 ≤ x → x ≤ 1 →
      ∫ ω in x..1, ccOdd a c h m col ω ≤ ∫ ω in (0:ℝ)..1, ccOdd a c h m col ω := by
    intro x hx0 hx1
    have i1 : IntervalIntegrable (ccOdd a c h m col) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (ccOdd a c h m col) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, ccOdd a c h m col ω :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => ccOdd_nonneg col ω)
    linarith
  obtain ⟨hR, -⟩ := odd_pair_parts hco hch hca ha2 m col hj hL
  have hnum : L ≤ 2 * (3 / 128) * (1 / 1000) := by linarith
  rcases hCQ with ⟨-, hJ1, hK2⟩ | ⟨-, hK1, hJ2⟩
  · left
    refine ⟨hJ1, fun x hx0 hx1 => ?_⟩
    have hs := hsplit x hx0 hx1
    have hf := front_of_coarse hjj hJ1 (β := 1 / 32) (by norm_num)
    have hm := pair_mass hjj hkk hν (Λ := (a:ℝ) / c) (β := 1 / 32) (κ := 3 / 128) (E := 1 / 1000)
      (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num) (by norm_num) (by linarith) hK2
      (by linarith) hx0
    linarith
  · right
    refine ⟨hK1, fun x hx0 hx1 => ?_⟩
    have hs := hsplit x hx0 hx1
    have hf := front_of_coarse hkk hK1 (β := 1 / 32) (by norm_num)
    have hR' : ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω
        * (2 * AxayCO.RRx (rC a c (c - j) (c * m) col) (rC a c j (c * m) col) ω) ≤ L := by
      have e : (fun ω => ccG a c m col ω
          * (2 * AxayCO.RRx (rC a c (c - j) (c * m) col) (rC a c j (c * m) col) ω))
          = fun ω => ccG a c m col ω
          * (2 * AxayCO.RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω) := by
        funext ω; rw [AxayCO.RRx_comm]
      rw [e]; exact hR
    have hm := pair_mass hkk hjj hν (Λ := (a:ℝ) / c) (β := 1 / 32) (κ := 3 / 128) (E := 1 / 1000)
      (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num) (by norm_num) (by linarith) hJ2
      (by linarith) hx0
    linarith

/-- the blue-first `J₊` bracket bound, with the branch independent of `x` -/
theorem odd_plus_unifB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b ε L B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) Y b ε) (hb : 12 / 25 ≤ b)
    (hε : b / a + ε ≤ 1 / 2000) (hL : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂
      (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
      (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
        (fun x => 1 - qC a c (c - j) (c * m) col x)))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) :
    (3 / 4 - Q (fun y => 1 - rC a c j (c * m) col y) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
        - Q (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω)
    ∨ (3 / 4 - Q (fun y => 1 - rC a c (c - j) (c * m) col y) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccOdd a c h m col ω))
        - Q (fun y => 1 - rC a c j (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω) := by
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hΛ1 : (1:ℝ) ≤ (a:ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hjj : Col (rC a c j (c * m) col) := col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  have hkk : Col (rC a c (c - j) (c * m) col) :=
    col_rC hco (by omega) (by omega) hca ha2 (c * m) col
  rw [← compl_rC, ← compl_rC] at hCQ
  have hcc := odd_ccB_total hco hch hca ha2 m col hRF hb hε hL hL5
  have hfi : IntervalIntegrable (fun ω => 1 - ccOdd a c h m col ω) volume 0 1 :=
    ii_of_bound_on (measurable_const.sub (measurable_ccOdd col)) zero_le_one (C := 1)
      (fun ω _ => by
        have := ccOdd_nonneg (a := a) (c := c) (h := h) (m := m) col ω
        have := ccOdd_le_one (a := a) (h := h) (m := m) hch col ω
        show |1 - ccOdd a c h m col ω| ≤ 1
        rw [abs_le]; constructor <;> linarith)
  have hsplit : ∀ x, 0 ≤ x → x ≤ 1 → ∫ ω in x..1, (1 - ccOdd a c h m col ω)
      ≤ ∫ ω in (0:ℝ)..1, (1 - ccOdd a c h m col ω) := by
    intro x hx0 hx1
    have i1 : IntervalIntegrable (fun ω => 1 - ccOdd a c h m col ω) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (fun ω => 1 - ccOdd a c h m col ω) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, (1 - ccOdd a c h m col ω) :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => by
        have := ccOdd_le_one (a := a) (h := h) (m := m) hch col ω; linarith)
    linarith
  obtain ⟨-, hR⟩ := odd_pair_parts hco hch hca ha2 m col hj hL
  have hnum : L ≤ 2 * (3 / 128) * (1 / 1000) := by linarith
  have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (fun ω => 1 - ccG a c m col ω) ω)
      = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  rcases hCQ with ⟨-, hJ1, hK2⟩ | ⟨-, hK1, hJ2⟩
  · left
    refine ⟨hJ1, fun x hx0 hx1 => ?_⟩
    have hs := hsplit x hx0 hx1
    have hf := front_of_coarse hjj.compl hJ1 (β := 1 / 32) (by norm_num)
    have hm := pair_mass hjj.compl hkk.compl hν.compl (Λ := (a:ℝ) / c) (β := 1 / 32)
      (κ := 3 / 128) (E := 1 / 1000) (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num)
      (by norm_num) (by linarith) hK2 (by linarith) hx0
    rw [hS] at hm
    linarith
  · right
    refine ⟨hK1, fun x hx0 hx1 => ?_⟩
    have hs := hsplit x hx0 hx1
    have hf := front_of_coarse hkk.compl hK1 (β := 1 / 32) (by norm_num)
    have hR' : ∫ ω in (1:ℝ)..((a:ℝ) / c), (fun ω => 1 - ccG a c m col ω) ω
        * (2 * AxayCO.RRx (fun x => 1 - rC a c (c - j) (c * m) col x)
            (fun x => 1 - rC a c j (c * m) col x) ω) ≤ L := by
      have e : (fun ω => (fun ω => 1 - ccG a c m col ω) ω
          * (2 * AxayCO.RRx (fun x => 1 - rC a c (c - j) (c * m) col x)
            (fun x => 1 - rC a c j (c * m) col x) ω))
          = fun ω => (fun ω => 1 - ccG a c m col ω) ω
          * (2 * AxayCO.RRx (fun x => 1 - rC a c j (c * m) col x)
            (fun x => 1 - rC a c (c - j) (c * m) col x) ω) := by
        funext ω; rw [AxayCO.RRx_comm]
      rw [e]; exact hR
    have hm := pair_mass hkk.compl hjj.compl hν.compl (Λ := (a:ℝ) / c) (β := 1 / 32)
      (κ := 3 / 128) (E := 1 / 1000) (X₂ := X₂) (x := x) hΛ1 (by norm_num) (by norm_num)
      (by norm_num) (by linarith) hJ2 (by linarith) hx0
    rw [hS] at hm
    linarith


/-! ## Cleaning lowers the true total cost (odd `c`, near-extremal regime) -/

lemma ca_of_34 (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) : c ≤ a ∧ 2 ≤ a := by
  have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
  have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma Lam_ge_one (hc : 1 ≤ c) (hca : c ≤ a) : (1:ℝ) ≤ (a:ℝ) / c := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca

/-- **red cleaning of the self class `c` lowers the true total cost** (odd `c`, red-first):
raising `r_c` on `[0, ℓ]`, `ℓ ≤ 1/10`, by any red density bump keeps the colour valid
and does not increase the total cost -/
theorem tot_clean_odd_self (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) {e : ℝ → ℝ} {ℓ : ℝ} (he : Col e)
    (hre : Col (fun x => rC a c c (c * m) col x + e x)) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 10)
    (hsupp : ∀ x, ℓ < x → e x = 0) :
    TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) c
          (fun x => rC a c c (c * m) col x + e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  refine clean_tot_self (κ0 := 1 / 10) (ℓ := ℓ) hν
    (fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col) hc he hre (by linarith) hsupp ?_ ?_
  · intro x hx
    have hb := odd_bracket_near hco hch hc3 ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
      (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2]) (fun t => t)
    show 1 / 10 ≤ AxayBath.Brk (ccG a c m col) (rC a c c (c * m) col) ((a:ℝ) / c) x
    rw [Brk_eq hν, hi]
    linarith [hx.2]
  · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
    linarith

/-- **blue cleaning of the self class `c` lowers the true total cost** (odd `c`, blue-first) -/
theorem tot_clean_odd_selfB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
      (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) {e : ℝ → ℝ} {ℓ : ℝ} (he : Col e)
    (hre : Col (fun x => rC a c c (c * m) col x - e x)) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 10)
    (hsupp : ∀ x, ℓ < x → e x = 0) :
    TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) c
          (fun x => rC a c c (c * m) col x - e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  refine clean_tot_selfB (κ0 := 1 / 10) (ℓ := ℓ) hν
    (fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col) hc he hre (by linarith) hsupp ?_ ?_
  · intro x hx
    have hb := odd_bracketB_near hco hch hc3 ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
      (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
        = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
      congr 1; funext ω; ring
    show 1 / 10 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
      (fun y => 1 - rC a c c (c * m) col y) ((a:ℝ) / c) x
    rw [Brk_eq hν.compl, hS]
    beta_reduce at hi
    rw [hi]
    linarith [hx.2]
  · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
    linarith

/-- **red cleaning of a `J₊` pair lowers the true total cost** (odd `c`, red-first):
one class of the pair, chosen once, can be raised on `[0, ℓ]`, `ℓ ≤ 4/5`, by any red
density bump without increasing the total cost -/
theorem tot_clean_odd_plus (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ}
    {j : ℕ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) :
    (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁ ∧
      ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c (j) (c * m) col x + e x) → ℓ ≤ 4 / 5
        → (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) (j)
          (fun x => rC a c (j) (c * m) col x + e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col))
    ∨ (3 / 4 - Q (rC a c (c - j) (c * m) col) (3 / 4) ≤ X₁ ∧
      ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c (c - j) (c * m) col x + e x) → ℓ ≤ 4 / 5
        → (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) (c - j)
          (fun x => rC a c (c - j) (c * m) col x + e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col)) := by
  obtain ⟨hca, ha2, n1, n3, hX1', hX2'⟩ := near_setup hch hc3 ha34 hζ0 hζ hb53 hX1 hX2
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hr := fun i (h1 : 1 ≤ i) (h2 : i ≤ c) => col_rC hco h1 h2 hca ha2 (c * m) col
  rcases odd_plus_unif hco hch hca ha2 m col hRF (by linarith) n1 hN n3 hj hCQ hX1' hX2' with
    ⟨hq, hB⟩ | ⟨hq, hB⟩
  · left
    refine ⟨hq, fun e ℓ he hre hℓ hsupp => ?_⟩
    refine clean_tot_cross (r := fun i => rC a c i (c * m) col) (j0 := j) (by omega) (by omega)
      (by omega) hν hr he hre (by linarith) hsupp ?_
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2]) (fun t => t)
    show 0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - j) (c * m) col) ((a:ℝ) / c) x
    rw [Brk_eq hν, hi]
    linarith [hx.2]
  · right
    refine ⟨hq, fun e ℓ he hre hℓ hsupp => ?_⟩
    have hcj : c - (c - j) = j := by omega
    refine clean_tot_cross (r := fun i => rC a c i (c * m) col) (j0 := c - j) (by omega)
      (by omega) (by omega) hν hr he hre (by linarith) hsupp ?_
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2]) (fun t => t)
    show 0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - (c - j)) (c * m) col) ((a:ℝ) / c) x
    rw [hcj, Brk_eq hν, hi]
    linarith [hx.2]

/-- **blue cleaning of a `J₊` pair lowers the true total cost** (odd `c`, blue-first) -/
theorem tot_clean_odd_plusB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ}
    {j : ℕ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
      (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂
      (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
      (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
        (fun x => 1 - qC a c (c - j) (c * m) col x))) :
    (3 / 4 - Q (fun y => 1 - rC a c j (c * m) col y) (3 / 4) ≤ X₁ ∧
      ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c (j) (c * m) col x - e x) → ℓ ≤ 4 / 5
        → (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) (j)
          (fun x => rC a c (j) (c * m) col x - e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col))
    ∨ (3 / 4 - Q (fun y => 1 - rC a c (c - j) (c * m) col y) (3 / 4) ≤ X₁ ∧
      ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c (c - j) (c * m) col x - e x) → ℓ ≤ 4 / 5
        → (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) (c - j)
          (fun x => rC a c (c - j) (c * m) col x - e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col)) := by
  obtain ⟨hca, ha2, n1, n3, hX1', hX2'⟩ := near_setup hch hc3 ha34 hζ0 hζ hb53 hX1 hX2
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hr := fun i (h1 : 1 ≤ i) (h2 : i ≤ c) => col_rC hco h1 h2 hca ha2 (c * m) col
  have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
      = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  rcases odd_plus_unifB hco hch hca ha2 m col hRF (by linarith) n1 hN n3 hj hCQ hX1' hX2' with
    ⟨hq, hB⟩ | ⟨hq, hB⟩
  · left
    refine ⟨hq, fun e ℓ he hre hℓ hsupp => ?_⟩
    refine clean_tot_crossB (r := fun i => rC a c i (c * m) col) (j0 := j) (by omega) (by omega)
      (by omega) hν hr he hre (by linarith) hsupp ?_
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    show 0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
      (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c) x
    rw [Brk_eq hν.compl, hS]
    beta_reduce at hi
    rw [hi]
    linarith [hx.2]
  · right
    refine ⟨hq, fun e ℓ he hre hℓ hsupp => ?_⟩
    have hcj : c - (c - j) = j := by omega
    refine clean_tot_crossB (r := fun i => rC a c i (c * m) col) (j0 := c - j) (by omega)
      (by omega) (by omega) hν hr he hre (by linarith) hsupp ?_
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    show 0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
      (fun y => 1 - rC a c (c - (c - j)) (c * m) col y) ((a:ℝ) / c) x
    rw [hcj, Brk_eq hν.compl, hS]
    beta_reduce at hi
    rw [hi]
    linarith [hx.2]

end AxayCO
