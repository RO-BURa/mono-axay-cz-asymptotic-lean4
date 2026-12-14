/-
Prepared with an AI Assistant.

Cleaning lowers the true total cost, even `c = 2h`.

For even `c` the self classes `c` and `h` have only a mean bracket.  Raising both classes
by the same small bump `e` changes the total cost by
`-2 ∫ e·(Brk r_c + Brk r_h) + 2 ∫ RR e = -4 ∫ e·Brk(avg) + 2 ∫ RR e ≤ -4 κ₀ m + 2 m² ≤ 0`
when the mass `m` of `e` is at most `2 κ₀`.  The `J₊` pairs are handled as for odd `c`.
-/
import AxayCZ.CleanTotOdd
import AxayCZ.CleanPairE

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h : ℕ}

/-! ## The mean bracket -/

lemma Q_avg {r s : ℝ → ℝ} (hr : Col r) (hs : Col s) (t : ℝ) :
    Q (avg r s) t = (Q r t + Q s t) / 2 := by
  unfold Q avg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (ii_col hr _ _) (ii_col hs _ _)]

lemma Brk_avg {κ r s : ℝ → ℝ} (hr : Col r) (hs : Col s) (Λ x : ℝ) :
    AxayBath.Brk κ (avg r s) Λ x = (AxayBath.Brk κ r Λ x + AxayBath.Brk κ s Λ x) / 2 := by
  unfold AxayBath.Brk
  rw [Q_avg hr hs]
  ring

lemma int_eBrk_avg {κ r s e : ℝ → ℝ} (hκ : Col κ) (hr : Col r) (hs : Col s) (he : Col e)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk κ (avg r s) Λ x)
      = ((∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk κ r Λ x)
        + ∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk κ s Λ x) / 2 := by
  have Ir := AxayBath.ii_triK_ω (AxayBath.lin_meas hκ hr he) zero_le_one
    (AxayBath.lin_abs hκ hr he) hΛ
  have Is := AxayBath.ii_triK_ω (AxayBath.lin_meas hκ hs he) zero_le_one
    (AxayBath.lin_abs hκ hs he) hΛ
  have Er : (∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk κ r Λ x)
      = ∫ ξ in (0:ℝ)..Λ, -(∫ ω in (0:ℝ)..Λ, AxayBath.triK (AxayBath.lin κ r e) ω ξ) := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le hΛ] at hξ
    simp only []
    rw [AxayBath.lin_inner hκ hr he hξ.1 hξ.2]; ring
  have Es : (∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk κ s Λ x)
      = ∫ ξ in (0:ℝ)..Λ, -(∫ ω in (0:ℝ)..Λ, AxayBath.triK (AxayBath.lin κ s e) ω ξ) := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le hΛ] at hξ
    simp only []
    rw [AxayBath.lin_inner hκ hs he hξ.1 hξ.2]; ring
  have Ea : (∫ x in (0:ℝ)..Λ, e x * AxayBath.Brk κ (avg r s) Λ x)
      = ∫ ξ in (0:ℝ)..Λ, (-(∫ ω in (0:ℝ)..Λ, AxayBath.triK (AxayBath.lin κ r e) ω ξ)
          - ∫ ω in (0:ℝ)..Λ, AxayBath.triK (AxayBath.lin κ s e) ω ξ) / 2 := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le hΛ] at hξ
    simp only []
    rw [Brk_avg hr hs, AxayBath.lin_inner hκ hr he hξ.1 hξ.2,
      AxayBath.lin_inner hκ hs he hξ.1 hξ.2]; ring
  have Irn : IntervalIntegrable
      (fun ξ => -(∫ ω in (0:ℝ)..Λ, AxayBath.triK (AxayBath.lin κ r e) ω ξ)) volume 0 Λ := Ir.neg
  rw [Ea, Er, Es, intervalIntegral.integral_div, intervalIntegral.integral_sub Irn Is,
    intervalIntegral.integral_neg, intervalIntegral.integral_neg]
  ring

/-! ## Raising both self classes of `c = 2h` -/

variable {ν e : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **cleaning both self classes `c` and `h` of `c = 2h` lowers the total cost** -/
theorem clean_tot_both (hch : c = 2 * h) (hh : 1 ≤ h) (hν : Col ν)
    (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (he : Col e)
    (hrc : Col (fun x => r c x + e x)) (hrh : Col (fun x => r h x + e x)) {Λ ℓ κ0 : ℝ}
    (hΛ : 0 ≤ Λ) (hsupp : ∀ x, ℓ < x → e x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, κ0 ≤ AxayBath.Brk ν (avg (r c) (r h)) Λ x)
    (hm : Q e Λ ≤ 2 * κ0) :
    TotF Λ c ν (Function.update (Function.update r c (fun x => r c x + e x)) h
      (fun x => r h x + e x)) ≤ TotF Λ c ν r := by
  have hc : 1 ≤ c := by omega
  set r2 := Function.update (Function.update r c (fun x => r c x + e x)) h
    (fun x => r h x + e x) with hr2
  have hcol2 : ∀ i, 1 ≤ i → i ≤ c → Col (r2 i) := col_upd (col_upd hr hrc) hrh
  have hr2c : r2 c = fun x => r c x + e x := by
    rw [hr2, upd_ne _ _ (show c ≠ h by omega), upd_eq]
  have hr2j : ∀ j, j ≠ h → j ≠ c → r2 j = r j := by
    intro j h1 h2; rw [hr2, upd_ne _ _ h1, upd_ne _ _ h2]
  have hr2h : r2 h = fun x => r h x + e x := by rw [hr2, upd_eq]
  rw [TotF_split hν hcol2 hc hΛ, TotF_split hν hr hc hΛ, hr2c]
  have hmem : h ∈ Finset.Ico 1 c := by simp only [Finset.mem_Ico]; omega
  have hsub : ∀ (f : ℕ → ℝ → ℝ), ∑ j ∈ Finset.Ico 1 c, ∫ ω in (0:ℝ)..Λ, pairF c ν f j ω
      = (∫ ω in (0:ℝ)..Λ, pairF c ν f h ω)
        + ∑ j ∈ (Finset.Ico 1 c).erase h, ∫ ω in (0:ℝ)..Λ, pairF c ν f j ω :=
    fun f => (Finset.add_sum_erase _ _ hmem).symm
  rw [hsub r2, hsub r]
  have hp : ∀ j ∈ (Finset.Ico 1 c).erase h,
      ∫ ω in (0:ℝ)..Λ, pairF c ν r2 j ω = ∫ ω in (0:ℝ)..Λ, pairF c ν r j ω := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_Ico] at hj
    unfold pairF
    rw [hr2j j (by omega) (by omega), hr2j (c - j) (by omega) (by omega)]
  rw [Finset.sum_congr rfl hp]
  have e1 : ∀ ω, pairF c ν r2 h ω
      = ν ω * RR (fun x => r h x + e x) ω + (1 - ν ω) * BB (fun x => r h x + e x) ω := by
    intro ω
    unfold pairF
    rw [show c - h = h by omega, hr2h]
    rfl
  have e2 : ∀ ω, pairF c ν r h ω = ν ω * RR (r h) ω + (1 - ν ω) * BB (r h) ω := by
    intro ω
    unfold pairF
    rw [show c - h = h by omega]
    rfl
  simp_rw [e1, e2]
  unfold selfC
  have hcc := hr c hc le_rfl
  have hhh := hr h hh (by omega)
  have Ec := AxayBath.clean_self_exact hν hcc he hrc hΛ
  have Eh := AxayBath.clean_self_exact hν hhh he hrh hΛ
  have Hav := int_eBrk_avg hν hcc hhh he hΛ
  have hca : Col (avg (r c) (r h)) := Col.avg hcc hhh
  have h1 := AxayBath.lin_bound hν hca he hΛ hsupp hBr
  rw [AxayBath.lin_swap hν hca he hΛ] at h1
  have h2 := AxayBath.RR_mass_sq he hΛ
  have h3 := Q_nonneg he hΛ
  have h4 : Q e Λ ^ 2 ≤ 2 * κ0 * Q e Λ := by nlinarith
  rw [Ec, Eh]
  linarith

lemma compl_upd2 (r : ℕ → ℝ → ℝ) {i0 i1 : ℕ} (e : ℝ → ℝ) (hne : i1 ≠ i0) :
    (fun i x => 1 - Function.update (Function.update r i0 (fun x => r i0 x - e x)) i1
        (fun x => r i1 x - e x) i x)
      = Function.update (Function.update (fun i x => 1 - r i x) i0 (fun x => (1 - r i0 x) + e x))
          i1 (fun x => (1 - r i1 x) + e x) := by
  funext i x
  simp only [Function.update_apply]
  split_ifs <;> ring

/-- **blue cleaning of both self classes `c` and `h` of `c = 2h`** -/
theorem clean_tot_bothB (hch : c = 2 * h) (hh : 1 ≤ h) (hν : Col ν)
    (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (he : Col e)
    (hrc : Col (fun x => r c x - e x)) (hrh : Col (fun x => r h x - e x)) {Λ ℓ κ0 : ℝ}
    (hΛ : 0 ≤ Λ) (hsupp : ∀ x, ℓ < x → e x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, κ0 ≤ AxayBath.Brk (fun ω => 1 - ν ω)
      (avg (fun y => 1 - r c y) (fun y => 1 - r h y)) Λ x)
    (hm : Q e Λ ≤ 2 * κ0) :
    TotF Λ c ν (Function.update (Function.update r c (fun x => r c x - e x)) h
      (fun x => r h x - e x)) ≤ TotF Λ c ν r := by
  rw [← TotF_swap Λ c ν (Function.update _ h _), ← TotF_swap Λ c ν r,
    compl_upd2 r e (show h ≠ c by omega)]
  have hrc' : Col (fun x => (1 - r c x) + e x) := by
    have := hrc.compl
    convert this using 1; funext x; ring
  have hrh' : Col (fun x => (1 - r h x) + e x) := by
    have := hrh.compl
    convert this using 1; funext x; ring
  exact clean_tot_both (r := fun i x => 1 - r i x) hch hh hν.compl
    (fun i h1 h2 => (hr i h1 h2).compl) he hrc' hrh' hΛ hsupp hBr hm

theorem even_plus_unif (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000) (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) :
    (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
        - Q (rC a c (c - j) (c * m) col) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - ccG a c m col ω))
    ∨ (3 / 4 - Q (rC a c (c - j) (c * m) col) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, ccEven a c h m col ω)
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
  have hcc := even_cc_total hco hch hh hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (ccEven a c h m col) volume 0 1 :=
    ii_of_bound_on (measurable_ccEven col) zero_le_one (C := 1) (fun ω _ => by
      rw [abs_of_nonneg (ccEven_nonneg col ω)]; exact ccEven_le_one hch hh col ω)
  have hsplit : ∀ x, 0 ≤ x → x ≤ 1 → ∫ ω in x..1, ccEven a c h m col ω ≤ ∫ ω in (0:ℝ)..1, ccEven a c h m col ω := by
    intro x hx0 hx1
    have i1 : IntervalIntegrable (ccEven a c h m col) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (ccEven a c h m col) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, ccEven a c h m col ω :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => ccEven_nonneg col ω)
    linarith
  obtain ⟨hR, -⟩ := even_pair_parts hco hch hh hca ha2 m col hj hL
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

theorem even_plus_unifB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ) (col : ℕ → Bool) {Y b e L B X₁ X₂ : ℝ} {j : ℕ}
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      Y b e) (hb : 12 / 25 ≤ b)
    (he : b / a + e ≤ 1 / 2000) (hL : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col) ≤ L) (hL5 : L ≤ 1 / 100000)
    (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (fun x => 1 - rC a c j (c * m) col x)
      (fun x => 1 - rC a c (c - j) (c * m) col x))
    (hX1 : X₁ ≤ 1 / 128) (hX2 : X₂ ≤ 1 / 48) :
    (3 / 4 - Q (fun y => 1 - rC a c j (c * m) col y) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
        - Q (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c - x)
        + ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω)
    ∨ (3 / 4 - Q (fun y => 1 - rC a c (c - j) (c * m) col y) (3 / 4) ≤ X₁
      ∧ ∀ x, 0 ≤ x → x ≤ 1 → 4 / 5 - x ≤ (1 - x) - (∫ ω in x..1, (1 - ccEven a c h m col ω))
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
  have hcc := even_ccB_total hco hch hh hca ha2 m col hRF hb he hL hL5
  have hfi : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume 0 1 :=
    ii_of_bound_on (measurable_const.sub (measurable_ccEven col)) zero_le_one (C := 1)
      (fun ω _ => by
        have := ccEven_nonneg (a := a) (c := c) (h := h) (m := m) col ω
        have := ccEven_le_one (a := a) (m := m) hch hh col ω
        show |1 - ccEven a c h m col ω| ≤ 1
        rw [abs_le]; constructor <;> linarith)
  have hsplit : ∀ x, 0 ≤ x → x ≤ 1 → ∫ ω in x..1, (1 - ccEven a c h m col ω)
      ≤ ∫ ω in (0:ℝ)..1, (1 - ccEven a c h m col ω) := by
    intro x hx0 hx1
    have i1 : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume 0 x :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx0, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc le_rfl hx1)
    have i2 : IntervalIntegrable (fun ω => 1 - ccEven a c h m col ω) volume x 1 :=
      hfi.mono_set (by rw [Set.uIcc_of_le hx1, Set.uIcc_of_le zero_le_one]
                       exact Icc_subset_Icc hx0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have : 0 ≤ ∫ ω in (0:ℝ)..x, (1 - ccEven a c h m col ω) :=
      intervalIntegral.integral_nonneg hx0 (fun ω _ => by
        have := ccEven_le_one (a := a) (m := m) hch hh col ω; linarith)
    linarith
  obtain ⟨-, hR⟩ := even_pair_parts hco hch hh hca ha2 m col hj hL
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

/-! ## The class weight below `1` for even `c` -/

lemma sum_Icc_pairsET (hch : c = 2 * h) (hh : 1 ≤ h) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 c, f i = f c + f h + ∑ j ∈ Finset.Ico 1 h, (f j + f (c - j)) := by
  have hc : 1 ≤ c := by omega
  rw [← Finset.insert_right_Ico hc, Finset.sum_insert (by simp), add_assoc]
  congr 1
  subst hch
  exact sum_pairs_even hh f

lemma ccG_eq_ccEven (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (ha : 1 ≤ a) {m : ℕ}
    (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω1 : ω ≤ 1) :
    ccG a c m col ω = ccEven a c h m col ω := by
  rw [ccG_split hco (by omega) ha hm col hω1, sum_Icc_pairsET hch hh]
  unfold ccEven
  ring

lemma int_ccG_ccEven (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (ha : 1 ≤ a)
    {m : ℕ} (hm : 1 ≤ m) (col : ℕ → Bool) {x : ℝ} (hx1 : x ≤ 1) (F : ℝ → ℝ) :
    (∫ ω in x..1, F (ccG a c m col ω)) = ∫ ω in x..1, F (ccEven a c h m col ω) := by
  apply intervalIntegral.integral_congr
  intro ω hω
  rw [uIcc_of_le hx1] at hω
  simp only []; rw [ccG_eq_ccEven hco hch hh ha hm col hω.2]

lemma ca_of_34E (hc2 : 2 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) : c ≤ a ∧ 2 ≤ a := by
  have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
  have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-! ## Cleaning lowers the true total cost (even `c`, near-extremal regime) -/

/-- **red cleaning of both self classes lowers the true total cost** (even `c`, red-first):
raising `r_c` and `r_h` on `[0, ℓ]`, `ℓ ≤ 1/20`, by the same red density bump does not
increase the total cost -/
theorem tot_clean_even_self (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b
      (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) {e : ℝ → ℝ} {ℓ : ℝ} (he : Col e)
    (hrc : Col (fun x => rC a c c (c * m) col x + e x))
    (hrh : Col (fun x => rC a c h (c * m) col x + e x)) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 20)
    (hsupp : ∀ x, ℓ < x → e x = 0) :
    TotF ((a:ℝ) / c) c (ccG a c m col)
      (Function.update (Function.update (fun i => rC a c i (c * m) col) c
        (fun x => rC a c c (c * m) col x + e x)) h (fun x => rC a c h (c * m) col x + e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  refine clean_tot_both (κ0 := 1 / 20) (ℓ := ℓ) hch hh hν
    (fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col) he hrc hrh (by linarith) hsupp ?_ ?_
  · intro x hx
    have hb := even_bracket_near hco hch hh ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
      (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => t)
    beta_reduce at hi
    show 1 / 20 ≤ AxayBath.Brk (ccG a c m col)
      (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c) x
    rw [Brk_eq hν, hi]
    linarith [hx.2]
  · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
    linarith

/-- **blue cleaning of both self classes lowers the true total cost** (even `c`, blue-first) -/
theorem tot_clean_even_selfB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100) {e : ℝ → ℝ} {ℓ : ℝ} (he : Col e)
    (hrc : Col (fun x => rC a c c (c * m) col x - e x))
    (hrh : Col (fun x => rC a c h (c * m) col x - e x)) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 20)
    (hsupp : ∀ x, ℓ < x → e x = 0) :
    TotF ((a:ℝ) / c) c (ccG a c m col)
      (Function.update (Function.update (fun i => rC a c i (c * m) col) c
        (fun x => rC a c c (c * m) col x - e x)) h (fun x => rC a c h (c * m) col x - e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  refine clean_tot_bothB (κ0 := 1 / 20) (ℓ := ℓ) hch hh hν
    (fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col) he hrc hrh (by linarith) hsupp ?_ ?_
  · intro x hx
    have hb := even_bracketB_near hco hch hh ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
      (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    beta_reduce at hi
    have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
        = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
      congr 1; funext ω; ring
    show 1 / 20 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
      (avg (fun y => 1 - rC a c c (c * m) col y) (fun y => 1 - rC a c h (c * m) col y))
      ((a:ℝ) / c) x
    rw [Brk_eq hν.compl, hS, hi]
    linarith [hx.2]
  · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
    linarith

/-- **red cleaning of a `J₊` pair lowers the true total cost** (even `c`, red-first) -/
theorem tot_clean_even_plus (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ} {j : ℕ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b
      (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 h)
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
  obtain ⟨hca, ha2, hε, n2, hX1'⟩ := near_setupE hch hh ha34 hζ0 hζ hb53 hX1
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hr := fun i (h1 : 1 ≤ i) (h2 : i ≤ c) => col_rC hco h1 h2 hca ha2 (c * m) col
  rcases even_plus_unif hco hch hh hca ha2 m col hRF (by linarith) hε hN n2 hj hCQ hX1' hX2 with
    ⟨hq, hB⟩ | ⟨hq, hB⟩
  · left
    refine ⟨hq, fun e ℓ he hre hℓ hsupp => ?_⟩
    refine clean_tot_cross (r := fun i => rC a c i (c * m) col) (j0 := j) (by omega) (by omega)
      (by omega) hν hr he hre (by linarith) hsupp ?_
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => t)
    beta_reduce at hi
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
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => t)
    beta_reduce at hi
    show 0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - (c - j)) (c * m) col) ((a:ℝ) / c) x
    rw [hcj, Brk_eq hν, hi]
    linarith [hx.2]

/-- **blue cleaning of a `J₊` pair lowers the true total cost** (even `c`, blue-first) -/
theorem tot_clean_even_plusB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ} {j : ℕ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (fun x => 1 - rC a c j (c * m) col x)
      (fun x => 1 - rC a c (c - j) (c * m) col x)) :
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
  obtain ⟨hca, ha2, hε, n2, hX1'⟩ := near_setupE hch hh ha34 hζ0 hζ hb53 hX1
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hr := fun i (h1 : 1 ≤ i) (h2 : i ≤ c) => col_rC hco h1 h2 hca ha2 (c * m) col
  have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
      = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  rcases even_plus_unifB hco hch hh hca ha2 m col hRF (by linarith) hε hN n2 hj hCQ hX1' hX2 with
    ⟨hq, hB⟩ | ⟨hq, hB⟩
  · left
    refine ⟨hq, fun e ℓ he hre hℓ hsupp => ?_⟩
    refine clean_tot_crossB (r := fun i => rC a c i (c * m) col) (j0 := j) (by omega) (by omega)
      (by omega) hν hr he hre (by linarith) hsupp ?_
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    beta_reduce at hi
    show 0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
      (fun y => 1 - rC a c (c - j) (c * m) col y) ((a:ℝ) / c) x
    rw [Brk_eq hν.compl, hS, hi]
    linarith [hx.2]
  · right
    refine ⟨hq, fun e ℓ he hre hℓ hsupp => ?_⟩
    have hcj : c - (c - j) = j := by omega
    refine clean_tot_crossB (r := fun i => rC a c i (c * m) col) (j0 := c - j) (by omega)
      (by omega) (by omega) hν hr he hre (by linarith) hsupp ?_
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    beta_reduce at hi
    show 0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
      (fun y => 1 - rC a c (c - (c - j)) (c * m) col y) ((a:ℝ) / c) x
    rw [hcj, Brk_eq hν.compl, hS, hi]
    linarith [hx.2]

end AxayCO
