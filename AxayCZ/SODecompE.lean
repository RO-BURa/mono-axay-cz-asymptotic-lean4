/-
  AxayCZ.SODecompE — decomposition (A) and the T₃ split for even `c = 2h` (gcd(a, c) = 1).

  The two self-paired classes `c` and `h` play the part of the odd self class:
    R_S = RR r_c + RR r_h,  B_S = BB r_c + BB r_h,
    R_P = Σ_{j=1}^{h−1} 2 RRx(r_j, r_{c−j}),  B_P likewise,
  and in T₃ the self classes get the share `(μ_c + μ_h)/c` of `(P_S₊ − e_R)` on `[0, u]` and
  `(2 − μ_c − μ_h)/c` of `(P_S₋ − e_B)` on `[v, 1]`, with `P_S = (2Q_c − ω) + (2Q_h − ω)`.
  The integrated form is `tot_ge_splitE`.
-/
import AxayCZ.SOTotSplit
import AxayCZ.PairLedgerE

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- the linear part, even c -/
theorem P_conc_eqE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (M : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    RRall a c M col ω - BBall a c M col ω
      = ((2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω))
        + ∑ j ∈ Finset.Ico 1 h,
            2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
  have hc : 1 ≤ c := by omega
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  rw [RRall_pairsE hch hh M col ω, BBall_pairsE hch hh M col ω]
  have e0 := RR_sub_BB (hrc c hc le_rfl) ω
  have e0' := RR_sub_BB (hrc h hh (by omega)) ω
  have e1 : ∀ j ∈ Finset.Ico 1 h,
      2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
        - 2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
      = 2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    have := RRx_sub_BBx (hrc j (by omega) (by omega)) (hrc (c - j) (by omega) (by omega)) ω
    linarith
  have := Finset.sum_congr rfl e1
  rw [Finset.sum_sub_distrib] at this
  linarith

/-- **decomposition (A) on the total cost, even c** -/
theorem tot_ge_decompAE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col : ℕ → Bool) :
    let Λ : ℝ := (a:ℝ) / c
    let RS := fun ω => RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω
    let BS := fun ω => BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    let χ := ccG a c m col
    (∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω))
      + (∫ ω in (0:ℝ)..1, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in (0:ℝ)..1, (χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  intro Λ RS BS RP BP χ
  have hc : 1 ≤ c := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hΛ : 1 ≤ Λ := by
    show 1 ≤ (a:ℝ) / c
    rw [le_div_iff₀ hc0, one_mul]; exact_mod_cast hca
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i (c * m) col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 (c * m) col
  have hcc := hrc c hc le_rfl
  have hch' := hrc h hh (by omega)
  have hj : ∀ j ∈ Finset.Ico 1 h, Col (rC a c j (c * m) col) ∧ Col (rC a c (c - j) (c * m) col) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨hrc j (by omega) (by omega), hrc (c - j) (by omega) (by omega)⟩
  have mRP : Measurable RP := Finset.measurable_sum _ (fun j hj' =>
    (measurable_RRx (hj j hj').1 (hj j hj').2).const_mul 2)
  have mBP : Measurable BP := Finset.measurable_sum _ (fun j hj' =>
    (measurable_RRx (hj j hj').1.compl (hj j hj').2.compl).const_mul 2)
  have hcard : ((Finset.Ico 1 h).card : ℝ) ≤ h := by
    simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le h 1
  set K : ℝ := (2 * (h:ℝ) + 2) * Λ with hK
  have hb : ∀ ω ∈ Icc 0 Λ, 0 ≤ RS ω ∧ RS ω ≤ K ∧ 0 ≤ BS ω ∧ BS ω ≤ K
      ∧ 0 ≤ RP ω ∧ RP ω ≤ K ∧ 0 ≤ BP ω ∧ BP ω ≤ K := by
    intro ω hω
    have h0 := hω.1
    have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
    have hK1 : 2 * Λ ≤ K := by rw [hK]; nlinarith
    have rpb : RP ω ≤ (h:ℝ) * (2 * ω) := by
      have := Finset.sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_left
        (RRx_le (hj j hj').1 (hj j hj').2 h0) (show (0:ℝ) ≤ 2 by norm_num))
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right hcard (by linarith))
    have bpb : BP ω ≤ (h:ℝ) * (2 * ω) := by
      have := Finset.sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_left
        (RRx_le (hj j hj').1.compl (hj j hj').2.compl h0) (show (0:ℝ) ≤ 2 by norm_num))
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right hcard (by linarith))
    have hhω : (h:ℝ) * (2 * ω) ≤ K := by
      rw [hK]; nlinarith [hω.2]
    have r1 := RR_le hcc h0; have r2 := RR_le hch' h0
    have b1 := RR_le hcc.compl h0; have b2 := RR_le hch'.compl h0
    refine ⟨add_nonneg (RR_nonneg hcc h0) (RR_nonneg hch' h0), by linarith [hω.2],
      add_nonneg (RR_nonneg hcc.compl h0) (RR_nonneg hch'.compl h0), by
        show BB _ ω + BB _ ω ≤ K
        have b1' : BB (rC a c c (c * m) col) ω ≤ ω := b1
        have b2' : BB (rC a c h (c * m) col) ω ≤ ω := b2
        linarith [hω.2],
      Finset.sum_nonneg (fun j hj' => mul_nonneg (by norm_num)
        (RRx_nonneg (hj j hj').1 (hj j hj').2 h0)), rpb.trans hhω,
      Finset.sum_nonneg (fun j hj' => mul_nonneg (by norm_num)
        (RRx_nonneg (hj j hj').1.compl (hj j hj').2.compl h0)), bpb.trans hhω⟩
  have hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1 := fun ω =>
    ⟨(col_ccG a c m col).nonneg ω, (col_ccG a c m col).le_one ω⟩
  have D := decompA_int hΛ ((measurable_RR hcc).add (measurable_RR hch'))
    ((measurable_BB hcc).add (measurable_BB hch')) mRP mBP
    (col_ccG a c m col).meas hb hχ
  rw [tot_eq hco hc hca ha2 col]
  refine D.trans (le_of_eq ?_)
  apply intervalIntegral.integral_congr
  intro ω _
  show χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)
    = ccG a c m col ω * RRall a c (c * m) col ω + (1 - ccG a c m col ω) * BBall a c (c * m) col ω
  rw [RRall_pairsE hch hh, BBall_pairsE hch hh]

/-- the class-colour sum over `[1, c]` as the two self classes plus the pairs (even c) -/
lemma sum_Icc_pairsE (hch : c = 2 * h) (hh : 1 ≤ h) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 c, f i = f c + f h + ∑ j ∈ Finset.Ico 1 h, (f j + f (c - j)) := by
  have hc : 1 ≤ c := by omega
  rw [← Finset.insert_right_Ico hc, Finset.sum_insert (by simp), add_assoc]
  congr 1
  subst hch
  exact sum_pairs_even hh f

/-- **the T₃ split with the self shares switched on only where used, even c** -/
theorem T3_split_indE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (u v : ℝ) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i => muC a c i M col (Λ * ω)
    let X := RRall a c M col ω - BBall a c M col ω
    let Ps := (2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω)
    let eR := 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := 2 * ∑ j ∈ Finset.Ico 1 h,
      min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
    (if ω ≤ u then ((μ c + μ h) / c) * (max Ps 0 - eR) else 0)
      + (if v ≤ ω then ((2 - μ c - μ h) / c) * (max (-Ps) 0 - eB) else 0)
      + ∑ j ∈ Finset.Ico 1 h,
          (((μ j + μ (c - j)) / c) * max X 0 + ((2 - μ j - μ (c - j)) / c) * max (-X) 0)
      ≤ ccG a c m col ω * max X 0 + (1 - ccG a c m col ω) * max (-X) 0 := by
  intro M Λ μ X Ps eR eB
  have hc : 1 ≤ c := by omega
  have ha : 1 ≤ a := by omega
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hχ : ccG a c m col ω
      = ((μ c + μ h) + ∑ j ∈ Finset.Ico 1 h, (μ j + μ (c - j))) / c := by
    rw [ccG_split hco hc ha hm col hω1, sum_Icc_pairsE hch hh]
  have hS : 0 ≤ ∑ j ∈ Finset.Ico 1 h, (μ j + μ (c - j)) :=
    Finset.sum_nonneg (fun j _ => add_nonneg ((col_muC a c j M col).nonneg _)
      ((col_muC a c (c - j) M col).nonneg _))
  have hμc0 : 0 ≤ μ c := (col_muC a c c M col).nonneg _
  have hμc1 : μ c ≤ 1 := (col_muC a c c M col).le_one _
  have hμh0 : 0 ≤ μ h := (col_muC a c h M col).nonneg _
  have hμh1 : μ h ≤ 1 := (col_muC a c h M col).le_one _
  have hcR : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hX := P_conc_eqE hco hch hh hca ha2 M col ω
  have lo : Ps - eR ≤ X := by
    have : ∀ j ∈ Finset.Ico 1 h,
        -(2 * min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω))
          ≤ 2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have := (pair_lin_bounds (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω).1
      linarith
    have s := Finset.sum_le_sum this
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at s
    show (2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω) - eR ≤ X
    simp only [X, eR]; rw [hX]; linarith
  have hi : X ≤ Ps + eB := by
    have : ∀ j ∈ Finset.Ico 1 h,
        2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω)
          ≤ 2 * min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω) := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      have := (pair_lin_bounds (hrc j (by omega) (by omega))
        (hrc (c - j) (by omega) (by omega)) hω).2
      linarith
    have s := Finset.sum_le_sum this
    have e3 : ∑ j ∈ Finset.Ico 1 h,
        2 * min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω)
        = 2 * ∑ j ∈ Finset.Ico 1 h,
          min (Q (rC a c j M col) ω) (Q (rC a c (c - j) M col) ω) := by rw [Finset.mul_sum]
    show RRall a c M col ω - BBall a c M col ω
      ≤ (2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω) + eB
    simp only [eB]; rw [hX]; linarith
  have eR0 : 0 ≤ eR := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact le_min (by linarith [Q_le (hrc j (by omega) (by omega)) hω])
      (by linarith [Q_le (hrc (c - j) (by omega) (by omega)) hω])))
  have eB0 : 0 ≤ eB := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact le_min (Q_nonneg (hrc j (by omega) (by omega)) hω)
      (Q_nonneg (hrc (c - j) (by omega) (by omega)) hω)))
  have hS' : 0 ≤ ∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j)) :=
    Finset.sum_nonneg (fun j _ => by
      linarith [(col_muC a c j M col).le_one (Λ * ω), (col_muC a c (c - j) M col).le_one (Λ * ω)])
  have r := alloc_ind (k := (c:ℝ)) (m0 := μ c + μ h)
    (S := ∑ j ∈ Finset.Ico 1 h, (μ j + μ (c - j))) (n0 := 2 - μ c - μ h)
    (S' := ∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j))) (X := X) (P := Ps)
    (pR := ω ≤ u) (pB := v ≤ ω) hc0 (by linarith) hS (by linarith) hS' lo hi eR0 eB0
  have e1 : 1 - ccG a c m col ω
      = ((2 - μ c - μ h) + ∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j))) / c := by
    rw [hχ]
    have hcard : ((Finset.Ico 1 h).card : ℝ) = (h:ℝ) - 1 := by
      simp only [Nat.card_Ico]; rw [Nat.cast_sub hh]; simp
    have : ∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j))
        = 2 * ((h:ℝ) - 1) - ∑ j ∈ Finset.Ico 1 h, (μ j + μ (c - j)) := by
      rw [← hcard, show (2:ℝ) * ((Finset.Ico 1 h).card : ℝ) = ∑ j ∈ Finset.Ico 1 h, (2:ℝ) by
        rw [Finset.sum_const, nsmul_eq_mul]; ring, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this]; field_simp; rw [hcR]; ring
  have e2 : ∑ j ∈ Finset.Ico 1 h,
      (((μ j + μ (c - j)) / c) * max X 0 + ((2 - μ j - μ (c - j)) / c) * max (-X) 0)
      = ((∑ j ∈ Finset.Ico 1 h, (μ j + μ (c - j))) / c) * max X 0
        + ((∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j))) / c) * max (-X) 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  rw [e2, e1, hχ]
  have e4 : 2 - μ c - μ h + ∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j))
      = (2 - μ c - μ h) + ∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j)) := rfl
  linarith

end AxayCO
