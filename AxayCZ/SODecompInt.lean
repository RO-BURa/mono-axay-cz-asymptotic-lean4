/-
  AxayCZ.SODecompInt — decomposition (A) integrated:
    ∫₀^Λ [χ(R_S + R_P) + (1 − χ)(B_S + B_P)]
      ≥ ∫₀^Λ min(R_S, B_S) + ∫₀^1 min((R_S − B_S)₊, B_P) + ∫₁^Λ min((B_S − R_S)₊, R_P)
        + ∫₀^1 [χ (R − B)₊ + (1 − χ)(B − R)₊],
  first for abstract bounded measurable densities (`decompA_int`), then on the concrete
  continuum object of a x + a y = c z, odd c (`tot_ge_decompA`).
-/
import AxayCZ.SODecompC

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

section abstract

variable {RS BS RP BP χ : ℝ → ℝ} {Λ K : ℝ}

lemma ii_of_bd {f : ℝ → ℝ} (hf : Measurable f) {u v C : ℝ} (huv : u ≤ v)
    (hC : ∀ x ∈ Icc u v, |f x| ≤ C) : IntervalIntegrable f volume u v :=
  ii_of_bound_on hf huv hC

/-- **decomposition (A), integrated** (abstract densities) -/
theorem decompA_int (hΛ : 1 ≤ Λ)
    (mRS : Measurable RS) (mBS : Measurable BS) (mRP : Measurable RP) (mBP : Measurable BP)
    (mχ : Measurable χ)
    (hb : ∀ ω ∈ Icc 0 Λ, 0 ≤ RS ω ∧ RS ω ≤ K ∧ 0 ≤ BS ω ∧ BS ω ≤ K
      ∧ 0 ≤ RP ω ∧ RP ω ≤ K ∧ 0 ≤ BP ω ∧ BP ω ≤ K)
    (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1) :
    (∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω))
      + (∫ ω in (0:ℝ)..1, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in (0:ℝ)..1, (χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      ≤ ∫ ω in (0:ℝ)..Λ, (χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) := by
  -- measurability
  have m0 : Measurable (fun ω => min (RS ω) (BS ω)) := mRS.min mBS
  have m1 : Measurable (fun ω => min (max (RS ω - BS ω) 0) (BP ω)) :=
    ((mRS.sub mBS).max measurable_const).min mBP
  have m2 : Measurable (fun ω => min (max (BS ω - RS ω) 0) (RP ω)) :=
    ((mBS.sub mRS).max measurable_const).min mRP
  have m3 : Measurable (fun ω => χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
      + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0) :=
    (mχ.mul (((mRS.add mRP).sub (mBS.add mBP)).max measurable_const)).add
      ((measurable_const.sub mχ).mul (((mBS.add mBP).sub (mRS.add mRP)).max measurable_const))
  have mT : Measurable (fun ω => χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) :=
    (mχ.mul (mRS.add mRP)).add ((measurable_const.sub mχ).mul (mBS.add mBP))
  -- pointwise bounds
  have bd : ∀ u v, 0 ≤ u → v ≤ Λ → ∀ ω ∈ Icc u v,
      |min (RS ω) (BS ω)| ≤ K ∧ |min (max (RS ω - BS ω) 0) (BP ω)| ≤ K
      ∧ |min (max (BS ω - RS ω) 0) (RP ω)| ≤ K
      ∧ |χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0| ≤ 2 * K
      ∧ |χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)| ≤ 2 * K := by
    intro u v hu hv ω hω
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb ω ⟨by linarith [hω.1], by linarith [hω.2]⟩
    obtain ⟨c0, c1⟩ := hχ ω
    have e1 : 0 ≤ min (RS ω) (BS ω) := le_min h1 h3
    have e2 : min (RS ω) (BS ω) ≤ K := (min_le_left _ _).trans h2
    have f1 : 0 ≤ min (max (RS ω - BS ω) 0) (BP ω) := le_min (le_max_right _ _) h7
    have f2 : min (max (RS ω - BS ω) 0) (BP ω) ≤ K := (min_le_right _ _).trans h8
    have g1 : 0 ≤ min (max (BS ω - RS ω) 0) (RP ω) := le_min (le_max_right _ _) h5
    have g2 : min (max (BS ω - RS ω) 0) (RP ω) ≤ K := (min_le_right _ _).trans h6
    have x1 : 0 ≤ max ((RS ω + RP ω) - (BS ω + BP ω)) 0 := le_max_right _ _
    have x2 : max ((RS ω + RP ω) - (BS ω + BP ω)) 0 ≤ 2 * K :=
      max_le (by linarith) (by linarith)
    have y1 : 0 ≤ max ((BS ω + BP ω) - (RS ω + RP ω)) 0 := le_max_right _ _
    have y2 : max ((BS ω + BP ω) - (RS ω + RP ω)) 0 ≤ 2 * K :=
      max_le (by linarith) (by linarith)
    have c2 : 0 ≤ 1 - χ ω := by linarith
    have z1 := mul_nonneg c0 x1
    have z2 := mul_nonneg c2 y1
    have z3 := mul_le_mul_of_nonneg_left x2 c0
    have z4 := mul_le_mul_of_nonneg_left y2 c2
    have s1 : 0 ≤ RS ω + RP ω := by linarith
    have s2 : RS ω + RP ω ≤ 2 * K := by linarith
    have s3 : 0 ≤ BS ω + BP ω := by linarith
    have s4 : BS ω + BP ω ≤ 2 * K := by linarith
    have w1 := mul_nonneg c0 s1
    have w2 := mul_nonneg c2 s3
    have w3 := mul_le_mul_of_nonneg_left s2 c0
    have w4 := mul_le_mul_of_nonneg_left s4 c2
    have k1 : χ ω * (2 * K) + (1 - χ ω) * (2 * K) = 2 * K := by ring
    refine ⟨abs_le.mpr ⟨by linarith, e2⟩, abs_le.mpr ⟨by linarith, f2⟩,
      abs_le.mpr ⟨by linarith, g2⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have h0Λ : (0:ℝ) ≤ Λ := by linarith
  have i0a := ii_of_bd m0 h01 (fun ω hω => (bd 0 1 le_rfl hΛ ω hω).1)
  have i0b := ii_of_bd m0 hΛ (fun ω hω => (bd 1 Λ h01 le_rfl ω hω).1)
  have i1 := ii_of_bd m1 h01 (fun ω hω => (bd 0 1 le_rfl hΛ ω hω).2.1)
  have i2 := ii_of_bd m2 hΛ (fun ω hω => (bd 1 Λ h01 le_rfl ω hω).2.2.1)
  have i3 := ii_of_bd m3 h01 (fun ω hω => (bd 0 1 le_rfl hΛ ω hω).2.2.2.1)
  have iTa := ii_of_bd mT h01 (fun ω hω => (bd 0 1 le_rfl hΛ ω hω).2.2.2.2)
  have iTb := ii_of_bd mT hΛ (fun ω hω => (bd 1 Λ h01 le_rfl ω hω).2.2.2.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals i0a i0b,
    ← intervalIntegral.integral_add_adjacent_intervals iTa iTb]
  -- on [0, 1]
  have A : (∫ ω in (0:ℝ)..1, min (RS ω) (BS ω))
      + (∫ ω in (0:ℝ)..1, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (0:ℝ)..1, (χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      ≤ ∫ ω in (0:ℝ)..1, (χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) := by
    rw [← intervalIntegral.integral_add i0a i1, ← intervalIntegral.integral_add (i0a.add i1) i3]
    apply intervalIntegral.integral_mono_on h01 ((i0a.add i1).add i3) iTa
    intro ω hω
    obtain ⟨_, _, _, _, h5, _, h7, _⟩ := hb ω ⟨hω.1, by linarith [hω.2]⟩
    have p := AxaySO.decompA_point (χ := χ ω) (RS := RS ω) (BS := BS ω) (RP := RP ω)
      (BP := BP ω) (hχ ω).1 (hχ ω).2 h5 h7
    linarith
  -- on [1, Λ]
  have B : (∫ ω in (1:ℝ)..Λ, min (RS ω) (BS ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      ≤ ∫ ω in (1:ℝ)..Λ, (χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) := by
    rw [← intervalIntegral.integral_add i0b i2]
    apply intervalIntegral.integral_mono_on hΛ (i0b.add i2) iTb
    intro ω hω
    obtain ⟨_, _, _, _, h5, _, h7, _⟩ := hb ω ⟨by linarith [hω.1], hω.2⟩
    obtain ⟨c0, c1⟩ := hχ ω
    have p := AxaySO.decompA_point' (RS := RS ω) (BS := BS ω) h5 h7
    have q : min (RS ω + RP ω) (BS ω + BP ω)
        ≤ χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω) := by
      rcases le_total (RS ω + RP ω) (BS ω + BP ω) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    linarith
  linarith

end abstract

variable {a c h m : ℕ}

/-- **decomposition (A) on the total cost** of a x + a y = c z (odd `c = 2h + 1`):
  with `R_S = RR r_c`, `B_S = BB r_c`, `R_P = Σ 2 RRx(r_j, r_{c−j})`, `B_P = Σ 2 BBx(…)`,
  `χ = ccG`, the total cost is at least `T₀ + T₁ + T₂ + T₃`. -/
theorem tot_ge_decompA (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (col : ℕ → Bool) :
    let Λ : ℝ := (a:ℝ) / c
    let RS := fun ω => RR (rC a c c (c * m) col) ω
    let BS := fun ω => BB (rC a c c (c * m) col) ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
      2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 (h + 1),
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
  have hj : ∀ j ∈ Finset.Ico 1 (h + 1), Col (rC a c j (c * m) col) ∧ Col (rC a c (c - j) (c * m) col) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨hrc j (by omega) (by omega), hrc (c - j) (by omega) (by omega)⟩
  have mRP : Measurable RP := Finset.measurable_sum _ (fun j hj' =>
    (measurable_RRx (hj j hj').1 (hj j hj').2).const_mul 2)
  have mBP : Measurable BP := Finset.measurable_sum _ (fun j hj' =>
    (measurable_RRx (hj j hj').1.compl (hj j hj').2.compl).const_mul 2)
  set K : ℝ := (2 * (h:ℝ) + 1) * Λ with hK
  have hb : ∀ ω ∈ Icc 0 Λ, 0 ≤ RS ω ∧ RS ω ≤ K ∧ 0 ≤ BS ω ∧ BS ω ≤ K
      ∧ 0 ≤ RP ω ∧ RP ω ≤ K ∧ 0 ≤ BP ω ∧ BP ω ≤ K := by
    intro ω hω
    have h0 := hω.1
    have hK1 : Λ ≤ K := by
      rw [hK]; have : (0:ℝ) ≤ h := Nat.cast_nonneg h
      nlinarith
    have rpb : RP ω ≤ (h:ℝ) * (2 * ω) := by
      have := Finset.sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_left
        (RRx_le (hj j hj').1 (hj j hj').2 h0) (show (0:ℝ) ≤ 2 by norm_num))
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
      simpa using this
    have bpb : BP ω ≤ (h:ℝ) * (2 * ω) := by
      have := Finset.sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_left
        (RRx_le (hj j hj').1.compl (hj j hj').2.compl h0) (show (0:ℝ) ≤ 2 by norm_num))
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
      simp only [Nat.add_sub_cancel] at this; exact this
    have hhω : (h:ℝ) * (2 * ω) ≤ K := by
      rw [hK]; have : (0:ℝ) ≤ h := Nat.cast_nonneg h
      nlinarith [hω.2]
    refine ⟨RR_nonneg hcc h0, (RR_le hcc h0).trans (hω.2.trans hK1),
      RR_nonneg hcc.compl h0, (RR_le hcc.compl h0).trans (hω.2.trans hK1),
      Finset.sum_nonneg (fun j hj' => mul_nonneg (by norm_num)
        (RRx_nonneg (hj j hj').1 (hj j hj').2 h0)), rpb.trans hhω,
      Finset.sum_nonneg (fun j hj' => mul_nonneg (by norm_num)
        (RRx_nonneg (hj j hj').1.compl (hj j hj').2.compl h0)), bpb.trans hhω⟩
  have hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1 := fun ω =>
    ⟨(col_ccG a c m col).nonneg ω, (col_ccG a c m col).le_one ω⟩
  have D := decompA_int hΛ (measurable_RR hcc) (measurable_BB hcc) mRP mBP
    (col_ccG a c m col).meas hb hχ
  rw [tot_eq hco hc hca ha2 col]
  refine D.trans (le_of_eq ?_)
  apply intervalIntegral.integral_congr
  intro ω _
  show χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)
    = ccG a c m col ω * RRall a c (c * m) col ω + (1 - ccG a c m col ω) * BBall a c (c * m) col ω
  rw [RRall_pairs hch, BBall_pairs hch]

end AxayCO
