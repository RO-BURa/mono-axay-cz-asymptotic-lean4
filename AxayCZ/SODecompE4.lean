/-
  AxayCZ.SODecompE4 — decomposition (A) for even `c = 2h` with the cut at a general point
  `v0 ∈ [0, 1]` (the `T₁` term kept on `[0, v0]`, the `T₂`-type terms on `[v0, Λ]`), and the
  `T₃` split with the exact pair term on the blue side (`e_B' = 2Σ(Q_j + Q_{c−j} − ω)₊`, the
  self blue share `(2 − μ_c − μ_h)/c · (P_S₋ − e_B')₊`).  Used for the even case `γ < 1/2`
  with `v0 = 2γ`.
-/
import AxayCZ.SODecompE3
import AxayCZ.SOT3SplitB

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

section abstract3

variable {RS BS RP BP χ : ℝ → ℝ} {Λ K : ℝ}

theorem decompA3_int (hΛ : 1 ≤ Λ) {v0 : ℝ} (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1)
    (mRS : Measurable RS) (mBS : Measurable BS) (mRP : Measurable RP) (mBP : Measurable BP)
    (mχ : Measurable χ)
    (hb : ∀ ω ∈ Icc 0 Λ, 0 ≤ RS ω ∧ RS ω ≤ K ∧ 0 ≤ BS ω ∧ BS ω ≤ K
      ∧ 0 ≤ RP ω ∧ RP ω ≤ K ∧ 0 ≤ BP ω ∧ BP ω ≤ K)
    (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1) :
    (∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω))
      + (∫ ω in (0:ℝ)..v0, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in v0..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in v0..Λ, min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω))
      + (∫ ω in (0:ℝ)..1, (χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      ≤ ∫ ω in (0:ℝ)..Λ, (χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) := by
  -- measurability
  have m0 : Measurable (fun ω => min (RS ω) (BS ω)) := mRS.min mBS
  have m1 : Measurable (fun ω => min (max (RS ω - BS ω) 0) (BP ω)) :=
    ((mRS.sub mBS).max measurable_const).min mBP
  have m2 : Measurable (fun ω => min (max (BS ω - RS ω) 0) (RP ω)) :=
    ((mBS.sub mRS).max measurable_const).min mRP
  have m2' : Measurable (fun ω => min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω)) :=
    ((mRP.sub ((mBS.sub mRS).max measurable_const)).max measurable_const).min mBP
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
      ∧ |min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω)| ≤ K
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
    have g3 : 0 ≤ min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω) := le_min (le_max_right _ _) h7
    have g4 : min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω) ≤ K := (min_le_right _ _).trans h8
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
      abs_le.mpr ⟨by linarith, g2⟩, abs_le.mpr ⟨by linarith, g4⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h0Λ : (0:ℝ) ≤ Λ := by linarith
  have hv1Λ : v0 ≤ Λ := by linarith
  have h1Λ : (1:ℝ) ≤ Λ := hΛ
  -- integrability on the three pieces
  have i0a := ii_of_bd m0 hv0 (fun ω hω => (bd 0 v0 le_rfl (by linarith) ω hω).1)
  have i0b := ii_of_bd m0 hv1 (fun ω hω => (bd v0 1 hv0 (by linarith) ω hω).1)
  have i0c := ii_of_bd m0 hΛ (fun ω hω => (bd 1 Λ zero_le_one le_rfl ω hω).1)
  have i1 := ii_of_bd m1 hv0 (fun ω hω => (bd 0 v0 le_rfl (by linarith) ω hω).2.1)
  have i2b := ii_of_bd m2 hv1 (fun ω hω => (bd v0 1 hv0 (by linarith) ω hω).2.2.1)
  have i2c := ii_of_bd m2 hΛ (fun ω hω => (bd 1 Λ zero_le_one le_rfl ω hω).2.2.1)
  have i2b' := ii_of_bd m2' hv1 (fun ω hω => (bd v0 1 hv0 (by linarith) ω hω).2.2.2.1)
  have i2c' := ii_of_bd m2' hΛ (fun ω hω => (bd 1 Λ zero_le_one le_rfl ω hω).2.2.2.1)
  have i3a := ii_of_bd m3 hv0 (fun ω hω => (bd 0 v0 le_rfl (by linarith) ω hω).2.2.2.2.1)
  have i3b := ii_of_bd m3 hv1 (fun ω hω => (bd v0 1 hv0 (by linarith) ω hω).2.2.2.2.1)
  have iTa := ii_of_bd mT hv0 (fun ω hω => (bd 0 v0 le_rfl (by linarith) ω hω).2.2.2.2.2)
  have iTb := ii_of_bd mT hv1 (fun ω hω => (bd v0 1 hv0 (by linarith) ω hω).2.2.2.2.2)
  have iTc := ii_of_bd mT hΛ (fun ω hω => (bd 1 Λ zero_le_one le_rfl ω hω).2.2.2.2.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i0a.trans i0b) i0c,
    ← intervalIntegral.integral_add_adjacent_intervals i0a i0b,
    ← intervalIntegral.integral_add_adjacent_intervals (iTa.trans iTb) iTc,
    ← intervalIntegral.integral_add_adjacent_intervals iTa iTb,
    ← intervalIntegral.integral_add_adjacent_intervals i2b i2c,
    ← intervalIntegral.integral_add_adjacent_intervals i2b' i2c',
    ← intervalIntegral.integral_add_adjacent_intervals i3a i3b]
  -- on [0, v0]
  have A : (∫ ω in (0:ℝ)..v0, min (RS ω) (BS ω))
      + (∫ ω in (0:ℝ)..v0, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in (0:ℝ)..v0, (χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      ≤ ∫ ω in (0:ℝ)..v0, (χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) := by
    rw [← intervalIntegral.integral_add i0a i1, ← intervalIntegral.integral_add (i0a.add i1) i3a]
    apply intervalIntegral.integral_mono_on hv0 ((i0a.add i1).add i3a) iTa
    intro ω hω
    obtain ⟨_, _, _, _, h5, _, h7, _⟩ := hb ω ⟨hω.1, by linarith [hω.2]⟩
    have p := AxaySO.decompA_point (χ := χ ω) (RS := RS ω) (BS := BS ω) (RP := RP ω)
      (BP := BP ω) (hχ ω).1 (hχ ω).2 h5 h7
    linarith
  -- on [v0, 1]
  have B : (∫ ω in v0..1, min (RS ω) (BS ω))
      + (∫ ω in v0..1, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in v0..1, min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω))
      + (∫ ω in v0..1, (χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      ≤ ∫ ω in v0..1, (χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) := by
    rw [← intervalIntegral.integral_add i0b i2b, ← intervalIntegral.integral_add (i0b.add i2b) i2b',
      ← intervalIntegral.integral_add ((i0b.add i2b).add i2b') i3b]
    apply intervalIntegral.integral_mono_on hv1 (((i0b.add i2b).add i2b').add i3b) iTb
    intro ω hω
    obtain ⟨_, _, _, _, h5, _, h7, _⟩ := hb ω ⟨by linarith [hω.1], by linarith [hω.2]⟩
    obtain ⟨c0, c1⟩ := hχ ω
    have p := decompA_point2 (RS := RS ω) (BS := BS ω) h5 h7
    have q : min (RS ω + RP ω) (BS ω + BP ω) + (χ ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
          + (1 - χ ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0)
        = χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω) := by
      rcases le_total (RS ω + RP ω) (BS ω + BP ω) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    linarith
  -- on [1, Λ]
  have C : (∫ ω in (1:ℝ)..Λ, min (RS ω) (BS ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in (1:ℝ)..Λ, min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω))
      ≤ ∫ ω in (1:ℝ)..Λ, (χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)) := by
    rw [← intervalIntegral.integral_add i0c i2c, ← intervalIntegral.integral_add (i0c.add i2c) i2c']
    apply intervalIntegral.integral_mono_on hΛ ((i0c.add i2c).add i2c') iTc
    intro ω hω
    obtain ⟨_, _, _, _, h5, _, h7, _⟩ := hb ω ⟨by linarith [hω.1], hω.2⟩
    obtain ⟨c0, c1⟩ := hχ ω
    have p := decompA_point2 (RS := RS ω) (BS := BS ω) h5 h7
    have q : min (RS ω + RP ω) (BS ω + BP ω)
        ≤ χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω) := by
      rcases le_total (RS ω + RP ω) (BS ω + BP ω) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    linarith
  linarith

end abstract3

variable {a c h m : ℕ}

theorem T3_split_indBE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (u v : ℝ) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i => muC a c i M col (Λ * ω)
    let X := RRall a c M col ω - BBall a c M col ω
    let Ps := (2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω)
    let eR := 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := 2 * ∑ j ∈ Finset.Ico 1 h,
      max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
    (if ω ≤ u then ((μ c + μ h) / c) * (max Ps 0 - eR) else 0)
      + (if v ≤ ω then ((2 - μ c - μ h) / c) * max (-Ps - eB) 0 else 0)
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
          ≤ 2 * max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0 := by
      intro j _
      have := le_max_left (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
      linarith
    have s := Finset.sum_le_sum this
    have e3 : ∑ j ∈ Finset.Ico 1 h,
        2 * max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
        = 2 * ∑ j ∈ Finset.Ico 1 h,
          max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0 := by rw [Finset.mul_sum]
    show RRall a c M col ω - BBall a c M col ω
      ≤ (2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω) + eB
    simp only [eB]; rw [hX]; linarith
  have eR0 : 0 ≤ eR := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j hj => by
    simp only [Finset.mem_Ico] at hj
    exact le_min (by linarith [Q_le (hrc j (by omega) (by omega)) hω])
      (by linarith [Q_le (hrc (c - j) (by omega) (by omega)) hω])))
  have eB0 : 0 ≤ eB := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => le_max_right _ _))
  have hS' : 0 ≤ ∑ j ∈ Finset.Ico 1 h, (2 - μ j - μ (c - j)) :=
    Finset.sum_nonneg (fun j _ => by
      linarith [(col_muC a c j M col).le_one (Λ * ω), (col_muC a c (c - j) M col).le_one (Λ * ω)])
  have r := alloc_indB (k := (c:ℝ)) (m0 := μ c + μ h)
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


theorem T3_intBE (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let Pc := fun ω => (2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω)
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
    (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * (max (Pc ω) 0 - eR ω))
      + (∫ ω in v..1, ((2 - μ c ω - μ h ω) / c) * max (-Pc ω - eB ω) 0)
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in (0:ℝ)..1, (ccG a c m col ω * max (X ω) 0 + (1 - ccG a c m col ω) * max (-X ω) 0) := by
  intro M Λ μ X Pc eR eB
  have hc : 1 ≤ c := by omega
  have hrc : ∀ i, 1 ≤ i → i ≤ c → Col (rC a c i M col) := fun i h1 h2 =>
    col_rC hco h1 h2 hca ha2 M col
  have hμ : ∀ i, Col (μ i) := fun i => col_scale (col_muC a c i M col) Λ
  -- continuity of the linear parts
  have cQ : ∀ i, 1 ≤ i → i ≤ c → Continuous (Q (rC a c i M col)) := fun i h1 h2 =>
    continuous_Q (hrc i h1 h2)
  have cPc : Continuous Pc := ((continuous_const.mul (cQ c hc le_rfl)).sub continuous_id).add
    ((continuous_const.mul (cQ h hh (by omega))).sub continuous_id)
  have cpair : ∀ j ∈ Finset.Ico 1 h, 1 ≤ j ∧ j ≤ c ∧ 1 ≤ c - j ∧ c - j ≤ c := by
    intro j hj; simp only [Finset.mem_Ico] at hj; omega
  have cX : Continuous X := by
    have e : X = fun ω => ((2 * Q (rC a c c M col) ω - ω) + (2 * Q (rC a c h M col) ω - ω))
        + ∑ j ∈ Finset.Ico 1 h,
            2 * (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) := by
      funext ω; exact P_conc_eqE hco hch hh hca ha2 M col ω
    rw [e]
    refine (((continuous_const.mul (cQ c hc le_rfl)).sub continuous_id).add
      ((continuous_const.mul (cQ h hh (by omega))).sub continuous_id)).add
      (continuous_finsetSum _ (fun j hj => ?_))
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact continuous_const.mul (((cQ j h1 h2).add (cQ (c - j) h3 h4)).sub continuous_id)
  have ceR : Continuous eR := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (continuous_id.sub (cQ j h1 h2)).min (continuous_id.sub (cQ (c - j) h3 h4))))
  have ceB : Continuous eB := continuous_const.mul (continuous_finsetSum _ (fun j hj => by
    obtain ⟨h1, h2, h3, h4⟩ := cpair j hj
    exact (((cQ j h1 h2).add (cQ (c - j) h3 h4)).sub continuous_id).max (continuous_const (y := (0:ℝ)))))
  have cXp : Continuous (fun ω => max (X ω) 0) := cX.max continuous_const
  have cXm : Continuous (fun ω => max (-X ω) 0) := cX.neg.max continuous_const
  -- integrability
  have iS : ∀ p q : ℝ, IntervalIntegrable (fun ω => ((μ c ω + μ h ω) / c) * (max (Pc ω) 0 - eR ω)) volume p q :=
    fun p q => (((ii_col (hμ c) p q).add (ii_col (hμ h) p q)).div_const _).mul_continuousOn
      ((cPc.max continuous_const).sub ceR).continuousOn
  have iB : ∀ p q : ℝ, IntervalIntegrable
      (fun ω => ((2 - μ c ω - μ h ω) / c) * max (-Pc ω - eB ω) 0) volume p q :=
    fun p q => (((intervalIntegrable_const.sub (ii_col (hμ c) p q)).sub (ii_col (hμ h) p q)).div_const _).mul_continuousOn
      ((cPc.neg.sub ceB).max continuous_const).continuousOn
  have iPj : ∀ j, ∀ p q : ℝ, IntervalIntegrable (fun ω =>
      ((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
        + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0) volume p q := by
    intro j p q
    have i1 : IntervalIntegrable (fun ω => μ j ω + μ (c - j) ω) volume p q :=
      (ii_col (hμ j) p q).add (ii_col (hμ (c - j)) p q)
    have i2 : IntervalIntegrable (fun ω => 2 - μ j ω - μ (c - j) ω) volume p q :=
      (intervalIntegrable_const.sub (ii_col (hμ j) p q)).sub (ii_col (hμ (c - j)) p q)
    exact ((i1.div_const _).mul_continuousOn cXp.continuousOn).add
      ((i2.div_const _).mul_continuousOn cXm.continuousOn)
  have iP : ∀ p q : ℝ, IntervalIntegrable (fun ω => ∑ j ∈ Finset.Ico 1 h,
      (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
        + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0)) volume p q := by
    intro p q
    have := IntervalIntegrable.sum (Finset.Ico 1 h) (fun j _ => iPj j p q)
    rw [Finset.sum_fn] at this; exact this
  have iT : ∀ p q : ℝ, IntervalIntegrable (fun ω => ccG a c m col ω * max (X ω) 0
      + (1 - ccG a c m col ω) * max (-X ω) 0) volume p q := by
    intro p q
    exact ((ii_col (col_ccG a c m col) p q).mul_continuousOn cXp.continuousOn).add
      ((ii_col (col_ccG a c m col).compl p q).mul_continuousOn cXm.continuousOn)
  -- split [0, 1] at u and v
  rw [← intervalIntegral.integral_add_adjacent_intervals (iT 0 u) (iT u 1),
    ← intervalIntegral.integral_add_adjacent_intervals (iT u v) (iT v 1),
    ← intervalIntegral.integral_add_adjacent_intervals (iP 0 u) (iP u 1),
    ← intervalIntegral.integral_add_adjacent_intervals (iP u v) (iP v 1)]
  have A : (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * (max (Pc ω) 0 - eR ω))
      + (∫ ω in (0:ℝ)..u, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in (0:ℝ)..u, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    rw [← intervalIntegral.integral_add (iS 0 u) (iP 0 u)]
    apply intervalIntegral.integral_mono_on hu ((iS 0 u).add (iP 0 u)) (iT 0 u)
    intro ω hω
    have p := T3_split_indBE hco hch hh hca ha2 hm col hω.1 (by linarith [hω.2]) u 2
    simp only at p
    rw [if_pos hω.2, if_neg (by linarith [hω.2])] at p
    linarith
  have B : (∫ ω in u..v, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in u..v, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_mono_on huv (iP u v) (iT u v)
    intro ω hω
    have p := T3_split_indBE (ω := ω) hco hch hh hca ha2 hm col (by linarith [hω.1]) (by linarith [hω.2]) (-1) 2
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_neg (by linarith [hω.2])] at p
    linarith
  have C : (∫ ω in v..1, ((2 - μ c ω - μ h ω) / c) * max (-Pc ω - eB ω) 0)
      + (∫ ω in v..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ ∫ ω in v..1, (ccG a c m col ω * max (X ω) 0
          + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    rw [← intervalIntegral.integral_add (iB v 1) (iP v 1)]
    apply intervalIntegral.integral_mono_on hv ((iB v 1).add (iP v 1)) (iT v 1)
    intro ω hω
    have p := T3_split_indBE (ω := ω) hco hch hh hca ha2 hm col (by linarith [hω.1]) hω.2 (-1) v
    simp only at p
    rw [if_neg (by linarith [hω.1]), if_pos hω.1] at p
    linarith
  linarith


/-- **decomposition (A) with the cut at `v0`**, even `c = 2h` -/
theorem tot_ge_decompA3E (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (col : ℕ → Bool) {v0 : ℝ} (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1) :
    let Λ : ℝ := (a:ℝ) / c
    let RS := fun ω => RR (rC a c c (c * m) col) ω + RR (rC a c h (c * m) col) ω
    let BS := fun ω => BB (rC a c c (c * m) col) ω + BB (rC a c h (c * m) col) ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * RRx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
    let χ := ccG a c m col
    (∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω))
      + (∫ ω in (0:ℝ)..v0, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in v0..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in v0..Λ, min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω))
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
  have D := decompA3_int hΛ hv0 hv1 ((measurable_RR hcc).add (measurable_RR hch'))
    ((measurable_BB hcc).add (measurable_BB hch')) mRP mBP
    (col_ccG a c m col).meas hb hχ
  rw [tot_eq hco hc hca ha2 col]
  refine D.trans (le_of_eq ?_)
  apply intervalIntegral.integral_congr
  intro ω _
  show χ ω * (RS ω + RP ω) + (1 - χ ω) * (BS ω + BP ω)
    = ccG a c m col ω * RRall a c (c * m) col ω + (1 - ccG a c m col ω) * BBall a c (c * m) col ω
  rw [RRall_pairsE hch hh, BBall_pairsE hch hh]


theorem tot_ge_splitA3E (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    {v0 : ℝ} (hv0 : 0 ≤ v0) (hv1 : v0 ≤ 1) :
    let M := c * m
    let Λ : ℝ := (a:ℝ) / c
    let rc := rC a c c M col
    let rh := rC a c h M col
    let μ := fun i ω => muC a c i M col (Λ * ω)
    let RS := fun ω => RR rc ω + RR rh ω
    let BS := fun ω => BB rc ω + BB rh ω
    let RP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * RRx (rC a c j M col) (rC a c (c - j) M col) ω
    let BP := fun ω => ∑ j ∈ Finset.Ico 1 h,
      2 * BBx (rC a c j M col) (rC a c (c - j) M col) ω
    let X := fun ω => RRall a c M col ω - BBall a c M col ω
    let Ps := fun ω => (2 * Q rc ω - ω) + (2 * Q rh ω - ω)
    let eR := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      min (ω - Q (rC a c j M col) ω) (ω - Q (rC a c (c - j) M col) ω)
    let eB := fun ω => 2 * ∑ j ∈ Finset.Ico 1 h,
      max (Q (rC a c j M col) ω + Q (rC a c (c - j) M col) ω - ω) 0
    2 * E2 Λ rc rh
      + (∫ ω in (0:ℝ)..v0, min (max (RS ω - BS ω) 0) (BP ω))
      + (∫ ω in v0..Λ, min (max (BS ω - RS ω) 0) (RP ω))
      + (∫ ω in v0..Λ, min (max (RP ω - max (BS ω - RS ω) 0) 0) (BP ω))
      + (∫ ω in (0:ℝ)..u, ((μ c ω + μ h ω) / c) * (max (Ps ω) 0 - eR ω))
      + (∫ ω in v..1, ((2 - μ c ω - μ h ω) / c) * max (-Ps ω - eB ω) 0)
      + (∫ ω in (0:ℝ)..1, ∑ j ∈ Finset.Ico 1 h,
          (((μ j ω + μ (c - j) ω) / c) * max (X ω) 0
            + ((2 - μ j ω - μ (c - j) ω) / c) * max (-X ω) 0))
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  intro M Λ rc rh μ RS BS RP BP X Ps eR eB
  have D := tot_ge_decompA3E (m := m) hco hch hh hca ha2 col hv0 hv1
  have T := T3_intBE hco hch hh hca ha2 hm col hu huv hv
  simp only at D T
  have hRB : ∀ ω, RS ω + RP ω - (BS ω + BP ω) = X ω := fun ω => by
    show RR rc ω + RR rh ω + RP ω - (BB rc ω + BB rh ω + BP ω)
      = RRall a c M col ω - BBall a c M col ω
    rw [RRall_pairsE hch hh, BBall_pairsE hch hh]
  have e3 : (∫ ω in (0:ℝ)..1, (ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0))
      = ∫ ω in (0:ℝ)..1, (ccG a c m col ω * max (X ω) 0
        + (1 - ccG a c m col ω) * max (-X ω) 0) := by
    apply intervalIntegral.integral_congr; intro ω _
    show ccG a c m col ω * max ((RS ω + RP ω) - (BS ω + BP ω)) 0
        + (1 - ccG a c m col ω) * max ((BS ω + BP ω) - (RS ω + RP ω)) 0
      = ccG a c m col ω * max (X ω) 0 + (1 - ccG a c m col ω) * max (-X ω) 0
    rw [← hRB, neg_sub]
  have eE : 2 * E2 Λ rc rh = ∫ ω in (0:ℝ)..Λ, min (RS ω) (BS ω) := (int_min_S rc rh Λ).symm
  rw [eE]
  linarith


end AxayCO
