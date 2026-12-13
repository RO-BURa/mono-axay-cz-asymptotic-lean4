/-
  AxayCZ.AllCOddNear2 — **every near-optimal colouring (odd c) has the coarse pair structure.**
  For odd `c ≥ 3` coprime to `a ≥ 2³⁰ c⁷`, if the continuum ledger is within a factor `1 + ζ`
  of the sharp constant (`ζ (2c − 1) ≤ 1/100`), then the class-c colour (or its swap) has a
  threshold `B` with `2B ≤ 1.05` and `(2B(1 − 50ε − 5/a))² ≤ (1 + ζK + 48hτ)(1 + a/(2Λ²))`,
  and every residue pair has the coarse structure of `pair_coarse_struct` (one member `J₋`
  with blue near 0, the other `J₊` nearly red on `[0, 3/4]`, `J₋` nearly blue on `[0, 1]`).
-/
import AxayCZ.AllCOddNear

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the coarse structure of a pair `(rj, rk)` -/
def CoarseP (a Λ ε τ B D : ℝ) (rj rk : ℝ → ℝ) : Prop :=
  (1 / (96 * Λ) ≤ 2 * B / Λ - Q rk (2 * B / Λ)
      ∧ 3 / 4 - Q rj (3 / 4)
          ≤ 2 * (2 * B / Λ) + 2 * (5 * ε * B + B / a) + 24 * (11 / 20) / Λ
      ∧ Q rk 1 ≤ 2 * (D + 12 * ε + τ / 4) + 4 * (5 * ε * B + B / a)
          + 5 * (2 * B / Λ) + (5 / 2 + 24 * (11 / 20)) / Λ)
    ∨ (1 / (96 * Λ) ≤ 2 * B / Λ - Q rj (2 * B / Λ)
      ∧ 3 / 4 - Q rk (3 / 4)
          ≤ 2 * (2 * B / Λ) + 2 * (5 * ε * B + B / a) + 24 * (11 / 20) / Λ
      ∧ Q rj 1 ≤ 2 * (D + 12 * ε + τ / 4) + 4 * (5 * ε * B + B / a)
          + 5 * (2 * B / Λ) + (5 / 2 + 24 * (11 / 20)) / Λ)

set_option maxHeartbeats 8000000 in
theorem odd_near_coarse {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha : 2 ^ 30 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ B : ℝ, (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a / (65536 * (2 * c - 1))))
          * (1 / 2 - 2 ^ 22 * (c:ℝ) ^ 5 / a / 8) ≤ B
      ∧ 2 * B ≤ 1 + 1 / 20
      ∧ (2 * B * (1 - 50 * (2 ^ 22 * (c:ℝ) ^ 5 / a / (65536 * (2 * c - 1))) - 5 / a)) ^ 2
          ≤ (1 + ζ * (2 * c - 1) + 48 * h * (2 ^ 22 * (c:ℝ) ^ 5 / a))
            * (1 + a / (2 * ((a:ℝ) / c) ^ 2))
      ∧ (((B - Q (qC a c c (c * m) col) B) + (Q (qC a c c (c * m) col) (2 * B)
              - Q (qC a c c (c * m) col) B) ≤ 5 * (2 ^ 22 * (c:ℝ) ^ 5 / a / (65536 * (2 * c - 1))) * B
            ∧ ∀ j ∈ Finset.Ico 1 (h + 1),
            CoarseP a ((a:ℝ) / c) (2 ^ 22 * (c:ℝ) ^ 5 / a / (65536 * (2 * c - 1)))
              (2 ^ 22 * (c:ℝ) ^ 5 / a) B (max (2 * B - 1) 0)
              (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
        ∨ ((B - Q (fun y => 1 - qC a c c (c * m) col y) B)
              + (Q (fun y => 1 - qC a c c (c * m) col y) (2 * B)
              - Q (fun y => 1 - qC a c c (c * m) col y) B) ≤ 5 * (2 ^ 22 * (c:ℝ) ^ 5 / a / (65536 * (2 * c - 1))) * B
            ∧ ∀ j ∈ Finset.Ico 1 (h + 1),
            CoarseP a ((a:ℝ) / c) (2 ^ 22 * (c:ℝ) ^ 5 / a / (65536 * (2 * c - 1)))
              (2 ^ 22 * (c:ℝ) ^ 5 / a) B (max (2 * B - 1) 0)
              (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
              (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
                (fun x => 1 - qC a c (c - j) (c * m) col x)))) := by
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have har7 : (2:ℝ) ^ 30 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha
  have hc0 : (0:ℝ) < c := by linarith
  have hc75 : (c:ℝ) ^ 5 ≤ (c:ℝ) ^ 7 := by
    have e7 : (c:ℝ) ^ 7 = (c:ℝ) ^ 5 * c ^ 2 := by ring
    have h1 : (1:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
    rw [e7]
    calc (c:ℝ) ^ 5 = (c:ℝ) ^ 5 * 1 := by ring
      _ ≤ (c:ℝ) ^ 5 * c ^ 2 := mul_le_mul_of_nonneg_left h1 (pow_pos hc0 5).le
  have har : (2:ℝ) ^ 26 * (c:ℝ) ^ 5 ≤ a := by nlinarith [pow_pos hc0 5]
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 30 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨hτ0, hτ16, hτΛ, hτa, hΛbig, -, haΛ⟩ := odd_sizes hcr har
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set τ : ℝ := 2 ^ 22 * (c:ℝ) ^ 5 / a with hτ
  set K : ℝ := 2 * (c:ℝ) - 1 with hK
  have ha0 : (0:ℝ) < a := by rw [haΛ]; positivity
  have hc4 : (81:ℝ) ≤ (c:ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hcr 4; norm_num at this; linarith
  have hc3' : (27:ℝ) ≤ (c:ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hcr 3; norm_num at this; linarith
  have hc54 : (c:ℝ) ^ 4 ≤ (c:ℝ) ^ 5 := by
    have e : (c:ℝ) ^ 5 = c * (c:ℝ) ^ 4 := by ring
    rw [e]; nlinarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛbig
  have hK1 : 1 ≤ K := by linarith
  have hK2 : K ≤ 2 * c := by linarith
  have hKc3 : 28 * K ≤ 2 ^ 22 * (c:ℝ) ^ 3 := by nlinarith
  -- τ is tiny
  have hτc : 256 * (c:ℝ) ^ 2 * τ ≤ 1 := by
    have e : 256 * (c:ℝ) ^ 2 * τ * a = 2 ^ 30 * (c:ℝ) ^ 7 := by
      rw [show 256 * (c:ℝ) ^ 2 * τ * a = 256 * (c:ℝ) ^ 2 * (τ * a) by ring, hτa]; ring
    by_contra hc; push Not at hc
    have : a < 256 * (c:ℝ) ^ 2 * τ * a := by nlinarith
    linarith
  have hc2 : (9:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have hτs : τ ≤ 1 / 2304 := by nlinarith
  set ε : ℝ := τ / (65536 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * K = τ / 65536 := by rw [hε]; field_simp
  have hεle : ε ≤ ε * K := le_mul_of_one_le_right hε0.le hK1
  have hΛε : Λ * ε = 64 * (c:ℝ) ^ 4 / K := by
    have e : Λ * ε = τ * Λ / (65536 * K) := by rw [hε]; ring
    rw [e, hτΛ]; field_simp; ring
  have hΛε4 : 32 * (c:ℝ) ^ 3 ≤ Λ * ε := by
    rw [hΛε, le_div_iff₀ (by linarith)]; nlinarith
  have hτΛ2 : τ * Λ ^ 2 = 2 ^ 22 * (c:ℝ) ^ 3 * a := by
    rw [haΛ]; have : τ * Λ ^ 2 = (τ * Λ) * Λ := by ring
    rw [this, hτΛ]; ring
  have hΛ2 : 2 ^ 52 * (c:ℝ) ^ 8 ≤ Λ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hΛbig 2; nlinarith
  have hΛ4K : 2048 * (2 * K) * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    rw [haΛ]
    have e : 2048 * (2 * K) * ((c:ℝ) * Λ) ^ 2 = (4096 * K * (c:ℝ) ^ 2) * Λ ^ 2 := by ring
    have e2 : Λ ^ 4 = Λ ^ 2 * Λ ^ 2 := by ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 4096 * K * (c:ℝ) ^ 2 ≤ 8192 * (c:ℝ) ^ 3 := by nlinarith
    nlinarith
  have hΛ4 : 2048 * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    have : 2048 * (a:ℝ) ^ 2 ≤ 2048 * (2 * K) * (a:ℝ) ^ 2 := by nlinarith
    linarith
  have hKm : 2 * (2 * K) ≤ Λ * min (1 / 2048 : ℝ) (τ / 16) := by
    rcases min_cases (1 / 2048 : ℝ) (τ / 16) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · nlinarith
    · have : Λ * (τ / 16) = 2 ^ 18 * (c:ℝ) ^ 4 := by
        have : Λ * (τ / 16) = τ * Λ / 16 := by ring
        rw [this, hτΛ]; ring
      rw [this]; nlinarith
  have hΛτK : 2 * K * (a:ℝ) ≤ τ * Λ ^ 2 := by
    rw [hτΛ2]; exact mul_le_mul_of_nonneg_right (by nlinarith) ha0.le
  have hΛεK : 4 * (2 * K) ≤ (Λ * ε) ^ 2 := by
    have h1 : (32 * (c:ℝ) ^ 3) ^ 2 ≤ (Λ * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hΛε4 2
    nlinarith
  have hΛa : 2 * Λ ≤ a := by rw [haΛ]; nlinarith
  have hΛτ : 4 * (a:ℝ) ≤ τ * Λ ^ 2 := by rw [hτΛ2]; nlinarith
  have ha12 : (12:ℝ) ≤ a := by nlinarith
  have hΛ8 : (8:ℝ) ≤ Λ := by nlinarith
  have hμc := col_muC a c c (c * m) col
  have hqc := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hD := AxayCK.asymptotic_lower_c2K_SεB (K := 2 * K) (by linarith) hτ0 (by linarith) hε0
    (by rw [hε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    (by rw [hε]; rw [div_le_iff₀ (by positivity)]; nlinarith) (by nlinarith)
    hΛa hΛτ hΛ4 hΛ4K hKm hΛτK hΛεK hμc hqc hμc hqc hν
  set JKv := AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
    (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
  set LPj := fun j => LP Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col) (ccG a c m col)
    (rC a c c (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) with hLPj
  have hcol : ∀ j ∈ Finset.Ico 1 (h + 1), Col (muC a c j (c * m) col) ∧ Col (qC a c j (c * m) col)
      ∧ Col (muC a c (c - j) (c * m) col) ∧ Col (qC a c (c - j) (c * m) col) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨col_muC a c j (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col,
      col_muC a c (c - j) (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col⟩
  have hc1 : (1:ℝ) ≤ c := by linarith
  have hrcc : Col (rC a c c (c * m) col) := col_rC hco (by omega) le_rfl hca ha2 (c * m) col
  have hLP0 : ∀ j ∈ Finset.Ico 1 (h + 1), 0 ≤ LPj j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    exact LP_nonneg hc1 h1 h3 hν hrcc (Col.rd (by linarith) h1 h2) (Col.rd (by linarith) h3 h4)
      hΛ0.le
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), LPj j := Finset.sum_nonneg hLP0
  have hcard : ((Finset.Ico 1 (h + 1)).card : ℝ) = h := by simp
  have hh1 : 1 ≤ h := by omega
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh1
  have hKh : K = 4 * (h:ℝ) + 1 := by
    rw [hK]; have : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
    rw [this]; ring
  have hgoal_pos : 0 < 8 * (c:ℝ) * Λ ^ 2 := by positivity
  change (1 / (c:ℝ)) * JKv + ∑ j ∈ Finset.Ico 1 (h + 1), LPj j ≤ (1 + ζ) * K / (8 * c * Λ ^ 2)
    at hN
  rcases hD with hbig | ⟨hJ, hS⟩
  · exfalso
    have k1 : (1 / (c:ℝ)) * (2 * K * (1 - τ) / (8 * Λ ^ 2)) ≤ (1 / (c:ℝ)) * JKv :=
      mul_le_mul_of_nonneg_left hbig (by positivity)
    have e : (1 / (c:ℝ)) * (2 * K * (1 - τ) / (8 * Λ ^ 2)) = 2 * K * (1 - τ) / (8 * c * Λ ^ 2) := by
      field_simp
    rw [e] at k1
    have k2 : 2 * K * (1 - τ) / (8 * c * Λ ^ 2) ≤ (1 + ζ) * K / (8 * c * Λ ^ 2) := by linarith
    rw [div_le_div_iff_of_pos_right hgoal_pos] at k2
    nlinarith
  -- the pair lower bounds and the near-optimal split
  have hsplit : ∀ (bd : ℝ), (∀ j ∈ Finset.Ico 1 (h + 1), bd ≤ LPj j) →
      (h:ℝ) * bd ≤ ∑ j ∈ Finset.Ico 1 (h + 1), LPj j
      ∧ ∀ j ∈ Finset.Ico 1 (h + 1), LPj j + ((h:ℝ) - 1) * bd ≤ ∑ j ∈ Finset.Ico 1 (h + 1), LPj j := by
    intro bd hbd
    refine ⟨?_, ?_⟩
    · have := Finset.card_nsmul_le_sum (Finset.Ico 1 (h + 1)) LPj _ hbd
      rw [nsmul_eq_mul, hcard] at this; exact this
    · intro j hj
      have e := Finset.add_sum_erase (Finset.Ico 1 (h + 1)) LPj hj
      have hc := Finset.card_nsmul_le_sum ((Finset.Ico 1 (h + 1)).erase j) LPj bd
        (fun i hi => hbd i (Finset.mem_of_mem_erase hi))
      rw [nsmul_eq_mul, Finset.card_erase_of_mem hj] at hc
      have hce : (((Finset.Ico 1 (h + 1)).card - 1 : ℕ) : ℝ) = (h:ℝ) - 1 := by
        rw [Nat.cast_sub (by rw [Nat.card_Ico]; omega), hcard]; simp
      rw [hce] at hc
      linarith
  have key : ∀ {q : ℝ → ℝ} {B : ℝ}, (∀ j ∈ Finset.Ico 1 (h + 1),
        (1 - 6 * τ) ^ 2 / 2 ≤ Λ ^ 2 * ((c:ℝ) * LPj j)) →
      (B * (1 - 50 * ε - 5 / a)) ^ 2 / (2 * Λ ^ 2 + a) ≤ JKv →
      (2 * B * (1 - 50 * ε - 5 / a)) ^ 2 ≤ (1 + ζ * K + 48 * h * τ) * (1 + a / (2 * Λ ^ 2))
      ∧ ∀ j ∈ Finset.Ico 1 (h + 1), Λ ^ 2 * ((c:ℝ) * LPj j) ≤ 11 / 20 := by
    intro q B hp hBJ
    have hbd : ∀ j ∈ Finset.Ico 1 (h + 1), (1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2) ≤ LPj j := by
      intro j hj
      rw [div_le_iff₀ (by positivity)]
      have e : LPj j * (2 * c * Λ ^ 2) = 2 * (Λ ^ 2 * ((c:ℝ) * LPj j)) := by ring
      rw [e]; linarith [hp j hj]
    obtain ⟨hs1, hs2⟩ := hsplit _ hbd
    have hJu : JKv ≤ (1 + ζ * K + 48 * h * τ) / (8 * Λ ^ 2) :=
      (near_arith hKh hc0 hΛ0 hhr hτ0.le (by linarith) hN hJ hs1 (hs2 _ (Finset.mem_Ico.mpr
        ⟨le_rfl, by omega⟩))).1
    have hζK : ζ * K ≤ 1 / 100 := hζ
    have hhτ : 48 * (h:ℝ) * τ ≤ 1 / 25 := by
      have : (h:ℝ) ≤ c := by
        have : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
        linarith
      have h2 : 48 * (h:ℝ) * τ ≤ 48 * c * τ := by nlinarith
      nlinarith
    refine ⟨?_, ?_⟩
    · have k := le_trans hBJ hJu
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at k
      have e : (1 + ζ * K + 48 * h * τ) * (1 + a / (2 * Λ ^ 2)) * (8 * Λ ^ 2)
          = 4 * ((1 + ζ * K + 48 * h * τ) * (2 * Λ ^ 2 + a)) := by field_simp; ring
      have e2 : (2 * B * (1 - 50 * ε - 5 / a)) ^ 2 * (8 * Λ ^ 2)
          = 4 * ((B * (1 - 50 * ε - 5 / a)) ^ 2 * (8 * Λ ^ 2)) := by ring
      have hpos : 0 < 8 * Λ ^ 2 := by positivity
      rw [← mul_le_mul_iff_of_pos_right hpos, e, e2]
      linarith
    · intro j hj
      have := (near_arith hKh hc0 hΛ0 hhr hτ0.le (by linarith) hN hJ hs1 (hs2 j hj)).2
      linarith
  -- the B bound and its consequences
  have hB2B : ∀ B : ℝ, (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B →
      (2 * B * (1 - 50 * ε - 5 / a)) ^ 2 ≤ (1 + ζ * K + 48 * h * τ) * (1 + a / (2 * Λ ^ 2)) →
      2 * B ≤ 1 + 1 / 20 := by
    intro B hB1 hB2
    have hζK : ζ * K ≤ 1 / 100 := hζ
    have hhτ : 48 * (h:ℝ) * τ ≤ 1 / 32 := by
      have ech : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
      have e48 : 48 * (h:ℝ) * τ = 24 * c * τ - 24 * τ := by rw [ech]; ring
      have hcτ : (c:ℝ) * τ ≤ 1 / 768 := by
        nlinarith [mul_le_mul_of_nonneg_right hcr (mul_nonneg hc0.le hτ0.le), hτc]
      rw [e48]; linarith [hτ0]
    have haΛ2 : a / (2 * Λ ^ 2) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hk : 99 / 100 ≤ 1 - 50 * ε - 5 / a := by
      have : (5:ℝ) / a ≤ 5 / 12 * (1 / 100) := by
        rw [div_le_iff₀ ha0]; nlinarith
      have : ε ≤ τ := by rw [hε, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hM : (1 + ζ * K + 48 * h * τ) * (1 + a / (2 * Λ ^ 2)) ≤ 21 / 20 := by
      have p : 0 ≤ ζ * K := by positivity
      have p2 : 0 ≤ a / (2 * Λ ^ 2) := by positivity
      have p3 : 0 ≤ 48 * (h:ℝ) * τ := by positivity
      nlinarith
    by_contra hc
    push Not at hc
    have hB0 : 0 ≤ 2 * B := by linarith
    have hx : 21 / 20 * (99 / 100) < 2 * B * (1 - 50 * ε - 5 / a) := by nlinarith
    have hx2 : (21 / 20 * (99 / 100) : ℝ) ^ 2 < (2 * B * (1 - 50 * ε - 5 / a)) ^ 2 :=
      pow_lt_pow_left₀ hx (by norm_num) two_ne_zero
    norm_num at hx2
    linarith
  rw [avg_self_fun, avg_self_fun] at hS
  have hετ' : ε ≤ τ / 4000 := by rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hτ64 : τ ≤ 1 / 64 := by linarith
  have haτ : 4000 ≤ τ * a := by rw [hτa]; nlinarith
  have hΛτ' : 160 ≤ τ * Λ := by rw [hτΛ]; nlinarith
  have hs3' : 14 * (a:ℝ) ≤ τ * Λ ^ 2 := by rw [hτΛ2]; nlinarith
  rcases hS with ⟨B, hB1, -, hB2, hBS, hBJ⟩ | ⟨B, hB1, -, hB2, hBS, hBJ⟩
  · -- red first
    have hp : ∀ j ∈ Finset.Ico 1 (h + 1), (1 - 6 * τ) ^ 2 / 2 ≤ Λ ^ 2 * ((c:ℝ) * LPj j) := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
      exact pair_struct_red (ν := ccG a c m col) (K := 2 * K) h1 h3 hν h2 h4 hμc hqc
        (by linarith) (by linarith) hτ0 (by linarith) hε0.le (by linarith) (by nlinarith) ha12 hΛ8
        (by rw [hτΛ]; nlinarith) (by rw [hτa]; nlinarith) (by rw [hτΛ2]; nlinarith) (by nlinarith)
        hB1 hB2 hBS
    obtain ⟨hBb, hPi⟩ := key (q := qC a c c (c * m) col) hp hBJ
    have h2B := hB2B B hB1 hBb
    refine ⟨B, hB1, h2B, hBb, Or.inl ⟨hBS, ?_⟩⟩
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    exact pair_coarse_struct (ν := ccG a c m col) h1 h3 hν h2 h4 hμc hqc (by linarith) hτ0 hτ64
      hε0.le hετ' ha12 haτ hΛτ' hs3' hB1 (le_trans (by linarith [le_max_left (2 * B - 1) 0]) le_rfl)
      (le_max_right _ _) (max_le (by linarith) (by norm_num)) hBS (hPi j hj)
  · -- blue first: swap all colours
    have hp : ∀ j ∈ Finset.Ico 1 (h + 1), (1 - 6 * τ) ^ 2 / 2 ≤ Λ ^ 2 * ((c:ℝ) * LPj j) := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
      exact pair_struct_blue (ν := ccG a c m col) (K := 2 * K) h1 h3 hν h2 h4 hμc hqc
        (by linarith) (by linarith) hτ0 (by linarith) hε0.le (by linarith) (by nlinarith) ha12 hΛ8
        (by rw [hτΛ]; nlinarith) (by rw [hτa]; nlinarith) (by rw [hτΛ2]; nlinarith) (by nlinarith)
        hB1 hB2 hBS
    obtain ⟨hBb, hPi⟩ := key (q := qC a c c (c * m) col) hp hBJ
    have h2B := hB2B B hB1 hBb
    refine ⟨B, hB1, h2B, hBb, Or.inr ⟨hBS, ?_⟩⟩
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    have hPj := hPi j hj
    simp only [hLPj, rC] at hPj
    rw [← LP_swap, ← rd_compl, ← rd_compl, ← rd_compl] at hPj
    exact pair_coarse_struct (ν := fun x => 1 - ccG a c m col x) h1.swap h3.swap hν.swap h2.swap
      h4.swap hμc.swap hqc.swap (by linarith) hτ0 hτ64
      hε0.le hετ' ha12 haτ hΛτ' hs3' hB1 (le_trans (by linarith [le_max_left (2 * B - 1) 0]) le_rfl)
      (le_max_right _ _) (max_le (by linarith) (by norm_num)) hBS hPj

end AxayCO
