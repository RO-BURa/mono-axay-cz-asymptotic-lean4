/-
  AxayCZ.AllCEven — **the sharp lower constant for even c**: for even `c ≥ 2` coprime to `a`
  with `a ≥ 2²⁶ c⁵`, the continuum ledger of every colouring is at least
      (1 − 12τ) · (4c − 4) / (8 c Λ²),     τ = 2²² c⁵ / a,  Λ = a / c,
  which matches the upper constant `4c − 4`.
-/
import AxayCZ.PairStructE
import AxayCZ.AllCOdd

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

lemma LPe_nonneg {Λ c : ℝ} {μj μk ν r0 r1 rj rk : ℝ → ℝ} (hc1 : 1 ≤ c) (hμj : Col μj)
    (hμk : Col μk) (hν : Col ν) (h0 : Col r0) (h1 : Col r1) (hj : Col rj) (hk : Col rk)
    (hΛ : 0 ≤ Λ) : 0 ≤ LPe Λ c μj μk ν r0 r1 rj rk :=
  intervalIntegral.integral_nonneg hΛ (fun ω hω => costPe_nonneg hc1 hμj hμk hν h0 h1 hj hk hω.1)

/-- the size facts used below, all from `a ≥ 2²⁶ c⁵` -/
lemma even_sizes {a c : ℝ} (hc : 2 ≤ c) (ha : 2 ^ 26 * c ^ 5 ≤ a) :
    let Λ := a / c; let τ := 2 ^ 22 * c ^ 5 / a
    0 < τ ∧ τ ≤ 1 / 16 ∧ τ * Λ = 2 ^ 22 * c ^ 4 ∧ τ * a = 2 ^ 22 * c ^ 5
      ∧ 2 ^ 26 * c ^ 4 ≤ Λ ∧ a = c * Λ := by
  intro Λ τ
  have hc0 : 0 < c := by linarith
  have hc5 : 0 < c ^ 5 := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · show 2 ^ 22 * c ^ 5 / a ≤ 1 / 16
    rw [div_le_iff₀ ha0]; linarith
  · show 2 ^ 22 * c ^ 5 / a * (a / c) = 2 ^ 22 * c ^ 4
    field_simp
  · show 2 ^ 22 * c ^ 5 / a * a = 2 ^ 22 * c ^ 5
    field_simp
  · show 2 ^ 26 * c ^ 4 ≤ a / c
    rw [le_div_iff₀ hc0]; nlinarith
  · show a = c * (a / c)
    field_simp

set_option maxHeartbeats 4000000 in
/-- **the continuum lower bound for even `c`** -/
theorem ledger_lower_even {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha : 2 ^ 26 * c ^ 5 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)
      ≤ (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
  have hc2n : 2 ≤ c := by omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc2n
  have hch' : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have har : (2:ℝ) ^ 26 * (c:ℝ) ^ 5 ≤ a := by exact_mod_cast ha
  have hca : c ≤ a := by
    have : c ≤ c ^ 5 := Nat.le_self_pow (by norm_num) c
    have : c ^ 5 ≤ 2 ^ 26 * c ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨hτ0, hτ16, hτΛ, hτa, hΛbig, haΛ⟩ := even_sizes hcr har
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set τ : ℝ := 2 ^ 22 * (c:ℝ) ^ 5 / a with hτ
  set K : ℝ := (c:ℝ) - 1 with hK
  have hc0 : (0:ℝ) < c := by linarith
  have hc3' : (8:ℝ) ≤ (c:ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hcr 3; norm_num at this; linarith
  have hc4' : (c:ℝ) ≤ (c:ℝ) ^ 4 := by
    have e : (c:ℝ) ^ 4 = c * (c:ℝ) ^ 3 := by ring
    rw [e]; nlinarith
  have hc34 : (c:ℝ) ^ 3 ≤ (c:ℝ) ^ 4 := by
    have e : (c:ℝ) ^ 4 = c * (c:ℝ) ^ 3 := by ring
    rw [e]; nlinarith
  have hc13 : (c:ℝ) ≤ (c:ℝ) ^ 3 := by
    have e : (c:ℝ) ^ 3 = c * (c:ℝ) ^ 2 := by ring
    rw [e]; nlinarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛbig
  have hK1 : 1 ≤ K := by linarith
  have hKc : K ≤ c := by linarith
  have hc54 : (c:ℝ) ^ 4 ≤ (c:ℝ) ^ 5 := by
    have e : (c:ℝ) ^ 5 = c * (c:ℝ) ^ 4 := by ring
    rw [e]; nlinarith
  have ha0 : (0:ℝ) < a := by rw [haΛ]; positivity
  -- the self-paired structure dichotomy with accuracy ε = τ/(131072 K)
  set ε : ℝ := τ / (131072 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * K = τ / 131072 := by rw [hε]; field_simp
  have hεle : ε ≤ ε * K := le_mul_of_one_le_right hε0.le hK1
  have hετ : ε ≤ τ / 400 := by linarith
  have hε2 : ε ≤ 1 / 65536 := by linarith
  have hΛε : Λ * ε = 32 * (c:ℝ) ^ 4 / K := by
    have e : Λ * ε = τ * Λ / (131072 * K) := by rw [hε]; ring
    rw [e, hτΛ]; field_simp; ring
  have hΛε4 : 32 * (c:ℝ) ^ 3 ≤ Λ * ε := by
    rw [hΛε, le_div_iff₀ (by linarith)]; nlinarith
  have hΛa : 2 * Λ ≤ a := by rw [haΛ]; nlinarith
  have hτΛ2 : τ * Λ ^ 2 = 2 ^ 22 * (c:ℝ) ^ 3 * a := by
    rw [haΛ]; have : τ * Λ ^ 2 = (τ * Λ) * Λ := by ring
    rw [this, hτΛ]; ring
  have hΛτ : 4 * (a:ℝ) ≤ τ * Λ ^ 2 := by rw [hτΛ2]; nlinarith
  have hΛ2 : 2 ^ 52 * (c:ℝ) ^ 8 ≤ Λ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hΛbig 2; nlinarith
  have hΛ4K : 2048 * K * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    rw [haΛ]
    have e : 2048 * K * ((c:ℝ) * Λ) ^ 2 = (2048 * K * (c:ℝ) ^ 2) * Λ ^ 2 := by ring
    have e2 : Λ ^ 4 = Λ ^ 2 * Λ ^ 2 := by ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 2048 * K * (c:ℝ) ^ 2 ≤ 2048 * (c:ℝ) ^ 3 := by nlinarith
    nlinarith
  have hΛ4 : 2048 * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    have : 2048 * (a:ℝ) ^ 2 ≤ 2048 * K * (a:ℝ) ^ 2 := by nlinarith
    linarith
  have hKm : 2 * K ≤ Λ * min (1 / 2048 : ℝ) (τ / 16) := by
    rcases min_cases (1 / 2048 : ℝ) (τ / 16) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · nlinarith
    · have : Λ * (τ / 16) = 2 ^ 18 * (c:ℝ) ^ 4 := by
        have : Λ * (τ / 16) = τ * Λ / 16 := by ring
        rw [this, hτΛ]; ring
      rw [this]; nlinarith
  have hΛτK : K * (a:ℝ) ≤ τ * Λ ^ 2 := by
    rw [hτΛ2]
    have : K ≤ 2 ^ 22 * (c:ℝ) ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right this ha0.le
  have hΛεK : 4 * K ≤ (Λ * ε) ^ 2 := by
    have h1 : (32 * (c:ℝ) ^ 3) ^ 2 ≤ (Λ * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hΛε4 2
    nlinarith
  have ha12 : (12:ℝ) ≤ a := by nlinarith
  have hΛ8 : (8:ℝ) ≤ Λ := by nlinarith
  have hs3 : 28 * K * (a:ℝ) ≤ τ * Λ ^ 2 := by
    rw [hτΛ2]
    have : 28 * K ≤ 2 ^ 22 * (c:ℝ) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this ha0.le
    linarith
  have hs5 : Λ * K ≤ 3 * (a:ℝ) := by rw [haΛ]; nlinarith
  have hμc := col_muC a c c (c * m) col
  have hqc := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hμh := col_muC a c h (c * m) col
  have hqh := col_qC hco hh (by omega) hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hD := AxayCK.asymptotic_lower_c2K_Sε hK1 hτ0 (by linarith) hε0 hετ hε2 (by linarith)
    hΛa hΛτ hΛ4 hΛ4K hKm hΛτK hΛεK hμc hqc hμh hqh hν
  set JKv := AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
    (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
  set LPj := fun j => LPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
    (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
    (rC a c (c - j) (c * m) col) with hLPj
  have hcol : ∀ j ∈ Finset.Ico 1 h, Col (muC a c j (c * m) col) ∧ Col (qC a c j (c * m) col)
      ∧ Col (muC a c (c - j) (c * m) col) ∧ Col (qC a c (c - j) (c * m) col) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨col_muC a c j (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col,
      col_muC a c (c - j) (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col⟩
  have hc1 : (1:ℝ) ≤ c := by linarith
  have hrcc : Col (rC a c c (c * m) col) := col_rC hco (by omega) le_rfl hca ha2 (c * m) col
  have hrch : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  have hLP0 : ∀ j ∈ Finset.Ico 1 h, 0 ≤ LPj j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    exact LPe_nonneg hc1 h1 h3 hν hrcc hrch (Col.rd (by linarith) h1 h2)
      (Col.rd (by linarith) h3 h4) hΛ0.le
  have hgoal_pos : 0 < 8 * (c:ℝ) * Λ ^ 2 := by positivity
  have h12 : 0 ≤ 1 - 12 * τ := by linarith
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hcard : ((Finset.Ico 1 h).card : ℝ) = h - 1 := by
    rw [Nat.card_Ico, Nat.cast_sub hh]; simp
  have hwt : (2 / (h:ℝ)) = 4 / c := by rw [hch']; field_simp; ring
  have hJ0 : 0 ≤ (2 / (h:ℝ)) := by positivity
  rcases hD with hbig | ⟨hJ, hS⟩
  · -- the self-paired cost alone pays
    have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico 1 h, LPj j := Finset.sum_nonneg hLP0
    have k1 : (1 - 12 * τ) * (4 * c - 4) / (8 * c * Λ ^ 2) ≤ (2 / (h:ℝ)) * JKv := by
      have := mul_le_mul_of_nonneg_left hbig hJ0
      have e : (2 / (h:ℝ)) * (K * (1 - τ) / (8 * Λ ^ 2))
          = (4 * c - 4) * (1 - τ) / (8 * c * Λ ^ 2) := by
        rw [hwt, hK]; field_simp
      rw [e] at this
      have : (1 - 12 * τ) * (4 * c - 4) / (8 * c * Λ ^ 2)
          ≤ (4 * c - 4) * (1 - τ) / (8 * c * Λ ^ 2) := by
        apply div_le_div_of_nonneg_right _ hgoal_pos.le; nlinarith
      linarith
    show (1 - 12 * τ) * (4 * c - 4) / (8 * c * Λ ^ 2)
      ≤ (2 / (h:ℝ)) * JKv + ∑ j ∈ Finset.Ico 1 h, LPj j
    linarith
  · -- structured: every pair pays twice
    have hpair : ∀ j ∈ Finset.Ico 1 h, (1 - 6 * τ) ^ 2 / (c * Λ ^ 2) ≤ LPj j := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
      have h2ε : (2 * ε) * K ≤ τ / 400 := by nlinarith
      have key : (1 - 6 * τ) ^ 2 ≤ Λ ^ 2 * ((c:ℝ) * LPj j) := by
        rcases hS with ⟨B, hB1, -, hB2, hBS⟩ | ⟨B, hB1, -, hB2, hBS⟩
        · have hB0 : 0 ≤ B := le_trans (by nlinarith) hB1
          obtain ⟨s0, s1⟩ := struct_halves hqc hqh hB0 hBS
          have e5 : 2 * (5 * ε * B) = 5 * (2 * ε) * B := by ring
          rw [e5] at s0 s1
          exact pair_struct_e_red (ν := ccG a c m col) h1 h3 hν h2 h4 hμc hqc hμh hqh hK1
            (by linarith) hτ0 (by linarith) (by positivity) (by linarith) h2ε ha12 hΛ8
            (by rw [hτΛ]; nlinarith) (by rw [hτa]; nlinarith) hs3 (by nlinarith) hs5
            (le_trans (by nlinarith) hB1) hB2 s0 s1
        · have hB0 : 0 ≤ B := le_trans (by nlinarith) hB1
          obtain ⟨s0, s1⟩ := struct_halves hqc.compl hqh.compl hB0 hBS
          have e5 : 2 * (5 * ε * B) = 5 * (2 * ε) * B := by ring
          rw [e5] at s0 s1
          exact pair_struct_e_blue (ν := ccG a c m col) h1 h3 hν h2 h4 hμc hqc hμh hqh hK1
            (by linarith) hτ0 (by linarith) (by positivity) (by linarith) h2ε ha12 hΛ8
            (by rw [hτΛ]; nlinarith) (by rw [hτa]; nlinarith) hs3 (by nlinarith) hs5
            (le_trans (by nlinarith) hB1) hB2 s0 s1
      rw [div_le_iff₀ (by positivity)]
      have e : LPj j * (c * Λ ^ 2) = Λ ^ 2 * ((c:ℝ) * LPj j) := by ring
      rw [e]; linarith
    have hsum : ((h:ℝ) - 1) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2)) ≤ ∑ j ∈ Finset.Ico 1 h, LPj j := by
      have := Finset.card_nsmul_le_sum (Finset.Ico 1 h) LPj _ hpair
      rw [nsmul_eq_mul, hcard] at this; exact this
    have k1 : 4 * (1 - τ) / (8 * c * Λ ^ 2) ≤ (2 / (h:ℝ)) * JKv := by
      have := mul_le_mul_of_nonneg_left hJ hJ0
      have e : (2 / (h:ℝ)) * ((1 - τ) / (8 * Λ ^ 2)) = 4 * (1 - τ) / (8 * c * Λ ^ 2) := by
        rw [hwt]; field_simp
      linarith
    have hfin : (1 - 12 * τ) * (4 * c - 4) / (8 * c * Λ ^ 2)
        ≤ 4 * (1 - τ) / (8 * c * Λ ^ 2) + ((h:ℝ) - 1) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2)) := by
      have e : 4 * (1 - τ) / (8 * c * Λ ^ 2) + ((h:ℝ) - 1) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2))
          = (4 * (1 - τ) + 8 * ((h:ℝ) - 1) * (1 - 6 * τ) ^ 2) / (8 * c * Λ ^ 2) := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hgoal_pos.le
      have hh0 : (0:ℝ) ≤ (h:ℝ) - 1 := by linarith
      have : (1 - 12 * τ) ≤ (1 - 6 * τ) ^ 2 := by nlinarith
      rw [hch']
      nlinarith
    show (1 - 12 * τ) * (4 * c - 4) / (8 * c * Λ ^ 2)
      ≤ (2 / (h:ℝ)) * JKv + ∑ j ∈ Finset.Ico 1 h, LPj j
    linarith

end AxayCO
