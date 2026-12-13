/-
  AxayCZ.AllCOdd — **the sharp lower constant for odd c**: for odd `c ≥ 3` coprime to `a` with
  `a ≥ 2²⁶ c⁵`, the continuum ledger of every colouring is at least
      (1 − 12τ) · (2c − 1) / (8 c Λ²),     τ = 2²² c⁵ / a,  Λ = a / c,
  which matches the upper constant `2c − 1`.
-/
import AxayCZ.PairStruct

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

lemma LP_nonneg {Λ c : ℝ} {μj μk ν rc rj rk : ℝ → ℝ} (hc1 : 1 ≤ c) (hμj : Col μj) (hμk : Col μk)
    (hν : Col ν) (hc : Col rc) (hj : Col rj) (hk : Col rk) (hΛ : 0 ≤ Λ) :
    0 ≤ LP Λ c μj μk ν rc rj rk :=
  intervalIntegral.integral_nonneg hΛ (fun ω hω => costP_nonneg hc1 hμj hμk hν hc hj hk hω.1)

lemma avg_self_fun (f : ℝ → ℝ) : AxayC2.avg f f = f := by funext x; exact avg_self f x

/-- the size facts used below, all from `a ≥ 2²⁶ c⁵` -/
lemma odd_sizes {a c : ℝ} (hc : 3 ≤ c) (ha : 2 ^ 26 * c ^ 5 ≤ a) :
    let Λ := a / c; let τ := 2 ^ 22 * c ^ 5 / a; let K := 2 * c - 1
    0 < τ ∧ τ ≤ 1 / 16 ∧ τ * Λ = 2 ^ 22 * c ^ 4 ∧ τ * a = 2 ^ 22 * c ^ 5
      ∧ 2 ^ 26 * c ^ 4 ≤ Λ ∧ Λ ^ 2 = Λ * Λ ∧ a = c * Λ := by
  intro Λ τ K
  have hc0 : 0 < c := by linarith
  have hc5 : 0 < c ^ 5 := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine ⟨by positivity, ?_, ?_, ?_, ?_, by ring, ?_⟩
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
/-- **the continuum lower bound for odd `c`** -/
theorem ledger_lower_odd {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha : 2 ^ 26 * c ^ 5 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)
      ≤ (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) := by
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have har : (2:ℝ) ^ 26 * (c:ℝ) ^ 5 ≤ a := by exact_mod_cast ha
  have hca : c ≤ a := by
    have : c ≤ c ^ 5 := Nat.le_self_pow (by norm_num) c
    have : c ^ 5 ≤ 2 ^ 26 * c ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨hτ0, hτ16, hτΛ, hτa, hΛbig, -, haΛ⟩ := odd_sizes hcr har
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set τ : ℝ := 2 ^ 22 * (c:ℝ) ^ 5 / a with hτ
  set K : ℝ := 2 * (c:ℝ) - 1 with hK
  have hc0 : (0:ℝ) < c := by linarith
  have hc4 : (81:ℝ) ≤ (c:ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hcr 4; norm_num at this; linarith
  have hc3' : (27:ℝ) ≤ (c:ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hcr 3; norm_num at this; linarith
  have hc4' : (c:ℝ) ≤ (c:ℝ) ^ 4 := by
    have e : (c:ℝ) ^ 4 = c * (c:ℝ) ^ 3 := by ring
    rw [e]; nlinarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛbig
  have hK1 : 1 ≤ K := by linarith
  have hK2 : K ≤ 2 * c := by linarith
  have hc27 : 27 * (c:ℝ) ≤ (c:ℝ) ^ 4 := by
    have e : (c:ℝ) ^ 4 = c * (c:ℝ) ^ 3 := by ring
    rw [e]; nlinarith
  have hKc : K ≤ (c:ℝ) ^ 4 := by linarith
  have hc54 : (c:ℝ) ^ 4 ≤ (c:ℝ) ^ 5 := by
    have e : (c:ℝ) ^ 5 = c * (c:ℝ) ^ 4 := by ring
    rw [e]; nlinarith
  have hK3 : 14 * K ≤ 2 ^ 22 * (c:ℝ) ^ 3 := by nlinarith
  have ha0 : (0:ℝ) < a := by rw [haΛ]; positivity
  -- the class-c structure dichotomy with accuracy ε = τ/(65536 K)
  set ε : ℝ := τ / (65536 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * K = τ / 65536 := by rw [hε]; field_simp
  have hεle : ε ≤ ε * K := le_mul_of_one_le_right hε0.le hK1
  have hετ : ε ≤ τ / 400 := by linarith
  have hε2 : ε ≤ 1 / 65536 := by linarith
  have hΛε : Λ * ε = 64 * (c:ℝ) ^ 4 / K := by
    have e : Λ * ε = τ * Λ / (65536 * K) := by rw [hε]; ring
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
    have : 2048 * K * (c:ℝ) ^ 2 ≤ 4096 * (c:ℝ) ^ 3 := by nlinarith
    nlinarith
  have hΛ4 : 2048 * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    have : 2048 * (a:ℝ) ^ 2 ≤ 2048 * K * (a:ℝ) ^ 2 := by nlinarith
    linarith
  have hKm : 2 * K ≤ Λ * min (1 / 2048 : ℝ) (τ / 16) := by
    rcases min_cases (1 / 2048 : ℝ) (τ / 16) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · linarith
    · have : Λ * (τ / 16) = 2 ^ 18 * (c:ℝ) ^ 4 := by
        have : Λ * (τ / 16) = τ * Λ / 16 := by ring
        rw [this, hτΛ]; ring
      rw [this]; linarith
  have hΛτK : K * (a:ℝ) ≤ τ * Λ ^ 2 := by
    rw [hτΛ2]
    have : K ≤ 2 ^ 22 * (c:ℝ) ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_right this ha0.le
  have hΛεK : 4 * K ≤ (Λ * ε) ^ 2 := by
    have h1 : (32 * (c:ℝ) ^ 3) ^ 2 ≤ (Λ * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hΛε4 2
    nlinarith
  have ha12 : (12:ℝ) ≤ a := by linarith
  have hΛ8 : (8:ℝ) ≤ Λ := by linarith
  have hs3 : 14 * K * (a:ℝ) ≤ τ * Λ ^ 2 := by
    rw [hτΛ2]
    have := mul_le_mul_of_nonneg_right hK3 ha0.le
    linarith
  have hμc := col_muC a c c (c * m) col
  have hqc := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hD := AxayCK.asymptotic_lower_c2K_Sε hK1 hτ0 (by linarith) hε0 hετ hε2 (by linarith)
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
  have hgoal_pos : 0 < 8 * (c:ℝ) * Λ ^ 2 := by positivity
  have h12 : 0 ≤ 1 - 12 * τ := by linarith
  have hcard : ((Finset.Ico 1 (h + 1)).card : ℝ) = h := by simp
  have hKh : K = 4 * (h:ℝ) + 1 := by
    rw [hK]; have : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
    rw [this]; ring
  rcases hD with hbig | ⟨hJ, hS⟩
  · -- the class-c cost alone pays
    have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico 1 (h + 1), LPj j := Finset.sum_nonneg hLP0
    have k1 : (1 - 12 * τ) * K / (8 * c * Λ ^ 2) ≤ (1 / (c:ℝ)) * JKv := by
      have : (1 / (c:ℝ)) * (K * (1 - τ) / (8 * Λ ^ 2)) ≤ (1 / (c:ℝ)) * JKv :=
        mul_le_mul_of_nonneg_left hbig (by positivity)
      have e : (1 / (c:ℝ)) * (K * (1 - τ) / (8 * Λ ^ 2)) = K * (1 - τ) / (8 * c * Λ ^ 2) := by
        field_simp
      rw [e] at this
      have : (1 - 12 * τ) * K / (8 * c * Λ ^ 2) ≤ K * (1 - τ) / (8 * c * Λ ^ 2) := by
        apply div_le_div_of_nonneg_right _ hgoal_pos.le; nlinarith
      linarith
    show (1 - 12 * τ) * K / (8 * c * Λ ^ 2) ≤ (1 / (c:ℝ)) * JKv + ∑ j ∈ Finset.Ico 1 (h + 1), LPj j
    linarith
  · -- structured: every pair pays
    rw [avg_self_fun, avg_self_fun] at hS
    have hpair : ∀ j ∈ Finset.Ico 1 (h + 1), (1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2) ≤ LPj j := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
      have key : (1 - 6 * τ) ^ 2 / 2 ≤ Λ ^ 2 * ((c:ℝ) * LPj j) := by
        rcases hS with ⟨B, hB1, -, hB2, hBS⟩ | ⟨B, hB1, -, hB2, hBS⟩
        · exact pair_struct_red (ν := ccG a c m col) h1 h3 hν h2 h4 hμc hqc hK1 (by linarith)
            hτ0 (by linarith) hε0.le hετ (by rw [hεK]; linarith) ha12 hΛ8
            (by rw [hτΛ]; linarith) (by rw [hτa]; linarith) hs3 (by linarith) hB1 hB2 hBS
        · exact pair_struct_blue (ν := ccG a c m col) h1 h3 hν h2 h4 hμc hqc hK1 (by linarith)
            hτ0 (by linarith) hε0.le hετ (by rw [hεK]; linarith) ha12 hΛ8
            (by rw [hτΛ]; linarith) (by rw [hτa]; linarith) hs3 (by linarith) hB1 hB2 hBS
      rw [div_le_iff₀ (by positivity)]
      have e : LPj j * (2 * c * Λ ^ 2) = 2 * (Λ ^ 2 * ((c:ℝ) * LPj j)) := by ring
      rw [e]; linarith
    have hsum : (h:ℝ) * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)) ≤ ∑ j ∈ Finset.Ico 1 (h + 1), LPj j := by
      have := Finset.card_nsmul_le_sum (Finset.Ico 1 (h + 1)) LPj _ hpair
      rw [nsmul_eq_mul, hcard] at this; exact this
    have k1 : (1 - τ) / (8 * c * Λ ^ 2) ≤ (1 / (c:ℝ)) * JKv := by
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 1 / c)
      have e : (1 / (c:ℝ)) * ((1 - τ) / (8 * Λ ^ 2)) = (1 - τ) / (8 * c * Λ ^ 2) := by
        field_simp
      linarith
    have hfin : (1 - 12 * τ) * K / (8 * c * Λ ^ 2)
        ≤ (1 - τ) / (8 * c * Λ ^ 2) + (h:ℝ) * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2)) := by
      rw [hKh]
      have e : (1 - τ) / (8 * c * Λ ^ 2) + (h:ℝ) * ((1 - 6 * τ) ^ 2 / (2 * c * Λ ^ 2))
          = ((1 - τ) + 4 * (h:ℝ) * (1 - 6 * τ) ^ 2) / (8 * c * Λ ^ 2) := by
        field_simp; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hgoal_pos.le
      have hh : (0:ℝ) ≤ h := by positivity
      have : (1 - 12 * τ) ≤ (1 - 6 * τ) ^ 2 := by nlinarith
      nlinarith
    show (1 - 12 * τ) * K / (8 * c * Λ ^ 2) ≤ (1 / (c:ℝ)) * JKv + ∑ j ∈ Finset.Ico 1 (h + 1), LPj j
    linarith

end AxayCO
