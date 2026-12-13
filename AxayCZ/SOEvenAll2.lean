/-
  AxayCZ.SOEvenAll2 — the even second-order chain for every even `c ≥ 2` (`c = 2` included):
  `even_near_core'`, `even_near_lower'`, `even_J_lower'`, `even_block2'`,
  `disc_second_order_even'`, `MminC_second_order_even'` are the `SOEvenStruct`, `SOEvenLower`,
  `SOEvenFinal` statements with `h ≥ 1`, built on `SOEvenH1b`.
-/
import AxayCZ.SOEvenFinal
import AxayCZ.SOEvenH1b

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 8000000 in
theorem even_near_core' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hhh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {B X₁ X₂ b γ₀ : ℝ}
    (hX₁ : X₁ ≤ 1 / (128 * h)) (hX₂48 : X₂ ≤ 1 / 48) (hX₂ : (h:ℝ) * X₂ ≤ 1 / 12)
    (hRF : RedFirst (AxayC2.avg (qC a c c (c * m) col) (qC a c h (c * m) col))
      ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hbal0 : Q (AxayC2.avg (rd a (muC a c c (c * m) col) (qC a c c (c * m) col))
      (rd a (muC a c h (c * m) col) (qC a c h (c * m) col))) (2 * γ₀) = γ₀)
    (hγ01 : 2 / 5 ≤ γ₀) (hγ02 : γ₀ ≤ 3 / 5) (hb53 : b ≤ 53 / 100) (hb48 : 48 / 100 ≤ b)
    (hCQ : ∀ j ∈ Finset.Ico 1 h,
      CoarseQ ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) :
    evenLow a c ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  -- arithmetic
  have hh : 1 ≤ h := by omega
  have hc1N : 1 ≤ c := by omega
  have hchr : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh2r : (1:ℝ) ≤ h := by exact_mod_cast hhh
  have hcr : (2:ℝ) ≤ c := by linarith
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  have hc0 : (0:ℝ) < c := by linarith
  have hc2 : (4:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have hc5 : (32:ℝ) ≤ (c:ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hcr 5
    norm_num at this; linarith
  have hc7 : (c:ℝ) ^ 7 = (c:ℝ) ^ 2 * (c:ℝ) ^ 5 := by ring
  have hc2a : 2 ^ 34 * (c:ℝ) ^ 2 ≤ a := by nlinarith
  have ha0 : (0:ℝ) < a := by nlinarith
  have hca : c ≤ a := by
    have : (c:ℝ) ≤ a := by nlinarith
    exact_mod_cast this
  have ha2 : 2 ≤ a := by omega
  have ha1 : (1:ℝ) ≤ a := by nlinarith
  have ha1000 : (1000:ℝ) ≤ a := by nlinarith
  have ha200 : 200 * (c:ℝ) ≤ a := by nlinarith
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hΛ200 : 200 ≤ Λ := by rw [hΛ, le_div_iff₀ hc0]; linarith
  have hΛa : Λ ≤ a := by rw [hΛ, div_le_iff₀ hc0]; nlinarith
  set e : ℝ := 2 * c / Λ with he_def
  have he0 : 0 ≤ e := by positivity
  have he : e ≤ 1 / 100000 := by
    have e1 : e = 2 * (c:ℝ) ^ 2 / a := by rw [he_def, hΛ]; field_simp
    rw [e1, div_le_iff₀ ha0]; nlinarith
  have hia : 1 / (a:ℝ) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
  have hia0 : 0 ≤ 1 / (a:ℝ) := by positivity
  -- columns
  have hμc : Col (muC a c c (c * m) col) := col_muC a c _ _ col
  have hqc : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hμh : Col (muC a c h (c * m) col) := col_muC a c _ _ col
  have hqh : Col (qC a c h (c * m) col) := col_qC hco hh (by omega) hca ha2 _ col
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 _ col
  set μb := AxayC2.avg (muC a c c (c * m) col) (muC a c h (c * m) col) with hμb
  set qb := AxayC2.avg (qC a c c (c * m) col) (qC a c h (c * m) col) with hqb
  have hμbC : Col μb := Col.avg hμc hμh
  have hqbC : Col qb := Col.avg hqc hqh
  set rb := rd (a:ℝ) μb qb with hrb
  have hrbC : Col rb := Col.rd ha1 hμbC hqbC
  have hrb' : rb = AxayC2.avg (rC a c c (c * m) col) (rC a c h (c * m) col) := by
    rw [hrb, hμb, hqb, AxayC2.rd_avg]; rfl
  have hQb : ∀ ω, Q rb ω = (Q (rC a c c (c * m) col) ω + Q (rC a c h (c * m) col) ω) / 2 :=
    fun ω => by rw [hrb']; exact Q_avg hrc hrh ω
  have hPb : ∀ ω, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω = 2 * Pf rb ω := by
    intro ω; unfold Pf; rw [hQb ω]; ring
  have hbal0' : Q rb (2 * γ₀) = γ₀ := by
    rw [hrb, hμb, hqb, ← avg_rd]; exact hbal0
  -- the last balance point below 5/4
  have hRF' := hRF
  obtain ⟨hb0, hbY, hAB⟩ := hRF'
  have hY : (5 / 4 : ℝ) ≤ Λ / 2 := by linarith
  have hP54 : Pf rb (5 / 4) < 0 := by
    have := pf_up_rf hμbC hqbC ha1 hRF (by linarith : b ≤ 5 / 4) hY
    have : 2 * (5 / 4 : ℝ) / a ≤ 1 / 1000 := by
      rw [div_le_iff₀ ha0]; nlinarith
    linarith
  have hP0 : Pf rb (2 * γ₀) = 0 := by unfold Pf; rw [hbal0']; ring
  have hγ0u : 2 * γ₀ ≤ 5 / 4 := by linarith
  obtain ⟨z, hz0, hz1, hPz, hneg0⟩ := last_zero (continuous_Pf hrbC) hγ0u hP0 hP54
  set γ : ℝ := z / 2 with hγdef
  have hz : z = 2 * γ := by rw [hγdef]; ring
  rw [hz] at hz0 hz1 hPz hneg0
  have hbal : Q rb (2 * γ) = γ := by unfold Pf at hPz; linarith
  have hb2γ : b ≤ 2 * γ := by linarith
  -- where γ sits
  have hγlo : (1 - 1 / (a:ℝ)) * (b - e) ≤ γ := by
    have h1 := (Qrd_bounds hμbC hqbC ha1 (show (0:ℝ) ≤ 2 * γ by linarith)).1
    have h2 := Q_mono hqbC hb2γ
    have h3 : b - e ≤ Q qb b := by
      have := Q_mono hqbC hbY; linarith
    have hk : 0 ≤ 1 - 1 / (a:ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left (h3.trans h2) hk
    linarith
  have hγhi : γ ≤ b + e + 4 / (a:ℝ) := by
    have := pf_up_rf hμbC hqbC ha1 hRF hb2γ (by linarith)
    rw [hPz] at this
    have : 2 * (2 * γ) / (a:ℝ) ≤ 4 / a := by
      rw [div_le_div_iff₀ ha0 ha0]; nlinarith
    have : (0:ℝ) ≤ 4 / a := by positivity
    linarith
  have h613 : 6 / 13 ≤ γ := by
    have k1 : 1 - 1 / 100000 ≤ 1 - 1 / (a:ℝ) := by linarith
    have k2 : 48 / 100 - 1 / 100000 ≤ b - e := by linarith
    have := mul_le_mul k1 k2 (by norm_num) (by linarith)
    linarith
  have h4a : 4 / (a:ℝ) = 4 * (1 / a) := by ring
  have h3a : 3 / (a:ℝ) = 3 * (1 / a) := by ring
  have hγ54 : γ ≤ 54 / 100 := by linarith
  have hγ25 : 2 / 5 ≤ γ := by linarith
  have hδ : 1 / 2 - γ ≤ γ / 12 := by linarith
  set κ : ℝ := e + 4 / (a:ℝ) with hκ_def
  have hκ0 : 0 ≤ κ := by positivity
  have hκ : κ ≤ 1 / 1000 := by
    have : 4 / (a:ℝ) = 4 * (1 / a) := by ring
    linarith
  have hγb : γ - b ≤ κ := by linarith
  -- self structure
  obtain ⟨hY', hβs, hg, hG⟩ := Asym.self_struct (a := (a:ℝ)) hμbC hqbC hΛ200 hΛa hRF
    (by linarith) hbal hγ25 (by linarith)
  -- orientation
  let σ : ℕ → Bool := fun j => decide (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ Q (rC a c (c - j) (c * m) col) 1 ≤ X₂)
  have horient : ∀ j ∈ Finset.Ico 1 h,
      3 / 4 - Q (rC a c (plC c σ j) (c * m) col) (3 / 4) ≤ X₁
        ∧ Q (rC a c (mnC c σ j) (c * m) col) 1 ≤ X₂ := by
    intro j hj
    unfold plC mnC
    by_cases hs : 3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
        ∧ Q (rC a c (c - j) (c * m) col) 1 ≤ X₂
    · have : σ j = true := by simp only [σ]; exact decide_eq_true hs
      rw [if_pos this, if_pos this]; exact hs
    · have : σ j = false := by simp only [σ]; exact decide_eq_false hs
      have hn : ¬ σ j = true := by simp [this]
      rw [if_neg hn, if_neg hn]
      rcases hCQ j hj with ⟨-, p2, p3⟩ | ⟨-, p2, p3⟩
      · exact (hs ⟨p2, p3⟩).elim
      · exact ⟨p2, p3⟩
  set S := Finset.Ico 1 h with hS
  have hcard : (S.card : ℝ) = h - 1 := by
    rw [hS, Nat.card_Ico]; push_cast [Nat.cast_sub (by omega : 1 ≤ h)]; ring
  have hcolp : ∀ j ∈ S, Col (μpC a c m col σ j) ∧ Col (qpC a c m col σ j) := by
    intro j hj
    obtain ⟨p1, p2⟩ := plC_memE hch σ hj
    exact ⟨col_muC a c _ _ col, col_qC hco p1 p2 hca ha2 _ col⟩
  have hεj : ∀ j ∈ S, 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) ≤ X₁ := by
    intro j hj
    obtain ⟨h1, h2⟩ := hcolp j hj
    rw [← Q_one_sub_rd h1 h2, Asym.Q_compl _ (Col.rd ha1 h1 h2)]
    exact (horient j hj).1
  have hhX₁ : ((h:ℝ) - 1) * X₁ ≤ 1 / 128 := by
    rcases le_total X₁ 0 with h0 | h0
    · nlinarith
    · have : (h:ℝ) * X₁ ≤ (h:ℝ) * (1 / (128 * h)) := mul_le_mul_of_nonneg_left hX₁ (by linarith)
      have e : (h:ℝ) * (1 / (128 * h)) = 1 / 128 := by field_simp
      nlinarith
  have hεS : ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 128 := by
    have := Finset.sum_le_sum hεj
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    linarith
  have hε : 2 * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64 := by
    linarith
  have hQf : ∀ j ∈ S, Q (fmC a c m col σ j) 1 ≤ 1 / 48 := fun j hj =>
    ((horient j hj).2).trans hX₂48
  have hhX₂ : ((h:ℝ) - 1) * X₂ ≤ 1 / 12 := by
    rcases le_total X₂ 0 with h0 | h0
    · nlinarith
    · nlinarith
  have hPsum : ∑ j ∈ S, Q (fmC a c m col σ j) 1 ≤ 1 / 12 := by
    have := Finset.sum_le_sum (fun j hj => (horient j hj).2)
    have e : ∑ j ∈ S, Q (fmC a c m col σ j) 1 = ∑ j ∈ S, Q (rC a c (mnC c σ j) (c * m) col) 1 := rfl
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    linarith
  have hX2' := AxayCO.hX_mid_near_even S (fmC a c m col σ) hμc hqc hμh hqh ha1000
    (by linarith : (4:ℝ) ≤ Λ) hRF (by rw [avg_rd, ← hμb, ← hqb, ← hrb]; exact hbal)
    (by linarith) hb2γ hγb hb53 hκ (by linarith) hPsum
  have hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ S, Q (fmC a c m col σ j) 1
      ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) := by
    intro ω hω
    have := hX2' ω ⟨by linarith [hω.1], hω.2⟩
    rw [avg_rd, ← hμb, ← hqb, ← hrb] at this
    rw [hPb ω]; linarith
  -- the low range
  have hYlo : ∀ ω, 0 ≤ ω → YloC S a (μpC a c m col σ) (qpC a c m col σ) ω ≤ 1 / 64 := by
    intro ω hω
    unfold YloC
    have : ∑ j ∈ S, Q (klF (rd a (μpC a c m col σ j) (qpC a c m col σ j))) ω
        ≤ ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
          + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, h2⟩ := hcolp j hj
      rw [Q_klF_eq ha1 h1 h2 hω]
      have m1 := Q_mono h1.compl (min_le_right ω (3 / 4 : ℝ))
      have m2 := Q_mono h2.compl (min_le_right ω (3 / 4 : ℝ))
      have k1 : 0 ≤ 1 - 1 / (a:ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left m1 hia0
      have := mul_le_mul_of_nonneg_left m2 k1
      linarith
    linarith
  have hYhi : ∀ mm ω, 0 ≤ ω → ω ≤ 3 / 4 → YhiC S a (μpC a c m col σ) mm ω = 0 := by
    intro mm ω h0 h1
    unfold YhiC
    rw [Finset.sum_eq_zero (fun j _ => Q_khF_low h0 h1)]; ring
  have hPf : ∀ ω ∈ Icc (1 / 16 : ℝ) γ, 1 / 64 ≤ Pf rb ω := by
    intro ω hω
    have := pf_low (a := (a:ℝ)) hμbC hqbC ha1 hRF hγb hκ0 (by linarith [hω.1]) hω.2
    have h2a : ω / (a:ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ ha0]; nlinarith [hω.2]
    linarith [hω.1]
  have hlow : ∀ mm, ∀ ω ∈ Icc (1 / 16 : ℝ) γ,
      YloC S a (μpC a c m col σ) (qpC a c m col σ) ω + YhiC S a (μpC a c m col σ) mm ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2 := by
    intro mm ω hω
    have h0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    rw [hYhi mm ω h0 (by linarith [hω.2]), hPb ω]
    linarith [hYlo ω h0, hPf ω hω]
  have hbal' : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ := hbal
  have hlowE : 0 ≤ (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) := by positivity
  unfold evenLow
  rcases lt_or_ge γ (1 / 2) with hlt | hge
  · -- γ < ½: mm = 2γ
    have hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - (2 * e + 1 / (a:ℝ)))
        ≤ -(Pf (rC a c c (c * m) col) (2 * γ + t) + Pf (rC a c h (c * m) col) (2 * γ + t)) := by
      intro t ht
      have := pf_inc_rf hμbC hqbC ha1 hRF hb2γ (by linarith [ht.1] : 2 * γ ≤ 2 * γ + t)
        (by linarith [ht.2])
      have hP0' : Pf rb (2 * γ) = 0 := hPz
      have : 2 * (2 * γ + t - 2 * γ) / (a:ℝ) ≤ 1 / (a:ℝ) := by
        rw [div_le_div_iff₀ ha0 ha0]; nlinarith [ht.2]
      rw [hPb]; linarith
    have hnegE : ∀ ω ∈ Icc (2 * γ) 1,
        Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0 := by
      intro ω hω
      rw [hPb]
      rcases lt_or_eq_of_le hω.1 with h | h
      · have := hneg0 ω h (by linarith [hω.2]); linarith
      · rw [← h, hPz]; norm_num
    exact even_final_lt_all' hco hch hca ha2 hm hhh ha200 (by linarith) col σ hγ25 hlt hδ hbal' hY' hβs hg hG
      (by norm_num : (0:ℝ) ≤ 1 / 16) (by norm_num) (by linarith) (hlow (2 * γ)) hε hQf hX2
      (by positivity) (by linarith) hXr hnegE
  · -- γ ≥ ½: mm = 1
    have hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - (2 * e + 3 / (a:ℝ) + 6 / 100))
        ≤ -(Pf (rC a c c (c * m) col) (1 + t) + Pf (rC a c h (c * m) col) (1 + t)) := by
      intro t ht
      have := pf_up_rf hμbC hqbC ha1 hRF (by linarith [ht.1] : b ≤ 1 + t) (by linarith [ht.2])
      have : 2 * (1 + t) / (a:ℝ) ≤ 3 / (a:ℝ) := by
        rw [div_le_div_iff₀ ha0 ha0]; nlinarith [ht.2]
      rw [hPb]; linarith
    have := even_final_ge' hco hch hca ha2 hm hhh ha200 (by linarith) col σ hge (by linarith) hbal' hY' hβs hg
      (by norm_num : (0:ℝ) ≤ 1 / 16) (by norm_num) (by linarith) (hlow 1) hε hQf hX2
      (by positivity) (by linarith) hXr
    linarith


set_option maxHeartbeats 4000000 in
theorem even_near_lower' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hhh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    evenLow a c ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨B, X₁, X₂, hX₁, hX₂48, hX₂, hbr⟩ :=
    even_near_full hco hch (by omega) ha34 hm col hζ0 hζ hζh hN
  rcases hbr with ⟨b, γ, hRF, hbal, hγ1, hγ2, -, -, hb53, hb48, hCQ⟩
      | ⟨b, γ, hRF, hbal, hγ1, hγ2, -, -, hb53, hb48, hCQ⟩
  · exact even_near_core' hco hch hhh ha34 hm col hX₁ hX₂48 hX₂ hRF hbal hγ1 hγ2 hb53 hb48 hCQ
  · set col' : ℕ → Bool := fun n => !col n with hcol'
    have eqc : qC a c c (c * m) col' = fun y => 1 - qC a c c (c * m) col y :=
      funext (qC_not ha2 c c (c * m) col)
    have eqh : qC a c h (c * m) col' = fun y => 1 - qC a c h (c * m) col y :=
      funext (qC_not ha2 c h (c * m) col)
    have emc : muC a c c (c * m) col' = fun y => 1 - muC a c c (c * m) col y :=
      funext (muC_not a c c (c * m) col)
    have emh : muC a c h (c * m) col' = fun y => 1 - muC a c h (c * m) col y :=
      funext (muC_not a c h (c * m) col)
    have hRF' : RedFirst (AxayC2.avg (qC a c c (c * m) col') (qC a c h (c * m) col'))
        ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)) := by
      rw [eqc, eqh]; exact hRF
    have hbal' : Q (AxayC2.avg (rd a (muC a c c (c * m) col') (qC a c c (c * m) col'))
        (rd a (muC a c h (c * m) col') (qC a c h (c * m) col'))) (2 * γ) = γ := by
      rw [eqc, eqh, emc, emh]; exact hbal
    have hCQ' : ∀ j ∈ Finset.Ico 1 h,
        CoarseQ ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col') (rC a c (c - j) (c * m) col') := by
      intro j hj
      rw [hcol', rC_not ha2, rC_not ha2]
      exact hCQ j hj
    have hd := even_near_core' hco hch hhh ha34 hm col' hX₁ hX₂48 hX₂ hRF' hbal' hγ1 hγ2
      hb53 hb48 hCQ'
    have hJ : JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
        = JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
      rw [hcol', JOC_not hco (by omega) hca ha2 col]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      exact JPC_not hco hj.1 hj.2 hca ha2 col
    rw [hJ] at hd
    exact hd


set_option maxHeartbeats 4000000 in
theorem even_J_lower' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hhh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    evenLow a c ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hchr : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh2r : (1:ℝ) ≤ h := by exact_mod_cast hhh
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  set ζ : ℝ := 1 / (100 * h * ((c:ℝ) - 1)) with hζd
  have hK : (0:ℝ) < (c:ℝ) - 1 := by linarith
  have hζ0 : 0 ≤ ζ := by positivity
  have hζe : ζ * ((c:ℝ) - 1) = 1 / (100 * h) := by rw [hζd]; field_simp
  have hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100 := by
    rw [hζe, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30 := by
    rw [hζe]
    have : (h:ℝ) * (1 / (100 * h)) = 1 / 100 := by field_simp
    rw [this]; norm_num
  by_cases hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)
  · exact even_near_lower' hco hch hhh ha34 hm col hζ0 hζ hζh hN
  · push Not at hN
    have hT := tot_ge_ledgerE2 hco hch hhh hca ha2 hm col
    have e1 : (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)
        = (1 + ζ) * (((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2)) := by field_simp; ring
    have e2 : ((c:ℝ) - 1) * c / (2 * a * (a + c)) ≤ ((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
    have e3 : ((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2)
        ≤ (1 + ζ) * (((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2)) := by
      have : 0 ≤ ((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2) := by positivity
      nlinarith
    have e4 : evenLow a c ≤ ((c:ℝ) - 1) * c / (2 * a * (a + c)) := by
      unfold evenLow
      have : 0 ≤ (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) := by positivity
      have : 0 ≤ 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4 := by positivity
      linarith
    linarith


set_option maxHeartbeats 4000000 in
theorem even_block2' (hco : Nat.Coprime a c) (hch : c = 2 * h) (hhh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (8 + 7 * (c:ℝ)) * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hc1 : 1 ≤ c := by omega
  have hJ := even_J_lower' hco hch hhh ha34 hm col
  have hD := disc_all_C hc1 hca ha2 hm col
  have hc4 : (2:ℝ) ≤ c := by
    have : 2 ≤ c := by omega
    exact_mod_cast this
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hM2 : ((c * m : ℕ) : ℝ) ^ 2 = (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hD
  have hpos : (0:ℝ) ≤ (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by positivity
  have k := mul_le_mul_of_nonneg_left hJ hpos
  have hK : (0:ℝ) < (c:ℝ) - 1 := by linarith
  have e : (c:ℝ) ^ 2 * (m:ℝ) ^ 2 * evenLow a c
      = ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2 / (8 * (a:ℝ) ^ 6) := by
    unfold evenLow
    have hd : (0:ℝ) < a + c := by linarith
    field_simp; ring
  rw [e] at k
  linarith


set_option maxHeartbeats 4000000 in
theorem disc_second_order_even' {a c : ℕ} (hco : Nat.Coprime a c) (hev : Even c) (hc4 : 2 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.monoC a c n col : ℝ) := by
  obtain ⟨h, hch⟩ := hev
  have hch' : c = 2 * h := by omega
  have hhh : 1 ≤ h := by omega
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc4
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have ha0 : (0:ℝ) < a := by linarith
  have hK : (0:ℝ) < (c:ℝ) - 1 := by linarith
  set η : ℝ := 1 - ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
    with hηd
  have hc7 : (c:ℝ) ^ 4 ≤ (c:ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have ha2c : 2 * (c:ℝ) ≤ a := by
    have : (c:ℝ) ≤ (c:ℝ) ^ 7 := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ c by linarith) (show 1 ≤ 7 by norm_num)
      simpa using this
    nlinarith
  have hθ1 : (a:ℝ) / (a + c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hθ0 : 2 / 3 ≤ (a:ℝ) / (a + c) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hη' : ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hc3' : (c:ℝ) ^ 3 ≤ (c:ℝ) ^ 4 := by nlinarith [pow_pos (show (0:ℝ) < c by linarith) 3]
    have ha4 : (c:ℝ) ^ 4 ≤ a := by nlinarith
    have : 291 * (c:ℝ) ^ 4 ≤ (a:ℝ) ^ 2 * ((c:ℝ) - 1) / 3 := by
      have : (a:ℝ) * 1 ≤ (a:ℝ) * a := by nlinarith
      nlinarith
    linarith
  have hη'0 : 0 ≤ ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)) := by positivity
  have hη0 : 0 ≤ 1 - η := by rw [hηd]; linarith
  have hη1 : 1 - η ≤ 1 := by rw [hηd]; linarith
  have hW0 : (0:ℝ) ≤ (4 * c - 4) * (c:ℝ) ^ 3 := by
    have : (0:ℝ) ≤ 4 * c - 4 := by linarith
    positivity
  have hW : (4 * c - 4) * (c:ℝ) ^ 3 ≤ 2 * (a:ℝ) ^ 4 := by
    have h1 : (c:ℝ) ^ 3 ≤ (a:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hcar 3
    have h2 : (4 * c - 4) * (c:ℝ) ^ 3 ≤ 2 * a * (a:ℝ) ^ 3 := by
      apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have e : 2 * (a:ℝ) * (a:ℝ) ^ 3 = 2 * (a:ℝ) ^ 4 := by ring
    linarith
  have hE : (0:ℝ) ≤ 8 + 7 * c := by positivity
  have e9 : (9:ℝ) + 7 * c = (8 + 7 * c) + 1 := by ring
  rw [e9]
  have hrw : ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
      = 1 - η := by rw [hηd]; ring
  rw [hrw]
  set m := n / (a ^ 2) with hmdef
  have hdm : a ^ 2 * m + n % (a ^ 2) = n := by rw [hmdef]; exact Nat.div_add_mod n (a ^ 2)
  have ha1n : 0 < a := by omega
  have hle : a ^ 2 * m ≤ n := Nat.le.intro hdm
  have hmod := Nat.mod_lt n (show 0 < a ^ 2 from Nat.pow_pos ha1n)
  have hle2 : n ≤ a ^ 2 * m + a ^ 2 := by omega
  have hxn : (a:ℝ) ^ 2 * m ≤ n := by exact_mod_cast hle
  have hxn2 : (n:ℝ) - (a:ℝ) ^ 2 ≤ (a:ℝ) ^ 2 * m := by
    have : (n:ℝ) ≤ ((a ^ 2 * m + a ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle2
    push_cast at this; linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hx : (a:ℝ) ^ 2 * m = 0 := by rw [hm]; simp
    rw [hx] at hxn hxn2
    refine extend_n hη0 hη1 hW0 hW ha0 le_rfl hxn hxn2 hE (Mx := 0) ?_
      (by exact_mod_cast Nat.zero_le _)
    simp
  · have hb := even_block2' hco hch' hhh ha34 hm col
    rw [hrw] at hb
    refine extend_n hη0 hη1 hW0 hW ha0 (by positivity) hxn hxn2 hE hb ?_
    exact_mod_cast monoC_mono a c hle col


theorem MminC_second_order_even' {a c : ℕ} (hco : Nat.Coprime a c) (hev : Even c) (hc4 : 2 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) :
    ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.MminC a c n : ℝ) := by
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = AxayCZ.MminC a c n :=
    Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = k}) ⟨_, fun _ => true, rfl⟩
  rw [← hcol]
  exact disc_second_order_even' hco hev hc4 ha34 n col


end AxayCO
