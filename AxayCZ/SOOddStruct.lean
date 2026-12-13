/-
  AxayCZ.SOOddStruct — odd c: the near-optimal structure (`odd_near_full`) supplies every
  structure hypothesis of the two total bounds `odd_total_lt_final2` (γ < ½) and `odd_total_ge`
  (γ ≥ ½). The result `odd_near_lower`: for `a ≥ 2³⁴c⁷` and a near-optimal colouring there is a
  balance point `γ ∈ [6/13, 54/100]` with `oddLT γ ≤ JOC + ΣJPC` (γ < ½) or `oddGE γ ≤ JOC + ΣJPC`
  (γ ≥ ½). The colour-swapped branch is reduced to the red-first one by `col ↦ !col`.
-/
import AxayCZ.SOOddLtFinal2
import AxayCZ.SOSelfSide
import AxayCZ.AllCOddNear6
import AxayCZ.SOSwapC
import AxayCZ.SOEps2
import AxayCZ.SOStruct

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

/-- the γ < ½ lower bound -/
def oddLT (a c h : ℕ) (γ : ℝ) : ℝ :=
  γ ^ 2 / ((a:ℝ) * (2 * ((a:ℝ) / c) + 1))
    + ((c:ℝ) - 1) / 2 * ((c:ℝ) * (2 * γ) ^ 2 / ((a:ℝ) * (2 * a + c)))
    - (h:ℝ) * ((c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * (2 * γ) / (2 * a + c)
        + 64 * h * ((c:ℝ) * (2 * γ) / (2 * a + c)) / c) ^ 2 / 2))
    + (1 / 2 - γ) ^ 2 / (2 * (c:ℝ) ^ 2)

/-- the γ ≥ ½ lower bound -/
def oddGE (a c h : ℕ) (γ : ℝ) : ℝ :=
  γ ^ 2 / ((a:ℝ) * (2 * ((a:ℝ) / c) + 1))
    + ((c:ℝ) - 1) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (2 * a + c)))
    - (h:ℝ) * ((c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * 1 / (2 * a + c)
        + 64 * h * ((c:ℝ) * 1 / (2 * a + c)) / c) ^ 2 / 2))

lemma sub_Q_mono {q : ℝ → ℝ} (hq : Col q) {u v : ℝ} (huv : u ≤ v) : u - Q q u ≤ v - Q q v := by
  have e := Q_sub hq u v
  have h1 := intervalIntegral.integral_mono_on huv (ii_col hq u v)
    (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => hq.le_one x)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  linarith

/-- red first up to `b`, balance near `b`: the self density is almost all red on `[0, γ]` -/
lemma pf_low {a : ℝ} {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {Y b e γ κ ω : ℝ}
    (hRF : RedFirst q Y b e) (hγb : γ - b ≤ κ) (hκ0 : 0 ≤ κ) (hω0 : 0 ≤ ω) (hωγ : ω ≤ γ) :
    ω - 2 * (ω / a + (e + κ)) ≤ Pf (rd a μ q) ω := by
  obtain ⟨hb0, hbY, hRe⟩ := hRF
  have hYb : 0 ≤ Q q Y - Q q b := by linarith [Q_mono hq hbY]
  have hη : ω - Q q ω ≤ e + κ := by
    rcases le_total ω b with h | h
    · have := sub_Q_mono hq h
      linarith
    · have := Q_mono hq h
      linarith
  have hbs0 := blue_split (a := a) hμ hq ω
  have hc1 := Asym.Q_compl μ hμ ω
  have hc2 := Asym.Q_compl q hq ω
  have hbs : ω - Q (rd a μ q) ω
      = (1 / a) * (ω - ∫ s in (0:ℝ)..ω, μ s) + (1 - 1 / a) * (ω - Q q ω) := by
    have h1 : (∫ s in (0:ℝ)..ω, (1 - μ s)) = ω - ∫ s in (0:ℝ)..ω, μ s := by
      unfold Q at hc1; simpa using hc1
    have h2 : (∫ s in (0:ℝ)..ω, (1 - q s)) = ω - Q q ω := by
      unfold Q at hc2 ⊢; simpa using hc2
    rw [hbs0, h1, h2]
  have hm1 : ∫ s in (0:ℝ)..ω, μ s ≥ 0 := intervalIntegral.integral_nonneg hω0 (fun s _ => hμ.nonneg s)
  have hqω : Q q ω ≤ ω := Q_le hq hω0
  have ha0 : 0 < a := by linarith
  have hk0 : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
    linarith
  have hk1 : 1 - 1 / a ≤ 1 := by linarith [show 0 ≤ 1 / a by positivity]
  have hX0 : 0 ≤ ω - Q q ω := by linarith
  have e1 : (1 - 1 / a) * (ω - Q q ω) ≤ e + κ := by nlinarith
  have e2 : (1 / a) * (ω - ∫ s in (0:ℝ)..ω, μ s) ≤ ω / a := by
    have : (1 / a) * (ω - ∫ s in (0:ℝ)..ω, μ s) ≤ (1 / a) * ω :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : (1 / a) * ω = ω / a := by ring
    linarith
  unfold Pf
  linarith

variable {a c h m : ℕ}

set_option maxHeartbeats 8000000 in
/-- **odd c, red-first branch.** -/
theorem odd_near_core (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {B X₁ X₂ b γ : ℝ}
    (hX₁ : X₁ ≤ 1 / (128 * h)) (hX₂ : (h:ℝ) * X₂ ≤ 1 / 48)
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hbal : Q (rd a (muC a c c (c * m) col) (qC a c c (c * m) col)) (2 * γ) = γ)
    (hγ1 : 2 / 5 ≤ γ) (hγ2 : γ ≤ 3 / 5)
    (hk1 : γ - b ≤ 9 * (c:ℝ) ^ 2 / a) (hk2 : b - γ ≤ 9 * (c:ℝ) ^ 2 / a)
    (hb1 : 48 / 100 ≤ b) (hb2 : b ≤ 53 / 100)
    (hCQ : ∀ j ∈ Finset.Ico 1 (h + 1),
      CoarseQ ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) :
    6 / 13 ≤ γ ∧ γ ≤ 54 / 100
      ∧ ((γ < 1 / 2 ∧ oddLT a c h γ ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)
        ∨ (1 / 2 ≤ γ ∧ oddGE a c h γ ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)) := by
  -- arithmetic
  have hh : 1 ≤ h := by omega
  have hc1N : 1 ≤ c := by omega
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have hchr : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  have hc0 : (0:ℝ) < c := by linarith
  have hc2 : (9:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have hc5 : (243:ℝ) ≤ (c:ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hcr 5
    norm_num at this; linarith
  have hc7 : (c:ℝ) ^ 7 = (c:ℝ) ^ 2 * (c:ℝ) ^ 5 := by ring
  have hc2a : 2 ^ 30 * (c:ℝ) ^ 2 ≤ a := by nlinarith
  have ha0 : (0:ℝ) < a := by nlinarith
  have hca : c ≤ a := by
    have : (c:ℝ) ≤ a := by nlinarith
    exact_mod_cast this
  have ha2 : 2 ≤ a := by omega
  have ha1 : (1:ℝ) ≤ a := by nlinarith
  have ha1000 : (1000:ℝ) ≤ a := by nlinarith
  have ha200 : 200 * (c:ℝ) ≤ a := by nlinarith
  have ha8 : 8 * (c:ℝ) * (c + 2) ≤ a := by nlinarith
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hΛ200 : 200 ≤ Λ := by rw [hΛ, le_div_iff₀ hc0]; linarith
  have hΛa : Λ ≤ a := by rw [hΛ, div_le_iff₀ hc0]; nlinarith
  have hκ : 9 * (c:ℝ) ^ 2 / a ≤ 1 / 1000 := by rw [div_le_iff₀ ha0]; nlinarith
  have he : 2 * (2 * (c:ℝ)) / Λ ≤ 1 / 1000 := by
    have e1 : 2 * (2 * (c:ℝ)) / Λ = 4 * (c:ℝ) ^ 2 / a := by rw [hΛ]; field_simp; ring
    rw [e1, div_le_iff₀ ha0]; nlinarith
  have hγ613 : 6 / 13 ≤ γ := by linarith
  have hγ54 : γ ≤ 54 / 100 := by linarith
  refine ⟨hγ613, hγ54, ?_⟩
  -- columns
  have hμc : Col (muC a c c (c * m) col) := col_muC a c _ _ col
  have hqc : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  -- self structure
  obtain ⟨hY, hβs, hg, hG⟩ := Asym.self_struct (a := (a:ℝ)) hμc hqc hΛ200 hΛa hRF
    (by linarith) hbal hγ1 (by linarith)
  -- orientation
  let σ : ℕ → Bool := fun j => decide (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ Q (rC a c (c - j) (c * m) col) 1 ≤ X₂)
  have horient : ∀ j ∈ Finset.Ico 1 (h + 1),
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
  set S := Finset.Ico 1 (h + 1) with hS
  have hcard : (S.card : ℝ) = h := by rw [hS]; simp
  have hcolp : ∀ j ∈ S, Col (μpC a c m col σ j) ∧ Col (qpC a c m col σ j) := by
    intro j hj
    obtain ⟨p1, p2⟩ := plC_mem hch σ hj
    exact ⟨col_muC a c _ _ col, col_qC hco p1 p2 hca ha2 _ col⟩
  -- the J₊ blue on [0, ¾]
  have hεj : ∀ j ∈ S, 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) ≤ X₁ := by
    intro j hj
    obtain ⟨h1, h2⟩ := hcolp j hj
    rw [← Q_one_sub_rd h1 h2, Asym.Q_compl _ (Col.rd ha1 h1 h2)]
    exact (horient j hj).1
  have hX₁0 : 2 * ((h:ℝ) * X₁) ≤ 1 / 64 := by
    have : (h:ℝ) * X₁ ≤ (h:ℝ) * (1 / (128 * h)) := mul_le_mul_of_nonneg_left hX₁ (by linarith)
    have e : (h:ℝ) * (1 / (128 * h)) = 1 / 128 := by field_simp
    linarith
  have hε : 2 * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64 := by
    have := Finset.sum_le_sum hεj
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    linarith
  -- J₋ red on [0, 1]
  have hX₂48 : X₂ ≤ 1 / 48 := by
    rcases le_total X₂ 0 with h0 | h0
    · linarith
    · nlinarith
  have hQf : ∀ j ∈ S, Q (fmC a c m col σ j) 1 ≤ 1 / 48 := fun j hj =>
    ((horient j hj).2).trans hX₂48
  have hP : 2 * ∑ j ∈ S, Q (fmC a c m col σ j) 1 ≤ 1 / 24 := by
    have := Finset.sum_le_sum (fun j hj => (horient j hj).2)
    have e : ∑ j ∈ S, Q (fmC a c m col σ j) 1 = ∑ j ∈ S, Q (rC a c (mnC c σ j) (c * m) col) 1 := rfl
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    linarith
  have hX2' := AxayCO.hX_mid_near S (fmC a c m col σ) hμc hqc ha1000 (by linarith) hRF hbal
    (by linarith) (by linarith) hk1 hb2 hκ he hP
  have hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ S, Q (fmC a c m col σ j) 1
      ≤ -Pf (rC a c c (c * m) col) ω := fun ω hω =>
    hX2' ω ⟨by linarith [hω.1], hω.2⟩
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
      have k0 : 0 ≤ 1 / (a:ℝ) := by positivity
      have k1 : 0 ≤ 1 - 1 / (a:ℝ) := by
        have : 1 / (a:ℝ) ≤ 1 := by rw [div_le_one ha0]; exact ha1
        linarith
      have := mul_le_mul_of_nonneg_left m1 k0
      have := mul_le_mul_of_nonneg_left m2 k1
      linarith
    linarith
  have hYhi : ∀ mm ω, 0 ≤ ω → ω ≤ 3 / 4 → YhiC S a (μpC a c m col σ) mm ω = 0 := by
    intro mm ω h0 h1
    unfold YhiC
    rw [Finset.sum_eq_zero (fun j _ => Q_khF_low h0 h1)]; ring
  have hPf : ∀ ω ∈ Icc (1 / 16 : ℝ) γ, 1 / 64 ≤ Pf (rC a c c (c * m) col) ω := by
    intro ω hω
    have := pf_low (a := (a:ℝ)) hμc hqc ha1 hRF hk1 (by positivity) (by linarith [hω.1]) hω.2
    have h2a : ω / (a:ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ ha0]; nlinarith [hω.2]
    show 1 / 64 ≤ Pf (rd a (muC a c c (c * m) col) (qC a c c (c * m) col)) ω
    linarith [hω.1]
  have hlow : ∀ mm, ∀ ω ∈ Icc (1 / 16 : ℝ) γ,
      YloC S a (μpC a c m col σ) (qpC a c m col σ) ω + YhiC S a (μpC a c m col σ) mm ω
        ≤ Pf (rC a c c (c * m) col) ω := by
    intro mm ω hω
    have h0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    rw [hYhi mm ω h0 (by linarith [hω.2])]
    linarith [hYlo ω h0, hPf ω hω]
  -- the two cases
  rcases lt_or_ge γ (1 / 2) with hlt | hge
  · left
    refine ⟨hlt, ?_⟩
    unfold oddLT
    exact odd_total_lt_final2 hco hch hca ha2 hm hh ha200 ha8 col σ hγ1 hlt (by linarith)
      hbal hY hβs hg hG (by norm_num) (by norm_num) (hlow (2 * γ)) hε hQf hX2
  · right
    refine ⟨hge, ?_⟩
    unfold oddGE
    exact odd_total_ge hco hch hca ha2 hm hh ha200 col σ hge (by linarith) hbal hY hβs hg
      (by norm_num) (by norm_num) (hlow 1) hε hQf hX2

end AxayCO
