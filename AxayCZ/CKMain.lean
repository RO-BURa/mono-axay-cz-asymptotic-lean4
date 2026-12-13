/-
  AxayCZ.C2Main — **Theorem B** for a x + a y = 2 z (a odd): the continuum lower bound

      JK ≥ (1 − τ) / (2a²) = (1 − τ)/(8λ²),   λ = a/2,

  for every colouring datum, once a ≥ max(16384, 200/τ, 4/ε), ε = min(τ/400, 1/65536).
  Explicit rate: a ≥ 262144 ⇒ 2a² JK ≥ 1 − 1600/a.

  Chain: E2 ≤ 2 JK (per class, (1 − 1/a)² ≥ 9/16) → stability for the mean q̄ at every scale
  X ∈ [1, λ] (`lemmaS2_explicit`) → the c = 1 ladder `Asym.ladder` on q̄ with scale λ →
  the charging lemmas 5.1′, 5.2′, 5.3′, whose per-class hypotheses come from
  "per-class mass ≤ 2 × mean mass".
-/
import AxayCZ.CKLemmaR

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {μ0 q0 μ1 q1 ρ f g : ℝ → ℝ} {a Λ : ℝ}

/-- **(I6)** swapping both colours in both classes changes nothing -/
theorem J2_swapK (ha : a ≠ 0) (μ0 q0 μ1 q1 ρ : ℝ → ℝ) :
    JK a Λ (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y) (fun y => 1 - q1 y)
      (fun y => 1 - ρ y) = JK a Λ μ0 q0 μ1 q1 ρ := by
  unfold JK
  have h0 : rd a (fun y => 1 - μ0 y) (fun y => 1 - q0 y) = fun x => 1 - rd a μ0 q0 x :=
    funext (rd_swap μ0 q0 ha)
  have h1 : rd a (fun y => 1 - μ1 y) (fun y => 1 - q1 y) = fun x => 1 - rd a μ1 q1 x :=
    funext (rd_swap μ1 q1 ha)
  rw [h0, h1, avg_compl]
  apply intervalIntegral.integral_congr; intro ω _
  unfold costK RR2 BB2
  rw [RR_compl, RR_compl, BB_compl, BB_compl]
  split_ifs <;> ring

/-- **(I3′)** `E2_X ≤ 2 JK` for `0 ≤ X ≤ a/2`, `a ≥ 4` -/
theorem E2_le_two_J2K (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 4 ≤ a) {X : ℝ} (hX0 : 0 ≤ X) (hXa : X ≤ Λ) :
    E2 X q0 q1 ≤ 2 * JK a Λ μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hk : 3 / 4 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 / 4 := by gcongr
    linarith
  have hk2 : 9 / 16 ≤ (1 - 1 / a) ^ 2 := by nlinarith
  have h0 := Col.rd ha1 hμ0 hq0
  have h1 := Col.rd ha1 hμ1 hq1
  have hχ := Col.avg hμ0 hμ1
  have hmin_m : Measurable (fun ω => min (RR2 q0 q1 ω) (BB2 q0 q1 ω)) :=
    (measurable_RR2 hq0 hq1).min (measurable_BB2 hq0 hq1)
  have hmin_i : IntervalIntegrable (fun ω => (9 / 16) * min (RR2 q0 q1 ω) (BB2 q0 q1 ω)) volume 0 X :=
    ii_of_bound_on (hmin_m.const_mul _) hX0 (C := X) (fun ω hω => by
      have z0 : 0 ≤ min (RR2 q0 q1 ω) (BB2 q0 q1 ω) :=
        le_min (RR2_nonneg hq0 hq1 hω.1) (BB2_nonneg hq0 hq1 hω.1)
      have z1 : min (RR2 q0 q1 ω) (BB2 q0 q1 ω) ≤ ω := (min_le_left _ _).trans (RR2_le hq0 hq1 hω.1)
      rw [abs_of_nonneg (by positivity)]; nlinarith [hω.2])
  have hJ := J2_geK hμ0 hq0 hμ1 hq1 hρ ha1 le_rfl hX0 hXa hmin_i (fun ω hω => by
    have z0 : 0 ≤ min (RR2 q0 q1 ω) (BB2 q0 q1 ω) :=
      le_min (RR2_nonneg hq0 hq1 hω.1) (BB2_nonneg hq0 hq1 hω.1)
    have r0 := RR_rd_ge ha1 hμ0 hq0 hω.1
    have r1 := RR_rd_ge ha1 hμ1 hq1 hω.1
    have b0 := BB_rd_ge ha1 hμ0 hq0 hω.1
    have b1 := BB_rd_ge ha1 hμ1 hq1 hω.1
    have p0 := RR_nonneg hq0 hω.1; have p1 := RR_nonneg hq1 hω.1
    have p2 := BB_nonneg hq0 hω.1; have p3 := BB_nonneg hq1 hω.1
    have hRR : (9 / 16) * RR2 q0 q1 ω ≤ RR2 (rd a μ0 q0) (rd a μ1 q1) ω := by
      unfold RR2; nlinarith
    have hBB : (9 / 16) * BB2 q0 q1 ω ≤ BB2 (rd a μ0 q0) (rd a μ1 q1) ω := by
      unfold BB2; nlinarith
    have hmin : (9 / 16) * min (RR2 q0 q1 ω) (BB2 q0 q1 ω)
        ≤ min (RR2 (rd a μ0 q0) (rd a μ1 q1) ω) (BB2 (rd a μ0 q0) (rd a μ1 q1) ω) := by
      apply le_min
      · have := min_le_left (RR2 q0 q1 ω) (BB2 q0 q1 ω); nlinarith
      · have := min_le_right (RR2 q0 q1 ω) (BB2 q0 q1 ω); nlinarith
    exact hmin.trans (cost2_ge_minK hχ hρ ω))
  rw [intervalIntegral.integral_const_mul] at hJ
  unfold E2
  have := J2_nonnegK hμ0 hq0 hμ1 hq1 hρ ha1 (Λ := Λ) (by linarith)
  linarith

/-! ## per-class mass ≤ 2 × mean mass -/

lemma blue_cls0K (hf : Col f) (hg : Col g) {c : ℝ} (hc : 0 ≤ c) :
    c - Q f c ≤ 2 * (c - Q (avg f g) c) := by
  rw [Q_avg hf hg]; have := Q_le hg hc; linarith

lemma blue_cls1K (hf : Col f) (hg : Col g) {c : ℝ} (hc : 0 ≤ c) :
    c - Q g c ≤ 2 * (c - Q (avg f g) c) := by
  rw [Q_avg hf hg]; have := Q_le hf hc; linarith

lemma red_cls0K (hf : Col f) (hg : Col g) {u v : ℝ} (huv : u ≤ v) :
    Q f v - Q f u ≤ 2 * (Q (avg f g) v - Q (avg f g) u) := by
  rw [Q_avg hf hg, Q_avg hf hg]; have := Q_mono hg huv; linarith

lemma red_cls1K (hf : Col f) (hg : Col g) {u v : ℝ} (huv : u ≤ v) :
    Q g v - Q g u ≤ 2 * (Q (avg f g) v - Q (avg f g) u) := by
  rw [Q_avg hf hg, Q_avg hf hg]; have := Q_mono hf huv; linarith

/-- Lemma 5.1′ at a ladder output -/
lemma useC2K (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 16384 ≤ a) (hΛ8 : 8 ≤ Λ) (hκ8 : 4 * a ≤ Λ ^ 2) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 65536) {c : ℝ} (hc0 : 0 < c)
    (hca : c < Λ / 16)
    (hcl : (c - Q (avg q0 q1) c) + (Q (avg q0 q1) (2 * c) - Q (avg q0 q1) c) ≤ 5 * ε * c) :
    (c - 5 * (10 * ε * c + c / a)) ^ 2 / (2 * Λ ^ 2 + a) ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hqb := Col.avg hq0 hq1
  have hbq : 0 ≤ c - Q (avg q0 q1) c := by linarith [Q_le hqb hc0.le]
  have hrq : 0 ≤ Q (avg q0 q1) (2 * c) - Q (avg q0 q1) c := by
    linarith [Q_mono hqb (show c ≤ 2 * c by linarith)]
  have hc2 : c ≤ 2 * c := by linarith
  have e2 : (2 * c - c) / a = c / a := by ring
  apply lemmaC2K hμ0 hq0 hμ1 hq1 hρ ha1 hΛ8 hκ8 hc0 (by linarith)
  · have := blue_rd_le ha1 hμ0 hq0 hc0.le
    have := blue_cls0K hq0 hq1 hc0.le
    linarith
  · have := red_rd_le ha1 hμ0 hq0 hc2
    have := red_cls0K hq0 hq1 hc2
    linarith
  · have := blue_rd_le ha1 hμ1 hq1 hc0.le
    have := blue_cls1K hq0 hq1 hc0.le
    linarith
  · have := red_rd_le ha1 hμ1 hq1 hc2
    have := red_cls1K hq0 hq1 hc2
    linarith
  · have h1 : c / a ≤ c / 16384 := by gcongr
    have h2 : ε * c ≤ 1 / 65536 * c := mul_le_mul_of_nonneg_right hε2 hc0.le
    nlinarith

/-! ## arithmetic of the cases -/

lemma caseI_arith2K {τ ε c : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) (hε0 : 0 < ε)
    (hετ : ε ≤ τ / 400) (ha : 200 / τ ≤ a) (ha2 : 16384 ≤ a) (hΛ0 : 0 < Λ)
    (hΛτ : 4 * a ≤ τ * Λ ^ 2)
    (hc : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ c) :
    (1 - τ) / (8 * Λ ^ 2) ≤ (c - 5 * (10 * ε * c + c / a)) ^ 2 / (2 * Λ ^ 2 + a) := by
  have ha0 : 0 < a := by linarith
  have haτ : 200 ≤ a * τ := by rw [div_le_iff₀ hτ0] at ha; linarith
  have h5a : 5 / a ≤ τ / 40 := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
  set k := 1 - 50 * ε - 5 / a with hk
  have hk1 : 1 - 3 * τ / 20 ≤ k := by rw [hk]; linarith
  have hp1 : 1 - 3 * τ / 100 ≤ 1 - 12 * ε := by linarith
  have e : c - 5 * (10 * ε * c + c / a) = c * k := by rw [hk]; ring
  rw [e]
  have hcp : 0 ≤ c := le_trans (mul_nonneg (by linarith) (by linarith)) hc
  have hck : (1 - 3 * τ / 100) * (1 - τ / 4) * (1 - 3 * τ / 20) ≤ 2 * (c * k) := by
    have h1 : (1 - 3 * τ / 100) * (1 / 2 - τ / 8) ≤ c := by
      have := mul_le_mul_of_nonneg_right hp1 (by linarith : (0:ℝ) ≤ 1 / 2 - τ / 8); linarith
    have h2 : (1 - 3 * τ / 100) * (1 / 2 - τ / 8) * (1 - 3 * τ / 20) ≤ c * k :=
      mul_le_mul h1 hk1 (by linarith) hcp
    have e2 : (1 - 3 * τ / 100) * (1 - τ / 4) * (1 - 3 * τ / 20)
        = 2 * ((1 - 3 * τ / 100) * (1 / 2 - τ / 8) * (1 - 3 * τ / 20)) := by ring
    rw [e2]; linarith
  have hP : 1 - 43 / 100 * τ ≤ (1 - 3 * τ / 100) * (1 - τ / 4) * (1 - 3 * τ / 20) := by
    have q1 : 1 - τ / 4 - 3 * τ / 100 ≤ (1 - 3 * τ / 100) * (1 - τ / 4) := by nlinarith [sq_nonneg τ]
    have q2 : (1 - τ / 4 - 3 * τ / 100) * (1 - 3 * τ / 20)
        ≤ (1 - 3 * τ / 100) * (1 - τ / 4) * (1 - 3 * τ / 20) :=
      mul_le_mul_of_nonneg_right q1 (by linarith)
    have q3 : 1 - 43 / 100 * τ ≤ (1 - τ / 4 - 3 * τ / 100) * (1 - 3 * τ / 20) := by
      nlinarith [sq_nonneg τ]
    linarith
  have hsq : 1 - 86 / 100 * τ ≤ 4 * (c * k) ^ 2 := by
    have h3 : 1 - 43 / 100 * τ ≤ 2 * (c * k) := le_trans hP hck
    have h4 : 0 ≤ 1 - 43 / 100 * τ := by linarith
    nlinarith
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have H2 : 2 * Λ ^ 2 * (1 - 86 / 100 * τ) ≤ 2 * Λ ^ 2 * (4 * (c * k) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have H1 : (1 - τ) * (2 * Λ ^ 2 + a) ≤ 2 * Λ ^ 2 * (1 - 86 / 100 * τ) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma caseIII_arith2K {ε c τ : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 65536) (ha2 : 16384 ≤ a)
    (hc : 99 / 100 ≤ c) (hτ0 : 0 < τ) (hΛ0 : 0 < Λ) (hκ8 : 4 * a ≤ Λ ^ 2) :
    (1 - τ) / (8 * Λ ^ 2) ≤ (c - 5 * (10 * ε * c + c / a)) ^ 2 / (2 * Λ ^ 2 + a) := by
  have ha0 : 0 < a := by linarith
  have h5a : 5 / a ≤ 5 / 16384 := by gcongr
  have e : c - 5 * (10 * ε * c + c / a) = c * (1 - 50 * ε - 5 / a) := by ring
  rw [e]
  have hk : 9 / 10 ≤ 1 - 50 * ε - 5 / a := by linarith
  have hck : 891 / 1000 ≤ c * (1 - 50 * ε - 5 / a) := by nlinarith
  have hsq : (891 / 1000 : ℝ) ^ 2 ≤ (c * (1 - 50 * ε - 5 / a)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hck 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have h1 : (1 - τ) * (2 * Λ ^ 2 + a) ≤ 2 * Λ ^ 2 + a :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h2 : 2 * Λ ^ 2 + a ≤ 3 * Λ ^ 2 := by nlinarith
  have h3 : 3 * Λ ^ 2 ≤ (c * (1 - 50 * ε - 5 / a)) ^ 2 * (8 * Λ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hΛ2.le]
  linarith

set_option maxHeartbeats 8000000 in
/-- the case analysis after a red-first threshold `b` of the mean at scale 2 -/
theorem main2_redK (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) (hε0 : 0 < ε) (hετ : ε ≤ τ / 400)
    (hε2 : ε ≤ 1 / 65536) (ha : 16384 ≤ a) (haτ : 200 / τ ≤ a)
    (hΛ : 4096 ≤ Λ) (hΛτ2 : 32 ≤ τ * Λ) (hΛa : 2 * Λ ≤ a) (hΛτ : 4 * a ≤ τ * Λ ^ 2)
    (hΛ4 : 2048 * a ^ 2 ≤ Λ ^ 4)
    (hSq : ∀ X, 1 ≤ X → X ≤ Λ →
      ∃ c, RedFirst (avg q0 q1) (X / 2) c (ε * X) ∨ BlueFirst (avg q0 q1) (X / 2) c (ε * X))
    (hSq' : ∀ X, 1 ≤ X → X ≤ Λ →
      ∃ c, RedFirst (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (X / 2) c (ε * X)
        ∨ BlueFirst (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (X / 2) c (ε * X))
    {b : ℝ} (hb : RedFirst (avg q0 q1) 1 b (2 * ε)) :
    (1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hκ8 : 4 * a ≤ Λ ^ 2 := by nlinarith
  have hRcmp : ∀ L, Λ / 16 ≤ L → (1 - τ) / (8 * Λ ^ 2) ≤ L ^ 2 / (64 * a ^ 2) := by
    intro L hL
    have hL2 : Λ ^ 2 / 256 ≤ L ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (show (0:ℝ) ≤ 8 * Λ ^ 2 by positivity)]
  have haτ' : 200 ≤ a * τ := by rw [div_le_iff₀ hτ0] at haτ; linarith
  have hqb : Col (avg q0 q1) := Col.avg hq0 hq1
  obtain ⟨hb0, hb1, hbl⟩ := hb
  have hQb1 : 0 ≤ Q (avg q0 q1) 1 - Q (avg q0 q1) b := by linarith [Q_mono hqb hb1]
  have hblb : 0 ≤ b - Q (avg q0 q1) b := by linarith [Q_le hqb hb0]
  rcases le_or_gt (1 / 2 - τ / 8) b with hI | hb_lt
  · -- Case I: b ≥ 1/2 − δ
    have hb14 : 1 / 4 ≤ b := by linarith
    rcases ladder hqb hε0 (by linarith) (le_refl (8 * ε)) (by linarith) hb14 (by linarith)
        (by nlinarith) hSq with ⟨c, hc1, hca, hcl⟩ | ⟨L, hL1, hL2, hLb⟩
    · have hc' : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ c := by
        have : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ (1 - 8 * ε - 4 * ε) * b := by
          have e : (1 - 8 * ε - 4 * ε) = (1 - 12 * ε) := by ring
          rw [e]; exact mul_le_mul_of_nonneg_left hI (by linarith)
        linarith
      have hc0 : 0 < c := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hc'
      exact le_trans (caseI_arith2K hτ0 hτ1 hε0 hετ haτ ha hΛ0 hΛτ hc')
        (useC2K hμ0 hq0 hμ1 hq1 hρ ha (by linarith) hκ8 hε0.le hε2 hc0 hca hcl)
    · have hR := lemmaR2K hμ0 hq0 hμ1 hq1 hρ (a := a) (Λ := Λ) (L := L) (by linarith) (by linarith)
        hΛa hL1 hL2 (by nlinarith)
        (by have := blue_mono hqb (show 1 / 16 ≤ b by linarith); linarith)
      linarith [hRcmp L hL1]
  rcases le_or_gt (1 / 2048) b with hII | hIII
  · -- Case II: δ₀ ≤ b < 1/2 − δ
    set e := 4 * ε + 1 / a with he
    have h1a0 : 0 < 1 / a := by positivity
    have he0 : 0 < e := by rw [he]; linarith
    have hae : 1 / a ≤ e := by rw [he]; linarith
    have h1a : 1 / a ≤ 1 / 16384 := by gcongr
    have h1aτ : 1 / a ≤ τ / 200 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
    have he1 : e ≤ 1 / 8192 := by rw [he]; linarith
    have he2 : e ≤ τ / 64 := by rw [he]; linarith
    have hm : 4 * e ≤ min b (1 / 2 - b - e) := le_min (by linarith) (by linarith)
    have hba : b / (Λ) ≤ τ / 32 := by
      rw [div_le_iff₀ hΛ0]; nlinarith
    have hY : τ / 8 ≤ 1 - (2 * b + 4 * e) - b / (Λ) := by linarith
    have hbc0 := blue_cls0K hq0 hq1 hb0
    have hbc1 := blue_cls1K hq0 hq1 hb0
    have hrc0 := red_cls0K hq0 hq1 hb1
    have hrc1 := red_cls1K hq0 hq1 hb1
    have hba1 : b / a ≤ 1 / a := by gcongr
    have hba2 : (1 - b) / a ≤ 1 / a := by gcongr; linarith
    have hH := lemmaH2K hμ0 hq0 hμ1 hq1 hρ (a := a) (Λ := Λ) (b := b) (e := e) (by linarith)
      (by linarith) hΛa (by linarith) he0
      (by have := blue_rd_le ha1 hμ0 hq0 hb0; rw [he]; linarith)
      (by have := red_rd_le ha1 hμ0 hq0 hb1; rw [he]; linarith)
      (by have := blue_rd_le ha1 hμ1 hq1 hb0; rw [he]; linarith)
      (by have := red_rd_le ha1 hμ1 hq1 hb1; rw [he]; linarith)
      hm (by linarith)
    have hm0 : min (1 / 2048) (τ / 16) ≤ min b (1 / 2 - b - e) :=
      le_min (le_trans (min_le_left _ _) hII) (le_trans (min_le_right _ _) (by linarith))
    have hm00 : 0 < min (1 / 2048 : ℝ) (τ / 16) := lt_min (by norm_num) (by linarith)
    have hma : 2 ≤ Λ * min (1 / 2048 : ℝ) (τ / 16) := by
      rcases min_cases (1 / 2048 : ℝ) (τ / 16) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have hA : (1 - τ) / (8 * Λ ^ 2) ≤ (min b (1 / 2 - b - e)) ^ 2 / 4 := by
      have hsq : (min (1 / 2048 : ℝ) (τ / 16)) ^ 2 ≤ (min b (1 / 2 - b - e)) ^ 2 :=
        pow_le_pow_left₀ hm00.le hm0 2
      have hma2 : 4 ≤ (Λ * min (1 / 2048 : ℝ) (τ / 16)) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg Λ, mul_pow Λ (min (1 / 2048 : ℝ) (τ / 16)) 2]
    have hB : (1 - τ) / (8 * Λ ^ 2)
        ≤ min ((b - e) * (2 * Λ / a)) (2 * e) * (1 - (2 * b + 4 * e) - b / (Λ)) := by
      have hlow : 2 / a ≤ min ((b - e) * (2 * Λ / a)) (2 * e) := by
        apply le_min
        · have hbe : 1 ≤ (b - e) * Λ := by nlinarith
          rw [show (b - e) * (2 * Λ / a) = 2 * ((b - e) * Λ) / a by ring]
          gcongr; linarith
        · have : 2 * (1 / a) ≤ 2 * e := by linarith
          rw [show 2 / a = 2 * (1 / a) by ring]; exact this
      have h1 : 2 / a * (τ / 8) ≤ min ((b - e) * (2 * Λ / a)) (2 * e) * (1 - (2 * b + 4 * e) - b / (Λ)) :=
        mul_le_mul hlow hY (by positivity) (le_trans (by positivity) hlow)
      have h2 : (1 - τ) / (8 * Λ ^ 2) ≤ 2 / a * (τ / 8) := by
        rw [div_le_iff₀ (by positivity)]
        have e2 : 2 / a * (τ / 8) * (8 * Λ ^ 2) = 2 * (τ * Λ ^ 2) / a := by field_simp
        rw [e2, le_div_iff₀ ha0]; nlinarith
      linarith
    exact le_trans (le_min hA hB) hH
  · -- Case III: b < δ₀ : swap colours
    have hq0' := hq0.swap; have hμ0' := hμ0.swap
    have hq1' := hq1.swap; have hμ1' := hμ1.swap; have hρ' := hρ.swap
    have hqb' : Col (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) := Col.avg hq0' hq1'
    have hQ' : ∀ x, Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) x = x - Q (avg q0 q1) x := by
      intro x; rw [avg_compl, Q_compl _ hqb]
    rw [← J2_swapK ha0.ne' μ0 q0 μ1 q1 ρ]
    have hQ1 : Q (avg q0 q1) 1 ≤ b + 2 * ε := by linarith [Q_le hqb hb0]
    have hbl' : 1 - Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) 1 ≤ (1 / 2048 + 10 * ε) * 1 := by
      rw [hQ']; linarith
    rcases ladder hqb' hε0 (by linarith) (by linarith) (by linarith) (by norm_num) (by linarith)
        hbl' hSq' with ⟨c, hc1, hca, hcl⟩ | ⟨L, hL1, hL2, hLb⟩
    · have hc : 99 / 100 ≤ c := by linarith
      exact le_trans (caseIII_arith2K hε0 hε2 ha hc hτ0 hΛ0 hκ8)
        (useC2K hμ0' hq0' hμ1' hq1' hρ' ha (by linarith) hκ8 hε0.le hε2 (by linarith) hca hcl)
    · have h16 : 1 / 16 - Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (1 / 16) ≤ 1 / 1024 := by
        have := blue_mono hqb' (show (1:ℝ) / 16 ≤ 1 by norm_num)
        have h1 := hQ' 1
        linarith
      have hR := lemmaR2K hμ0' hq0' hμ1' hq1' hρ' (a := a) (Λ := Λ) (L := L) (by linarith)
        (by linarith) hΛa hL1 hL2 (by nlinarith) h16
      linarith [hRcmp L hL1]

set_option maxHeartbeats 4000000 in
/-- **Theorem B (c = 2)**: with `ε = min(τ/400, 1/65536)`, every `a ≥ max(16384, 200/τ, 4/ε)`
    has `JK ≥ (1 − τ)/(2a²)` for all colouring data. -/
theorem asymptotic_lower_c2K {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) {a : ℝ}
    (hΛε : 4 / min (τ / 400) (1 / 65536) ≤ Λ) (hΛa : 2 * Λ ≤ a) (hΛτ : 4 * a ≤ τ * Λ ^ 2)
    (hΛ4 : 2048 * a ^ 2 ≤ Λ ^ 4)
    (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ) :
    (1 - τ) / (8 * Λ ^ 2) ≤ JK a Λ μ0 q0 μ1 q1 ρ := by
  set ε := min (τ / 400) (1 / 65536) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hετ : ε ≤ τ / 400 := min_le_left _ _
  have hε2 : ε ≤ 1 / 65536 := min_le_right _ _
  have hΛε' : 4 ≤ Λ * ε := by rwa [div_le_iff₀ hε0] at hΛε
  have hΛpos : 0 < Λ := by
    by_contra h; push_neg at h; nlinarith
  have hΛb : 262144 ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hε2 hΛpos.le
    have hΛε2 : Λ * ε = ε * Λ := mul_comm _ _
    nlinarith
  have hΛ : 4096 ≤ Λ := by linarith
  have hΛτ2 : 32 ≤ τ * Λ := by nlinarith [mul_le_mul_of_nonneg_left hετ hΛpos.le]
  have ha1 : 16384 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha2 : 200 / τ ≤ a := by rw [div_le_iff₀ hτ0]; nlinarith
  rcases le_or_gt (1 / (8 * Λ ^ 2)) (JK a Λ μ0 q0 μ1 q1 ρ) with hbig | hsmall
  · have : (1 - τ) / (8 * Λ ^ 2) ≤ 1 / (8 * Λ ^ 2) := by gcongr; linarith
    linarith
  -- small cost: stability for the mean at every scale X ∈ [1, a/2]
  have hE : ∀ (μ₀ p₀ μ₁ p₁ ρ₁ : ℝ → ℝ), Col μ₀ → Col p₀ → Col μ₁ → Col p₁ → Col ρ₁ →
      JK a Λ μ₀ p₀ μ₁ p₁ ρ₁ < 1 / (8 * Λ ^ 2) →
      ∀ X, 1 ≤ X → X ≤ Λ →
        ∃ c, RedFirst (avg p₀ p₁) (X / 2) c (ε * X) ∨ BlueFirst (avg p₀ p₁) (X / 2) c (ε * X) := by
    intro μ₀ p₀ μ₁ p₁ ρ₁ hμ₀ hp₀ hμ₁ hp₁ hρ₁ hJ X hX1 hXa
    apply lemmaS2_explicit hε0 (by linarith) hp₀ hp₁
    have h1 := E2_le_two_J2K hμ₀ hp₀ hμ₁ hp₁ hρ₁ (a := a) (Λ := Λ) (by linarith) (by linarith) hXa
    have h2 : 2 * JK a Λ μ₀ p₀ μ₁ p₁ ρ₁ ≤ 1 / (4 * Λ ^ 2) := by
      have e : 2 * (1 / (8 * Λ ^ 2)) = 1 / (4 * Λ ^ 2) := by field_simp; ring
      linarith
    have h3 : 1 / (4 * Λ ^ 2) ≤ ε ^ 2 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    have h4 : ε ^ 2 / 16 ≤ ε ^ 2 / 16 * X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX2 (by positivity : (0:ℝ) ≤ ε ^ 2 / 16); linarith
    linarith
  have hSq := hE μ0 q0 μ1 q1 ρ hμ0 hq0 hμ1 hq1 hρ hsmall
  have hsmall' : JK a Λ (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y)
      (fun y => 1 - q1 y) (fun y => 1 - ρ y) < 1 / (8 * Λ ^ 2) := by
    rw [J2_swapK ha0.ne']; exact hsmall
  have hSq' := hE _ _ _ _ _ hμ0.swap hq0.swap hμ1.swap hq1.swap hρ.swap hsmall'
  obtain ⟨b, hb⟩ := hSq 2 (by norm_num) (by linarith)
  have e2 : (2:ℝ) / 2 = 1 := by norm_num
  rw [e2, mul_comm] at hb
  have ha' : 16384 ≤ a := ha1
  rcases hb with hRF | hBF
  · exact main2_redK hμ0 hq0 hμ1 hq1 hρ hτ0 hτ1 hε0 hετ hε2 ha' ha2 hΛ hΛτ2 hΛa hΛτ hΛ4 hSq hSq' hRF
  · -- blue-first: swap the colours
    have hqb := Col.avg hq0 hq1
    have hRF' := BlueFirst.swap hqb hBF
    rw [← avg_compl] at hRF'
    have hqq0 : (fun y => 1 - (fun y => 1 - q0 y) y) = q0 := by funext y; simp
    have hqq1 : (fun y => 1 - (fun y => 1 - q1 y) y) = q1 := by funext y; simp
    have hSq'' : ∀ X, 1 ≤ X → X ≤ Λ → ∃ c,
        RedFirst (avg (fun y => 1 - (fun y => 1 - q0 y) y) (fun y => 1 - (fun y => 1 - q1 y) y))
          (X / 2) c (ε * X)
        ∨ BlueFirst (avg (fun y => 1 - (fun y => 1 - q0 y) y) (fun y => 1 - (fun y => 1 - q1 y) y))
          (X / 2) c (ε * X) := by
      rw [hqq0, hqq1]; exact hSq
    rw [← J2_swapK ha0.ne' μ0 q0 μ1 q1 ρ]
    exact main2_redK hμ0.swap hq0.swap hμ1.swap hq1.swap hρ.swap hτ0 hτ1 hε0 hετ hε2 ha' ha2
      hΛ hΛτ2 hΛa hΛτ hΛ4 hSq' hSq'' hRF'


end AxayCK
