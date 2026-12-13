/-
  AxayCZ.SOThresh — the self-class threshold is near ½ (odd c).

  The self-class functional (tie scale Λ = λ, multiple weight 1/a, tied weight θ = 1/c):
    selfX Λ θ μ r ω = θ (μ(Λω) RR r + (1 − μ(Λω)) BB r)   for ω ≤ 1,
                    = min(RR r, BB r)                      for ω > 1,
    JSelf a Λ θ μ q = ∫₀^Λ selfX Λ θ μ (rd a μ q).
  For odd c the multi-class functional satisfies c²J ≥ JSelf a λ (1/c) μ₀ q₀ pointwise
  (cc ≥ μ₀/c, 1 − cc ≥ ν₀/c, R ≥ r₀∗r₀, B ≥ b₀∗b₀).

  * `JSelf_ge_JK`: θ · JK a Λ μ q μ q ρ_min ≤ JSelf (ρ_min picks the smaller of RR, BB);
    so the two-class Lemma R and Lemma H of `CKLemmaR` / `CKLemmaH` (with both classes equal)
    bound JSelf from below.
  * `JSelf_swap`: JSelf is unchanged when every colour is swapped.
  * `self_window`: a red-first threshold b (error e ≤ 1/16384) of the self class has
    15/32 < b < Λ/16 unless JSelf ≥ θ/(16a).
-/
import AxayCZ.CKLemmaR
import AxayCZ.SOStruct

open MeasureTheory Set Asym

noncomputable section

namespace AxayCK

open AxayC2

variable {μ q ρ r : ℝ → ℝ} {a Λ θ : ℝ}

/-- the self-class cost density -/
def selfX (Λ θ : ℝ) (μ r : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then θ * (μ (Λ * ω) * RR r ω + (1 - μ (Λ * ω)) * BB r ω)
  else min (RR r ω) (BB r ω)

/-- the self-class functional -/
def JSelf (a Λ θ : ℝ) (μ q : ℝ → ℝ) : ℝ := ∫ ω in (0:ℝ)..Λ, selfX Λ θ μ (rd a μ q) ω

/-- the colour of the untied sums that realises the minimum -/
def rhoMin (r : ℝ → ℝ) (ω : ℝ) : ℝ := if RR r ω ≤ BB r ω then 1 else 0

lemma Col.rhoMin (hr : Col r) : Col (rhoMin r) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le (measurable_RR hr) (measurable_BB hr))
      measurable_const measurable_const
  · intro x; unfold AxayCK.rhoMin; split_ifs <;> norm_num
  · intro x; unfold AxayCK.rhoMin; split_ifs <;> norm_num

lemma avg_self (f : ℝ → ℝ) : avg f f = f := by
  funext x; unfold avg; ring

lemma RR2_self (r : ℝ → ℝ) (ω : ℝ) : RR2 r r ω = RR r ω := by unfold RR2; ring
lemma BB2_self (r : ℝ → ℝ) (ω : ℝ) : BB2 r r ω = BB r ω := by unfold BB2; ring

lemma measurable_selfX (hμ : Col μ) (hr : Col r) : Measurable (selfX Λ θ μ r) := by
  unfold selfX
  have hμa : Measurable (fun ω => μ (Λ * ω)) := hμ.meas.comp (measurable_const_mul _)
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact ((hμa.mul (measurable_RR hr)).add
      ((measurable_const.sub hμa).mul (measurable_BB hr))).const_mul _
  · exact (measurable_RR hr).min (measurable_BB hr)

lemma selfX_nonneg (hμ : Col μ) (hr : Col r) (hθ : 0 ≤ θ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ selfX Λ θ μ r ω := by
  unfold selfX
  have h1 := RR_nonneg hr hω; have h2 := BB_nonneg hr hω
  split_ifs
  · have := hμ.nonneg (Λ * ω); have := hμ.le_one (Λ * ω)
    have : 0 ≤ μ (Λ * ω) * RR r ω + (1 - μ (Λ * ω)) * BB r ω := by
      have := mul_nonneg (hμ.nonneg (Λ * ω)) h1
      have := mul_nonneg (show 0 ≤ 1 - μ (Λ * ω) by linarith) h2
      linarith
    positivity
  · exact le_min h1 h2

lemma selfX_le (hμ : Col μ) (hr : Col r) (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {ω : ℝ} (hω : 0 ≤ ω) :
    selfX Λ θ μ r ω ≤ ω := by
  unfold selfX
  have h1 := RR_le hr hω; have h2 := BB_le hr hω
  split_ifs
  · have hm := mix_le_max (x := RR r ω) (y := BB r ω) (hμ.nonneg (Λ * ω)) (hμ.le_one (Λ * ω))
    have hmx : max (RR r ω) (BB r ω) ≤ ω := max_le h1 h2
    have h0 : 0 ≤ μ (Λ * ω) * RR r ω + (1 - μ (Λ * ω)) * BB r ω := by
      have := mul_nonneg (hμ.nonneg (Λ * ω)) (RR_nonneg hr hω)
      have := mul_nonneg (show 0 ≤ 1 - μ (Λ * ω) by linarith [hμ.le_one (Λ * ω)])
        (BB_nonneg hr hω)
      linarith
    have : θ * (μ (Λ * ω) * RR r ω + (1 - μ (Λ * ω)) * BB r ω)
        ≤ 1 * (μ (Λ * ω) * RR r ω + (1 - μ (Λ * ω)) * BB r ω) :=
      mul_le_mul_of_nonneg_right hθ1 h0
    linarith
  · exact (min_le_left _ _).trans h1

/-- **Reduction to the two-class functional with equal classes.** -/
theorem JSelf_ge_JK (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    θ * JK a Λ μ q μ q (rhoMin (rd a μ q)) ≤ JSelf a Λ θ μ q := by
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hρ : Col (rhoMin (rd a μ q)) := Col.rhoMin hr
  unfold JK JSelf
  rw [avg_self, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hΛ
  · exact (ii_cost2K hμ hρ hr hr le_rfl hΛ).const_mul θ
  · exact ii_of_bound_on (measurable_selfX hμ hr) hΛ (C := Λ) (fun x hx => by
      rw [abs_of_nonneg (selfX_nonneg hμ hr hθ0 hx.1)]
      exact (selfX_le hμ hr hθ0 hθ1 hx.1).trans hx.2)
  · intro ω hω
    have hω0 : 0 ≤ ω := hω.1
    unfold costK selfX
    rw [RR2_self, BB2_self]
    split_ifs with h1
    · exact le_rfl
    · unfold AxayCK.rhoMin at *
      have hR := RR_nonneg hr hω0; have hB := BB_nonneg hr hω0
      split_ifs at * with h3
      · rw [min_eq_left h3]; nlinarith
      · rw [min_eq_right (le_of_lt (not_le.mp h3))]; nlinarith

lemma selfX_swap (μ r : ℝ → ℝ) (ω : ℝ) :
    selfX Λ θ (fun y => 1 - μ y) (fun x => 1 - r x) ω = selfX Λ θ μ r ω := by
  unfold selfX
  rw [RR_compl, BB_compl, min_comm]
  split_ifs <;> ring

/-- **Swapping every colour leaves JSelf unchanged.** -/
theorem JSelf_swap (ha : a ≠ 0) (μ q : ℝ → ℝ) :
    JSelf a Λ θ (fun y => 1 - μ y) (fun y => 1 - q y) = JSelf a Λ θ μ q := by
  unfold JSelf
  have h0 : rd a (fun y => 1 - μ y) (fun y => 1 - q y) = fun x => 1 - rd a μ q x :=
    funext (rd_swap μ q ha)
  rw [h0]
  apply intervalIntegral.integral_congr; intro ω _
  exact selfX_swap μ (rd a μ q) ω

/-- **Self-class Lemma R.** -/
theorem self_lemmaR (hμ : Col μ) (hq : Col q) (ha : 64 ≤ a) (hΛ1 : 1 ≤ Λ) (hΛa : 2 * Λ ≤ a)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {L : ℝ} (hL1 : Λ / 16 ≤ L) (hL2 : L ≤ Λ / 8)
    (hblL : L - Q q L ≤ L / 32) (hbl16 : 1 / 16 - Q q (1 / 16) ≤ 1 / 1024) :
    θ * (L ^ 2 / (64 * a ^ 2)) ≤ JSelf a Λ θ μ q := by
  have ha1 : 1 ≤ a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hR := lemmaR2K hμ hq hμ hq (Col.rhoMin hr) ha hΛ1 hΛa hL1 hL2
    (by rw [avg_self]; exact hblL) (by rw [avg_self]; exact hbl16)
  have h := JSelf_ge_JK (Λ := Λ) hμ hq ha1 (by linarith) hθ0 hθ1
  have := mul_le_mul_of_nonneg_left hR hθ0
  linarith

/-- **Self-class Lemma H.** -/
theorem self_lemmaH (hμ : Col μ) (hq : Col q) (ha : 2 ≤ a) (hΛ1 : 1 ≤ Λ) (hΛa : 2 * Λ ≤ a)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {b e : ℝ} (hb0 : 0 < b) (he0 : 0 < e)
    (hbl : b - Q (rd a μ q) b ≤ e) (hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e)
    (hm : 4 * e ≤ min b (1 / 2 - b - e))
    (hY : 0 < 1 - (2 * b + 4 * e) - b / Λ) :
    θ * min ((min b (1 / 2 - b - e)) ^ 2 / 4)
        (min ((b - e) * (2 * Λ / a)) (2 * e) * (1 - (2 * b + 4 * e) - b / Λ))
      ≤ JSelf a Λ θ μ q := by
  have ha1 : 1 ≤ a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hH := lemmaH2K hμ hq hμ hq (Col.rhoMin hr) ha hΛ1 hΛa hb0 he0 hbl hrd hbl hrd hm hY
  have h := JSelf_ge_JK (Λ := Λ) hμ hq ha1 (by linarith) hθ0 hθ1
  have := mul_le_mul_of_nonneg_left hH hθ0
  linarith

/-- **The threshold window.** A red-first threshold `b` (error `e ≤ 1/16384`) of the self class
  lies in `(15/32, Λ/16)` unless `JSelf ≥ θ/(16a)`. -/
theorem self_window (hμ : Col μ) (hq : Col q) (ha : 1048576 ≤ a) (hΛ : 4096 ≤ Λ)
    (hΛa : 2 * Λ ≤ a) (hΛ2 : 1024 * a ≤ Λ ^ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {b e : ℝ}
    (hRF : RedFirst q (Λ / 2) b e) (he : e ≤ 1 / 16384)
    (hJ : JSelf a Λ θ μ q < θ / (16 * a)) :
    15 / 32 < b ∧ b < Λ / 16 := by
  obtain ⟨hb0, hbY, hAB⟩ := hRF
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hA : 0 ≤ b - Q q b := by have := Q_le hq hb0; linarith
  have hB : 0 ≤ Q q (Λ / 2) - Q q b := by have := Q_mono hq hbY; linarith
  have he0 : 0 ≤ e := by linarith
  have hAe : b - Q q b ≤ e := by linarith
  have hBe : Q q (Λ / 2) - Q q b ≤ e := by linarith
  -- the Lemma R bound beats θ/(16a)
  have hRbig : θ / (16 * a) ≤ θ * ((Λ / 16) ^ 2 / (64 * a ^ 2)) := by
    have e1 : θ * ((Λ / 16) ^ 2 / (64 * a ^ 2)) = θ * Λ ^ 2 / (16384 * a ^ 2) := by
      field_simp; ring
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : θ * (1024 * a) ≤ θ * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ2 hθ0.le
    have h2 : θ * (16384 * a ^ 2) = 16 * a * (θ * (1024 * a)) := by ring
    have h3 : θ * Λ ^ 2 * (16 * a) = 16 * a * (θ * Λ ^ 2) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨?_, ?_⟩
  · by_contra hlo
    push Not at hlo
    rcases lt_or_ge b (1 / 2048) with hsmall | hb1
    · -- tiny threshold: Lemma R for the swapped colours
      have hμ' := hμ.swap; have hq' := hq.swap
      have hQL : Q q (Λ / 16) ≤ b + e := by
        have := Q_mono hq (show Λ / 16 ≤ Λ / 2 by linarith)
        have := Q_le hq hb0
        linarith
      have hblL : Λ / 16 - Q (fun y => 1 - q y) (Λ / 16) ≤ Λ / 16 / 32 := by
        rw [Q_compl q hq]
        have : (1:ℝ) / 2048 + 1 / 16384 ≤ Λ / 16 / 32 := by
          rw [div_div, le_div_iff₀ (by norm_num)]; linarith
        linarith
      have hbl16 : 1 / 16 - Q (fun y => 1 - q y) (1 / 16) ≤ 1 / 1024 := by
        rw [Q_compl q hq]
        have := Q_mono hq (show (1:ℝ) / 16 ≤ Λ / 2 by linarith)
        have := Q_le hq hb0
        linarith
      have hR := self_lemmaR (θ := θ) hμ' hq' (by linarith) (by linarith) hΛa hθ0.le hθ1 le_rfl
        (by linarith) hblL hbl16
      rw [JSelf_swap ha0.ne'] at hR
      linarith
    · -- intermediate threshold: Lemma H with e' = e + 1/a
      set e' := e + 1 / a with he'
      have hia : 0 < 1 / a := by positivity
      have hia2 : 1 / a ≤ 1 / 1048576 := by
        rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      have he'0 : 0 < e' := by linarith
      have he'1 : e' ≤ 1 / 8192 := by linarith
      have hbl : b - Q (rd a μ q) b ≤ e' := by
        have := blue_rd_le ha1 hμ hq hb0
        have : b / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
        linarith
      have hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e' := by
        have := red_rd_le ha1 hμ hq (show b ≤ 1 by linarith)
        have : (1 - b) / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
        have := Q_mono hq (show (1:ℝ) ≤ Λ / 2 by linarith)
        linarith
      have hmlo : 1 / 2048 ≤ min b (1 / 2 - b - e') := le_min hb1 (by linarith)
      have hm : 4 * e' ≤ min b (1 / 2 - b - e') := by linarith
      have hbΛ : b / Λ ≤ 1 / 4096 := by
        rw [div_le_div_iff₀ hΛ0 (by norm_num)]; nlinarith
      have hYlo : 1 / 32 ≤ 1 - (2 * b + 4 * e') - b / Λ := by linarith
      have hH := self_lemmaH (θ := θ) hμ hq (by linarith) (by linarith) hΛa hθ0.le hθ1
        (by linarith) he'0 hbl hrd hm (by linarith)
      -- both parts of the minimum are at least 1/(16a)
      have hx1 : 1 / (16 * a) ≤ (min b (1 / 2 - b - e')) ^ 2 / 4 := by
        have := pow_le_pow_left₀ (by norm_num) hmlo 2
        have : 1 / (16 * a) ≤ 1 / 16777216 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith
      have hx2 : 1 / (16 * a) ≤ min ((b - e') * (2 * Λ / a)) (2 * e') * (1 - (2 * b + 4 * e') - b / Λ) := by
        have hk : 2 / a ≤ min ((b - e') * (2 * Λ / a)) (2 * e') := by
          apply le_min
          · have h1 : (3:ℝ) / 8192 ≤ b - e' := by linarith
            have h2 : 2 / a ≤ (3 / 8192) * (2 * Λ / a) := by
              rw [show (3:ℝ) / 8192 * (2 * Λ / a) = (6 * Λ / 8192) / a by ring]
              exact div_le_div_of_nonneg_right (by linarith) ha0.le
            have h3 : (3 / 8192) * (2 * Λ / a) ≤ (b - e') * (2 * Λ / a) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            linarith
          · have : 2 / a = 2 * (1 / a) := by ring
            linarith
        have h2a : 0 ≤ 2 / a := by positivity
        have := mul_le_mul hk hYlo (by norm_num) (le_trans h2a hk)
        have e1 : 2 / a * (1 / 32) = 1 / (16 * a) := by field_simp; ring
        linarith
      have hmin := le_min hx1 hx2
      have := mul_le_mul_of_nonneg_left hmin hθ0.le
      have e2 : θ * (1 / (16 * a)) = θ / (16 * a) := by ring
      linarith
  · by_contra hhi
    push Not at hhi
    have hblL : Λ / 16 - Q q (Λ / 16) ≤ Λ / 16 / 32 := by
      have := blue_mono hq hhi
      have : (1:ℝ) / 16384 ≤ Λ / 16 / 32 := by
        rw [div_div, le_div_iff₀ (by norm_num)]; linarith
      linarith
    have hbl16 : 1 / 16 - Q q (1 / 16) ≤ 1 / 1024 := by
      have := blue_mono hq (show (1:ℝ) / 16 ≤ b by linarith)
      linarith
    have hR := self_lemmaR (θ := θ) hμ hq (by linarith) (by linarith) hΛa hθ0.le hθ1 le_rfl
      (by linarith) hblL hbl16
    linarith

end AxayCK

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- `self_struct` for a balanced point up to `L/10` -/
theorem self_struct_w (hμ : Col μ) (hq : Col q) {L b e γ : ℝ} (hL : 200 ≤ L) (hLa : L ≤ a)
    (hRF : RedFirst q (L / 2) b e) (he : e ≤ 1 / 100)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ1 : 2 / 5 ≤ γ) (hγ2 : γ ≤ L / 10) :
    4 * γ + 2 * (Q (rd a μ q) (L / 2) - γ) ≤ L / 2
      ∧ γ - Q (rd a μ q) γ ≤ γ / 8
      ∧ (1 - 1 / a) * (∫ s in (2 * γ)..(L / 2), q s) ≤ γ / 8
      ∧ Q (rd a μ q) (L / 2) ≤ γ + 1 := by
  obtain ⟨hb0, hbY, hAB⟩ := hRF
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  set t := 1 / a with ht
  set k := 1 - 1 / a with hk
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 200 := by rw [ht, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hkt : k = 1 - t := by rw [hk, ht]
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  -- Q of rd
  have hQr : ∀ x, 0 ≤ x → k * Q q x ≤ Q (rd a μ q) x ∧ Q (rd a μ q) x ≤ t * x + k * Q q x := by
    intro x hx
    have e := int_rd_split (a := a) hμ hq 0 x
    have hm0 : 0 ≤ ∫ s in (0:ℝ)..x, μ s := intervalIntegral.integral_nonneg hx (fun s _ => hμ.nonneg s)
    have hm1 : ∫ s in (0:ℝ)..x, μ s ≤ x := by
      have := Q_le hμ hx; unfold Q at this; exact this
    have hQ : Q (rd a μ q) x = (1 / a) * (∫ s in (0:ℝ)..x, μ s) + (1 - 1 / a) * Q q x := by
      unfold Q; exact e
    rw [hQ, ← ht, ← hk]
    constructor
    · have := mul_nonneg ht0 hm0; linarith
    · have := mul_le_mul_of_nonneg_left hm1 ht0; linarith
  set Y := L / 2 with hYdef
  have hY100 : 100 ≤ Y := by rw [hYdef]; linarith
  set A := b - Q q b with hA
  set B := Q q Y - Q q b with hB
  have hA0 : 0 ≤ A := by have := Q_le hq hb0; linarith
  have hB0 : 0 ≤ B := by have := Q_mono hq hbY; linarith
  have hγ0 : 0 ≤ 2 * γ := by linarith
  have h2γY : 2 * γ ≤ Y := by linarith
  have hQq2γ := Q_le hq hγ0
  -- step 1: b ≤ 2γ
  have hb2γ : b ≤ 2 * γ := by
    by_contra hlt
    push Not at hlt
    have hbl := blue_mono hq hlt.le
    have h1 := (hQr (2 * γ) hγ0).1
    rw [hbal] at h1
    have hk1 : 199 / 200 ≤ k := by linarith
    have hQq : 2 * γ - e ≤ Q q (2 * γ) := by linarith
    have hQq0 : 0 ≤ Q q (2 * γ) := Q_nonneg hq hγ0
    nlinarith
  have hQb2γ : Q q b ≤ Q q (2 * γ) := Q_mono hq hb2γ
  have hQ2γY : Q q (2 * γ) ≤ Q q Y := Q_mono hq h2γY
  have hQqb0 : 0 ≤ Q q b := Q_nonneg hq hb0
  have hk0 : 0 ≤ k := by linarith
  have hk1 : k ≤ 1 := by linarith
  -- γ ≥ k Q q b
  have hγk : k * Q q b ≤ γ := by
    have := (hQr (2 * γ) hγ0).1; rw [hbal] at this
    have := mul_le_mul_of_nonneg_left hQb2γ hk0; linarith
  -- hG
  have hG : Q (rd a μ q) Y ≤ γ + 1 := by
    have h1 := (hQr Y (by linarith)).2
    have hQY : Q q Y = Q q b + B := by rw [hB]; ring
    have htY : t * Y ≤ 1 / 2 := by
      rw [ht, hYdef]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hkB : k * B ≤ B := by have := mul_le_mul_of_nonneg_right hk1 hB0; linarith
    rw [hQY] at h1
    have : k * (Q q b + B) = k * Q q b + k * B := by ring
    linarith
  refine ⟨?_, ?_, ?_, hG⟩
  · linarith
  · -- hβ
    have h1 := (hQr γ (by linarith)).1
    have hQγ := Q_le hq (show 0 ≤ γ by linarith)
    have hQγ0 := Q_nonneg hq (show 0 ≤ γ by linarith)
    -- γ − Q q γ ≤ e + 2γ t
    have hblue : γ - Q q γ ≤ e + 2 * γ * t := by
      rcases le_total γ b with hγb | hγb
      · have := blue_mono hq hγb; nlinarith
      · -- γ − b ≤ 2γt + B
        have h2 := (hQr (2 * γ) hγ0).2; rw [hbal] at h2
        have hQ2 : Q q (2 * γ) ≤ Q q b + B := by linarith
        have hkQ : k * Q q (2 * γ) ≤ Q q (2 * γ) := by
          have := mul_le_mul_of_nonneg_right hk1 (Q_nonneg hq hγ0); linarith
        have hγb' : γ - b ≤ 2 * γ * t + B := by nlinarith
        have hQm := Q_mono hq hγb
        linarith
    have e1 : γ - k * Q q γ = (γ - Q q γ) + t * Q q γ := by rw [hkt]; ring
    have h3 : t * Q q γ ≤ t * γ := mul_le_mul_of_nonneg_left hQγ ht0
    nlinarith
  · -- hg
    have e1 : ∫ s in (2 * γ)..Y, q s = Q q Y - Q q (2 * γ) := (Q_sub hq _ _).symm
    rw [e1]
    have : Q q Y - Q q (2 * γ) ≤ B := by linarith
    have h0 : 0 ≤ Q q Y - Q q (2 * γ) := by linarith
    have := mul_le_mul_of_nonneg_right hk1 h0
    nlinarith

/-- `self_balance` for a threshold up to `L/16` -/
theorem self_balance_w (hμ : Col μ) (hq : Col q) {L b e : ℝ} (hL : 200 ≤ L) (hLa : L ≤ a)
    (hRF : RedFirst q (L / 2) b e) (he0 : 0 ≤ e) (he : e ≤ 1 / 100)
    (hb1 : 1 / 4 ≤ b) (hb2 : b ≤ L / 16) :
    ∃ γ, Q (rd a μ q) (2 * γ) = γ ∧ (1 - 1 / a) * (b - e) ≤ γ ∧ γ ≤ (b + e) / (1 - 2 / a) := by
  obtain ⟨hb0, hbY, hAB⟩ := hRF
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  set t := 1 / a with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 200 := by rw [ht, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have e2a : 2 / a = 2 * t := by rw [ht]; ring
  rw [e2a]
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hQr : ∀ x, 0 ≤ x → (1 - t) * Q q x ≤ Q (rd a μ q) x
      ∧ Q (rd a μ q) x ≤ t * x + (1 - t) * Q q x := by
    intro x hx
    have e := int_rd_split (a := a) hμ hq 0 x
    have hm0 : 0 ≤ ∫ s in (0:ℝ)..x, μ s := intervalIntegral.integral_nonneg hx (fun s _ => hμ.nonneg s)
    have hm1 : ∫ s in (0:ℝ)..x, μ s ≤ x := by
      have := Q_le hμ hx; unfold Q at this; exact this
    have hQ : Q (rd a μ q) x = (1 / a) * (∫ s in (0:ℝ)..x, μ s) + (1 - 1 / a) * Q q x := by
      unfold Q; exact e
    rw [hQ, ← ht]
    constructor
    · have := mul_nonneg ht0 hm0; linarith
    · have := mul_le_mul_of_nonneg_left hm1 ht0; linarith
  set t₁ := (1 - t) * (b - e) with ht₁
  set t₂ := (b + e) / (1 - 2 * t) with ht₂
  have h12t : 0 < 1 - 2 * t := by linarith
  have ht₂e : t₂ * (1 - 2 * t) = b + e := by rw [ht₂]; field_simp
  have hbt₂ : b + e ≤ t₂ := by
    have : (b + e) * (1 - 2 * t) ≤ b + e := by nlinarith
    rw [ht₂, le_div_iff₀ h12t]; linarith
  have ht₂1 : t₂ ≤ L / 10 := by rw [ht₂, div_le_iff₀ h12t]; nlinarith
  have hbt₁ : b ≤ 2 * t₁ := by rw [ht₁]; nlinarith
  have ht₁t₂ : t₁ ≤ t₂ := by rw [ht₁]; nlinarith
  have ht₁0 : 0 ≤ t₁ := by rw [ht₁]; nlinarith
  set f := fun x => Q (rd a μ q) (2 * x) - x with hf
  have hfc : Continuous f := ((continuous_Q hr).comp (continuous_const.mul continuous_id)).sub
    continuous_id
  -- f(t₁) ≥ 0
  have hf1 : 0 ≤ f t₁ := by
    simp only [hf]
    have h1 := (hQr (2 * t₁) (by linarith)).1
    have hm := Q_mono hq hbt₁
    have hA : b - e ≤ Q q b := by have := Q_mono hq hbY; linarith
    have : (1 - t) * (b - e) ≤ (1 - t) * Q q (2 * t₁) :=
      mul_le_mul_of_nonneg_left (hA.trans hm) (by linarith)
    rw [ht₁] at this ⊢; linarith
  -- f(t₂) ≤ 0
  have hf2 : f t₂ ≤ 0 := by
    simp only [hf]
    have h2 := (hQr (2 * t₂) (by linarith)).2
    have hY2 : 2 * t₂ ≤ L / 2 := by linarith
    have hQ : Q q (2 * t₂) ≤ Q q b + e := by
      have := Q_mono hq hY2
      have := Q_le hq hb0
      have : b - Q q b ≥ 0 := by linarith
      linarith
    have hQ0 : 0 ≤ Q q (2 * t₂) := Q_nonneg hq (by linarith)
    have hQb := Q_le hq hb0
    have hk : (1 - t) * Q q (2 * t₂) ≤ Q q (2 * t₂) := by nlinarith
    nlinarith
  obtain ⟨γ, hγ, hfγ⟩ := intermediate_value_Icc' ht₁t₂ hfc.continuousOn ⟨hf2, hf1⟩
  refine ⟨γ, ?_, hγ.1, hγ.2⟩
  simp only [hf] at hfγ; linarith

/-- **The self side of the second-order bound, from a red-first threshold.** If the self class
  is red-first on `[0, Λ/2]` (error `e ≤ 1/16384`), `JSelf < θ/(16a)` and `E_Λ(r₀) ≤ 1`, then it
  has a balanced point `γ ≥ 6/13`, and Proposition G′ holds at `γ` (with the half-red deficit
  when `γ < 1/2`). -/
theorem self_second_order_red (hμ : Col μ) (hq : Col q) (ha : 1048576 ≤ a) {Λ θ b e : ℝ}
    (hΛ : 4096 ≤ Λ) (hΛa : 2 * Λ ≤ a) (hΛ2 : 1024 * a ≤ Λ ^ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hRF : RedFirst q (Λ / 2) b e) (he : e ≤ 1 / 16384)
    (hJ : AxayCK.JSelf a Λ θ μ q < θ / (16 * a)) (hE : E Λ (rd a μ q) ≤ 1) :
    ∃ γ, Q (rd a μ q) (2 * γ) = γ ∧ 6 / 13 ≤ γ ∧
      (γ < 1 / 2 →
        γ ^ 2 / (a * (2 * Λ + 1))
            + (Λ / a) * ((1 - 2 / a) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / Λ) ^ 2 / 2)
          ≤ E Λ (rd a μ q)
            + (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ), μ (Λ * ω) * max (Pf (rd a μ q) ω) 0)
            + (Λ / a) * ∫ ω in (2 * γ)..1, (1 - μ (Λ * ω)) * max (-Pf (rd a μ q) ω) 0) ∧
      (1 / 2 ≤ γ →
        γ ^ 2 / (a * (2 * Λ + 1))
          ≤ E Λ (rd a μ q)
            + (Λ / a) * ∫ ω in (0:ℝ)..(γ / Λ), μ (Λ * ω) * max (Pf (rd a μ q) ω) 0) := by
  have ha0 : 0 < a := by linarith
  have hΛa' : Λ ≤ a := by linarith
  obtain ⟨hb1, hb2⟩ := AxayCK.self_window hμ hq ha hΛ hΛa hΛ2 hθ0 hθ1 hRF he hJ
  have he0 : 0 ≤ e := by
    obtain ⟨hb0, hbY, hAB⟩ := hRF
    have := Q_le hq hb0; have := Q_mono hq hbY; linarith
  obtain ⟨γ, hbal, hγ1, hγ2⟩ := self_balance_w hμ hq (by linarith) hΛa' hRF he0 (by linarith)
    (by linarith) hb2.le
  have hia : 1 / a ≤ 1 / 1048576 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hγlo : 6 / 13 ≤ γ := by
    have h1 : (1 - 1 / a) * (15 / 32 - 1 / 16384) ≤ (1 - 1 / a) * (b - e) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (6:ℝ) / 13 ≤ (1 - 1 / a) * (15 / 32 - 1 / 16384) := by nlinarith
    linarith
  have hγhi : γ ≤ Λ / 10 := by
    have h12 : 0 < 1 - 2 / a := by
      have : 2 / a = 2 * (1 / a) := by ring
      linarith
    have : (b + e) / (1 - 2 / a) ≤ Λ / 10 := by
      rw [div_le_iff₀ h12]
      have : 2 / a = 2 * (1 / a) := by ring
      nlinarith
    linarith
  obtain ⟨hY, hβ, hg, hG⟩ := self_struct_w hμ hq (by linarith) hΛa' hRF (by linarith) hbal
    (by linarith) hγhi
  refine ⟨γ, hbal, hγlo, fun hlt => ?_, fun hge => ?_⟩
  · exact self_G_lt_link hμ hq (by linarith) (by linarith) hΛa' (by linarith) hlt
      (by linarith) hbal hY hβ hg hG hE
  · exact self_G_ge_link hμ hq (by linarith) (by linarith) hΛa' (by linarith) hbal hY hβ hg

/-- the conclusion of `self_second_order_red`, as a proposition -/
def SelfG (a Λ : ℝ) (μ q : ℝ → ℝ) : Prop :=
  ∃ γ, Q (rd a μ q) (2 * γ) = γ ∧ 6 / 13 ≤ γ ∧
      (γ < 1 / 2 →
        γ ^ 2 / (a * (2 * Λ + 1))
            + (Λ / a) * ((1 - 2 / a) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / Λ) ^ 2 / 2)
          ≤ E Λ (rd a μ q)
            + (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ), μ (Λ * ω) * max (Pf (rd a μ q) ω) 0)
            + (Λ / a) * ∫ ω in (2 * γ)..1, (1 - μ (Λ * ω)) * max (-Pf (rd a μ q) ω) 0) ∧
      (1 / 2 ≤ γ →
        γ ^ 2 / (a * (2 * Λ + 1))
          ≤ E Λ (rd a μ q)
            + (Λ / a) * ∫ ω in (0:ℝ)..(γ / Λ), μ (Λ * ω) * max (Pf (rd a μ q) ω) 0)

/-- **The self side of the second-order bound.** If `E_Λ(r₀)` is tiny (so Lemma S gives a
  threshold with error `1/16384`) and `JSelf < θ/(16a)`, then Proposition G′ holds at a balanced
  point `γ ≥ 6/13`, for the colouring or for the colouring with every colour swapped. -/
theorem self_second_order (hμ : Col μ) (hq : Col q) (ha : 1048576 ≤ a) {Λ θ : ℝ}
    (hΛ : 4096 ≤ Λ) (hΛa : 2 * Λ ≤ a) (hΛ2 : 1024 * a ≤ Λ ^ 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hJ : AxayCK.JSelf a Λ θ μ q < θ / (16 * a))
    (hE : E Λ (rd a μ q) ≤ 9 / 68719476736) :
    SelfG a Λ μ q ∨ SelfG a Λ (fun y => 1 - μ y) (fun y => 1 - q y) := by
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set ε := 1 / (16384 * Λ) with hε
  have hε0 : 0 < ε := by positivity
  have heps : ε * Λ = 1 / 16384 := by rw [hε]; field_simp
  have hES : E Λ (rd a μ q) ≤ (9 / 16) * (ε ^ 2 / 16 * Λ ^ 2) := by
    have : (9 / 16) * (ε ^ 2 / 16 * Λ ^ 2) = 9 / 68719476736 := by
      have : ε ^ 2 * Λ ^ 2 = (1 / 16384) ^ 2 := by rw [← heps]; ring
      nlinarith
    linarith
  have hE1 : E Λ (rd a μ q) ≤ 1 := by linarith
  obtain ⟨b, hRF | hBF⟩ := self_lemmaS (by linarith) hμ hq hΛ0 hε0 hES
  · left
    rw [heps] at hRF
    exact self_second_order_red hμ hq ha hΛ hΛa hΛ2 hθ0 hθ1 hRF le_rfl hJ hE1
  · right
    rw [heps] at hBF
    have hRF := hBF.swap hq
    have hrs : rd a (fun y => 1 - μ y) (fun y => 1 - q y) = fun x => 1 - rd a μ q x :=
      funext (rd_swap μ q ha0.ne')
    have hE' : E Λ (rd a (fun y => 1 - μ y) (fun y => 1 - q y)) ≤ 1 := by
      rw [hrs, E_swap]; exact hE1
    have hJ' : AxayCK.JSelf a Λ θ (fun y => 1 - μ y) (fun y => 1 - q y) < θ / (16 * a) := by
      rw [AxayCK.JSelf_swap ha0.ne']; exact hJ
    exact self_second_order_red hμ.swap hq.swap ha hΛ hΛa hΛ2 hθ0 hθ1 hRF le_rfl hJ' hE'

end Asym
