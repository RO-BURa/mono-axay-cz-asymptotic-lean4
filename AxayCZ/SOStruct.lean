/-
  AxayCZ.SOStruct — the structure conditions of the self-class Proposition G′ from the self
  class alone.

  * `E_q_le_E_rd`: (1 − 1/a)² E_X(q) ≤ E_X(rd a μ q); so a small T₀ = E_λ(r₀) makes E_λ(q₀) small
    and the c = 1 Lemma S (lemmaS_explicit) applies to the self class at length λ.
  * `self_struct`: if the self class is red-first on [0, λ/2] with L¹ error e ≤ 1/100 and its
    balanced point γ lies in [2/5, 1], then the hypotheses hY, hβ, hg, hG of `self_G_lt_far`
    hold (a ≥ L ≥ 200).
-/
import AxayCZ.SOLink

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

lemma E_q_le_E_rd (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {X : ℝ} (hX : 0 ≤ X) :
    (1 - 1 / a) ^ 2 * E X q ≤ E X (rd a μ q) := by
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have hk : 0 ≤ (1 - 1 / a) ^ 2 := sq_nonneg _
  unfold E
  rw [← intervalIntegral.integral_const_mul]
  have hmq : Measurable (fun ω => min (RR q ω) (BB q ω)) := (measurable_RR hq).min (measurable_BB hq)
  have hmr : Measurable (fun ω => min (RR (rd a μ q) ω) (BB (rd a μ q) ω)) :=
    (measurable_RR hr).min (measurable_BB hr)
  apply intervalIntegral.integral_mono_on hX
  · exact ii_of_bound_on (hmq.const_mul _) hX (C := (1 - 1 / a) ^ 2 * X) (fun ω hω => by
      have h0 : 0 ≤ min (RR q ω) (BB q ω) := le_min (RR_nonneg hq hω.1) (BB_nonneg hq hω.1)
      have h1 : min (RR q ω) (BB q ω) ≤ ω := (min_le_left _ _).trans (RR_le hq hω.1)
      rw [abs_of_nonneg (mul_nonneg hk h0)]
      exact mul_le_mul_of_nonneg_left (h1.trans hω.2) hk)
  · exact ii_of_bound_on hmr hX (C := X) (fun ω hω => by
      have h0 : 0 ≤ min (RR (rd a μ q) ω) (BB (rd a μ q) ω) :=
        le_min (RR_nonneg hr hω.1) (BB_nonneg hr hω.1)
      have h1 : min (RR (rd a μ q) ω) (BB (rd a μ q) ω) ≤ ω := (min_le_left _ _).trans (RR_le hr hω.1)
      rw [abs_of_nonneg h0]; linarith [hω.2])
  intro ω hω
  have hRR := RR_rd_ge ha hμ hq hω.1
  have hBB := BB_rd_ge ha hμ hq hω.1
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans hRR
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hk).trans hBB

/-- **Lemma S for the self class.** A small `E_L(rd a μ q)` makes `q` a threshold on `[0, L/2]`. -/
theorem self_lemmaS (ha : 4 ≤ a) (hμ : Col μ) (hq : Col q) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hE : E L (rd a μ q) ≤ (9 / 16) * (ε ^ 2 / 16 * L ^ 2)) :
    ∃ b, RedFirst q (L / 2) b (ε * L) ∨ BlueFirst q (L / 2) b (ε * L) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hk : 3 / 4 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 / 4 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    linarith
  have hk2 : 9 / 16 ≤ (1 - 1 / a) ^ 2 := by nlinarith
  have h1 := E_q_le_E_rd ha1 hμ hq hL.le
  have hEq0 : 0 ≤ E L q := by
    unfold E
    exact intervalIntegral.integral_nonneg hL.le (fun ω hω =>
      le_min (RR_nonneg hq hω.1) (BB_nonneg hq hω.1))
  have h2 : (9 / 16) * E L q ≤ (1 - 1 / a) ^ 2 * E L q := mul_le_mul_of_nonneg_right hk2 hEq0
  have hEq : E L q ≤ ε ^ 2 / 16 * L ^ 2 := by nlinarith
  exact lemmaS_explicit hε hL hq hEq

/-- **Structure conditions for the self class.** -/
theorem self_struct (hμ : Col μ) (hq : Col q) {L b e γ : ℝ} (hL : 200 ≤ L) (hLa : L ≤ a)
    (hRF : RedFirst q (L / 2) b e) (he : e ≤ 1 / 100)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ1 : 2 / 5 ≤ γ) (hγ2 : γ ≤ 1) :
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

/-- **A balanced point next to the threshold.** If the self class is red-first on `[0, L/2]`
  with threshold `b ∈ [1/4, 1]` and error `e ≤ 1/100`, it has a balanced point
  `γ ∈ [(1 − 1/a)(b − e), (b + e)/(1 − 2/a)]`. -/
theorem self_balance (hμ : Col μ) (hq : Col q) {L b e : ℝ} (hL : 200 ≤ L) (hLa : L ≤ a)
    (hRF : RedFirst q (L / 2) b e) (he0 : 0 ≤ e) (he : e ≤ 1 / 100)
    (hb1 : 1 / 4 ≤ b) (hb2 : b ≤ 1) :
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
  have ht₂1 : t₂ ≤ 2 := by rw [ht₂, div_le_iff₀ h12t]; nlinarith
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

/-- **Self-class Proposition G′ from the threshold structure** (`γ < 1/2`): only the red-first
  structure of the self class on `[0, λ/2]`, a balanced point `γ ∈ [2/5, 1/2)` with `δ ≤ γ/12`,
  and `E_λ(r₀) ≤ 1` are assumed. -/
theorem self_G_lt_struct (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L b e γ : ℝ} (hL : 200 ≤ L)
    (hLa : L ≤ a) (hRF : RedFirst q (L / 2) b e) (he : e ≤ 1 / 100)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ1 : 2 / 5 ≤ γ) (hγ2 : γ < 1 / 2)
    (hδ : 1 / 2 - γ ≤ γ / 12) (hE : E L (rd a μ q) ≤ 1) :
    γ ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / L) ^ 2 / 2)
      ≤ E L (rd a μ q)
        + (L / a) * (∫ ω in (0:ℝ)..(γ / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0)
        + (L / a) * ∫ ω in (2 * γ)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  obtain ⟨hY, hβ, hg, hG⟩ := self_struct hμ hq hL hLa hRF he hbal hγ1 (by linarith)
  exact self_G_lt_link hμ hq ha hL hLa hγ1 hγ2 hδ hbal hY hβ hg hG hE

/-- the same for `γ ∈ [2/5, 1]` without the deficit -/
theorem self_G_ge_struct (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L b e γ : ℝ} (hL : 200 ≤ L)
    (hLa : L ≤ a) (hRF : RedFirst q (L / 2) b e) (he : e ≤ 1 / 100)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ1 : 2 / 5 ≤ γ) (hγ2 : γ ≤ 1) :
    γ ^ 2 / (a * (2 * L + 1))
      ≤ E L (rd a μ q) + (L / a) * ∫ ω in (0:ℝ)..(γ / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0 := by
  obtain ⟨hY, hβ, hg, hG⟩ := self_struct hμ hq hL hLa hRF he hbal hγ1 hγ2
  exact self_G_ge_link hμ hq ha (by linarith) hLa hγ1 hbal hY hβ hg

end Asym
