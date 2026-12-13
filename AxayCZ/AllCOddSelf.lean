/-
  AxayCZ.AllCOddSelf — the self class of a near-optimal colouring, globally.

  * `self_global`: if the self-class ledger is `JK ≤ M/(8Λ²)` (`M ≥ 1`), then the self colour
    is a threshold on all of `[0, Λ/2]` (red-first or blue-first) with L¹ error `2M/Λ`
    (Lemma S at the full length `X = Λ`).  This replaces the coarse assumption (P1): every
    use of (P1) in the second-order argument goes through `X_ge_redfirst` on `[0, Λ/2]`.
  * `orient_blue_false`, `orient_red_close`: a local red-first threshold `B` on `[0, 2B]`
    (error `δ`) is incompatible with a blue-first threshold on `[0, Y]` (error `e`) once
    `B > δ + e`, and a red-first threshold `b` on `[0, Y]` lies within `δ + e` of `B`.
  * `balance_point`: a red-first threshold `b` (error `e`) has a balance point `γ`,
    `Q (rd a μ q) (2γ) = γ`, with `|γ − b| ≤ 2e + 2b/a`.  This gives (P5).
-/
import AxayCZ.AllCOddNear

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

lemma E_eq_E2_self (X : ℝ) (q : ℝ → ℝ) : E X q = AxayC2.E2 X q q := by
  unfold E AxayC2.E2
  simp only [AxayC2.RR2, AxayC2.BB2]
  congr 1; funext ω; congr 1 <;> ring

/-- **Global Lemma S for the self class.** -/
theorem self_global (ha : 4 ≤ a) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) {Λ M : ℝ}
    (hΛ : 0 < Λ) (hM : 1 ≤ M)
    (hJ : AxayCK.JK a Λ μ q μ q ρ ≤ M / (8 * Λ ^ 2)) :
    ∃ b, RedFirst q (Λ / 2) b (2 * M / Λ) ∨ BlueFirst q (Λ / 2) b (2 * M / Λ) := by
  have h1 := AxayCK.E2_le_two_J2K hμ hq hμ hq hρ (a := a) (Λ := Λ) ha hΛ.le le_rfl
  have hε : 0 < 2 * M / Λ ^ 2 := by positivity
  have hE : AxayC2.E2 Λ q q ≤ (2 * M / Λ ^ 2) ^ 2 / 16 * Λ ^ 2 := by
    have e : (2 * M / Λ ^ 2) ^ 2 / 16 * Λ ^ 2 = M ^ 2 / (4 * Λ ^ 2) := by field_simp; ring
    have e2 : 2 * (M / (8 * Λ ^ 2)) = M / (4 * Λ ^ 2) := by field_simp; ring
    have h3 : M / (4 * Λ ^ 2) ≤ M ^ 2 / (4 * Λ ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    rw [e]; linarith
  obtain ⟨b, hb⟩ := AxayC2.lemmaS2_explicit hε hΛ hq hq hE
  have e3 : 2 * M / Λ ^ 2 * Λ = 2 * M / Λ := by field_simp
  rw [avg_self_fun, e3] at hb
  exact ⟨b, hb⟩

/-- A local red-first threshold is incompatible with a global blue-first one. -/
theorem orient_blue_false (hq : Col q) {B δ Y b e : ℝ} (hB0 : 0 ≤ B) (h2B : 2 * B ≤ Y)
    (hS : (B - Q q B) + (Q q (2 * B) - Q q B) ≤ δ) (hBF : BlueFirst q Y b e)
    (hBig : δ + e < B) : False := by
  obtain ⟨hb0, hbY, hbe⟩ := hBF
  have hrB := Q_mono hq (show B ≤ 2 * B by linarith)
  have hbB := blue_mono hq (show B ≤ 2 * B by linarith)
  have hr0 := Q_nonneg hq hb0
  rcases le_total b B with h | h
  · -- blue on [B, 2B] ⊂ [b, Y]
    have k1 := blue_mono hq h
    have k2 := blue_mono hq h2B
    have k3 : Q q B - Q q B ≤ 0 := by linarith
    have hQB := Q_lip hq (show B ≤ 2 * B by linarith)
    have hQb := Q_le hq hb0
    -- (Y − b) − (QY − Qb) ≥ (2B − B) − (Q 2B − Q B)
    have : (2 * B - B) - (Q q (2 * B) - Q q B) ≤ (Y - b) - (Q q Y - Q q b) := by linarith
    have hBl : B - Q q B ≥ 0 := by linarith [Q_le hq hB0]
    linarith
  · -- red on [0, B] ≤ Q q b
    have := Q_mono hq h
    have hBl : 0 ≤ (Y - b) - (Q q Y - Q q b) := by linarith [Q_lip hq hbY]
    have hQ2 : 0 ≤ Q q (2 * B) - Q q B := by linarith
    linarith

/-- A global red-first threshold sits next to the local one. -/
theorem orient_red_close (hq : Col q) {B δ Y b e : ℝ} (hB0 : 0 ≤ B) (h2B : 2 * B ≤ Y)
    (hS : (B - Q q B) + (Q q (2 * B) - Q q B) ≤ δ) (hRF : RedFirst q Y b e)
    (hBig : δ + e < B) :
    b - B ≤ δ + e ∧ B - b ≤ δ + e := by
  obtain ⟨hb0, hbY, hbe⟩ := hRF
  have hbl0 : 0 ≤ b - Q q b := by linarith [Q_le hq hb0]
  have hBl0 : 0 ≤ B - Q q B := by linarith [Q_le hq hB0]
  have hr2 : 0 ≤ Q q (2 * B) - Q q B := by linarith [Q_mono hq (show B ≤ 2 * B by linarith)]
  have hrY : 0 ≤ Q q Y - Q q b := by linarith [Q_mono hq hbY]
  constructor
  · rcases le_total b (2 * B) with h | h
    · rcases le_total b B with h' | h'
      · linarith
      · -- b ∈ [B, 2B]: b − B = blue + red on [B, b]
        have k1 := blue_mono hq h'
        have k2 := Q_mono hq h
        -- red on [B,b] ≤ Q 2B − Q B, blue on [B,b] ≤ b − Q b
        have : (b - B) - (Q q b - Q q B) ≤ b - Q q b := by linarith
        linarith
    · -- b ≥ 2B: blue on [B, 2B] ≤ blue on [0, b]
      have k1 := blue_mono hq h
      have : (2 * B - Q q (2 * B)) ≤ b - Q q b := k1
      -- then B ≤ δ + e
      have hB : B ≤ δ + e := by linarith
      linarith
  · rcases le_total B b with h | h
    · linarith
    · -- b < B: red on [b, B] ≤ Q Y − Q b
      have k1 := Q_mono hq (show B ≤ Y by linarith)
      have : B - b ≤ (B - Q q B) + (Q q B - Q q b) := by linarith
      linarith

/-- **Balance point near a red-first threshold** (this gives (P5)). -/
theorem balance_point (ha : 4 ≤ a) (hμ : Col μ) (hq : Col q) {Y b e : ℝ}
    (hRF : RedFirst q Y b e) (hκb : 2 * (2 * e + 2 * b / a) ≤ b)
    (hκY : 2 * (b + (2 * e + 2 * b / a)) ≤ Y) :
    ∃ γ, Q (rd a μ q) (2 * γ) = γ ∧ b - (2 * e + 2 * b / a) ≤ γ ∧ γ ≤ b + (2 * e + 2 * b / a) := by
  obtain ⟨hb0, hbY, hbe⟩ := hRF
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  set κ := 2 * e + 2 * b / a with hκ
  have hba : 0 ≤ b / a := by positivity
  have hbl0 : 0 ≤ b - Q q b := by linarith [Q_le hq hb0]
  have hrY : 0 ≤ Q q Y - Q q b := by linarith [Q_mono hq hbY]
  have he0 : 0 ≤ e := by linarith
  have hκ0 : 0 ≤ κ := by positivity
  have hφc : Continuous (fun t => Q (rd a μ q) (2 * t) - t) :=
    ((continuous_Q hr).comp (continuous_const.mul continuous_id)).sub continuous_id
  have hφlo : 0 ≤ Q (rd a μ q) (2 * (b - κ)) - (b - κ) := by
    have h1 := Q_mono hr (show b ≤ 2 * (b - κ) by linarith)
    have h2 := blue_rd_le ha1 hμ hq hb0
    have h3 : e + b / a ≤ κ := by
      have : 2 * b / a = 2 * (b / a) := by ring
      linarith
    linarith
  have hφhi : Q (rd a μ q) (2 * (b + κ)) - (b + κ) ≤ 0 := by
    have h1 := red_rd_le ha1 hμ hq (show b ≤ 2 * (b + κ) by linarith)
    have h2 : Q q (2 * (b + κ)) - Q q b ≤ e := by
      have := Q_mono hq (show 2 * (b + κ) ≤ Y by linarith)
      linarith
    have h3 := Q_le hr hb0
    have h4 : (2 * (b + κ) - b) / a ≤ κ - e := by
      have e1 : (2 * (b + κ) - b) / a = (b + 2 * κ) / a := by ring
      have e2 : κ - e = e + 2 * (b / a) := by rw [hκ]; ring
      have h5 : (b + 2 * κ) / a ≤ (2 * b) / a := div_le_div_of_nonneg_right (by linarith) ha0.le
      have e3 : (2 * b) / a = 2 * (b / a) := by ring
      rw [e1, e2]; linarith
    linarith
  obtain ⟨γ, hγI, hφ0⟩ := intermediate_value_Icc' (f := fun t => Q (rd a μ q) (2 * t) - t)
    (show b - κ ≤ b + κ by linarith) hφc.continuousOn ⟨hφhi, hφlo⟩
  refine ⟨γ, ?_, hγI.1, hγI.2⟩
  simp only at hφ0; linarith

end AxayCO
