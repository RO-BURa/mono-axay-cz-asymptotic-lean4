/-
  AxayCZ.EvenSelf — the two self classes of a near-optimal colouring (even c).
  For even `c = 2h` the self classes are `c` and `h`; their ledger is the cross term
  `JK(μ_c, q_c, μ_h, q_h, ν)`.  Lemma S applied to the pair gives a threshold for the
  AVERAGE `q̄ = (q_c + q_h)/2` on all of `[0, Λ/2]`; the local structure of the two classes
  orients it, and the averaged `rd` has a balance point `γ ∈ [2/5, 3/5]`.
  * `self_global2`: `JK ≤ M/(8Λ²)` ⇒ `q̄` red-first or blue-first on `[0, Λ/2]`, error `2M/Λ`.
  * `red_q_le`: red mass of `q` on `[u,v]` ≤ `(v−u)/a` + red mass of `rd a μ q`.
  * `avg_struct_of_rd`: local `rd` structure of both classes ⇒ local structure of `q̄`.
  * `even_branch`: the red-first branch (threshold `b`, balance point `γ`, `|γ − b|` small).
-/
import AxayCZ.AllCOddSelf
import AxayCZ.AllCEvenNear

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

/-- Global Lemma S for the pair of self classes. -/
theorem self_global2 {a : ℝ} {μ0 q0 μ1 q1 ρ : ℝ → ℝ} (ha : 4 ≤ a) (hμ0 : Col μ0) (hq0 : Col q0)
    (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ) {Λ M : ℝ}
    (hΛ : 0 < Λ) (hM : 1 ≤ M)
    (hJ : AxayCK.JK a Λ μ0 q0 μ1 q1 ρ ≤ M / (8 * Λ ^ 2)) :
    ∃ b, RedFirst (AxayC2.avg q0 q1) (Λ / 2) b (2 * M / Λ)
      ∨ BlueFirst (AxayC2.avg q0 q1) (Λ / 2) b (2 * M / Λ) := by
  have h1 := AxayCK.E2_le_two_J2K hμ0 hq0 hμ1 hq1 hρ (a := a) (Λ := Λ) ha hΛ.le le_rfl
  have hε : 0 < 2 * M / Λ ^ 2 := by positivity
  have hE : AxayC2.E2 Λ q0 q1 ≤ (2 * M / Λ ^ 2) ^ 2 / 16 * Λ ^ 2 := by
    have e : (2 * M / Λ ^ 2) ^ 2 / 16 * Λ ^ 2 = M ^ 2 / (4 * Λ ^ 2) := by field_simp; ring
    have e2 : 2 * (M / (8 * Λ ^ 2)) = M / (4 * Λ ^ 2) := by field_simp; ring
    have h3 : M / (4 * Λ ^ 2) ≤ M ^ 2 / (4 * Λ ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    rw [e]; linarith
  obtain ⟨b, hb⟩ := AxayC2.lemmaS2_explicit hε hΛ hq0 hq1 hE
  have e3 : 2 * M / Λ ^ 2 * Λ = 2 * M / Λ := by field_simp
  rw [e3] at hb
  exact ⟨b, hb⟩

/-- red mass of `q` is at most `(v−u)/a` plus red mass of `rd a μ q` -/
lemma red_q_le {a : ℝ} {μ q : ℝ → ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {u v : ℝ}
    (huv : u ≤ v) :
    Q q v - Q q u ≤ (v - u) / a + (Q (rd a μ q) v - Q (rd a μ q) u) := by
  have h := red_rd_le ha hμ.compl hq.compl huv
  rw [rd_compl] at h
  have hr := Col.rd ha hμ hq
  rw [Q_one_sub hr, Q_one_sub hr, Q_one_sub hq, Q_one_sub hq] at h
  linarith

lemma Q_zero' (r : ℝ → ℝ) : Q r 0 = 0 := by unfold Q; simp

/-- local `rd` structure of both classes gives the local structure of the average `q̄` -/
lemma avg_struct_of_rd {a B e : ℝ} {μ0 q0 μ1 q1 : ℝ → ℝ} (ha : 1 ≤ a) (hμ0 : Col μ0)
    (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hB0 : 0 ≤ B)
    (h0a : B - Q (rd a μ0 q0) B ≤ e) (h0b : Q (rd a μ0 q0) (2 * B) - Q (rd a μ0 q0) B ≤ e)
    (h1a : B - Q (rd a μ1 q1) B ≤ e) (h1b : Q (rd a μ1 q1) (2 * B) - Q (rd a μ1 q1) B ≤ e) :
    (B - Q (AxayC2.avg q0 q1) B) + (Q (AxayC2.avg q0 q1) (2 * B) - Q (AxayC2.avg q0 q1) B)
      ≤ 2 * (e + B / a) := by
  rw [AxayC2.Q_avg hq0 hq1, AxayC2.Q_avg hq0 hq1]
  have k0 := red_rd_le ha hμ0 hq0 hB0
  have k1 := red_rd_le ha hμ1 hq1 hB0
  have l0 := red_q_le ha hμ0 hq0 (show B ≤ 2 * B by linarith)
  have l1 := red_q_le ha hμ1 hq1 (show B ≤ 2 * B by linarith)
  rw [Q_zero', Q_zero'] at k0 k1
  have e1 : (B - 0) / a = B / a := by ring
  have e2 : (2 * B - B) / a = B / a := by ring
  rw [e1] at k0 k1; rw [e2] at l0 l1
  linarith

lemma rd_avg (a : ℝ) (μ0 q0 μ1 q1 : ℝ → ℝ) :
    rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1) = AxayC2.avg (rd a μ0 q0) (rd a μ1 q1) := by
  funext x; unfold rd AxayC2.avg; ring

lemma avg_compl (f g : ℝ → ℝ) :
    AxayC2.avg (fun y => 1 - f y) (fun y => 1 - g y) = fun y => 1 - AxayC2.avg f g y := by
  funext x; unfold AxayC2.avg; ring

/-- **The red-first branch for the pair of self classes.** -/
theorem even_branch {a : ℝ} {μ0 q0 μ1 q1 ρ : ℝ → ℝ} (ha : 4000 ≤ a) (hμ0 : Col μ0)
    (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ) {Λ M B e : ℝ}
    (hΛ : 8 ≤ Λ) (hM : 1 ≤ M) (hMΛ : 2 * M / Λ ≤ 1 / 1000)
    (hJ : AxayCK.JK a Λ μ0 q0 μ1 q1 ρ ≤ M / (8 * Λ ^ 2))
    (hB1 : 49 / 100 ≤ B) (hB2 : 2 * B ≤ 21 / 20) (he0 : 0 ≤ e) (he : e ≤ 1 / 100)
    (h0a : B - Q (rd a μ0 q0) B ≤ e) (h0b : Q (rd a μ0 q0) (2 * B) - Q (rd a μ0 q0) B ≤ e)
    (h1a : B - Q (rd a μ1 q1) B ≤ e) (h1b : Q (rd a μ1 q1) (2 * B) - Q (rd a μ1 q1) B ≤ e) :
    ∃ b γ, RedFirst (AxayC2.avg q0 q1) (Λ / 2) b (2 * M / Λ)
      ∧ b - B ≤ 2 * (e + B / a) + 2 * M / Λ ∧ B - b ≤ 2 * (e + B / a) + 2 * M / Λ
      ∧ Q (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) (2 * γ) = γ ∧ 2 / 5 ≤ γ ∧ γ ≤ 3 / 5
      ∧ b - (2 * (2 * M / Λ) + 2 * b / a) ≤ γ ∧ γ ≤ b + (2 * (2 * M / Λ) + 2 * b / a) := by
  have hΛ0 : 0 < Λ := by linarith
  have ha4 : 4 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hM0 : 0 ≤ 2 * M / Λ := by positivity
  have hq := AxayC2.Col.avg hq0 hq1
  have hμ := AxayC2.Col.avg hμ0 hμ1
  have hBa : B / a ≤ 1 / 4000 := by rw [div_le_iff₀ ha0]; nlinarith
  have hBa0 : 0 ≤ B / a := div_nonneg (by linarith) ha0.le
  have hS := avg_struct_of_rd ha1 hμ0 hq0 hμ1 hq1 (by linarith) h0a h0b h1a h1b
  obtain ⟨b, hb⟩ := self_global2 ha4 hμ0 hq0 hμ1 hq1 hρ hΛ0 hM hJ
  have h2BY : 2 * B ≤ Λ / 2 := by linarith
  have hBig : 2 * (e + B / a) + 2 * M / Λ < B := by linarith
  rcases hb with hRF | hBF
  · obtain ⟨hc1, hc2⟩ := orient_red_close hq (by linarith) h2BY hS hRF hBig
    have hb1 : 46 / 100 ≤ b := by linarith
    have hb2 : b ≤ 56 / 100 := by linarith
    have hba : b / a ≤ 1 / 4000 := by
      rw [div_le_iff₀ ha0]; nlinarith
    have hκb : 2 * (2 * (2 * M / Λ) + 2 * b / a) ≤ b := by
      have : 2 * b / a = 2 * (b / a) := by ring
      linarith
    have hκY : 2 * (b + (2 * (2 * M / Λ) + 2 * b / a)) ≤ Λ / 2 := by
      have : 2 * b / a = 2 * (b / a) := by ring
      linarith
    obtain ⟨γ, hγ, hγ1, hγ2⟩ := balance_point ha4 hμ hq hRF hκb hκY
    rw [rd_avg] at hγ
    have : 2 * b / a = 2 * (b / a) := by ring
    exact ⟨b, γ, hRF, hc1, hc2, hγ, by linarith, by linarith, hγ1, hγ2⟩
  · exact (orient_blue_false hq (by linarith) h2BY hS hBF hBig).elim

end AxayCO
