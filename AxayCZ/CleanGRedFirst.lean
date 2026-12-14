/-
  AxayCZ.CleanGRedFirst — the self-class weight from a red-first threshold.
  Prepared with an AI Assistant.

  `AllCOddSelf.self_global` gives a near-optimal colouring's self colour `q` as a red-first
  threshold `b` on `[0, Λ/2]` with L¹ error `e = 2M/Λ`.  Here that threshold is turned into the
  self-class loss used by `CleanGSelf`: with `κ = 2(e + b/a + (1/2 − b)₊)`,
  `2 Q(rd a μ q)(ω) ≥ ω − min(ω, κ)` on `[0, 1]` (`self_sigma_redfirst`), so
  `G(ω) ≥ −min(ω, κ) − Σ_j β_j` (`GallF_ge_redfirst`).  When `b ≥ 1/2` the weight is
  `O(e + 1/a)`; when `b < 1/2` the extra term is `2(1/2 − b)`, which is `O(c²/a)` in Case A
  (`|γ − b| ≤ 9c²/a`, `AllCOddCaseC.odd_near_gb`).
  `self_weight_near` packages this for the red-first branch of `AllCOddCaseC2.odd_near_gb2`
  (error `4c²/a`, `b ≤ 53/100`): with `δ ≥ 1/2 − γ`, the weight is `κ = 2(13c²/a + 1/a + δ)`.
-/
import AxayCZ.CleanGSelf

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

/-- `t ↦ t − Q q t` is monotone -/
lemma sub_Q_mono_g {q : ℝ → ℝ} (hq : Col q) {t b : ℝ} (htb : t ≤ b) :
    t - Q q t ≤ b - Q q b := by
  have hsplit : Q q b = Q q t + ∫ s in t..b, q s := by
    unfold Q; rw [intervalIntegral.integral_add_adjacent_intervals (ii_col hq _ _) (ii_col hq _ _)]
  have hle : ∫ s in t..b, q s ≤ ∫ s in t..b, (1:ℝ) :=
    intervalIntegral.integral_mono_on htb (ii_col hq _ _) intervalIntegrable_const
      (fun s _ => hq.le_one s)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
  linarith

/-- below a red-first threshold the class density keeps up with `t` up to `e + b/a` -/
lemma Q_rd_ge_redfirst {a : ℝ} (ha : 1 ≤ a) {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q)
    {Y b e : ℝ} (hRF : RedFirst q Y b e) {t : ℝ} (ht0 : 0 ≤ t) (htb : t ≤ b) :
    t - (e + b / a) ≤ Q (rd a μ q) t := by
  obtain ⟨hb0, hbY, he⟩ := hRF
  have ha0 : 0 < a := by linarith
  have hQYb : 0 ≤ Q q Y - Q q b := by
    -- the second summand of the error is nonnegative because `b ≤ Y`, so `b − Q q b ≤ e`
    exact sub_nonneg.2 (Q_mono hq hbY)
  have hb : b - Q q b ≤ e := by linarith
  have hm := sub_Q_mono_g hq htb
  have e1 : Q (rd a μ q) t = (1 / a) * Q μ t + (1 - 1 / a) * Q q t := by
    unfold Q
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
    apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring
  have hQμ : 0 ≤ Q μ t := Q_nonneg hμ ht0
  have hQq : 0 ≤ Q q t := Q_nonneg hq ht0
  have hia : 0 ≤ 1 / a := by positivity
  have hia1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hQqt : Q q t ≤ t := by
    have hle : ∫ s in (0:ℝ)..t, q s ≤ ∫ s in (0:ℝ)..t, (1:ℝ) :=
      intervalIntegral.integral_mono_on ht0 (ii_col hq _ _) intervalIntegrable_const
        (fun s _ => hq.le_one s)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    unfold Q; exact hle
  have hbt : t / a ≤ b / a := div_le_div_of_nonneg_right htb ha0.le
  have e2 : (1 / a) * Q q t ≤ t / a := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hQqt ha0.le
  rw [e1]
  nlinarith

/-- **the self-class loss from a red-first threshold** -/
lemma self_sigma_redfirst {a : ℝ} (ha : 1 ≤ a) {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q)
    {Y b e : ℝ} (hRF : RedFirst q Y b e) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ω - min ω (2 * (e + b / a + max 0 (1 / 2 - b))) ≤ 2 * Q (rd a μ q) ω := by
  have hb0 : 0 ≤ b := hRF.1
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  rcases le_total b (1 / 2) with hb | hb
  · have hmx : max 0 (1 / 2 - b) = 1 / 2 - b := max_eq_right (by linarith)
    rw [hmx]
    exact self_sigma_caseA hr hb0 hb hω0 hω1
      (fun t ht => Q_rd_ge_redfirst ha hμ hq hRF ht.1 ht.2)
  · have hmx : max 0 (1 / 2 - b) = 0 := max_eq_left (by linarith)
    have h := self_sigma_caseA hr (γ := 1 / 2) (β := e + b / a) (by norm_num) le_rfl hω0 hω1
      (fun t ht => Q_rd_ge_redfirst ha hμ hq hRF ht.1 (le_trans ht.2 hb))
    rw [hmx]; simpa using h

/-- **`G` from a red-first self class**: the weight is `min(ω, κ)` plus the pair losses -/
lemma GallF_ge_redfirst {a : ℝ} (ha : 1 ≤ a) {c : ℕ} (hc : 1 ≤ c) {r : ℕ → ℝ → ℝ}
    (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q)
    (hself : r c = rd a μ q) {Y b e : ℝ} (hRF : RedFirst q Y b e) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ 1) (β : ℕ → ℝ)
    (hβ : ∀ j ∈ Finset.Ico 1 c, ω - β j ≤ Q (r j) ω + Q (r (c - j)) ω) :
    -(min ω (2 * (e + b / a + max 0 (1 / 2 - b)))) - ∑ j ∈ Finset.Ico 1 c, β j
      ≤ GallF c r ω := by
  apply GallF_ge_self hr hc β _ hβ
  rw [hself]; exact self_sigma_redfirst ha hμ hq hRF hω0 hω1

/-- monotonicity of the loss in `κ` -/
lemma sub_min_mono {ω κ κ' : ℝ} (h : κ ≤ κ') : ω - min ω κ' ≤ ω - min ω κ := by
  have := min_le_min_left ω h; linarith

/-- **the self-class weight of a near-optimal colouring in Case A** (red-first branch of
    `AllCOddCaseC2.odd_near_gb2`, `δ ≥ 1/2 − γ`): `2 Q r_c(ω) ≥ ω − min(ω, 2(13c²/a + 1/a + δ))` -/
theorem self_weight_near {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c) {μ q : ℝ → ℝ} (hμ : Col μ)
    (hq : Col q) {b γ δ : ℝ} (hRF : RedFirst q (a / c / 2) b (2 * (2 * c) / (a / c)))
    (hγb : γ - b ≤ 9 * c ^ 2 / a) (hb53 : b ≤ 53 / 100) (hδ0 : 0 ≤ δ) (hδ : 1 / 2 - γ ≤ δ)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ω - min ω (2 * (13 * c ^ 2 / a + 1 / a + δ)) ≤ 2 * Q (rd a μ q) ω := by
  have ha0 : 0 < a := by linarith
  refine le_trans (sub_min_mono ?_) (self_sigma_redfirst ha hμ hq hRF hω0 hω1)
  have he : 2 * (2 * c) / (a / c) = 4 * c ^ 2 / a := by field_simp; ring
  have hba : b / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
  have hc2 : 0 ≤ 9 * c ^ 2 / a := by positivity
  have hmx : max 0 (1 / 2 - b) ≤ δ + 9 * c ^ 2 / a := max_le (by linarith) (by linarith)
  have e13 : 13 * c ^ 2 / a = 4 * c ^ 2 / a + 9 * c ^ 2 / a := by ring
  rw [he, e13]
  linarith

end AxayCO
