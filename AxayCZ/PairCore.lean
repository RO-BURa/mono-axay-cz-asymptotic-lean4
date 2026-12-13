/-
  AxayCZ.PairCore — the core inequality of the pair lemma P3: all pieces put together
  for given case choices (`θ`, `b`, the blue-pair density `Yf`, the free length `L`).
-/
import AxayCZ.PairCost

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {f g μ : ℝ → ℝ}

lemma ii_RRx_on (hf : Col f) (hg : Col g) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (RRx f g) volume u v :=
  ii_of_bound_on (measurable_RRx hf hg) huv (C := v) (fun ω hω => by
    rw [abs_of_nonneg (RRx_nonneg hf hg (hu.trans hω.1))]
    exact (RRx_le hf hg (hu.trans hω.1)).trans hω.2)

lemma Q_cutF_le_Q (hf : Col f) {σ y : ℝ} (hσ : 0 ≤ σ) (hy : 0 ≤ y) :
    Q (cutF σ f) y ≤ Q f σ := by
  rcases le_total y σ with h | h
  · rw [Q_cutF_le hσ hy h]; exact Q_mono hf h
  · rw [Q_cutF_ge hf hσ h]

lemma Col.smul' {q : ℝ → ℝ} (hq : Col q) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Col (fun x => α * q x) where
  meas := measurable_const.mul hq.meas
  nonneg := fun x => mul_nonneg h0 (hq.nonneg x)
  le_one := fun x => by nlinarith [hq.nonneg x, hq.le_one x]

/-- `A_bound` allowing the empty case `x = 0` -/
theorem A_bound' (hμ : Col μ) (hg : Col g) {P : ℝ → ℝ} (hPm : Measurable P)
    {Λ σ t s x δ κ θ β : ℝ} (hΛ : 0 < Λ) (hσ0 : 0 ≤ σ) (hx0 : 0 ≤ x) (hxσ : x ≤ Λ * σ)
    (ht : 0 ≤ t) (hxs : x ≤ s - t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hκδ : 3 * σ ≤ κ * δ * Λ)
    (hP : ∀ ω ∈ Icc 0 σ, 0 ≤ P ω ∧ P ω ≤ 3 * ω ∧ (1 + 2 * θ) * ω - 2 * β ≤ P ω)
    (hm : x = 0 ∨ ∀ ξ ∈ Icc 0 x, δ ≤ Q g (s - ξ) - Q g t) :
    (1 + 2 * θ) * x ^ 2 / 2 - 2 * Λ * β * x
      ≤ Λ ^ 2 * ((∫ ω in (0:ℝ)..σ, μ (Λ * ω) * P ω)
        + κ * ∫ ω in t..s, RRx (fun y => 1 - μ y) g ω) := by
  rcases hm with h0 | hm
  · subst h0
    have i1 : 0 ≤ ∫ ω in (0:ℝ)..σ, μ (Λ * ω) * P ω :=
      intervalIntegral.integral_nonneg hσ0 (fun ω hω => mul_nonneg (hμ.nonneg _) (hP ω hω).1)
    have i2 : 0 ≤ ∫ ω in t..s, RRx (fun y => 1 - μ y) g ω :=
      intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
        RRx_nonneg hμ.compl hg (ht.trans hω.1))
    have : 0 ≤ Λ ^ 2 * ((∫ ω in (0:ℝ)..σ, μ (Λ * ω) * P ω)
        + κ * ∫ ω in t..s, RRx (fun y => 1 - μ y) g ω) := by positivity
    simpa using this
  · exact A_bound hμ hg hPm hΛ hσ0 hx0 hxσ ht hxs hθ0 hθ1 hβ hκ hκδ hP hm

lemma int_shift_lin (S e L : ℝ) : ∫ ω in S..(S + L), (ω - S - 2 * e) = L ^ 2 / 2 - 2 * e * L := by
  have h := intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 * u + (-2 * e))
    (a := S) (b := S + L) S
  simp only [sub_self, add_sub_cancel_left] at h
  have e1 : (fun ω : ℝ => ω - S - 2 * e) = fun ω => 1 * (ω - S) + (-2 * e) := by
    funext ω; ring
  rw [e1, h, int_lin]; ring

variable {μj μk ν qj qk rc : ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **core inequality of P3** for given case choices -/
theorem P3_core (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hrc : Col rc) {a Λ c B e t δ : ℝ} (ha : 12 ≤ a) (hc2 : 2 ≤ c) (hΛ8 : 8 ≤ Λ) (hB : 0 < B)
    (he : 0 ≤ e) (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (h1 : 8 * (2 * B / Λ) ≤ t) (h2 : 16 * B / a + 4 * e ≤ t) (h3 : t + 2 * B / Λ + e ≤ B / 2)
    (h4 : 3 * (2 * B / Λ) ≤ 4 * (1 / a) * (1 - 1 / a) * δ * Λ) (hσ1 : 2 * B / Λ ≤ 1)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxs : x ≤ 2 * B - 2 * t) (hy0 : 0 ≤ y) (hys : y ≤ 2 * B - 2 * t)
    (hmx : x = 0 ∨ ∀ ξ ∈ Icc 0 x,
      δ ≤ Q (fun z => 1 - qk z) (2 * B - t - ξ) - Q (fun z => 1 - qk z) t)
    (hmy : y = 0 ∨ ∀ ξ ∈ Icc 0 y,
      δ ≤ Q (fun z => 1 - qj z) (2 * B - t - ξ) - Q (fun z => 1 - qj z) t)
    {θ b : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb : 0 ≤ b)
    (hφ : ∀ ω ∈ Icc 0 (2 * B / Λ), θ * ω - b ≤ RRx (rd a μj qj) (rd a μk qk) ω)
    {Yf : ℝ → ℝ} (hYm : Measurable Yf)
    (hY : ∀ ω ∈ Icc t (2 * B - t), 0 ≤ Yf ω ∧ Yf ω ≤ 2 * (2 * B / Λ)
      ∧ Yf ω ≤ 2 * (1 - 1 / a) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω)
    {L : ℝ} (hL0 : 0 ≤ L) (hLΛ : 2 * B + L ≤ Λ) (hLB : L ≤ B)
    (hFr : ∀ ω ∈ Icc (2 * B) (2 * B + L), ω - 2 * B ≤ 2 * RRx (rd a μj qj) (rd a μk qk) ω) :
    (1 + 2 * θ) * (x ^ 2 + y ^ 2) / 2 - 2 * Λ * b * (x + y)
      + 2 * Λ ^ 2 * (∫ ω in t..(2 * B - t), Yf ω) + Λ ^ 2 * (L ^ 2 - 4 * e * L)
      ≤ Λ ^ 2 * (c * LP Λ c μj μk ν rc (rd a μj qj) (rd a μk qk)) := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set w := 1 / a with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 / 12 := by rw [hw]; exact one_div_le_one_div_of_le (by norm_num) ha
  set σ := 2 * B / Λ with hσ
  set s := 2 * B - t with hs
  have hσ0 : 0 ≤ σ := by positivity
  have ht0 : 0 ≤ t := by linarith
  have hσt : σ ≤ t := by linarith
  have hσB : σ ≤ B := by
    rw [hσ, div_le_iff₀ hΛ0]; nlinarith
  have hts : t ≤ s := by rw [hs]; linarith
  have hΛσ : Λ * σ = 2 * B := by rw [hσ]; field_simp
  have hrj := Col.rd ha1 hμj hqj
  have hrk := Col.rd ha1 hμk hqk
  set rj := rd a μj qj
  set rk := rd a μk qk
  have hbc := hrc.compl
  have hcut := hbc.cutF σ
  set β₀ := σ - Q rc σ with hβ₀
  have hβ₀0 : 0 ≤ β₀ := by have := Q_le hrc hσ0; linarith
  have hβ₀e : β₀ ≤ e := by have := blue_mono hrc hσB; linarith
  -- the pieces
  set R1 := RRx (fun z => 1 - μj z) (fun z => 1 - qk z)
  set R2 := RRx (fun z => 1 - μk z) (fun z => 1 - qj z)
  set Zf := RRx (cutF σ (fun z => 1 - rc z)) (fun z => 1 - rc z)
  set Mid : ℝ → ℝ := fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω) + Zf ω + Yf ω
  set Fr : ℝ → ℝ := fun ω => ω - 2 * B - 2 * e
  set P : ℝ → ℝ := fun ω => RR rc ω + 2 * RRx rj rk ω
  have iR1 : IntervalIntegrable R1 volume t s := ii_RRx_on hμj.compl hqk.compl ht0 hts
  have iR2 : IntervalIntegrable R2 volume t s := ii_RRx_on hμk.compl hqj.compl ht0 hts
  have iZ : IntervalIntegrable Zf volume t s := ii_RRx_on hcut hbc ht0 hts
  have iY : IntervalIntegrable Yf volume t s :=
    ii_of_bound_on hYm hts (C := 2 * σ) (fun ω hω => by
      rw [abs_of_nonneg (hY ω hω).1]; exact (hY ω hω).2.1)
  have iM : IntervalIntegrable Mid volume t s :=
    (((iR1.add iR2).const_mul _).add iZ).add iY
  have iF : IntervalIntegrable Fr volume (2 * B) (2 * B + L) :=
    ((continuous_id.sub continuous_const).sub continuous_const).intervalIntegrable _ _
  -- pointwise: middle
  have hM : ∀ ω ∈ Icc t s, Mid ω ≤ min (RR rc ω + 2 * RRx rj rk ω)
      (BB rc ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := ht0.trans hω.1
    have hωS : ω ≤ 2 * B := by linarith [hω.2]
    set m := min ω (2 * B - ω)
    have hm : t ≤ m := le_min hω.1 (by linarith [hω.2])
    have hRR := RR_mid hrc hS1 ω0 hωS
    have hψ := BBx_rd_ge ha1 hμj hqj hμk hqk ω0
    rw [RRx_comm (fun z => 1 - qj z) (fun z => 1 - μk z)] at hψ
    have hZB : Zf ω ≤ BB rc ω :=
      RRx_mono hcut hbc hbc hbc (fun z => cutF_le hbc σ z) (fun _ => le_rfl) ω0
    have hZe : Zf ω ≤ e := by
      have z1 := RRx_le_Q hcut hbc ω0
      have z2 := Q_cutF_le_Q hbc hσ0 ω0
      rw [Q_compl rc hrc σ] at z2
      linarith
    have r1 := RRx_le hμj.compl hqk.compl ω0
    have r2 := RRx_le hμk.compl hqj.compl ω0
    have r1' := RRx_nonneg hμj.compl hqk.compl ω0
    have r2' := RRx_nonneg hμk.compl hqj.compl ω0
    have hX : 2 * w * (1 - w) * (R1 ω + R2 ω) ≤ 8 * w * B := by
      have : R1 ω + R2 ω ≤ 4 * B := by
        change RRx (fun z => 1 - μj z) (fun z => 1 - qk z) ω
          + RRx (fun z => 1 - μk z) (fun z => 1 - qj z) ω ≤ 4 * B
        linarith
      have h0 : 0 ≤ R1 ω + R2 ω := add_nonneg r1' r2'
      calc 2 * w * (1 - w) * (R1 ω + R2 ω) ≤ 2 * w * 1 * (R1 ω + R2 ω) := by
            apply mul_le_mul_of_nonneg_right _ h0
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 8 * w * B := by nlinarith
    have hwB : 16 * w * B = 16 * B / a := by rw [hw]; ring
    have hY' := hY ω hω
    have hsplit := min_split (A := RR rc ω) (X := 2 * w * (1 - w) * (R1 ω + R2 ω)) (Z := Zf ω)
      (Y := 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) (cap := m / 4)
      (by nlinarith) (by nlinarith)
    have hYc : Yf ω ≤ min (m / 4) (2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) :=
      le_min (by linarith [hY'.2.1]) hY'.2.2
    have hφ0 := RRx_nonneg hrj hrk ω0
    have hP : RR rc ω ≤ RR rc ω + 2 * RRx rj rk ω := by linarith
    have hN : 2 * w * (1 - w) * (R1 ω + R2 ω)
        + 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω + Zf ω
        ≤ BB rc ω + 2 * BBx rj rk ω := by
      change 2 * w * (1 - w) * (RRx (fun z => 1 - μj z) (fun z => 1 - qk z) ω
          + RRx (fun z => 1 - μk z) (fun z => 1 - qj z) ω)
        + 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω + Zf ω
        ≤ BB rc ω + 2 * BBx rj rk ω
      rw [hw]; linarith
    calc Mid ω = 2 * w * (1 - w) * (R1 ω + R2 ω) + Zf ω + Yf ω := rfl
      _ ≤ 2 * w * (1 - w) * (R1 ω + R2 ω) + Zf ω + min (m / 4)
            (2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) := by linarith
      _ ≤ min (RR rc ω) (2 * w * (1 - w) * (R1 ω + R2 ω)
            + 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω + Zf ω) := hsplit
      _ ≤ _ := min_le_min hP hN
  -- pointwise: free
  have hF : ∀ ω ∈ Icc (2 * B) (2 * B + L), Fr ω ≤ min (RR rc ω + 2 * RRx rj rk ω)
      (BB rc ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := by linarith [hω.1]
    have hBBf := BB_free hrc hS2 hB.le hω.1 (by linarith [hω.2])
    have h0 := RR_nonneg hrc ω0
    have hψ0 : 0 ≤ BBx rj rk ω := by have h := RRx_nonneg hrj.compl hrk.compl ω0; exact h
    have := hFr ω hω
    exact le_min (by simp only [Fr]; linarith) (by simp only [Fr]; linarith)
  have hmaster := master (Λ := Λ) (ν := ν) hc2 hμj hμk hν hrc hrj hrk hσ0 hσt hts
    (by rw [hs]; linarith) hL0 hLΛ hσ1 iM iF hM hF
  -- integrability of the tiny pieces
  have hPm : Measurable P := (measurable_RR hrc).add (measurable_const.mul (measurable_RRx hrj hrk))
  have hPb : ∀ ω ∈ Icc 0 σ, 0 ≤ P ω ∧ P ω ≤ 3 * ω ∧ (1 + 2 * θ) * ω - 2 * (β₀ + b) ≤ P ω := by
    intro ω hω
    have r0 := RR_nonneg hrc hω.1; have r1 := RR_le hrc hω.1
    have f0 := RRx_nonneg hrj hrk hω.1; have f1 := RRx_le hrj hrk hω.1
    have rb := AxayCK.RR_ge_blueK hrc hω.1 hω.2
    have := hφ ω hω
    refine ⟨by simp only [P]; linarith, by simp only [P]; linarith, ?_⟩
    simp only [P]; nlinarith
  have iT : ∀ {μ : ℝ → ℝ}, Col μ → IntervalIntegrable (fun ω => μ (Λ * ω) * P ω) volume 0 σ := by
    intro μ hμ
    refine ii_of_bound_on ((hμ.meas.comp (measurable_const_mul Λ)).mul hPm) hσ0 (C := 3 * σ)
      (fun ω hω => ?_)
    have h := hPb ω hω
    show |μ (Λ * ω) * P ω| ≤ _
    rw [abs_mul, abs_of_nonneg (hμ.nonneg _), abs_of_nonneg h.1]
    calc μ (Λ * ω) * P ω ≤ 1 * P ω := mul_le_mul_of_nonneg_right (hμ.le_one _) h.1
      _ ≤ 3 * σ := by linarith [h.2.1, hω.2]
  have eT : ∫ ω in (0:ℝ)..σ, (μj (Λ * ω) + μk (Λ * ω)) * (RR rc ω + 2 * RRx rj rk ω)
      = (∫ ω in (0:ℝ)..σ, μj (Λ * ω) * P ω) + ∫ ω in (0:ℝ)..σ, μk (Λ * ω) * P ω := by
    rw [← intervalIntegral.integral_add (iT hμj) (iT hμk)]
    congr 1; funext ω; simp only [P]; ring
  have i12 : IntervalIntegrable (fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω)) volume t s :=
    (iR1.add iR2).const_mul _
  have eM1 := intervalIntegral.integral_add (f := fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω) + Zf ω)
    (g := Yf) (i12.add iZ) iY
  have eM2 := intervalIntegral.integral_add (f := fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω))
    (g := Zf) i12 iZ
  have eM3 := intervalIntegral.integral_const_mul (a := t) (b := s) (μ := volume)
    (2 * w * (1 - w)) (fun ω => R1 ω + R2 ω)
  have eM4 := intervalIntegral.integral_add (f := R1) (g := R2) iR1 iR2
  have eM0 : (∫ ω in t..s, Mid ω)
      = ∫ ω in t..s, (2 * w * (1 - w) * (R1 ω + R2 ω) + Zf ω + Yf ω) := rfl
  have eM : ∫ ω in t..s, Mid ω
      = 2 * w * (1 - w) * ((∫ ω in t..s, R1 ω) + ∫ ω in t..s, R2 ω)
        + (∫ ω in t..s, Zf ω) + ∫ ω in t..s, Yf ω := by
    rw [eM0, eM1, eM2, eM3, eM4]
  have eF : ∫ ω in (2 * B)..(2 * B + L), Fr ω = L ^ 2 / 2 - 2 * e * L := int_shift_lin (2 * B) e L
  rw [eT, eM, eF] at hmaster
  -- the two multiple pieces
  have hκ : 0 ≤ 4 * w * (1 - w) := mul_nonneg (by positivity) (by linarith)
  have hβ : 0 ≤ β₀ + b := by linarith
  have Aj : (1 + 2 * θ) * x ^ 2 / 2 - 2 * Λ * (β₀ + b) * x
      ≤ Λ ^ 2 * ((∫ ω in (0:ℝ)..σ, μj (Λ * ω) * P ω) + 4 * w * (1 - w) * ∫ ω in t..s, R1 ω) := by
    have h := A_bound' hμj hqk.compl hPm hΛ0 hσ0 hx0 (by rw [hΛσ]; linarith) ht0
      (by rw [hs]; linarith) hθ0 hθ1 hβ hκ h4 hPb hmx
    exact h
  have Ak : (1 + 2 * θ) * y ^ 2 / 2 - 2 * Λ * (β₀ + b) * y
      ≤ Λ ^ 2 * ((∫ ω in (0:ℝ)..σ, μk (Λ * ω) * P ω) + 4 * w * (1 - w) * ∫ ω in t..s, R2 ω) := by
    have h := A_bound' hμk hqj.compl hPm hΛ0 hσ0 hy0 (by rw [hΛσ]; linarith) ht0
      (by rw [hs]; linarith) hθ0 hθ1 hβ hκ h4 hPb hmy
    exact h
  -- the small-blue piece
  have hZ := int_Z hrc (t := t) (s := s) (σ := σ) ht0 hσ0 (by rw [hs]; linarith)
  have q1 := Q_mono hrc (show s - σ ≤ 2 * B by rw [hs]; linarith)
  have q2 := Q_lip hrc (show t ≤ B by linarith)
  have hD : B / 2 ≤ (s - σ - Q rc (s - σ)) - (t - Q rc t) := by rw [hs] at *; linarith
  have kZ : β₀ * (B / 2) ≤ ∫ ω in t..s, Zf ω :=
    le_trans (mul_le_mul_of_nonneg_left hD hβ₀0) hZ
  have kL : 2 * Λ * β₀ * (x + y) ≤ Λ ^ 2 * β₀ * B := by
    have hq0 : 8 * B ≤ Λ * B := mul_le_mul_of_nonneg_right hΛ8 hB.le
    have hq : 2 * (x + y) ≤ Λ * B := by linarith
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg hΛ0.le hβ₀0)
    have e1 : Λ * β₀ * (2 * (x + y)) = 2 * Λ * β₀ * (x + y) := by ring
    have e2 : Λ * β₀ * (Λ * B) = Λ ^ 2 * β₀ * B := by ring
    linarith
  have hm2 := mul_le_mul_of_nonneg_left hmaster (sq_nonneg Λ)
  have kZ2 := mul_le_mul_of_nonneg_left kZ (sq_nonneg Λ)
  clear_value R1 R2 Zf Mid Fr P rj rk
  linarith

end AxayCO
