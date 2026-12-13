/-
  AxayCZ.PairCoreE — the master inequality and the core inequality of the pair lemma for
  **even** `c`: the self part of the ledger is `RR r0 + RR r1` (two self-paired classes),
  and every piece of the odd proof is paid twice.
-/
import AxayCZ.PairLedgerE
import AxayCZ.PairP3

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {Λ c : ℝ} {μj μk ν r0 r1 rj rk : ℝ → ℝ}

/-- `c · costPe ≥ 2 min(SR + 2φ, SB + 2ψ)` for every sum (`c ≥ 2`) -/
lemma costPe_G (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (h0 : Col r0)
    (h1 : Col r1) (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) :
    2 * min (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω) (BB r0 ω + BB r1 ω + 2 * BBx rj rk ω)
      ≤ c * costPe Λ c μj μk ν r0 r1 rj rk ω := by
  have hc0 : 0 < c := by linarith
  have r1' := RR_nonneg h0 hω; have b1 := BB_nonneg h0 hω
  have r3 := RR_nonneg h1 hω; have b3 := BB_nonneg h1 hω
  have r2 := RRx_nonneg hj hk hω
  have b2 : 0 ≤ BBx rj rk ω := by have h := RRx_nonneg hj.compl hk.compl hω; exact h
  set P := RR r0 ω + RR r1 ω + 2 * RRx rj rk ω
  set N := BB r0 ω + BB r1 ω + 2 * BBx rj rk ω
  have m1 := min_le_left P N; have m2 := min_le_right P N
  unfold costPe
  have u1 := hμj.nonneg (Λ * ω); have u2 := hμj.le_one (Λ * ω)
  have v1 := hμk.nonneg (Λ * ω); have v2 := hμk.le_one (Λ * ω)
  have n1 := hν.nonneg ω; have n2 := hν.le_one ω
  split_ifs
  · rw [← mul_assoc, mul_one_div_cancel hc0.ne', one_mul]
    nlinarith
  · have e : c * (ν ω * (2 / c * (RR r0 ω + RR r1 ω) + 2 * RRx rj rk ω)
        + (1 - ν ω) * (2 / c * (BB r0 ω + BB r1 ω) + 2 * BBx rj rk ω))
        = ν ω * (2 * (RR r0 ω + RR r1 ω) + 2 * c * RRx rj rk ω)
          + (1 - ν ω) * (2 * (BB r0 ω + BB r1 ω) + 2 * c * BBx rj rk ω) := by
      field_simp
    rw [e]
    have f1 : 2 * min P N ≤ 2 * (RR r0 ω + RR r1 ω) + 2 * c * RRx rj rk ω := by nlinarith
    have f2 : 2 * min P N ≤ 2 * (BB r0 ω + BB r1 ω) + 2 * c * BBx rj rk ω := by nlinarith
    nlinarith

/-- the red multiples of the tiny sums, even `c` -/
lemma costPe_T (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (h0 : Col r0) (h1 : Col r1)
    (hj : Col rj) (hk : Col rk) {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (μj (Λ * ω) + μk (Λ * ω)) * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      ≤ c * costPe Λ c μj μk ν r0 r1 rj rk ω := by
  have hc0 : 0 < c := by linarith
  have b1 := BB_nonneg h0 hω; have b3 := BB_nonneg h1 hω
  have b2 : 0 ≤ BBx rj rk ω := by have h := RRx_nonneg hj.compl hk.compl hω; exact h
  have u2 := hμj.le_one (Λ * ω); have v2 := hμk.le_one (Λ * ω)
  unfold costPe
  rw [if_pos hω1, ← mul_assoc, mul_one_div_cancel hc0.ne', one_mul]
  nlinarith

lemma ii_c_costPe (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (h0 : Col r0)
    (h1 : Col r1) (hj : Col rj) (hk : Col rk) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun ω => c * costPe Λ c μj μk ν r0 r1 rj rk ω) volume u v := by
  have hc1 : (1:ℝ) ≤ c := by linarith
  refine ii_of_bound_on (measurable_const.mul (measurable_costPe hμj hμk hν h0 h1 hj hk)) huv
    (C := c * (16 * v)) (fun ω hω => ?_)
  have e0 := costPe_nonneg (Λ := Λ) (ν := ν) hc1 hμj hμk hν h0 h1 hj hk (hu.trans hω.1)
  have e1 := costPe_le (Λ := Λ) (ν := ν) hc1 hμj hμk hν h0 h1 hj hk (hu.trans hω.1)
  show |c * costPe Λ c μj μk ν r0 r1 rj rk ω| ≤ _
  rw [abs_of_nonneg (mul_nonneg (by linarith) e0)]
  exact mul_le_mul_of_nonneg_left (e1.trans (by linarith [hω.2])) (by linarith)

/-- **master inequality**, even `c` -/
theorem master_e (hc2 : 2 ≤ c) (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (h0 : Col r0)
    (h1 : Col r1) (hj : Col rj) (hk : Col rk) {σ t s S L : ℝ} (hσ0 : 0 ≤ σ) (hσt : σ ≤ t)
    (hts : t ≤ s) (hsS : s ≤ S) (hL : 0 ≤ L) (hSL : S + L ≤ Λ) (hσ1 : σ ≤ 1)
    {Mid Fr : ℝ → ℝ} (iM : IntervalIntegrable Mid volume t s)
    (iF : IntervalIntegrable Fr volume S (S + L))
    (hM : ∀ ω ∈ Icc t s, Mid ω ≤ min (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      (BB r0 ω + BB r1 ω + 2 * BBx rj rk ω))
    (hF : ∀ ω ∈ Icc S (S + L), Fr ω ≤ min (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      (BB r0 ω + BB r1 ω + 2 * BBx rj rk ω)) :
    (∫ ω in (0:ℝ)..σ, (μj (Λ * ω) + μk (Λ * ω)) * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω))
      + 2 * (∫ ω in t..s, Mid ω) + 2 * (∫ ω in S..(S + L), Fr ω)
      ≤ c * LPe Λ c μj μk ν r0 r1 rj rk := by
  have hc1 : (1:ℝ) ≤ c := by linarith
  have hS0 : 0 ≤ S := by linarith
  have ii : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun ω => c * costPe Λ c μj μk ν r0 r1 rj rk ω) volume u v :=
    fun hu huv => ii_c_costPe hc2 hμj hμk hν h0 h1 hj hk hu huv
  unfold LPe
  have eL : c * ∫ ω in (0:ℝ)..Λ, costPe Λ c μj μk ν r0 r1 rj rk ω
      = ∫ ω in (0:ℝ)..Λ, c * costPe Λ c μj μk ν r0 r1 rj rk ω :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [eL]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii le_rfl hσ0) (ii hσ0 (by linarith : σ ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii hσ0 hσt) (ii (by linarith) (by linarith : t ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (by linarith) hts) (ii (by linarith) (by linarith : s ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (by linarith) hsS) (ii hS0 (by linarith : S ≤ Λ)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii hS0 (by linarith : S ≤ S + L)) (ii (by linarith) hSL)]
  have nn : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      0 ≤ ∫ ω in u..v, c * costPe Λ c μj μk ν r0 r1 rj rk ω := fun hu huv =>
    intervalIntegral.integral_nonneg huv (fun ω hω =>
      mul_nonneg (by linarith) (costPe_nonneg hc1 hμj hμk hν h0 h1 hj hk (hu.trans hω.1)))
  have p2 := nn hσ0 hσt
  have p4 := nn (by linarith) hsS
  have p6 := nn (by linarith : 0 ≤ S + L) hSL
  have mT : Measurable (fun ω => (μj (Λ * ω) + μk (Λ * ω))
      * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)) :=
    ((hμj.meas.comp (measurable_const_mul Λ)).add (hμk.meas.comp (measurable_const_mul Λ))).mul
      (((measurable_RR h0).add (measurable_RR h1)).add (measurable_const.mul (measurable_RRx hj hk)))
  have p1 : ∫ ω in (0:ℝ)..σ, (μj (Λ * ω) + μk (Λ * ω)) * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      ≤ ∫ ω in (0:ℝ)..σ, c * costPe Λ c μj μk ν r0 r1 rj rk ω := by
    apply intervalIntegral.integral_mono_on hσ0 _ (ii le_rfl hσ0)
    · intro ω hω
      exact costPe_T hc2 hμj hμk h0 h1 hj hk hω.1 (hω.2.trans hσ1)
    · refine ii_of_bound_on mT hσ0 (C := 2 * (4 * σ)) (fun ω hω => ?_)
      have a1 := hμj.nonneg (Λ * ω); have a2 := hμj.le_one (Λ * ω)
      have b1 := hμk.nonneg (Λ * ω); have b2 := hμk.le_one (Λ * ω)
      have q1 := RR_nonneg h0 hω.1; have q2 := RR_le h0 hω.1
      have q3 := RR_nonneg h1 hω.1; have q4 := RR_le h1 hω.1
      have f1 := RRx_nonneg hj hk hω.1; have f2 := RRx_le hj hk hω.1
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      apply mul_le_mul (by linarith) (by linarith [hω.2]) (by linarith) (by norm_num)
  have p3 : 2 * ∫ ω in t..s, Mid ω ≤ ∫ ω in t..s, c * costPe Λ c μj μk ν r0 r1 rj rk ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hts (iM.const_mul 2) (ii (by linarith) hts)
    intro ω hω
    have := costPe_G (Λ := Λ) (ν := ν) hc2 hμj hμk hν h0 h1 hj hk (show 0 ≤ ω by linarith [hω.1])
    have := hM ω hω; linarith
  have p5 : 2 * ∫ ω in S..(S + L), Fr ω
      ≤ ∫ ω in S..(S + L), c * costPe Λ c μj μk ν r0 r1 rj rk ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (iF.const_mul 2) (ii hS0 (by linarith))
    intro ω hω
    have := costPe_G (Λ := Λ) (ν := ν) hc2 hμj hμk hν h0 h1 hj hk (show 0 ≤ ω by linarith [hω.1])
    have := hF ω hω; linarith
  linarith

variable {qj qk : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **core inequality of the even pair lemma** for given case choices -/
theorem P3e_core (hμj : Col μj) (hμk : Col μk) (hν : Col ν) (hqj : Col qj) (hqk : Col qk)
    (hr0 : Col r0) (hr1 : Col r1) {a Λ c B e t δ : ℝ} (ha : 12 ≤ a) (hc2 : 2 ≤ c) (hΛ8 : 8 ≤ Λ)
    (hB : 0 < B) (he : 0 ≤ e)
    (hS1 : B - Q r0 B ≤ e) (hS2 : Q r0 (2 * B) - Q r0 B ≤ e)
    (hS1' : B - Q r1 B ≤ e) (hS2' : Q r1 (2 * B) - Q r1 B ≤ e)
    (h1 : 8 * (2 * B / Λ) ≤ t) (h2 : 16 * B / a + 4 * e ≤ t) (h3 : t + 2 * B / Λ + e ≤ B / 2)
    (h4 : 3 * (2 * B / Λ) ≤ 2 * (1 / a) * (1 - 1 / a) * δ * Λ) (hσ1 : 2 * B / Λ ≤ 1)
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
    (hFr : ∀ ω ∈ Icc (2 * B) (2 * B + L), ω - 2 * B ≤ RRx (rd a μj qj) (rd a μk qk) ω) :
    (1 + θ) * (x ^ 2 + y ^ 2) - 2 * Λ * b * (x + y)
      + 2 * Λ ^ 2 * (∫ ω in t..(2 * B - t), Yf ω) + 2 * Λ ^ 2 * (L ^ 2 - 4 * e * L)
      ≤ Λ ^ 2 * (c * LPe Λ c μj μk ν r0 r1 (rd a μj qj) (rd a μk qk)) := by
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
  have hb0 := hr0.compl
  have hb1 := hr1.compl
  have hcut0 := hb0.cutF σ
  have hcut1 := hb1.cutF σ
  set β₀ := σ - Q r0 σ with hβ₀
  set β₁ := σ - Q r1 σ with hβ₁
  have hβ₀0 : 0 ≤ β₀ := by have := Q_le hr0 hσ0; linarith
  have hβ₁0 : 0 ≤ β₁ := by have := Q_le hr1 hσ0; linarith
  have hβ₀e : β₀ ≤ e := by have := blue_mono hr0 hσB; linarith
  have hβ₁e : β₁ ≤ e := by have := blue_mono hr1 hσB; linarith
  -- the pieces
  set R1 := RRx (fun z => 1 - μj z) (fun z => 1 - qk z)
  set R2 := RRx (fun z => 1 - μk z) (fun z => 1 - qj z)
  set Z0 := RRx (cutF σ (fun z => 1 - r0 z)) (fun z => 1 - r0 z)
  set Z1 := RRx (cutF σ (fun z => 1 - r1 z)) (fun z => 1 - r1 z)
  set Mid : ℝ → ℝ := fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω) + (Z0 ω + Z1 ω) + Yf ω
  set Fr : ℝ → ℝ := fun ω => 2 * (ω - 2 * B - 2 * e)
  set P : ℝ → ℝ := fun ω => (RR r0 ω + RR r1 ω) / 2 + RRx rj rk ω
  have iR1 : IntervalIntegrable R1 volume t s := ii_RRx_on hμj.compl hqk.compl ht0 hts
  have iR2 : IntervalIntegrable R2 volume t s := ii_RRx_on hμk.compl hqj.compl ht0 hts
  have iZ0 : IntervalIntegrable Z0 volume t s := ii_RRx_on hcut0 hb0 ht0 hts
  have iZ1 : IntervalIntegrable Z1 volume t s := ii_RRx_on hcut1 hb1 ht0 hts
  have iY : IntervalIntegrable Yf volume t s :=
    ii_of_bound_on hYm hts (C := 2 * σ) (fun ω hω => by
      rw [abs_of_nonneg (hY ω hω).1]; exact (hY ω hω).2.1)
  have iM : IntervalIntegrable Mid volume t s :=
    (((iR1.add iR2).const_mul _).add (iZ0.add iZ1)).add iY
  have iF : IntervalIntegrable Fr volume (2 * B) (2 * B + L) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)).intervalIntegrable _ _
  -- pointwise: middle
  have hM : ∀ ω ∈ Icc t s, Mid ω ≤ min (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      (BB r0 ω + BB r1 ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := ht0.trans hω.1
    have hωS : ω ≤ 2 * B := by linarith [hω.2]
    set m := min ω (2 * B - ω)
    have hm : t ≤ m := le_min hω.1 (by linarith [hω.2])
    have hRR0 := RR_mid hr0 hS1 ω0 hωS
    have hRR1 := RR_mid hr1 hS1' ω0 hωS
    have hψ := BBx_rd_ge ha1 hμj hqj hμk hqk ω0
    rw [RRx_comm (fun z => 1 - qj z) (fun z => 1 - μk z)] at hψ
    have hZB0 : Z0 ω ≤ BB r0 ω :=
      RRx_mono hcut0 hb0 hb0 hb0 (fun z => cutF_le hb0 σ z) (fun _ => le_rfl) ω0
    have hZB1 : Z1 ω ≤ BB r1 ω :=
      RRx_mono hcut1 hb1 hb1 hb1 (fun z => cutF_le hb1 σ z) (fun _ => le_rfl) ω0
    have hZe0 : Z0 ω ≤ e := by
      have z1 := RRx_le_Q hcut0 hb0 ω0
      have z2 := Q_cutF_le_Q hb0 hσ0 ω0
      rw [Q_compl r0 hr0 σ] at z2
      linarith
    have hZe1 : Z1 ω ≤ e := by
      have z1 := RRx_le_Q hcut1 hb1 ω0
      have z2 := Q_cutF_le_Q hb1 hσ0 ω0
      rw [Q_compl r1 hr1 σ] at z2
      linarith
    have g1 := RRx_le hμj.compl hqk.compl ω0
    have g2 := RRx_le hμk.compl hqj.compl ω0
    have g1' := RRx_nonneg hμj.compl hqk.compl ω0
    have g2' := RRx_nonneg hμk.compl hqj.compl ω0
    have hX : 2 * w * (1 - w) * (R1 ω + R2 ω) ≤ 8 * w * B := by
      have : R1 ω + R2 ω ≤ 4 * B := by
        change RRx (fun z => 1 - μj z) (fun z => 1 - qk z) ω
          + RRx (fun z => 1 - μk z) (fun z => 1 - qj z) ω ≤ 4 * B
        linarith
      have h0 : 0 ≤ R1 ω + R2 ω := add_nonneg g1' g2'
      calc 2 * w * (1 - w) * (R1 ω + R2 ω) ≤ 2 * w * 1 * (R1 ω + R2 ω) := by
            apply mul_le_mul_of_nonneg_right _ h0
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 8 * w * B := by nlinarith
    have hwB : 16 * w * B = 16 * B / a := by rw [hw]; ring
    have hY' := hY ω hω
    have hm1 := min_le_left ω (2 * B - ω)
    have hm2 := min_le_right ω (2 * B - ω)
    have hsplit := min_split (A := RR r0 ω + RR r1 ω) (X := 2 * w * (1 - w) * (R1 ω + R2 ω))
      (Z := Z0 ω + Z1 ω)
      (Y := 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) (cap := m / 4)
      (by nlinarith) (by nlinarith)
    have hYc : Yf ω ≤ min (m / 4) (2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) :=
      le_min (by
        have : 2 * σ ≤ t / 4 := by linarith
        linarith [hY'.2.1]) hY'.2.2
    have hφ0 := RRx_nonneg hrj hrk ω0
    have hP : RR r0 ω + RR r1 ω ≤ RR r0 ω + RR r1 ω + 2 * RRx rj rk ω := by linarith
    have hN : 2 * w * (1 - w) * (R1 ω + R2 ω)
        + 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω + (Z0 ω + Z1 ω)
        ≤ BB r0 ω + BB r1 ω + 2 * BBx rj rk ω := by
      change 2 * w * (1 - w) * (RRx (fun z => 1 - μj z) (fun z => 1 - qk z) ω
          + RRx (fun z => 1 - μk z) (fun z => 1 - qj z) ω)
        + 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω + (Z0 ω + Z1 ω)
        ≤ BB r0 ω + BB r1 ω + 2 * BBx rj rk ω
      rw [hw]; linarith
    calc Mid ω = 2 * w * (1 - w) * (R1 ω + R2 ω) + (Z0 ω + Z1 ω) + Yf ω := rfl
      _ ≤ 2 * w * (1 - w) * (R1 ω + R2 ω) + (Z0 ω + Z1 ω) + min (m / 4)
            (2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω) := by linarith
      _ ≤ min (RR r0 ω + RR r1 ω) (2 * w * (1 - w) * (R1 ω + R2 ω)
            + 2 * (1 - w) ^ 2 * RRx (fun z => 1 - qj z) (fun z => 1 - qk z) ω
            + (Z0 ω + Z1 ω)) := hsplit
      _ ≤ _ := min_le_min hP hN
  -- pointwise: free
  have hF : ∀ ω ∈ Icc (2 * B) (2 * B + L), Fr ω ≤ min (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      (BB r0 ω + BB r1 ω + 2 * BBx rj rk ω) := by
    intro ω hω
    have ω0 : 0 ≤ ω := by linarith [hω.1]
    have hBBf0 := BB_free hr0 hS2 hB.le hω.1 (by linarith [hω.2])
    have hBBf1 := BB_free hr1 hS2' hB.le hω.1 (by linarith [hω.2])
    have e0 := RR_nonneg hr0 ω0
    have e1 := RR_nonneg hr1 ω0
    have hψ0 : 0 ≤ BBx rj rk ω := by have h := RRx_nonneg hrj.compl hrk.compl ω0; exact h
    have := hFr ω hω
    exact le_min (by simp only [Fr]; linarith) (by simp only [Fr]; linarith)
  have hmaster := master_e (Λ := Λ) (ν := ν) hc2 hμj hμk hν hr0 hr1 hrj hrk hσ0 hσt hts
    (by rw [hs]; linarith) hL0 hLΛ hσ1 iM iF hM hF
  -- the tiny pieces
  have hPm : Measurable P :=
    (((measurable_RR hr0).add (measurable_RR hr1)).div_const 2).add (measurable_RRx hrj hrk)
  have hPb : ∀ ω ∈ Icc 0 σ, 0 ≤ P ω ∧ P ω ≤ 3 * ω
      ∧ (1 + 2 * (θ / 2)) * ω - 2 * ((β₀ + β₁ + b) / 2) ≤ P ω := by
    intro ω hω
    have q0 := RR_nonneg hr0 hω.1; have q1 := RR_le hr0 hω.1
    have q2 := RR_nonneg hr1 hω.1; have q3 := RR_le hr1 hω.1
    have f0 := RRx_nonneg hrj hrk hω.1; have f1 := RRx_le hrj hrk hω.1
    have rb0 := AxayCK.RR_ge_blueK hr0 hω.1 hω.2
    have rb1 := AxayCK.RR_ge_blueK hr1 hω.1 hω.2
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
  have eT : ∫ ω in (0:ℝ)..σ, (μj (Λ * ω) + μk (Λ * ω)) * (RR r0 ω + RR r1 ω + 2 * RRx rj rk ω)
      = 2 * ((∫ ω in (0:ℝ)..σ, μj (Λ * ω) * P ω) + ∫ ω in (0:ℝ)..σ, μk (Λ * ω) * P ω) := by
    rw [← intervalIntegral.integral_add (iT hμj) (iT hμk), ← intervalIntegral.integral_const_mul]
    congr 1; funext ω; simp only [P]; ring
  have i12 : IntervalIntegrable (fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω)) volume t s :=
    (iR1.add iR2).const_mul _
  have eM1 := intervalIntegral.integral_add
    (f := fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω) + (Z0 ω + Z1 ω)) (g := Yf) (i12.add (iZ0.add iZ1)) iY
  have eM2 := intervalIntegral.integral_add (f := fun ω => 2 * w * (1 - w) * (R1 ω + R2 ω))
    (g := fun ω => Z0 ω + Z1 ω) i12 (iZ0.add iZ1)
  have eM3 := intervalIntegral.integral_const_mul (a := t) (b := s) (μ := volume)
    (2 * w * (1 - w)) (fun ω => R1 ω + R2 ω)
  have eM4 := intervalIntegral.integral_add (f := R1) (g := R2) iR1 iR2
  have eM5 := intervalIntegral.integral_add (f := Z0) (g := Z1) iZ0 iZ1
  have eM0 : (∫ ω in t..s, Mid ω)
      = ∫ ω in t..s, (2 * w * (1 - w) * (R1 ω + R2 ω) + (Z0 ω + Z1 ω) + Yf ω) := rfl
  have eM : ∫ ω in t..s, Mid ω
      = 2 * w * (1 - w) * ((∫ ω in t..s, R1 ω) + ∫ ω in t..s, R2 ω)
        + ((∫ ω in t..s, Z0 ω) + ∫ ω in t..s, Z1 ω) + ∫ ω in t..s, Yf ω := by
    rw [eM0, eM1, eM2, eM3, eM4, eM5]
  have eF : ∫ ω in (2 * B)..(2 * B + L), Fr ω = L ^ 2 - 4 * e * L := by
    have h := int_shift_lin (2 * B) e L
    have e1 : ∫ ω in (2 * B)..(2 * B + L), Fr ω
        = 2 * ∫ ω in (2 * B)..(2 * B + L), (ω - 2 * B - 2 * e) := by
      rw [← intervalIntegral.integral_const_mul]
    rw [e1, h]; ring
  rw [eT, eM, eF] at hmaster
  -- the two multiple pieces
  have hκ : 0 ≤ 2 * w * (1 - w) := mul_nonneg (by positivity) (by linarith)
  have hβ : 0 ≤ (β₀ + β₁ + b) / 2 := by linarith
  have hθ0' : 0 ≤ θ / 2 := by linarith
  have hθ1' : θ / 2 ≤ 1 := by linarith
  have Aj : (1 + 2 * (θ / 2)) * x ^ 2 / 2 - 2 * Λ * ((β₀ + β₁ + b) / 2) * x
      ≤ Λ ^ 2 * ((∫ ω in (0:ℝ)..σ, μj (Λ * ω) * P ω)
        + 2 * w * (1 - w) * ∫ ω in t..s, R1 ω) := by
    have h := A_bound' hμj hqk.compl hPm hΛ0 hσ0 hx0 (by rw [hΛσ]; linarith) ht0
      (by rw [hs]; linarith) hθ0' hθ1' hβ hκ h4 hPb hmx
    exact h
  have Ak : (1 + 2 * (θ / 2)) * y ^ 2 / 2 - 2 * Λ * ((β₀ + β₁ + b) / 2) * y
      ≤ Λ ^ 2 * ((∫ ω in (0:ℝ)..σ, μk (Λ * ω) * P ω)
        + 2 * w * (1 - w) * ∫ ω in t..s, R2 ω) := by
    have h := A_bound' hμk hqj.compl hPm hΛ0 hσ0 hy0 (by rw [hΛσ]; linarith) ht0
      (by rw [hs]; linarith) hθ0' hθ1' hβ hκ h4 hPb hmy
    exact h
  -- the small-blue pieces
  have kZ0 : β₀ * (B / 2) ≤ ∫ ω in t..s, Z0 ω := by
    have hZ := int_Z hr0 (t := t) (s := s) (σ := σ) ht0 hσ0 (by rw [hs]; linarith)
    have q1 := Q_mono hr0 (show s - σ ≤ 2 * B by rw [hs]; linarith)
    have q2 := Q_lip hr0 (show t ≤ B by linarith)
    have hD : B / 2 ≤ (s - σ - Q r0 (s - σ)) - (t - Q r0 t) := by rw [hs] at *; linarith
    exact le_trans (mul_le_mul_of_nonneg_left hD hβ₀0) hZ
  have kZ1 : β₁ * (B / 2) ≤ ∫ ω in t..s, Z1 ω := by
    have hZ := int_Z hr1 (t := t) (s := s) (σ := σ) ht0 hσ0 (by rw [hs]; linarith)
    have q1 := Q_mono hr1 (show s - σ ≤ 2 * B by rw [hs]; linarith)
    have q2 := Q_lip hr1 (show t ≤ B by linarith)
    have hD : B / 2 ≤ (s - σ - Q r1 (s - σ)) - (t - Q r1 t) := by rw [hs] at *; linarith
    exact le_trans (mul_le_mul_of_nonneg_left hD hβ₁0) hZ
  have hq0 : 8 * B ≤ Λ * B := mul_le_mul_of_nonneg_right hΛ8 hB.le
  have hq : 2 * (x + y) ≤ Λ * B := by linarith
  have kL0 : 2 * Λ * β₀ * (x + y) ≤ Λ ^ 2 * β₀ * B := by
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg hΛ0.le hβ₀0)
    have e1 : Λ * β₀ * (2 * (x + y)) = 2 * Λ * β₀ * (x + y) := by ring
    have e2 : Λ * β₀ * (Λ * B) = Λ ^ 2 * β₀ * B := by ring
    linarith
  have kL1 : 2 * Λ * β₁ * (x + y) ≤ Λ ^ 2 * β₁ * B := by
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg hΛ0.le hβ₁0)
    have e1 : Λ * β₁ * (2 * (x + y)) = 2 * Λ * β₁ * (x + y) := by ring
    have e2 : Λ * β₁ * (Λ * B) = Λ ^ 2 * β₁ * B := by ring
    linarith
  have hm2 := mul_le_mul_of_nonneg_left hmaster (sq_nonneg Λ)
  have kZ02 := mul_le_mul_of_nonneg_left kZ0 (sq_nonneg Λ)
  have kZ12 := mul_le_mul_of_nonneg_left kZ1 (sq_nonneg Λ)
  clear_value R1 R2 Z0 Z1 Mid Fr P rj rk
  linarith

end AxayCO
