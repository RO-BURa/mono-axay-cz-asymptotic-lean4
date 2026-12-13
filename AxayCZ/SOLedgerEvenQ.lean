import AxayCZ.SOLedgerEven
import AxayCZ.SOLedgerOddQ
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOLedgerEven — the shared ledger for even `c` (two self classes, averaged).

  For even `c` the linear part of T₂ is `X = 2(ω − 2Q̄(ω)) = −2Pf r̄`, `r̄` the average of the
  two self classes. T₂ uses `X` only through `X₊`, so the ledger is run with `X₊`: on the
  low range `X₊ ≥ t − ε₁` (where `t − ε₁ ≥ 0`, `2(t − ε₁) ≥ t − ε₁`; elsewhere `X₊ ≥ 0`), with the
  same `ε₁ = (2γ − 1)₊ + 2F` as odd `c`, `F = Q̄(7/6) − Q̄(2γ)`. The middle range needs
  `ΣQ₋(1) ≤ 1/12` (`hX_mid_near_even`, already given by the even structure numbers), the far
  range `X ≥ 0.93` (`hX_far_gen`). The result is `ledger_odd` with `r̄` and `X = −2Pf r̄`.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

theorem hX_low_even {r : ℝ → ℝ} (hr : Col r) {γ : ℝ} (hbal : Q r (2 * γ) = γ) :
    ∀ t ∈ Icc (0:ℝ) (1 / 4),
      t - 2 * (max (2 * γ - 1) 0 + 2 * (Q r (5 / 4) - Q r (2 * γ))) ≤ 2 * -Pf r (1 + t) := by
  intro t ht
  have h := X_tail hr hbal (t := t) (U := 5 / 4) (by linarith [ht.2])
  linarith [ht.1]

theorem hX_mid_near_even {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ)
    {μ0 q0 μ1 q1 : ℝ → ℝ} (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a Λ b e γ κ : ℝ}
    (ha : 1000 ≤ a) (hΛ : 4 ≤ Λ) (hRF : RedFirst (AxayC2.avg q0 q1) (Λ / 2) b e)
    (hbal : Q (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) (2 * γ) = γ) (hγ1 : γ ≤ 3 / 5)
    (hb2γ : b ≤ 2 * γ) (hγb : γ - b ≤ κ) (hb : b ≤ 53 / 100) (hκ : κ ≤ 1 / 1000)
    (he : e ≤ 1 / 1000) (hP : ∑ i ∈ S, Q (fm i) 1 ≤ 1 / 12) :
    ∀ ω ∈ Icc (5 / 4 : ℝ) 2,
      2 * ∑ i ∈ S, Q (fm i) 1 ≤ 2 * -Pf (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) ω := fun ω hω =>
  AxayCO.hX_mid_near_even S fm hμ0 hq0 hμ1 hq1 ha hΛ hRF hbal hγ1 hb2γ hγb hb hκ he hP ω
    ⟨by linarith [hω.1], hω.2⟩

/-- `hX_far_near` with any pair charge `2ΣQ₋(1) ≤ 9/10` -/
theorem hX_far_gen {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) {μ q : ℝ → ℝ} (hμ : Col μ)
    (hq : Col q) {a Λ b e L : ℝ}
    (ha : 1000 ≤ a) (hRF : RedFirst q (Λ / 2) b e) (hb : b ≤ 53 / 100) (he : e ≤ 1 / 1000)
    (hLY : L ≤ Λ / 2) (hP : 2 * ∑ i ∈ S, Q (fm i) 1 ≤ 9 / 10) :
    ∀ ω ∈ Icc (2:ℝ) L, 2 * ∑ i ∈ S, Q (fm i) 1 ≤ -Pf (rd a μ q) ω := by
  intro ω hω
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hbω : b ≤ ω := by linarith [hω.1]
  have h := AxaySO.X_ge_redfirst hμ hq ha1 hRF hbω (hω.2.trans hLY)
  have e0 : -Pf (rd a μ q) ω = ω - 2 * Q (rd a μ q) ω := by unfold Pf; ring
  have h2a : 2 / a ≤ 1 / 500 := by rw [div_le_iff₀ ha0]; linarith
  have h1a : 0 ≤ 1 / a := by positivity
  have h1a' : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have hb0 : 0 ≤ b := hRF.1
  have he0 : 0 ≤ b + e := by
    obtain ⟨_, hbY, hRe⟩ := hRF
    have := Q_le hq hb0
    have := Q_mono hq hbY
    linarith
  have k1 : (1 - 2 / a) * ω ≥ (1 - 1 / 500) * 2 := by nlinarith [hω.1]
  have k2 : 2 * (1 - 1 / a) * (b + e) ≤ 2 * (b + e) := by nlinarith
  rw [e0]; linarith

theorem ledger_even {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm fp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hfp : ∀ j, Col (fp j))
    {μ0 q0 μ1 q1 : ℝ → ℝ} (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a k t₀ Z TB NA δm HB DEF γ D L Λ b e κ' : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a) (ha1000 : 1000 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hΛ : 4 ≤ Λ) (hRF : RedFirst (AxayC2.avg q0 q1) (Λ / 2) b e)
    (hbal : Q (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) (2 * γ) = γ) (hγ : 2 / 5 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hZ : 0 ≤ Z) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 12)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (5 / 4) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ))))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (5 / 4) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ)))))
    (hTBS : ∑ j ∈ S, AxaySO.topBlue (fp j) ≤ TB)
    (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (fp j) (2 - ξ) - Q (fp j) (5 / 4 - ξ)))
      + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (fp j) (L - 1) - Q (fp j) 2))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp (fun ω => 2 * -Pf (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) ω) ω)
          + γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), AxayC2.avg q0 q1 s)) + HB / 2 + DEF
        + 32 * (27 * k * (t₀ + 8 * (5 / 4 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hμ := AxayC2.Col.avg hμ0 hμ1
  have hq := AxayC2.Col.avg hq0 hq1
  rw [avg_rd] at hbal
  set μ := AxayC2.avg μ0 μ1 with hμdef
  set q := AxayC2.avg q0 q1 with hqdef
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hb0 : 0 ≤ b := hRF.1
  have hγb' : γ ≤ 531 / 1000 := by linarith
  have h2γY : 2 * γ ≤ Λ / 2 := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha1
    linarith
  have hg0 : 0 ≤ (1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s :=
    mul_nonneg hk1 (intervalIntegral.integral_nonneg h2γY (fun x _ => hq.nonneg x))
  have hF := F_le hμ hq ha1 (u := 2 * γ) (U := 5 / 4) (V := Λ / 2) (by linarith) (by linarith)
  have hF0 : 0 ≤ Q (rd a μ q) (5 / 4) - Q (rd a μ q) (2 * γ) := by
    have := Q_mono hr (show 2 * γ ≤ 5 / 4 by linarith); linarith
  set X : ℝ → ℝ := fun ω => max (2 * -Pf (rd a μ q) ω) 0 with hXdef
  have hXm : Measurable X :=
    ((continuous_const.mul (continuous_Pf hr).neg).max continuous_const).measurable
  have hXlow : ∀ t ∈ Icc (0:ℝ) (1 / 4),
      t - (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (5 / 4) - Q (rd a μ q) (2 * γ))) ≤ X (1 + t) := by
    intro t ht
    have h := hX_low hr hbal t ht
    simp only [hXdef]
    rcases le_total (t - (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (5 / 4) - Q (rd a μ q) (2 * γ)))) 0
      with h1 | h1
    · exact h1.trans (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  have hXmid : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ S, Q (fm j) 1 ≤ X ω := by
    intro ω hω
    have h := hX_mid_near_even S fm hμ0 hq0 hμ1 hq1 ha1000 hΛ hRF
      (by rw [avg_rd]; exact hbal) hγ1 hb2γ hγb hb hκ he hP ω hω
    rw [avg_rd] at h
    exact h.trans (le_max_left _ _)
  have hS0 : 0 ≤ ∑ j ∈ S, Q (fm j) 1 :=
    Finset.sum_nonneg (fun j _ => Q_nonneg (hfm j) (by norm_num))
  have hXfar : ∀ ω ∈ Icc (2:ℝ) L, 2 * ∑ j ∈ S, Q (fm j) 1 ≤ X ω := by
    intro ω hω
    have h := hX_far_gen S fm hμ hq ha1000 hRF hb he hLY (by linarith) ω hω
    have h0 : 0 ≤ -Pf (rd a μ q) ω := le_trans (by linarith) h
    exact le_trans (by linarith) (le_max_left _ _)
  have hmain := ledger_T2_L5 s ν G S fm fp hfm hfp hXm hk ha haJ hcard hcardS hD hν iG h0 h1 hGs
    hγ hg0 hZ hF0 ht₀ hn hnk (by linarith) hF hXlow hGb hTBS hTB hNA hHB hDEF hXmid hL hXfar
  have eT : AxaySO.T2f S fm fp X = AxaySO.T2f S fm fp (fun ω => 2 * -Pf (rd a μ q) ω) := by
    funext ω; unfold AxaySO.T2f; simp only [hXdef, max_eq_left (le_max_right _ (0:ℝ))]
  rw [eT] at hmain
  exact hmain

end AxayCO.QT
