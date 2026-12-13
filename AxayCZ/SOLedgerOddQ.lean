import AxayCZ.SOLedgerOdd
import AxayCZ.SOLedgerT2Q
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOLedgerOdd — the shared ledger for odd `c`, with every range condition of T₂ checked.

  * `ledger_T2_L5`: `ledger_T2` with lemma L5 alone on `[2, L]` (`T2_ge`, condition
    `X ≥ 2ΣQ₋(1)` there in place of `X ≥ 2ΣQ₋(ω)`), for `L ≥ 3`.
  * `hX_far_near`: on `[2, L]`, `L ≤ Λ/2`, the self blue excess `−Pf r₀ ≥ 0.93`.
  * `ledger_odd`: for odd `c`, with the near-optimal self structure (`RedFirst q₀(Λ/2) b e`,
    `b ≤ 0.53`, `γ ∈ [2/5, 3/5]`, `|γ − b| ≤ κ ≤ 1/1000`, `e ≤ 1/1000`) and `2ΣQ₋(1) ≤ 1/24`,
    the slope term, the pair charge on `[7/6, 2]` and the L5 charge on `[2, L]` are paid by one
    `∫₁^L T2f` with `X = −Pf r₀`, plus `(γ/2)g` with `g` the self far red. The low, middle and
    far conditions on `X`, `F ≤ (7/6 − 2γ)/a + g` and the measurability of `X` are all proved here.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

/-- the low range of `X` up to `1/4` (`U = 5/4`) -/
theorem hX_low {r : ℝ → ℝ} (hr : Col r) {γ : ℝ} (hbal : Q r (2 * γ) = γ) :
    ∀ t ∈ Icc (0:ℝ) (1 / 4),
      t - (max (2 * γ - 1) 0 + 2 * (Q r (5 / 4) - Q r (2 * γ))) ≤ -Pf r (1 + t) := by
  intro t ht
  exact X_tail hr hbal (by linarith [ht.2])

theorem hX_mid_near {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) {μ q : ℝ → ℝ} (hμ : Col μ)
    (hq : Col q) {a Λ b e γ κ : ℝ}
    (ha : 1000 ≤ a) (hΛ : 4 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ) (hb : b ≤ 53 / 100) (hκ : κ ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hP : 2 * ∑ i ∈ S, Q (fm i) 1 ≤ 1 / 24) :
    ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ i ∈ S, Q (fm i) 1 ≤ -Pf (rd a μ q) ω := fun ω hω =>
  AxayCO.hX_mid_near S fm hμ hq ha hΛ hRF hbal hγ1 hb2γ hγb hb hκ he hP ω
    ⟨by linarith [hω.1], hω.2⟩

theorem ledger_T2_L5 {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm fp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hfp : ∀ j, Col (fp j))
    {X : ℝ → ℝ} (hXm : Measurable X)
    {a k t₀ U F g Z TB NA δm HB DEF γ D L : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g) (hZ : 0 ≤ Z) (hF0 : 0 ≤ F) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hU : U - 2 * γ ≤ 1 / 2) (hF : F ≤ (U - 2 * γ) / a + g)
    (hX : ∀ t ∈ Icc (0:ℝ) (1 / 4), t - (max (2 * γ - 1) 0 + 2 * F) ≤ X (1 + t))
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * F))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a) (4 * (max (2 * γ - 1) 0 + 2 * F)))
    (hTBS : ∑ j ∈ S, AxaySO.topBlue (fp j) ≤ TB)
    (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) 
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ S, Q (fm j) 1 ≤ X ω)
    (hL : 3 ≤ L)
    (hX3 : ∀ ω ∈ Icc (2:ℝ) L, 2 * ∑ j ∈ S, Q (fm j) 1 ≤ X ω) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (fp j) (2 - ξ) - Q (fp j) (5 / 4 - ξ)))
      + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (fp j) (L - 1) - Q (fp j) 2))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp X ω) + γ / 2 * g) + HB / 2 + DEF
        + 32 * (27 * k * (t₀ + 8 * (U - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have hL2 : (2:ℝ) ≤ L := by linarith
  have h1 := lemmaRT_shells s ν G S fm fp hfm hfp hXm hk ha haJ hcard hcardS hD hν iG h0 h1 hGs
    hγ hg0 hZ hF0 ht₀ hn hnk hU hF hX hGb hTBS hTB hNA hHB hDEF
  have h2 := AxaySO.T2_ge_u S fm fp hfm hfp hXm (x := 1) (u := 5 / 4) (L := 2)
    (by norm_num) (by norm_num) (by norm_num) hX2
  have h3 := AxaySO.T2_ge S fm fp hfm hfp hXm hL hX3
  have i1 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 1) (L := 5 / 4) (by norm_num) (by norm_num)
  have i2 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 5 / 4) (L := 2) (by norm_num) (by norm_num)
  have i3 := AxaySO.ii_T2f S fm fp hfm hfp hXm (u := 2) (L := L) (by norm_num) hL2
  have hsplit : (∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp X ω)
      = (∫ ω in (1:ℝ)..(5 / 4), AxaySO.T2f S fm fp X ω)
        + (∫ ω in (5 / 4 : ℝ)..2, AxaySO.T2f S fm fp X ω)
        + ∫ ω in (2:ℝ)..L, AxaySO.T2f S fm fp X ω := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  have e2 : (∫ ω in (5 / 4 : ℝ)..2, AxaySO.T2f S fm fp X ω)
      = ∫ ω in (5 / 4 : ℝ)..2, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := rfl
  have e3 : (∫ ω in (2:ℝ)..L, AxaySO.T2f S fm fp X ω)
      = ∫ ω in (2:ℝ)..L, min (max (X ω) 0) (2 * ∑ i ∈ S, RRx (fm i) (fp i) ω) := rfl
  rw [hsplit, e2, e3]
  linarith


/-- on the free sums `[2, L]`, `L ≤ Λ/2`, the self blue excess `X = −Pf r₀` is at least
  `(1 − 2/a)·2 − 2(b + e) ≥ 0.93`, so L5's condition holds once `2ΣQ₋(1) ≤ 1/24` -/
theorem hX_far_near {ι : Type*} (S : Finset ι) (fm : ι → ℝ → ℝ) {μ q : ℝ → ℝ} (hμ : Col μ)
    (hq : Col q) {a Λ b e L : ℝ}
    (ha : 1000 ≤ a) (hRF : RedFirst q (Λ / 2) b e) (hb : b ≤ 53 / 100) (he : e ≤ 1 / 1000)
    (hLY : L ≤ Λ / 2) (hP : 2 * ∑ i ∈ S, Q (fm i) 1 ≤ 1 / 24) :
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

/-- **the ledger for odd `c` with every T₂ range condition supplied.** The self class is
  `r₀ = rd a μ q`, red first on `[0, Λ/2]` with threshold `b ≤ 0.53` and error `e`; the
  balanced point `γ` (`Q r₀(2γ) = γ`) is in `[2/5, 3/5]` and within `κ` of `b`. Then
  `X = −Pf r₀`, `F = Q r₀(7/6) − Q r₀(2γ)` and the far red `g = (1 − 1/a)∫_{2γ}^{Λ/2} q`
  meet the low, middle and far conditions as soon as `2ΣQ₋(1) ≤ 1/24`. -/
theorem ledger_odd {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm fp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hfp : ∀ j, Col (fp j))
    {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q)
    {a k t₀ Z TB NA δm HB DEF γ D L Λ b e κ' : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a) (ha1000 : 1000 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hΛ : 4 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ : 2 / 5 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hZ : 0 ≤ Z) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : 2 * ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 24)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (5 / 4) - Q (rd a μ q) (2 * γ))))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (5 / 4) - Q (rd a μ q) (2 * γ)))))
    (hTBS : ∑ j ∈ S, AxaySO.topBlue (fp j) ≤ TB)
    (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (fp j) (2 - ξ) - Q (fp j) (5 / 4 - ξ)))
      + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (fp j) (L - 1) - Q (fp j) 2))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm fp (fun ω => -Pf (rd a μ q) ω) ω)
          + γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s)) + HB / 2 + DEF
        + 32 * (27 * k * (t₀ + 8 * (5 / 4 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : (0:ℝ) < a := by linarith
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
  have hXm : Measurable (fun ω => -Pf (rd a μ q) ω) := (continuous_Pf hr).neg.measurable
  exact ledger_T2_L5 s ν G S fm fp hfm hfp hXm hk ha haJ hcard hcardS hD hν iG h0 h1 hGs
    hγ hg0 hZ hF0 ht₀ hn hnk (by linarith) hF (hX_low hr hbal) hGb hTBS hTB hNA hHB hDEF
    (hX_mid_near S fm hμ hq ha1000 hΛ hRF hbal hγ1 hb2γ hγb hb hκ he hP) hL
    (hX_far_near S fm hμ hq ha1000 hRF hb he hLY hP)

end AxayCO.QT
