/-
  AxayCZ.SOSelfLedger — the self side and the ledger added together (odd c).

  * `def_paid`: the ledger's top-blue cost `128k³δm²/a` (`δm = (1 − m)/2`, `m = min(1, 2γ)`) is at
    most half of the self deficit `(L/a)(1 − 2/a)(2δ − δ/L)²/2`, when `L ≥ 160k³`.
  * `self_ledger_even`: the same for even c, with the mean colouring of the two self classes,
    T₀ = E2 and X = −2Pf r̄.
  * `self_ledger_odd`: `self_G_lt_link_g` (γ < ½) or `self_G_ge_link_g` (γ ≥ ½) plus
    `ledger_odd_full`. The far red `(γ/2)·g` that the ledger needs is kept on the self side, and
    the cost `128k³δm²/a` is paid by half the self deficit. What is left is one inequality whose
    right side holds only parts of the decomposition (A) (T₀ = E, the self parts of T₃, the window
    parts of T₃, ∫₁^L T2f, the T₁ high-blue part) and constants of size `k⁴/a⁴`.
-/
import AxayCZ.SOLedgerFull

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

/-- the top-blue cost is paid by half the self deficit -/
lemma def_paid {k a L δ : ℝ} (hk : 0 ≤ k) (ha : 12 ≤ a) (hL : 200 ≤ L) (hkL : 160 * k ^ 3 ≤ L)
    (hδ : 0 ≤ δ) :
    128 * k ^ 3 * δ ^ 2 / a ≤ (L / a) * ((1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2) / 2 := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hA : 5 / 6 ≤ 1 - 2 / a := by
    have : 2 / a ≤ 1 / 6 := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hdL : δ / L ≤ δ / 200 := div_le_div_of_nonneg_left hδ (by norm_num) hL
  have hB : 1995 / 1000 * δ ≤ 2 * δ - δ / L := by linarith
  have hB0 : 0 ≤ 1995 / 1000 * δ := by positivity
  have hsq : (1995 / 1000 * δ) ^ 2 ≤ (2 * δ - δ / L) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  set X := (1 - 2 / a) * (2 * δ - δ / L) ^ 2 / 2 with hXdef
  have hX : (5 / 6) * (1995 / 1000 * δ) ^ 2 / 2 ≤ X := by
    have := mul_le_mul hA hsq (by positivity) (by linarith)
    rw [hXdef]; linarith
  have hk3 : 0 ≤ k ^ 3 := by positivity
  have hLX : 160 * k ^ 3 * ((5 / 6) * (1995 / 1000 * δ) ^ 2 / 2) ≤ L * X :=
    mul_le_mul hkL hX (by positivity) hL0.le
  have hkd : 0 ≤ k ^ 3 * δ ^ 2 := by positivity
  have key : 128 * k ^ 3 * δ ^ 2 ≤ L * X / 2 := by nlinarith
  have e : (L / a) * X / 2 = (L * X / 2) / a := by ring
  rw [e]
  exact div_le_div_of_nonneg_right key ha0.le

/-- **odd c: the self side plus the ledger.** -/
theorem self_ledger_odd {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm μp qp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hμp : ∀ j, Col (μp j))
    (hqp : ∀ j, Col (qp j))
    {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q)
    {a k t₀ w γ D L Λ b e κ' : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a) (ha1000 : 1000 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hΛ : 200 ≤ Λ) (hΛa : Λ ≤ a) (hΛk : 160 * k ^ 3 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ : 6 / 13 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hw : w ≤ 1 / 2) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : 2 * ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 24)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 6) - Q (fm j) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (7 / 6) - Q (rd a μ q) (2 * γ)))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (7 / 6) - Q (rd a μ q) (2 * γ)))))
    (hY : 4 * γ + 2 * (Q (rd a μ q) (Λ / 2) - γ) ≤ Λ / 2)
    (hβ : γ - Q (rd a μ q) γ ≤ γ / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * γ)..(Λ / 2), q s) ≤ γ / 8)
    (hG : Q (rd a μ q) (Λ / 2) ≤ γ + 1) (hE : E Λ (rd a μ q) ≤ 1) :
    γ ^ 2 / (a * (2 * Λ + 1))
        + (Λ / a) * ((1 - 2 / a) * (2 * ((1 - min 1 (2 * γ)) / 2)
            - ((1 - min 1 (2 * γ)) / 2) / Λ) ^ 2 / 2) / 2
        + RedLin a μ q γ + BlueOne a Λ μ q
        + slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
        + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (2 - ξ) - Q (rd a (μp j) (qp j)) (7 / 6 - ξ)))
        + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (rd a (μp j) (qp j)) (L - 1) - Q (rd a (μp j) (qp j)) 2))
      ≤ E Λ (rd a μ q)
        + (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ), μ (Λ * ω) * max (Pf (rd a μ q) ω) 0)
        + (Λ / a) * (∫ ω in (2 * γ)..(max 1 (2 * γ)), (1 - μ (Λ * ω)) * max (-Pf (rd a μ q) ω) 0)
        + 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + (∫ ω in (1:ℝ)..L, AxaySO.T2f S fm (fun j => rd a (μp j) (qp j)) (fun ω => -Pf (rd a μ q) ω) ω)
        + (∫ ω in γ..(min 1 (2 * γ)), min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12)) / 2
        + 32 * (27 * k * (t₀ + 8 * (7 / 6 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha12 : (12:ℝ) ≤ a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hk0 : (0:ℝ) ≤ k := by linarith
  have hγ25 : (2:ℝ) / 5 ≤ γ := by linarith
  have hgn : 0 ≤ (1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s := by
    apply mul_nonneg (one_sub_inv_nonneg ha1)
    exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => hq.nonneg x)
  have hled := ledger_odd_full s ν G S fm μp qp hfm hμp hqp hμ hq hk ha haJ ha1000 hcard hcardS hD
    hν iG h0 h1 hGs (by linarith) hRF hbal hγ25 hγ1 hb2γ hγb hb hκ he hw ht₀ hn hnk hP hL hLY hGb
  rcases lt_or_ge γ (1 / 2) with hlt | hge
  · have em : min 1 (2 * γ) = 2 * γ := min_eq_right (by linarith)
    have eM : max 1 (2 * γ) = 1 := max_eq_left (by linarith)
    have ed : (1 - 2 * γ) / 2 = 1 / 2 - γ := by ring
    rw [em, ed] at hled ⊢
    rw [eM]
    have hδ : 1 / 2 - γ ≤ γ / 12 := by linarith
    have hself := self_G_lt_link_g hμ hq ha12 hΛ hΛa hγ25 hlt hδ hbal hY hβ hg hG hE
    have hpay := def_paid hk0 ha12 hΛ hΛk (by linarith : (0:ℝ) ≤ 1 / 2 - γ)
    linarith
  · have em : min 1 (2 * γ) = 1 := min_eq_left (by linarith)
    have eM : max 1 (2 * γ) = 2 * γ := max_eq_right (by linarith)
    rw [em] at hled ⊢
    rw [eM, intervalIntegral.integral_same]
    have hself := self_G_ge_link_g hμ hq ha12 (by linarith : (48:ℝ) ≤ Λ) hΛa hγ25 hbal hY hβ hg
    have hz : (Λ / a) * ((1 - 2 / a) * (2 * ((1 - 1) / 2) - ((1 - 1) / 2) / Λ) ^ 2 / 2) / 2 = 0 := by
      ring
    have hz2 : 128 * k ^ 3 * ((1 - 1) / 2) ^ 2 / a = 0 := by ring
    have hγg : γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s)
        ≤ γ * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s) := by nlinarith
    rw [hz]
    linarith

/-- **even c: the self side (mean of the two self classes) plus the ledger.** -/
theorem self_ledger_even {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm μp qp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hμp : ∀ j, Col (μp j))
    (hqp : ∀ j, Col (qp j))
    {μ0 q0 μ1 q1 : ℝ → ℝ} (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a k t₀ w γ D L Λ b e κ' : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a) (ha1000 : 1000 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hΛ : 200 ≤ Λ) (hΛa : Λ ≤ a) (hΛk : 160 * k ^ 3 ≤ Λ) (hRF : RedFirst (AxayC2.avg q0 q1) (Λ / 2) b e)
    (hbal : Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ) = γ) (hγ : 6 / 13 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hw : w ≤ 1 / 2) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 12)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 6) - Q (fm j) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (7 / 6) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ)))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (7 / 6) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ)))))
    (hY : 4 * γ + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (Λ / 2) - γ) ≤ Λ / 2)
    (hβ : γ - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) γ ≤ γ / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * γ)..(Λ / 2), AxayC2.avg q0 q1 s) ≤ γ / 8)
    (hG : Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (Λ / 2) ≤ γ + 1) (hE : AxayC2.E2 Λ (rd a μ0 q0) (rd a μ1 q1) ≤ 1) :
    γ ^ 2 / (a * (2 * Λ + 1))
        + (Λ / a) * ((1 - 2 / a) * (2 * ((1 - min 1 (2 * γ)) / 2)
            - ((1 - min 1 (2 * γ)) / 2) / Λ) ^ 2 / 2) / 2
        + RedLin a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1) γ + BlueOne a Λ (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)
        + slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
        + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (2 - ξ) - Q (rd a (μp j) (qp j)) (7 / 6 - ξ)))
        + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (rd a (μp j) (qp j)) (L - 1) - Q (rd a (μp j) (qp j)) 2))
      ≤ AxayC2.E2 Λ (rd a μ0 q0) (rd a μ1 q1)
        + (Λ / a) * (∫ ω in (0:ℝ)..(γ / Λ), AxayC2.avg μ0 μ1 (Λ * ω) * max (Pf (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) ω) 0)
        + (Λ / a) * (∫ ω in (2 * γ)..(max 1 (2 * γ)), (1 - AxayC2.avg μ0 μ1 (Λ * ω)) * max (-Pf (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) ω) 0)
        + 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + (∫ ω in (1:ℝ)..L, AxaySO.T2f S fm (fun j => rd a (μp j) (qp j)) (fun ω => 2 * -Pf (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) ω) ω)
        + (∫ ω in γ..(min 1 (2 * γ)), min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12)) / 2
        + 32 * (27 * k * (t₀ + 8 * (7 / 6 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha12 : (12:ℝ) ≤ a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hk0 : (0:ℝ) ≤ k := by linarith
  have hγ25 : (2:ℝ) / 5 ≤ γ := by linarith
  have hgn : 0 ≤ (1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), AxayC2.avg q0 q1 s := by
    apply mul_nonneg (one_sub_inv_nonneg ha1)
    exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => (AxayC2.Col.avg hq0 hq1).nonneg x)
  have hbal2 : Q (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) (2 * γ) = γ := by
    rw [← AxayC2.rd_avg]; exact hbal
  have hled := ledger_even_full s ν G S fm μp qp hfm hμp hqp hμ0 hq0 hμ1 hq1 hk ha haJ ha1000 hcard hcardS hD
    hν iG h0 h1 hGs (by linarith) hRF hbal2 hγ25 hγ1 hb2γ hγb hb hκ he hw ht₀ hn hnk hP hL hLY hGb
  rcases lt_or_ge γ (1 / 2) with hlt | hge
  · have em : min 1 (2 * γ) = 2 * γ := min_eq_right (by linarith)
    have eM : max 1 (2 * γ) = 1 := max_eq_left (by linarith)
    have ed : (1 - 2 * γ) / 2 = 1 / 2 - γ := by ring
    rw [em, ed] at hled ⊢
    rw [eM]
    have hδ : 1 / 2 - γ ≤ γ / 12 := by linarith
    have hself := AxayC2.self_G_lt_link_even_g hμ0 hq0 hμ1 hq1 ha12 hΛ hΛa hγ25 hlt hδ hbal hY hβ hg hG hE
    have hpay := def_paid hk0 ha12 hΛ hΛk (by linarith : (0:ℝ) ≤ 1 / 2 - γ)
    linarith
  · have em : min 1 (2 * γ) = 1 := min_eq_left (by linarith)
    have eM : max 1 (2 * γ) = 2 * γ := max_eq_right (by linarith)
    rw [em] at hled ⊢
    rw [eM, intervalIntegral.integral_same]
    have hself := AxayC2.self_G_ge_link_even_g hμ0 hq0 hμ1 hq1 ha12 (by linarith : (48:ℝ) ≤ Λ) hΛa hγ25 hbal hY hβ hg
    have hz : (Λ / a) * ((1 - 2 / a) * (2 * ((1 - 1) / 2) - ((1 - 1) / 2) / Λ) ^ 2 / 2) / 2 = 0 := by
      ring
    have hz2 : 128 * k ^ 3 * ((1 - 1) / 2) ^ 2 / a = 0 := by ring
    have hγg : γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), AxayC2.avg q0 q1 s)
        ≤ γ * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), AxayC2.avg q0 q1 s) := by nlinarith
    rw [hz]
    linarith

end AxayCO
