/-
  AxayCZ.SOLedgerTB — the ledger with the top-blue inputs supplied.

  The `J₊` member of a pair is `rd a μ⁺ q⁺` (multiples `μ⁺` with weight `1/a`, non-multiples
  `q⁺`). Its blue on `[3/4, 1]` splits exactly as `NA/a + Z` (`TB_split`), with `NA ≤ k/4`
  automatically. With `δm = 0` the `DEF` share is `0`. So `ledger_odd_tb`, `ledger_even_tb`
  are `ledger_odd`, `ledger_even` with no top-blue input left except the high-blue share
  `HB ≥ Z²/(96k²)`, `Z = (1 − 1/a) Σ topBlue q⁺`.
-/
import AxayCZ.SOLedgerEven

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO

/-- the `J₊` top blue splits into blue multiples and high blue non-multiples:
  `Σ topBlue(rd a μ⁺ q⁺) = NA/a + Z`, `NA = Σ topBlue μ⁺ ≤ k/4`, `Z = (1 − 1/a) Σ topBlue q⁺ ≥ 0` -/
theorem TB_split {κ : Type*} (S : Finset κ) (μp qp : κ → ℝ → ℝ) (hμp : ∀ j, Col (μp j))
    (hqp : ∀ j, Col (qp j)) {a k : ℝ} (ha : 1 ≤ a) (hcardS : (S.card : ℝ) ≤ k) :
    ∑ j ∈ S, AxaySO.topBlue (rd a (μp j) (qp j))
        = (∑ j ∈ S, AxaySO.topBlue (μp j)) / a + (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j)
      ∧ ∑ j ∈ S, AxaySO.topBlue (μp j) ≤ k / 4
      ∧ 0 ≤ (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j) := by
  have ha0 : (0:ℝ) < a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold AxaySO.topBlue
    have e := int_rd_split (a := a) (hμp j) (hqp j) (3 / 4) 1
    rw [Q_sub (Col.rd ha (hμp j) (hqp j)), Q_sub (hμp j), Q_sub (hqp j), e]
    field_simp
    ring
  · have h : ∀ j ∈ S, AxaySO.topBlue (μp j) ≤ 1 / 4 := by
      intro j _
      unfold AxaySO.topBlue
      have := Q_mono (hμp j) (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      linarith
    have := Finset.sum_le_sum h
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  · have hk1 : 0 ≤ 1 - 1 / a := by
      have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
      linarith
    exact mul_nonneg hk1 (Finset.sum_nonneg (fun j _ => AxaySO.topBlue_nonneg (hqp j)))

theorem ledger_odd_tb {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm μp qp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hμp : ∀ j, Col (μp j))
    (hqp : ∀ j, Col (qp j))
    {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q)
    {a k t₀ HB γ D L Λ b e κ' : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a) (ha1000 : 1000 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hΛ : 4 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ : 2 / 5 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : 2 * ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 24)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 6) - Q (fm j) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (7 / 6) - Q (rd a μ q) (2 * γ)))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (7 / 6) - Q (rd a μ q) (2 * γ)))))
    (hHB : ((1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j)) ^ 2 / (96 * k ^ 2) ≤ HB) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (2 - ξ) - Q (rd a (μp j) (qp j)) (7 / 6 - ξ)))
      + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (rd a (μp j) (qp j)) (L - 1) - Q (rd a (μp j) (qp j)) 2))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm (fun j => rd a (μp j) (qp j)) (fun ω => -Pf (rd a μ q) ω) ω)
          + γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s)) + HB / 2
        + 32 * (27 * k * (t₀ + 8 * (7 / 6 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hk0 : 0 < k := by linarith
  have hfp : ∀ j, Col (rd a (μp j) (qp j)) := fun j => Col.rd ha1 (hμp j) (hqp j)
  obtain ⟨hsplit, hNA, hZ⟩ := TB_split S μp qp hμp hqp ha1 hcardS
  have h := ledger_odd s ν G S fm (fun j => rd a (μp j) (qp j)) hfm hfp hμ hq
    (Z := (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j))
    (TB := (∑ j ∈ S, AxaySO.topBlue (μp j)) / a + (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j))
    (NA := ∑ j ∈ S, AxaySO.topBlue (μp j)) (δm := 0) (DEF := 0)
    hk ha haJ ha1000 hcard hcardS hD hν iG h0 h1 hGs hΛ hRF hbal hγ hγ1 hb2γ hγb hb hκ he hZ ht₀
    hn hnk hP hL hLY hGb hsplit.le (by simp) hNA hHB (by simp)
  simpa using h

theorem ledger_even_tb {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
    (S : Finset κ) (fm μp qp : κ → ℝ → ℝ) (hfm : ∀ j, Col (fm j)) (hμp : ∀ j, Col (μp j))
    (hqp : ∀ j, Col (qp j))
    {μ0 q0 μ1 q1 : ℝ → ℝ} (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    {a k t₀ HB γ D L Λ b e κ' : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a) (ha1000 : 1000 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hcardS : (S.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hΛ : 4 ≤ Λ) (hRF : RedFirst (AxayC2.avg q0 q1) (Λ / 2) b e)
    (hbal : Q (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) (2 * γ) = γ) (hγ : 2 / 5 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 12)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 6) - Q (fm j) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (7 / 6) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ)))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (7 / 6) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ)))))
    (hHB : ((1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j)) ^ 2 / (96 * k ^ 2) ≤ HB) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (2 - ξ) - Q (rd a (μp j) (qp j)) (7 / 6 - ξ)))
      + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (rd a (μp j) (qp j)) (L - 1) - Q (rd a (μp j) (qp j)) 2))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm (fun j => rd a (μp j) (qp j)) (fun ω => 2 * -Pf (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) ω) ω)
          + γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), AxayC2.avg q0 q1 s)) + HB / 2
        + 32 * (27 * k * (t₀ + 8 * (7 / 6 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hk0 : 0 < k := by linarith
  have hfp : ∀ j, Col (rd a (μp j) (qp j)) := fun j => Col.rd ha1 (hμp j) (hqp j)
  obtain ⟨hsplit, hNA, hZ⟩ := TB_split S μp qp hμp hqp ha1 hcardS
  have h := ledger_even s ν G S fm (fun j => rd a (μp j) (qp j)) hfm hfp hμ0 hq0 hμ1 hq1
    (Z := (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j))
    (TB := (∑ j ∈ S, AxaySO.topBlue (μp j)) / a + (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j))
    (NA := ∑ j ∈ S, AxaySO.topBlue (μp j)) (δm := 0) (DEF := 0)
    hk ha haJ ha1000 hcard hcardS hD hν iG h0 h1 hGs hΛ hRF hbal hγ hγ1 hb2γ hγb hb hκ he hZ ht₀
    hn hnk hP hL hLY hGb hsplit.le (by simp) hNA hHB (by simp)
  simpa using h

end AxayCO
