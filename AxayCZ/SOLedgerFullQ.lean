import AxayCZ.SOLedgerFull
import AxayCZ.SOLedgerEvenQ
/-
  [Quarter version: shells and the T2 block range reach 1/4 (omega up to 5/4); the pair
   share of T2 starts at 5/4.  Names live in AxayCO.QT.]
  AxayCZ.SOLedgerFull — the ledger with every top-blue input supplied, for all `γ ∈ [2/5, 3/5]`.

  Put `m = min(1, 2γ)` (so `3/4 ≤ m ≤ 1`, `m ≤ 2γ`, `γ ≤ m − 1/8`).
  * `TB_split_m`: the J₊ blue on `[3/4, 1]` is `NA/a + Z + (blue on (m, 1])`, with
    `Z = (1 − 1/a)·highBlue(m)` and the last part at most `k(1 − m) = 2k·δm`, `δm = (1 − m)/2`.
  * `HB_link_m`: T₁'s kept high blue gives `HB = ∫_γ^m min(2(1 − w)·highBlue, (2γ − ω)/12)
    ≥ Z²/(96k²)` (`hb_gain_lip` with the top `m`).
  * `ledger_odd_full`, `ledger_even_full`: `ledger_odd`, `ledger_even` with these inputs; the
    only top-blue charge left on the right is `HB/2 + 128k³δm²/a`, and `δm = 0` when `γ ≥ 1/2`.
-/

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayCO.QT

/-- the non-multiple blue on `[¾, m]` grows at rate at most `k` below `m` -/
lemma highBlue_lip_m {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j))
    {k m : ℝ} (hcard : (S.card : ℝ) ≤ k) (hm : 3 / 4 ≤ m) {ω : ℝ} (hω : ω ≤ m) :
    highBlue S qp m - k * (m - ω) ≤ highBlue S qp ω := by
  have h : highBlue S qp m - highBlue S qp ω ≤ ∑ j ∈ S, (m - ω) := by
    unfold highBlue
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [max_eq_left hm]
    have hω' : max ω (3 / 4) ≤ m := max_le hω hm
    have := Q_mono (hqp j) hω'
    have := le_max_left ω (3 / 4)
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have h1 : 0 ≤ m - ω := by linarith
  have h0 : (0:ℝ) ≤ S.card := by positivity
  nlinarith

lemma highBlue_le_m {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j))
    {k m : ℝ} (hcard : (S.card : ℝ) ≤ k) (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1) :
    highBlue S qp m ≤ k / 4 := by
  have h : highBlue S qp m ≤ ∑ j ∈ S, (1 / 4 : ℝ) := by
    unfold highBlue
    apply Finset.sum_le_sum
    intro j _
    rw [max_eq_left hm]
    have := Q_mono (hqp j) hm
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith

/-- **the high-blue share up to `m`** (`3/4 ≤ m ≤ 1`, `m ≤ 2γ`, `γ ≤ m − 1/8`) -/
theorem HB_link_m {κ : Type*} (S : Finset κ) (qp : κ → ℝ → ℝ) (hqp : ∀ j, Col (qp j))
    {a k γ w m : ℝ} (hk : 1 ≤ k) (hcard : (S.card : ℝ) ≤ k) (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1)
    (hm2 : m ≤ 2 * γ) (hγm : γ ≤ m - 1 / 8) (hw : w ≤ 1 / 2) (ha : 1 ≤ a) :
    ((1 - 1 / a) * highBlue S qp m) ^ 2 / (96 * k ^ 2)
      ≤ ∫ ω in γ..m, min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12) := by
  have hk0 : 0 < k := by linarith
  have hZm0 := highBlue_nonneg S qp hqp m
  have hZmk := highBlue_le_m S qp hqp hcard hm hm1
  have hL : γ ≤ m - highBlue S qp m / (2 * k) := by
    have : highBlue S qp m / (2 * k) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hc : Continuous (fun ω => min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12)) :=
    (continuous_const.mul (continuous_highBlue S qp hqp)).min
      ((continuous_const.sub continuous_id).div_const 12)
  have h := AxaySO.hb_gain_lip (γ := γ) (m := m) (w := w) (k := k)
    (Zm := highBlue S qp m) (Z := highBlue S qp) (by linarith) hw hZm0 hL hm2
    (fun ω _ => highBlue_nonneg S qp hqp ω)
    (fun ω hω => highBlue_lip_m S qp hqp hcard hm hω.2)
    (hc.intervalIntegrable _ _)
  have ha0 : (0:ℝ) < a := by linarith
  have h1a : 0 ≤ 1 / a := by positivity
  have h1 : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
    linarith
  have hsq : ((1 - 1 / a) * highBlue S qp m) ^ 2 ≤ (highBlue S qp m) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h1 hZm0) (by nlinarith) 2
  have := div_le_div_of_nonneg_right hsq (by positivity : (0:ℝ) ≤ 96 * k ^ 2)
  linarith

/-- **top blue up to `m`**: `Σ topBlue(rd a μ⁺ q⁺) ≤ NA/a + Z + 2k·(1 − m)/2` with
  `Z = (1 − 1/a)·highBlue(m)` (the blue on `(m, 1]` costs at most `k(1 − m)`) -/
theorem TB_split_m {κ : Type*} (S : Finset κ) (μp qp : κ → ℝ → ℝ) (hμp : ∀ j, Col (μp j))
    (hqp : ∀ j, Col (qp j)) {a k m : ℝ} (ha : 1 ≤ a) (hcardS : (S.card : ℝ) ≤ k)
    (hm : 3 / 4 ≤ m) (hm1 : m ≤ 1) :
    ∑ j ∈ S, AxaySO.topBlue (rd a (μp j) (qp j))
        ≤ (∑ j ∈ S, AxaySO.topBlue (μp j)) / a + (1 - 1 / a) * highBlue S qp m
          + 2 * k * ((1 - m) / 2)
      ∧ ∑ j ∈ S, AxaySO.topBlue (μp j) ≤ k / 4
      ∧ 0 ≤ (1 - 1 / a) * highBlue S qp m := by
  obtain ⟨he, hNA, _⟩ := TB_split S μp qp hμp hqp ha hcardS
  have ha0 : (0:ℝ) < a := by linarith
  have h1a : 0 ≤ 1 / a := by positivity
  have h1 : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
    linarith
  refine ⟨?_, hNA, mul_nonneg h1 (highBlue_nonneg S qp hqp m)⟩
  have hq : ∑ j ∈ S, AxaySO.topBlue (qp j) ≤ highBlue S qp m + ∑ j ∈ S, (1 - m) := by
    unfold highBlue
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    unfold AxaySO.topBlue
    rw [max_eq_left hm]
    have := Q_mono (hqp j) hm1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hq
  have hc : (S.card : ℝ) * (1 - m) ≤ k * (1 - m) :=
    mul_le_mul_of_nonneg_right hcardS (by linarith)
  have hk0 : 0 ≤ k * (1 - m) := le_trans (by positivity) hc
  have h2 : (1 - 1 / a) * ∑ j ∈ S, AxaySO.topBlue (qp j)
      ≤ (1 - 1 / a) * highBlue S qp m + k * (1 - m) := by
    have := mul_le_mul_of_nonneg_left hq h1
    nlinarith
  rw [he]
  linarith

theorem ledger_odd_full {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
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
    (hΛ : 4 ≤ Λ) (hRF : RedFirst q (Λ / 2) b e)
    (hbal : Q (rd a μ q) (2 * γ) = γ) (hγ : 2 / 5 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hw : w ≤ 1 / 2) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : 2 * ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 24)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (5 / 4) - Q (rd a μ q) (2 * γ))))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a μ q) (5 / 4) - Q (rd a μ q) (2 * γ))))) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (2 - ξ) - Q (rd a (μp j) (qp j)) (5 / 4 - ξ)))
      + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (rd a (μp j) (qp j)) (L - 1) - Q (rd a (μp j) (qp j)) 2))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm (fun j => rd a (μp j) (qp j)) (fun ω => -Pf (rd a μ q) ω) ω)
          + γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), q s)) + (∫ ω in γ..(min 1 (2 * γ)),
            min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12)) / 2
        + 128 * k ^ 3 * ((1 - min 1 (2 * γ)) / 2) ^ 2 / a
        + 32 * (27 * k * (t₀ + 8 * (5 / 4 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hk0 : 0 < k := by linarith
  have hfp : ∀ j, Col (rd a (μp j) (qp j)) := fun j => Col.rd ha1 (hμp j) (hqp j)
  set m := min 1 (2 * γ) with hmdef
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ 2 * γ := min_le_right _ _
  have hm34 : 3 / 4 ≤ m := le_min (by norm_num) (by linarith)
  have hγm : γ ≤ m - 1 / 8 := by
    rcases le_total 1 (2 * γ) with h | h
    · rw [hmdef, min_eq_left h]; linarith
    · rw [hmdef, min_eq_right h]; linarith
  obtain ⟨hTB, hNA, hZ⟩ := TB_split_m S μp qp hμp hqp ha1 hcardS hm34 hm1
  have hHB := HB_link_m S qp hqp hk hcardS hm34 hm1 hm2 hγm hw (a := a) ha1
  have h := ledger_odd s ν G S fm (fun j => rd a (μp j) (qp j)) hfm hfp hμ hq
    (Z := (1 - 1 / a) * highBlue S qp m)
    (TB := ∑ j ∈ S, AxaySO.topBlue (rd a (μp j) (qp j)))
    (NA := ∑ j ∈ S, AxaySO.topBlue (μp j)) (δm := (1 - m) / 2)
    (DEF := 128 * k ^ 3 * ((1 - m) / 2) ^ 2 / a)
    (HB := ∫ ω in γ..m, min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12))
    hk ha haJ ha1000 hcard hcardS hD hν iG h0 h1 hGs hΛ hRF hbal hγ hγ1 hb2γ hγb hb hκ he hZ ht₀
    hn hnk hP hL hLY hGb le_rfl hTB hNA hHB le_rfl
  exact h

theorem ledger_even_full {ι κ : Type*} (s : Finset ι) (ν G : ι → ℝ → ℝ)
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
    (hΛ : 4 ≤ Λ) (hRF : RedFirst (AxayC2.avg q0 q1) (Λ / 2) b e)
    (hbal : Q (AxayC2.avg (rd a μ0 q0) (rd a μ1 q1)) (2 * γ) = γ) (hγ : 2 / 5 ≤ γ) (hγ1 : γ ≤ 3 / 5) (hb2γ : b ≤ 2 * γ)
    (hγb : γ - b ≤ κ') (hb : b ≤ 53 / 100) (hκ : κ' ≤ 1 / 1000) (he : e ≤ 1 / 1000)
    (hw : w ≤ 1 / 2) (ht₀ : 0 ≤ t₀)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hnk : ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t ≤ k / 4)
    (hP : ∑ j ∈ S, Q (fm j) 1 ≤ 1 / 12)
    (hL : 3 ≤ L) (hLY : L ≤ Λ / 2)
    (hGb : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤
      (∑ j ∈ S, (Q (fm j) (1 / 4) - Q (fm j) (min (1 / 4) (max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (5 / 4) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ))))))))
      + t₀ + max (16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a)
        (4 * (max (2 * γ - 1) 0 + 2 * (Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (5 / 4) - Q (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) (2 * γ))))) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      + 2 * (∑ j ∈ S, ∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (2 - ξ) - Q (rd a (μp j) (qp j)) (5 / 4 - ξ)))
      + 2 * (∑ j ∈ S, Q (fm j) 1 * (Q (rd a (μp j) (qp j)) (L - 1) - Q (rd a (μp j) (qp j)) 2))
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
        + ((∫ ω in (1:ℝ)..L, AxaySO.T2f S fm (fun j => rd a (μp j) (qp j)) (fun ω => 2 * -Pf (rd a (AxayC2.avg μ0 μ1) (AxayC2.avg q0 q1)) ω) ω)
          + γ / 2 * ((1 - 1 / a) * ∫ s in (2 * γ)..(Λ / 2), AxayC2.avg q0 q1 s)) + (∫ ω in γ..(min 1 (2 * γ)),
            min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12)) / 2
        + 128 * k ^ 3 * ((1 - min 1 (2 * γ)) / 2) ^ 2 / a
        + 32 * (27 * k * (t₀ + 8 * (5 / 4 - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hk0 : 0 < k := by linarith
  have hfp : ∀ j, Col (rd a (μp j) (qp j)) := fun j => Col.rd ha1 (hμp j) (hqp j)
  set m := min 1 (2 * γ) with hmdef
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ 2 * γ := min_le_right _ _
  have hm34 : 3 / 4 ≤ m := le_min (by norm_num) (by linarith)
  have hγm : γ ≤ m - 1 / 8 := by
    rcases le_total 1 (2 * γ) with h | h
    · rw [hmdef, min_eq_left h]; linarith
    · rw [hmdef, min_eq_right h]; linarith
  obtain ⟨hTB, hNA, hZ⟩ := TB_split_m S μp qp hμp hqp ha1 hcardS hm34 hm1
  have hHB := HB_link_m S qp hqp hk hcardS hm34 hm1 hm2 hγm hw (a := a) ha1
  have h := ledger_even s ν G S fm (fun j => rd a (μp j) (qp j)) hfm hfp hμ0 hq0 hμ1 hq1
    (Z := (1 - 1 / a) * highBlue S qp m)
    (TB := ∑ j ∈ S, AxaySO.topBlue (rd a (μp j) (qp j)))
    (NA := ∑ j ∈ S, AxaySO.topBlue (μp j)) (δm := (1 - m) / 2)
    (DEF := 128 * k ^ 3 * ((1 - m) / 2) ^ 2 / a)
    (HB := ∫ ω in γ..m, min (2 * (1 - w) * highBlue S qp ω) ((2 * γ - ω) / 12))
    hk ha haJ ha1000 hcard hcardS hD hν iG h0 h1 hGs hΛ hRF hbal hγ hγ1 hb2γ hγb hb hκ he hZ ht₀
    hn hnk hP hL hLY hGb le_rfl hTB hNA hHB le_rfl
  exact h

end AxayCO.QT
