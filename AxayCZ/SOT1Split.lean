/-
  AxayCZ.SOT1Split — the even `T₁` cap split.

  `qR q m` is `q` with the window `(¾, m]` made fully red.  Pointwise
    `1 − rd a μ q = (1 − rd a μ (qR q m)) + hbF a q m`,
  so `BPC(q) = BPC(qR) + YhbC(q)`, while `YloC`, `QmC` do not see the change and `YhbC(qR) = 0`.
  With the even cap `2P` and `min(2p, A + B) ≥ min(p, A) + min(p, B)` (`p, A, B ≥ 0`):
    `∫₀¹ min((2P)₊, BPC q) ≥ ∫₀¹ min(P₊, BPC qR) + ∫₀¹ min(P₊, YhbC q)`  (`T1_cap_split`),
  and `T1_tsR` is `T1_ts` with `qR` in the `T1_pairs_net` part (no `Yhb` term there).
-/
import AxayCZ.SOT1Ts
import AxayCZ.SODef

open MeasureTheory Set Asym Finset

noncomputable section

namespace AxayCO

variable {κ : Type*} (S : Finset κ) (μp qp fm : κ → ℝ → ℝ) {a : ℝ}

def qR (q : ℝ → ℝ) (m : ℝ) (y : ℝ) : ℝ := if 3 / 4 < y ∧ y ≤ m then 1 else q y

lemma col_qR {q : ℝ → ℝ} (hq : Col q) (m : ℝ) : Col (qR q m) := by
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · exact Measurable.ite (measurableSet_Ioc (a := (3 / 4 : ℝ)) (b := m)) measurable_const hq.meas
  · unfold qR; split_ifs
    · norm_num
    · exact hq.nonneg x
  · unfold qR; split_ifs
    · exact le_refl _
    · exact hq.le_one x

lemma blue_qR {μ q : ℝ → ℝ} (m x : ℝ) :
    1 - rd a μ q x = (1 - rd a μ (qR q m) x) + hbF a q m x := by
  unfold hbF winF qR rd
  by_cases h : 3 / 4 < x ∧ x ≤ m
  · simp only [h, and_self, if_true]; ring
  · simp only [h, if_false]; ring

lemma klF_qR {μ q : ℝ → ℝ} (m : ℝ) : klF (rd a μ (qR q m)) = klF (rd a μ q) := by
  funext x
  unfold klF cutF rd qR
  by_cases h : x ≤ 3 / 4
  · have hn : ¬(3 / 4 < x ∧ x ≤ m) := fun h' => by linarith [h'.1]
    simp only [h, hn, if_true, if_false]
  · simp only [h, if_false]

lemma hbF_qR {q : ℝ → ℝ} (m : ℝ) : hbF a (qR q m) m = fun _ => 0 := by
  funext x
  unfold hbF winF qR
  by_cases h : 3 / 4 < x ∧ x ≤ m
  · simp only [h, and_self, if_true]; ring
  · simp only [h, if_false]

def qRs (qp : κ → ℝ → ℝ) (m : ℝ) : κ → ℝ → ℝ := fun j => qR (qp j) m

lemma YloC_qR (m : ℝ) : YloC S a μp (qRs qp m) = YloC S a μp qp := by
  funext ω; unfold YloC qRs; simp only [klF_qR]

lemma QmC_qR (m : ℝ) : QmC S a μp (qRs qp m) fm m = QmC S a μp qp fm m := by
  funext ω; unfold QmC qRs; simp only [klF_qR]

lemma YhbC_qR (m : ℝ) : YhbC S a (qRs qp m) fm m = fun _ => 0 := by
  funext ω; unfold YhbC qRs; simp only [hbF_qR]; unfold RRx; simp

lemma BPC_split (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) (m ω : ℝ) :
    BPC S a μp qp fm ω = BPC S a μp (qRs qp m) fm ω + YhbC S a qp fm m ω := by
  unfold BPC YhbC qRs
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 : Col (fun x => 1 - rd a (μp j) (qR (qp j) m) x) :=
    (Col.rd ha (hμ j hj) (col_qR (hq j hj) m)).compl
  have h2 : Col (hbF a (qp j) m) := col_hbF ha (hq j hj) m
  have e : (fun x => 1 - rd a (μp j) (qp j) x)
      = fun x => (1 - rd a (μp j) (qR (qp j) m) x) + hbF a (qp j) m x := by
    funext x; exact blue_qR m x
  unfold BBx
  rw [e, AxaySO.RRx_add_left h1 h2 (hf j hj).compl]
  ring

lemma min_two_split {p A B : ℝ} :
    min p A + min p B ≤ min (2 * p) (A + B) := by
  rcases le_total p A with h1 | h1 <;> rcases le_total p B with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;> apply le_min <;> linarith

/-- the even cap split of `T₁` -/
theorem T1_cap_split (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {P : ℝ → ℝ} (hPm : Measurable P) (m : ℝ) :
    (∫ ω in (0:ℝ)..1, min (max (P ω) 0) (BPC S a μp (qRs qp m) fm ω))
      + ∫ ω in (0:ℝ)..1, min (max (P ω) 0) (YhbC S a qp fm m ω)
      ≤ ∫ ω in (0:ℝ)..1, min (max (2 * P ω) 0) (BPC S a μp qp fm ω) := by
  have hqR : ∀ j ∈ S, Col (qRs qp m j) := fun j hj => col_qR (hq j hj) m
  have mB := meas_BPC S μp qp fm ha hμ hq hf
  have mBR := meas_BPC S μp (qRs qp m) fm ha hμ hqR hf
  have eY : YhbC S a qp fm m = fun ω => BPC S a μp qp fm ω - BPC S a μp (qRs qp m) fm ω := by
    funext ω; rw [BPC_split S μp qp fm ha hμ hq hf m ω]; ring
  have mY : Measurable (YhbC S a qp fm m) := by rw [eY]; exact mB.sub mBR
  have hBn : ∀ ω, 0 ≤ ω → 0 ≤ BPC S a μp qp fm ω := fun ω hω => BPC_nonneg S μp qp fm ha hμ hq hf hω
  have hBRn : ∀ ω, 0 ≤ ω → 0 ≤ BPC S a μp (qRs qp m) fm ω := fun ω hω =>
    BPC_nonneg S μp (qRs qp m) fm ha hμ hqR hf hω
  have hYn : ∀ ω, 0 ≤ ω → 0 ≤ YhbC S a qp fm m ω := fun ω hω => YhbC_nonneg S qp fm ha hq hf hω
  have hBle : ∀ ω ∈ Icc (0:ℝ) 1, BPC S a μp qp fm ω ≤ S.card * 2 := fun ω hω => by
    have := BPC_le S μp qp fm ha hμ hq hf hω.1
    have : (S.card : ℝ) * (2 * ω) ≤ S.card * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hω.2]) (Nat.cast_nonneg _)
    linarith
  have hsp : ∀ ω, BPC S a μp qp fm ω = BPC S a μp (qRs qp m) fm ω + YhbC S a qp fm m ω :=
    fun ω => BPC_split S μp qp fm ha hμ hq hf m ω
  have i1 : IntervalIntegrable (fun ω => min (max (P ω) 0) (BPC S a μp (qRs qp m) fm ω)) volume 0 1 :=
    ii_of_bound_on ((hPm.max measurable_const).min mBR) (by norm_num) (C := S.card * 2) (fun ω hω => by
      have h0 : 0 ≤ min (max (P ω) 0) (BPC S a μp (qRs qp m) fm ω) :=
        le_min (le_max_right _ _) (hBRn ω hω.1)
      rw [abs_of_nonneg h0]
      have := min_le_right (max (P ω) 0) (BPC S a μp (qRs qp m) fm ω)
      linarith [hBle ω hω, hsp ω, hYn ω hω.1])
  have i2 : IntervalIntegrable (fun ω => min (max (P ω) 0) (YhbC S a qp fm m ω)) volume 0 1 :=
    ii_of_bound_on ((hPm.max measurable_const).min mY) (by norm_num) (C := S.card * 2) (fun ω hω => by
      have h0 : 0 ≤ min (max (P ω) 0) (YhbC S a qp fm m ω) :=
        le_min (le_max_right _ _) (hYn ω hω.1)
      rw [abs_of_nonneg h0]
      have := min_le_right (max (P ω) 0) (YhbC S a qp fm m ω)
      linarith [hBle ω hω, hsp ω, hBRn ω hω.1])
  have i3 : IntervalIntegrable (fun ω => min (max (2 * P ω) 0) (BPC S a μp qp fm ω)) volume 0 1 :=
    ii_of_bound_on (((hPm.const_mul 2).max measurable_const).min mB) (by norm_num)
      (C := S.card * 2) (fun ω hω => by
      have h0 : 0 ≤ min (max (2 * P ω) 0) (BPC S a μp qp fm ω) :=
        le_min (le_max_right _ _) (hBn ω hω.1)
      rw [abs_of_nonneg h0]
      have := min_le_right (max (2 * P ω) 0) (BPC S a μp qp fm ω)
      linarith [hBle ω hω])
  rw [← intervalIntegral.integral_add i1 i2]
  apply intervalIntegral.integral_mono_on (by norm_num) (i1.add i2) i3
  intro ω hω
  have e2 : max (2 * P ω) 0 = 2 * max (P ω) 0 := by
    rcases le_total (P ω) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  rw [e2, hsp ω]
  exact min_two_split

theorem T1_tsR (ha : 1 ≤ a) (hμ : ∀ j ∈ S, Col (μp j)) (hq : ∀ j ∈ S, Col (qp j))
    (hf : ∀ j ∈ S, Col (fm j)) {P ρ : ℝ → ℝ} (hPm : Measurable P) {γ m x₁ ε Yx k : ℝ}
    (u L : κ → ℝ)
    (hx₁0 : 0 ≤ x₁) (hx₁γ : x₁ ≤ γ) (hγm : γ ≤ m) (hm2 : m ≤ 2 * γ) (hm1 : m ≤ 1)
    (hcard : (S.card : ℝ) ≤ k)
    (h1u : ∀ j ∈ S, 1 ≤ u j) (huL : ∀ j ∈ S, u j ≤ L j) (hL2 : ∀ j ∈ S, 2 ≤ L j)
    {ts t₀ η : ℝ} (hts : ts = m - t₀) (ht0 : 0 ≤ t₀) (h34 : 3 / 4 ≤ ts) (hk0 : 0 ≤ k)
    (hη : 0 < η) (hka : 32 * k ≤ a)
    (iρ : IntervalIntegrable ρ volume γ m)
    (hYx : ∀ ω ∈ Icc 0 x₁, YloC S a μp qp ω + YhiC S a μp m ω ≤ Yx)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC S a μp qp ω + YhiC S a μp m ω ≤ P ω)
    (hYlo : ∀ ω ∈ Icc γ m, YloC S a μp qp ω ≤ ε)
    (hP : ∀ ω ∈ Icc γ m, P ω = (2 * γ - ω) - 2 * ρ ω)
    (hρ0 : ∀ ω ∈ Icc γ m, 0 ≤ ρ ω) (hρD : ∀ ω ∈ Icc γ m, ρ ω ≤ 2 * γ - ω) :
    (∫ ω in (0:ℝ)..m, (YloC S a μp qp ω + YhiC S a μp m ω))
        - 2 * ∑ j ∈ S, ((∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
          + (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1)))
        - (2 / a + 64 * k / a ^ 2 * (t₀ / η))
            * ∑ j ∈ S, (∫ x in (3 / 4 : ℝ)..ts, (1 - μp j x) * (ts - x))
        - ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s t₀)) / a
        - (S.card : ℝ) * (64 * k / a ^ 2 * (t₀ / η * ((t₀ + η) ^ 2 / 2)))
        - x₁ * Yx - 8 * (max (ε - (2 * γ - m) / 8) 0) ^ 2
        - (4 / 3) * (∫ ω in γ..m, ρ ω)
      ≤ ∫ ω in (0:ℝ)..1, min (max (P ω) 0) (BPC S a μp (qRs qp m) fm ω) := by
  have ha0 : 0 < a := by linarith
  have hm34 : 3 / 4 ≤ m := by linarith
  set ξs : κ → ℝ := fun j => u j - Q (rd a (μp j) (qp j)) 1 with hξs
  have hξ : ∀ j ∈ S, 0 ≤ ξs j := fun j hj => by
    simp only [hξs]
    have := Q_le (Col.rd ha (hμ j hj) (hq j hj)) (show (0:ℝ) ≤ 1 by norm_num)
    linarith [h1u j hj]
  have hqR : ∀ j ∈ S, Col (qRs qp m j) := fun j hj => col_qR (hq j hj) m
  have h1 := T1_pairs_net S μp (qRs qp m) fm ha hμ hqR hf hPm ξs hx₁0 hx₁γ hγm hm2 hm1 hm34 hcard hξ iρ
    (by rw [YloC_qR]; exact hYx) (by rw [YloC_qR]; exact hlow) (by rw [YloC_qR]; exact hYlo)
    hP hρ0 hρD
  have hz : ∫ ω in γ..m, min (YhbC S a (qRs qp m) fm m ω) ((2 * γ - ω) / 12) = 0 := by
    rw [YhbC_qR]
    have : ∫ ω in γ..m, min ((fun _ : ℝ => (0:ℝ)) ω) ((2 * γ - ω) / 12) = ∫ _ in γ..m, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro ω hω; rw [uIcc_of_le hγm] at hω
      simp only
      exact min_eq_left (by linarith [hω.2])
    rw [this]; simp
  rw [hz, YloC_qR, QmC_qR] at h1
  have h2 := QmC_le_win S μp qp fm ha hμ hq hf u L hm34 hm1 h1u huL hL2
  have h3 := ramp_win_ts S μp fm hμ hf ξs hts ht0 h34 ha0 hk0 hξ hη hka

  have hD : (0:ℝ) ≤ m - 3 / 4 := by linarith
  have ewl : ∀ j ∈ S, (1 / a) * (∫ s in (0:ℝ)..(m - 3 / 4),
        (1 - μp j (m - s)) * Q (cutF (u j - Q (rd a (μp j) (qp j)) 1) (fm j)) s)
      = (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a := by
    intro j hj
    rw [one_div_mul_eq_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs; rw [uIcc_of_le hD] at hs
    simp only
    rw [Q_cutF_min (hf j hj) (hξ j hj) hs.1]
  rw [Finset.sum_congr rfl (fun j hj => by rw [ewl j hj])] at h2
  rw [Finset.mul_sum] at h2
  simp only [mul_add] at h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  have e3 : ∑ j ∈ S, 2 * ((∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a)
      = ∑ j ∈ S, 2 * (∫ s in (0:ℝ)..(m - 3 / 4), (1 - μp j (m - s)) * Q (fm j) (min s (ξs j))) / a := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [e3] at h2
  have e4 : 2 * ∑ j ∈ S, ((∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
          + (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1)))
      = ∑ j ∈ S, 2 * (∫ ξ in (0:ℝ)..1, fm j ξ * (Q (rd a (μp j) (qp j)) (L j - ξ)
              - Q (rd a (μp j) (qp j)) (u j - ξ)))
        + ∑ j ∈ S, 2 * (∫ ξ in (0:ℝ)..1, fm j ξ * min (max (u j - Q (rd a (μp j) (qp j)) 1 - ξ) 0)
              (Q (klF (rd a (μp j) (qp j))) 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [e4]
  linarith

end AxayCO
