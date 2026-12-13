import AxayCZ.ColT
import AxayCZ.Count
import AxayCZ.Card2

open Finset

namespace AxayCZ

/-- blue small self multiples -/
def M1s (a c P1 Q1 : ℕ) : Finset ℕ := (Icc 1 P1).filter (fun v => a ∣ v ∧ c ∣ 2 * v ∧ Q1 < v)
/-- blue first-half multiples -/
def M2s (a c P2 Q2 : ℕ) : Finset ℕ :=
  (Icc 1 P2).filter (fun v => a ∣ v ∧ ¬ c ∣ 2 * v ∧ 2 * (v % c) < c ∧ Q2 < v)
/-- pairs `(x, y)`, `x` a blue small self multiple, `y > P1` -/
def Bset (a c P1 P2 Q1 : ℕ) : Finset (ℕ × ℕ) :=
  (M1s a c P1 Q1 ×ˢ Icc 1 P2).filter (fun q => P1 < q.2 ∧ q.1 + q.2 ≤ P2 ∧ c ∣ q.1 + q.2)
/-- pairs `(x, y)`, `x` a blue first-half multiple -/
def Cset (a c P2 Q2 : ℕ) : Finset (ℕ × ℕ) :=
  (M2s a c P2 Q2 ×ˢ Icc 1 P2).filter (fun q => 0 < q.2 ∧ q.1 + q.2 ≤ P2 ∧ c ∣ q.1 + q.2)

/-- red ordered monochromatic solutions -/
def monoR (a c n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 + a * t.2.1 = c * t.2.2 ∧ col t.1 = true ∧ col t.2.1 = true ∧
      col t.2.2 = true)).card
/-- blue ordered monochromatic solutions -/
def monoB (a c n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 + a * t.2.1 = c * t.2.2 ∧ col t.1 = false ∧ col t.2.1 = false ∧
      col t.2.2 = false)).card

lemma monoC_le_R_B (a c n : ℕ) (col : ℕ → Bool) :
    monoC a c n col ≤ monoR a c n col + monoB a c n col := by
  unfold monoC monoR monoB
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro t ht
  simp only [mem_filter, mem_union] at ht ⊢
  obtain ⟨hm, h, h1, h2⟩ := ht
  cases hz : col t.2.2 <;> simp_all

variable {a c n P1 P2 P3 Q1 Q2 : ℕ}

theorem monoR_colT_le (ha : 1 ≤ a) (hc : 1 ≤ c) (hca : c ≤ a) (hac : Nat.Coprime a c)
    (hP3 : P3 = c * n / a) (hP2 : P2 = c * P3 / a) (hP1 : P1 = P2 / 2)
    (hQ1 : Q1 ≤ P1) (hQ2 : Q2 ≤ P2) :
    monoR a c n (colT a c P1 P2 P3 Q1 Q2) ≤
      ∑ t ∈ Tself a c Q1 ∪ TJ a c Q2, (Xs c t).card := by
  rw [← card_sigma]
  unfold monoR
  apply card_le_card_of_injOn (fun p => (⟨p.2.2 / a, p.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hx1, hxn⟩, ⟨hy1, hyn⟩, ⟨hz1, hzn⟩⟩, h, h1, h2, h3⟩ := hp
    obtain ⟨hx2, t, ht1, hz, hct, hcase⟩ :=
      monoT_red_struct ha hc hca hac hP3 hP2 hP1 hQ1 hQ2 hx1 hy1 hz1 hzn h h1 h2 h3
    have hzt : p.2.2 / a = t := by rw [hz]; exact Nat.mul_div_cancel_left t (by omega)
    simp only [coe_sigma, Set.mem_sigma_iff, coe_union, Set.mem_union, mem_coe]
    rw [hzt]
    refine ⟨?_, ?_⟩
    · rcases hcase with ⟨hd, hle⟩ | ⟨hd, hj, hle⟩
      · left
        simp only [Tself, mem_filter, mem_Icc]
        exact ⟨⟨ht1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)⟩, hd⟩
      · right
        simp only [TJ, mem_filter, mem_Icc]
        exact ⟨⟨ht1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)⟩, hd, hj⟩
    · simp only [Xs, mem_filter, mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hx2⟩
  · intro p hp q hq hpq
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp hq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
    obtain ⟨hzq, hxq⟩ := hpq
    obtain ⟨⟨_, _, _⟩, hp', _⟩ := hp
    obtain ⟨⟨_, _, _⟩, hq', _⟩ := hq
    have hap : a ∣ p.2.2 := by
      have : a ∣ c * p.2.2 := ⟨p.1 + p.2.1, by rw [← hp']; ring⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left hac this
    have haq : a ∣ q.2.2 := by
      have : a ∣ c * q.2.2 := ⟨q.1 + q.2.1, by rw [← hq']; ring⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left hac this
    have hz : p.2.2 = q.2.2 := by
      rw [← Nat.div_mul_cancel hap, ← Nat.div_mul_cancel haq, hzq]
    have hy : p.2.1 = q.2.1 := by
      have : a * p.2.1 = a * q.2.1 := by
        have e1 : a * p.1 + a * p.2.1 = a * q.1 + a * q.2.1 := by rw [hp', hq', hz]
        rw [hxq] at e1; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Prod.ext hxq (Prod.ext hy hz)

theorem monoB_colT_le (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c)
    (hP2 : P2 = c * P3 / a) (hP1 : P1 = P2 / 2) :
    monoB a c n (colT a c P1 P2 P3 Q1 Q2) ≤
      (M1s a c P1 Q1).card ^ 2 + 2 * (Bset a c P1 P2 Q1).card + 2 * (Cset a c P2 Q2).card := by
  unfold monoB
  have hB := card_image_le (s := Bset a c P1 P2 Q1) (f := Prod.swap)
  have hC := card_image_le (s := Cset a c P2 Q2) (f := Prod.swap)
  have hA : (M1s a c P1 Q1 ×ˢ M1s a c P1 Q1).card = (M1s a c P1 Q1).card ^ 2 := by
    rw [card_product, sq]
  refine le_trans (card_le_card_of_injOn (fun p => (p.1, p.2.1)) (t :=
    (M1s a c P1 Q1 ×ˢ M1s a c P1 Q1) ∪ Bset a c P1 P2 Q1 ∪ (Bset a c P1 P2 Q1).image Prod.swap
      ∪ Cset a c P2 Q2 ∪ (Cset a c P2 Q2).image Prod.swap) ?_ ?_) ?_
  · intro p hp
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hx1, hxn⟩, ⟨hy1, hyn⟩, ⟨hz1, hzn⟩⟩, h, h1, h2, h3⟩ := hp
    obtain ⟨hcxy, hsum, hcase⟩ := monoT_blue_struct ha hc hac hP2 hP1 hx1 hy1 h h1 h2 h3
    simp only [coe_union, Set.mem_union, mem_coe, coe_image, Set.mem_image, Bset, Cset, M1s,
      mem_filter, mem_product, mem_Icc, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    unfold inM1 inM2 at hcase
    rcases hcase with ⟨m1, m2⟩ | ⟨m1, hy⟩ | ⟨m1, hx⟩ | m1 | m1
    · left; left; left; left
      exact ⟨⟨⟨by omega, m1.2.2.2⟩, m1.1, m1.2.1, m1.2.2.1⟩,
        ⟨⟨by omega, m2.2.2.2⟩, m2.1, m2.2.1, m2.2.2.1⟩⟩
    · left; left; left; right
      exact ⟨⟨⟨⟨by omega, m1.2.2.2⟩, m1.1, m1.2.1, m1.2.2.1⟩, by omega, by omega⟩,
        hy, hsum, hcxy⟩
    · left; left; right
      refine ⟨p.2.1, p.1, ⟨⟨⟨⟨by omega, m1.2.2.2⟩, m1.1, m1.2.1, m1.2.2.1⟩, by omega, by omega⟩,
        hx, by omega, by rw [add_comm]; exact hcxy⟩, rfl, rfl⟩
    · left; right
      simp only [M2s, mem_filter, mem_Icc]
      exact ⟨⟨⟨⟨by omega, m1.2.2.2.2⟩, m1.1, m1.2.1, m1.2.2.1, m1.2.2.2.1⟩, by omega, by omega⟩,
        by omega, hsum, hcxy⟩
    · right
      simp only [M2s, mem_filter, mem_Icc]
      refine ⟨p.2.1, p.1, ⟨⟨⟨⟨by omega, m1.2.2.2.2⟩, m1.1, m1.2.1, m1.2.2.1, m1.2.2.2.1⟩,
        by omega, by omega⟩, by omega, by omega, by rw [add_comm]; exact hcxy⟩, rfl, rfl⟩
  · intro p hp q hq hpq
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hx, hy⟩ := hpq
    have hp' := hp.2.1; have hq' := hq.2.1
    have hz : p.2.2 = q.2.2 := by
      have : c * p.2.2 = c * q.2.2 := by rw [← hp', ← hq', hx, hy]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Prod.ext hx (Prod.ext hy hz)
  · refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (card_union_le _ _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (card_union_le _ _) _) _) _) ?_
    rw [hA]; omega

end AxayCZ
