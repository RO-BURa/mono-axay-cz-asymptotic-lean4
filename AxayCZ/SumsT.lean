import AxayCZ.CountT
import AxayCZ.Sums

open Finset

namespace AxayCZ

variable {a c P1 P2 Q1 Q2 : ℕ}

lemma mC_dvd (c : ℕ) : mC c ∣ c := ⟨sC c, by rw [mul_comm]; exact (sC_mul_mC c).symm⟩

lemma M1s_mod (hac : Nat.Coprime a c) {x : ℕ} (hx : x ∈ M1s a c P1 Q1) : x % (a * mC c) = 0 := by
  simp only [M1s, mem_filter] at hx
  obtain ⟨_, hax, hcx, _⟩ := hx
  have hm : mC c ∣ x := dvd_two_mul_iff_mC.mp hcx
  have hcop : Nat.Coprime a (mC c) := Nat.Coprime.coprime_dvd_right (mC_dvd c) hac
  exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hax hm)

lemma M1s_bounds (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    a * mC c * (M1s a c P1 Q1).card ≤ P1 + a * mC c - (Q1 + 1) ∧
    2 * (a * mC c) * (∑ x ∈ M1s a c P1 Q1, (P1 - x)) ≤
      (P1 - Q1) ^ 2 + 2 * (a * mC c) * (P1 - Q1) + 2 * (a * mC c) ^ 2 := by
  have hd : 1 ≤ a * mC c := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by have := mC_pos hc; omega))
  have hF : ∀ x ∈ M1s a c P1 Q1, Q1 < x ∧ x ≤ P1 := by
    intro x hx
    simp only [M1s, mem_filter, mem_Icc] at hx
    exact ⟨hx.2.2.2, hx.1.2⟩
  have hcong : ∀ x ∈ M1s a c P1 Q1, ∀ y ∈ M1s a c P1 Q1, x % (a * mC c) = y % (a * mC c) := by
    intro x hx y hy; rw [M1s_mod hac hx, M1s_mod hac hy]
  exact ⟨card_le_of_cong _ hd Q1 _ P1 hF hcong, sum_dist_le_of_cong _ hd Q1 P1 _ hF hcong⟩

lemma inner_card (hc : 1 ≤ c) (L U x : ℕ) (P : ℕ) :
    c * ((Icc 1 P).filter (fun y => L < y ∧ y ≤ U ∧ c ∣ x + y)).card ≤ U + c - (L + 1) := by
  apply card_le_of_cong c hc L
  · intro y hy; simp only [mem_filter] at hy; exact ⟨hy.2.1, hy.2.2.1⟩
  · intro y hy y' hy'
    simp only [mem_filter] at hy hy'
    have e : x + y ≡ x + y' [MOD c] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_zero_of_dvd hy.2.2.2, Nat.mod_eq_zero_of_dvd hy'.2.2.2]
    exact Nat.ModEq.add_left_cancel' x e

lemma Bset_bound (hc : 1 ≤ c) (hP12 : P2 ≤ 2 * P1 + 1) :
    c * (Bset a c P1 P2 Q1).card ≤ (∑ x ∈ M1s a c P1 Q1, (P1 - x)) + c * (M1s a c P1 Q1).card := by
  unfold Bset
  rw [card_filter_prod (M1s a c P1 Q1) (Icc 1 P2)
    (fun x y => P1 < y ∧ x + y ≤ P2 ∧ c ∣ x + y), mul_sum, card_eq_sum_ones, mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hxP : x ≤ P1 := by simp only [M1s, mem_filter, mem_Icc] at hx; exact hx.1.2
  have e : (Icc 1 P2).filter (fun y => P1 < y ∧ x + y ≤ P2 ∧ c ∣ x + y) =
      (Icc 1 P2).filter (fun y => P1 < y ∧ y ≤ P2 - x ∧ c ∣ x + y) := by
    apply filter_congr; intro y _; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
  rw [e]
  have := inner_card hc P1 (P2 - x) x P2
  omega

lemma Cset_bound (hc : 1 ≤ c) :
    c * (Cset a c P2 Q2).card ≤ (∑ x ∈ M2s a c P2 Q2, (P2 - x)) + c * (M2s a c P2 Q2).card := by
  unfold Cset
  rw [card_filter_prod (M2s a c P2 Q2) (Icc 1 P2)
    (fun x y => 0 < y ∧ x + y ≤ P2 ∧ c ∣ x + y), mul_sum, card_eq_sum_ones, mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have e : (Icc 1 P2).filter (fun y => 0 < y ∧ x + y ≤ P2 ∧ c ∣ x + y) =
      (Icc 1 P2).filter (fun y => 0 < y ∧ y ≤ P2 - x ∧ c ∣ x + y) := by
    apply filter_congr; intro y _; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
  rw [e]
  have := inner_card hc 0 (P2 - x) x P2
  omega

lemma M2s_maps (hc : 1 ≤ c) : ∀ x ∈ M2s a c P2 Q2, x % c ∈ Icc 1 ((c - 1) / 2) := by
  intro x hx
  simp only [M2s, mem_filter] at hx
  obtain ⟨_, _, hnd, hlt, _⟩ := hx
  simp only [mem_Icc]
  constructor
  · by_contra h0
    have h0' : x % c = 0 := by omega
    exact hnd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0') 2)
  · omega

lemma M2s_fibre_cong (hac : Nat.Coprime a c) (j : ℕ) :
    ∀ x ∈ (M2s a c P2 Q2).filter (fun x => x % c = j),
    ∀ y ∈ (M2s a c P2 Q2).filter (fun x => x % c = j), x % (a * c) = y % (a * c) := by
  intro x hx y hy
  simp only [M2s, mem_filter] at hx hy
  have e1 : x ≡ y [MOD a] := by
    unfold Nat.ModEq; rw [Nat.mod_eq_zero_of_dvd hx.1.2.1, Nat.mod_eq_zero_of_dvd hy.1.2.1]
  have e2 : x ≡ y [MOD c] := by unfold Nat.ModEq; rw [hx.2, hy.2]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hac).mp ⟨e1, e2⟩

lemma M2s_bounds (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    a * c * (M2s a c P2 Q2).card ≤ ((c - 1) / 2) * (P2 + a * c - (Q2 + 1)) ∧
    2 * (a * c) * (∑ x ∈ M2s a c P2 Q2, (P2 - x)) ≤
      ((c - 1) / 2) * ((P2 - Q2) ^ 2 + 2 * (a * c) * (P2 - Q2) + 2 * (a * c) ^ 2) := by
  have hd : 1 ≤ a * c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hmap := M2s_maps (a := a) (P2 := P2) (Q2 := Q2) hc
  have hcard : (Icc 1 ((c - 1) / 2)).card = (c - 1) / 2 := by simp
  have hF : ∀ j, ∀ x ∈ (M2s a c P2 Q2).filter (fun x => x % c = j), Q2 < x ∧ x ≤ P2 := by
    intro j x hx
    simp only [M2s, mem_filter, mem_Icc] at hx
    exact ⟨hx.1.2.2.2.2, hx.1.1.2⟩
  constructor
  · rw [card_eq_sum_card_fiberwise hmap, mul_sum]
    calc ∑ j ∈ Icc 1 ((c - 1) / 2), a * c * ((M2s a c P2 Q2).filter (fun x => x % c = j)).card
        ≤ ∑ _j ∈ Icc 1 ((c - 1) / 2), (P2 + a * c - (Q2 + 1)) := by
          apply sum_le_sum; intro j _
          exact card_le_of_cong _ hd Q2 _ P2 (hF j) (M2s_fibre_cong hac j)
      _ = _ := by rw [sum_const, hcard, smul_eq_mul]
  · rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
    calc ∑ j ∈ Icc 1 ((c - 1) / 2), 2 * (a * c) *
          ∑ x ∈ (M2s a c P2 Q2).filter (fun x => x % c = j), (P2 - x)
        ≤ ∑ _j ∈ Icc 1 ((c - 1) / 2),
            ((P2 - Q2) ^ 2 + 2 * (a * c) * (P2 - Q2) + 2 * (a * c) ^ 2) := by
          apply sum_le_sum; intro j _
          exact sum_dist_le_of_cong _ hd Q2 P2 _ (hF j) (M2s_fibre_cong hac j)
      _ = _ := by rw [sum_const, hcard, smul_eq_mul]

end AxayCZ
