import AxayCZ.Count
import AxayCZ.SumBound

open Finset

namespace AxayCZ

/-- `s = gcd(2, c)` -/
def sC (c : ℕ) : ℕ := if c % 2 = 0 then 2 else 1
/-- `m = c / s` -/
def mC (c : ℕ) : ℕ := c / sC c

lemma sC_mul_mC (c : ℕ) : sC c * mC c = c := by
  unfold mC sC; split_ifs with h <;> omega

lemma mC_pos {c : ℕ} (hc : 1 ≤ c) : 1 ≤ mC c := by
  unfold mC sC; split_ifs with h <;> omega

lemma dvd_two_mul_iff_mC {c x : ℕ} : c ∣ 2 * x ↔ mC c ∣ x := by
  unfold mC sC
  split_ifs with h
  · obtain ⟨m, rfl⟩ : 2 ∣ c := Nat.dvd_of_mod_eq_zero h
    rw [Nat.mul_div_cancel_left m (by norm_num)]
    exact Nat.mul_dvd_mul_iff_left (by norm_num)
  · rw [Nat.div_one]
    have h2 : Nat.Coprime c 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    exact h2.dvd_mul_left

lemma card_Xs (c t : ℕ) (hc : 1 ≤ c) : (Xs c t).card = sC c * t := by
  unfold Xs
  simp_rw [dvd_two_mul_iff_mC]
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  have hm := mC_pos hc
  have : c * t = (sC c * t) * mC c := by
    have e := sC_mul_mC c
    calc c * t = (sC c * mC c) * t := by rw [e]
      _ = (sC c * t) * mC c := by ring
  rw [this, Nat.mul_div_cancel _ (by omega)]

variable {a c : ℕ}

lemma sum_Tself (hc : 1 ≤ c) (hac : Nat.Coprime a c) (P1 : ℕ) :
    2 * mC c * (∑ t ∈ Tself a c P1, t) ≤ (P1 / a) ^ 2 + 2 * mC c * (P1 / a) + 2 * mC c ^ 2 := by
  apply sum_le_of_cong (mC c) (mC_pos hc)
  · intro x hx
    simp only [Tself, mem_filter, mem_Icc] at hx
    exact hx.1.2
  · have key : ∀ x ∈ Tself a c P1, x % mC c = 0 := by
      intro x hx
      simp only [Tself, mem_filter] at hx
      have h1 : c ∣ a * (2 * x) := by rw [show a * (2 * x) = 2 * (a * x) by ring]; exact hx.2
      have h2 : c ∣ 2 * x := Nat.Coprime.dvd_of_dvd_mul_left hac.symm h1
      exact Nat.mod_eq_zero_of_dvd (dvd_two_mul_iff_mC.mp h2)
    intro x hx y hy
    rw [key x hx, key y hy]

/-- `J = (c - 1) / 2`, the number of "first half" nonzero residues -/
lemma sum_TJ (hc : 1 ≤ c) (hac : Nat.Coprime a c) (P2 : ℕ) :
    2 * c * (∑ t ∈ TJ a c P2, t) ≤
      ((c - 1) / 2) * ((P2 / a) ^ 2 + 2 * c * (P2 / a) + 2 * c ^ 2) := by
  have hmap : ∀ t ∈ TJ a c P2, (a * t) % c ∈ Icc 1 ((c - 1) / 2) := by
    intro t ht
    simp only [TJ, mem_filter] at ht
    obtain ⟨_, hnd, hlt⟩ := ht
    simp only [mem_Icc]
    constructor
    · by_contra h0
      have h0' : (a * t) % c = 0 := by omega
      exact hnd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0') 2)
    · omega
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  have hcard : (Icc 1 ((c - 1) / 2)).card = (c - 1) / 2 := by simp
  calc ∑ j ∈ Icc 1 ((c - 1) / 2), 2 * c * ∑ i ∈ TJ a c P2 with a * i % c = j, i
      ≤ ∑ _j ∈ Icc 1 ((c - 1) / 2), ((P2 / a) ^ 2 + 2 * c * (P2 / a) + 2 * c ^ 2) := by
        apply sum_le_sum
        intro j _
        apply sum_le_of_cong c hc
        · intro x hx
          simp only [TJ, mem_filter, mem_Icc] at hx
          exact hx.1.1.2
        · intro x hx y hy
          simp only [mem_filter] at hx hy
          have hxy : c * x ≡ c * y [MOD c] := by simp [Nat.ModEq, Nat.mul_mod_right]
          have e : a * x ≡ a * y [MOD c] := by
            unfold Nat.ModEq; rw [hx.2, hy.2]
          exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hac) e
    _ = ((c - 1) / 2) * ((P2 / a) ^ 2 + 2 * c * (P2 / a) + 2 * c ^ 2) := by
        rw [sum_const, hcard, smul_eq_mul]

lemma disj_T (P1 P2 : ℕ) : Disjoint (Tself a c P1) (TJ a c P2) := by
  rw [disjoint_left]
  intro t h1 h2
  simp only [Tself, TJ, mem_filter] at h1 h2
  exact h2.2.1 h1.2

end AxayCZ
