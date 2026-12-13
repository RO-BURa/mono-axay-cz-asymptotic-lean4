import AxayCZ.Struct

open Finset

namespace AxayCZ

/-- `t` with `a t ≤ P1` and `a t` self-paired -/
def Tself (a c P1 : ℕ) : Finset ℕ := (Icc 1 (P1 / a)).filter (fun t => c ∣ 2 * (a * t))
/-- `t` with `a t ≤ P2` and `a t` in a "first half" residue -/
def TJ (a c P2 : ℕ) : Finset ℕ :=
  (Icc 1 (P2 / a)).filter (fun t => ¬ c ∣ 2 * (a * t) ∧ 2 * ((a * t) % c) < c)
/-- possible first coordinates `x` for a given `t` -/
def Xs (c t : ℕ) : Finset ℕ := (Ioc 0 (c * t)).filter (fun x => c ∣ 2 * x)

variable {a c n P1 P2 P3 : ℕ}

theorem monoC_colU_le (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : Nat.Coprime a c)
    (hP3 : P3 = c * n / a) (hP2 : P2 = c * P3 / a) (hP1 : P1 = P2 / 2) :
    monoC a c n (colU a c P1 P2 P3) ≤ ∑ t ∈ Tself a c P1 ∪ TJ a c P2, (Xs c t).card := by
  rw [← card_sigma]
  unfold monoC
  apply card_le_card_of_injOn (fun p => (⟨p.2.2 / a, p.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hx1, hxn⟩, ⟨hy1, hyn⟩, ⟨hz1, hzn⟩⟩, h, h1, h2⟩ := hp
    obtain ⟨hx2, t, ht1, hz, hct, hcase⟩ :=
      mono_struct ha hc hac hP3 hP2 hP1 hx1 hy1 hz1 hzn h h1 h2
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
    obtain ⟨⟨_, _, ⟨hpz1, _⟩⟩, hp', _, _⟩ := hp
    obtain ⟨⟨_, _, ⟨hqz1, _⟩⟩, hq', _, _⟩ := hq
    -- z determined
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

end AxayCZ
