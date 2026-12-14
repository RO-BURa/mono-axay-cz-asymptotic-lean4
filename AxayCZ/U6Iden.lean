/-
  AxayCZ.U6Iden — every solution of a x + a y = c z (gcd(a, c) = 1, c ≤ a) is
  (x, c t − x, a t) with 1 ≤ t ≤ ⌊n/a⌋, 1 ≤ x ≤ c t − 1, so
    #mono ≤ Σ_t [ Σ_x b(x) b(c t − x) + f(a t) (2 Σ_{x < c t} f(x) − (c t − 1)) ]
  (f = red indicator, b = 1 − f), and the blue double sum is a sum over pairs (x, y)
  with c ∣ x + y, x + y ≤ c ⌊n/a⌋.
-/
import AxayCZ.Defs
import Asym.DiscCount
import AxayCZ.U6Per

open Finset Asym

noncomputable section

namespace AxayU6

variable {a c : ℕ}

/-- pairs `(t, x)`, `1 ≤ t ≤ T`, `1 ≤ x ≤ c t − 1` -/
def PT (c T : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 T).sigma (fun t => Icc 1 (c * t - 1))

theorem monoC_le_PT (ha : 1 ≤ a) (hca : c ≤ a) (hac : Nat.Coprime a c) (n : ℕ)
    (col : ℕ → Bool) :
    AxayCZ.monoC a c n col ≤ ((PT c (n / a)).filter (fun p => col p.2 = col (c * p.1 - p.2)
      ∧ col (c * p.1 - p.2) = col (a * p.1))).card := by
  unfold AxayCZ.monoC
  apply Finset.card_le_card_of_injOn (fun p => (⟨p.2.2 / a, p.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hx1, hxn⟩, ⟨hy1, hyn⟩, ⟨hz1, hzn⟩⟩, h, h1, h2⟩ := hp
    have hdz : a ∣ p.2.2 := by
      have : a ∣ c * p.2.2 := ⟨p.1 + p.2.1, by rw [← h]; ring⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left hac this
    obtain ⟨t, ht⟩ := hdz
    have hzt : p.2.2 / a = t := by rw [ht]; exact Nat.mul_div_cancel_left t (by omega)
    have hxy : p.1 + p.2.1 = c * t := by
      have e : a * (p.1 + p.2.1) = a * (c * t) := by rw [mul_add, h, ht]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) e
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0] at ht; omega
      · exact h0
    have htn : t ≤ n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]; rw [ht] at hzn; linarith [mul_comm a t]
    simp only [coe_filter, PT, mem_sigma, mem_Icc, Set.mem_ofPred_eq]
    rw [hzt]
    have hy : c * t - p.1 = p.2.1 := by omega
    refine ⟨⟨⟨ht1, htn⟩, hx1, by omega⟩, ?_⟩
    rw [hy, ← ht]; exact ⟨h1, h2⟩
  · intro p hp q hq hpq
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp hq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
    obtain ⟨hzq, hxq⟩ := hpq
    obtain ⟨⟨_, _, ⟨hpz1, _⟩⟩, hp', _, _⟩ := hp
    obtain ⟨⟨_, _, ⟨hqz1, _⟩⟩, hq', _, _⟩ := hq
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

/-- **the count as a blue part and a red-`z` part** -/
theorem monoC_le_sum (ha : 1 ≤ a) (hca : c ≤ a) (hac : Nat.Coprime a c) (n : ℕ)
    (col : ℕ → Bool) :
    (AxayCZ.monoC a c n col : ℝ) ≤
      ∑ t ∈ Icc 1 (n / a), ∑ x ∈ Icc 1 (c * t - 1),
          (1 - fr col x) * (1 - fr col (c * t - x))
        + ∑ t ∈ Icc 1 (n / a), fr col (a * t)
          * (2 * ∑ x ∈ Icc 1 (c * t - 1), fr col x - ((c * t - 1 : ℕ) : ℝ)) := by
  have h1 := monoC_le_PT ha hca hac n col
  have h1' : (AxayCZ.monoC a c n col : ℝ) ≤ (((PT c (n / a)).filter (fun p => col p.2 =
      col (c * p.1 - p.2) ∧ col (c * p.1 - p.2) = col (a * p.1))).card : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans (le_of_eq ?_)
  rw [Finset.card_filter]
  push_cast
  unfold PT
  rw [Finset.sum_sigma]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have e1 : ∀ x, (if col x = col (c * t - x) ∧ col (c * t - x) = col (a * t) then (1:ℝ) else 0)
      = (1 - fr col x) * (1 - fr col (c * t - x))
        + fr col (a * t) * (fr col x + fr col (c * t - x) - 1) := by
    intro x; unfold fr; exact mono_ind _ _ _
  simp_rw [e1, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hr := sum_reflect (c * t) (fun x => fr col x)
  rw [hr]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  ring

/-- **the swap**: the blue double sum over `(x, y)` with `c ∣ x + y`, `x + y ≤ c T` -/
theorem sum_swap (hc : 1 ≤ c) (T : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ t ∈ Icc 1 T, ∑ x ∈ Icc 1 (c * t - 1), φ x (c * t - x)
      = ∑ x ∈ Icc 1 (c * T), ∑ y ∈ Icc 1 (c * T - x), (if c ∣ x + y then φ x y else 0) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [← Finset.sum_filter_add_sum_filter_not ((Icc 1 (c * T)).sigma fun x => Icc 1 (c * T - x))
    (fun p => c ∣ p.1 + p.2)]
  have h0 : ∑ p ∈ ((Icc 1 (c * T)).sigma fun x => Icc 1 (c * T - x)).filter
      (fun p => ¬ c ∣ p.1 + p.2), (if c ∣ p.1 + p.2 then φ p.1 p.2 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    simp only [mem_filter] at hp; rw [if_neg hp.2]
  rw [h0, add_zero]
  have h2 : ∑ p ∈ ((Icc 1 (c * T)).sigma fun x => Icc 1 (c * T - x)).filter
      (fun p => c ∣ p.1 + p.2), (if c ∣ p.1 + p.2 then φ p.1 p.2 else 0)
      = ∑ p ∈ ((Icc 1 (c * T)).sigma fun x => Icc 1 (c * T - x)).filter
      (fun p => c ∣ p.1 + p.2), φ p.1 p.2 := by
    apply Finset.sum_congr rfl; intro p hp
    simp only [mem_filter] at hp; rw [if_pos hp.2]
  rw [h2]
  apply Finset.sum_bij' (fun p _ => (⟨p.2, c * p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
    (fun q _ => (⟨(q.1 + q.2) / c, q.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    simp only [mem_sigma, mem_Icc] at hp
    simp only [mem_filter, mem_sigma, mem_Icc]
    obtain ⟨⟨ht1, htT⟩, hx1, hx2⟩ := hp
    have : c * p.1 ≤ c * T := Nat.mul_le_mul_left c htT
    refine ⟨⟨⟨hx1, by omega⟩, by omega, by omega⟩, ?_⟩
    rw [show p.2 + (c * p.1 - p.2) = c * p.1 by omega]; exact dvd_mul_right c _
  · intro q hq
    simp only [mem_filter, mem_sigma, mem_Icc] at hq
    simp only [mem_sigma, mem_Icc]
    obtain ⟨⟨⟨hx1, hxT⟩, hy1, hy2⟩, hd⟩ := hq
    obtain ⟨k, hk⟩ := hd
    have hk' : (q.1 + q.2) / c = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    rw [hk']
    have hkT : c * k ≤ c * T := by omega
    have : k ≤ T := Nat.le_of_mul_le_mul_left hkT (by omega)
    refine ⟨⟨?_, this⟩, hx1, by omega⟩
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  · intro p hp
    simp only [mem_sigma, mem_Icc] at hp
    obtain ⟨⟨ht1, htT⟩, hx1, hx2⟩ := hp
    have e : p.2 + (c * p.1 - p.2) = c * p.1 := by omega
    simp only [e, Nat.mul_div_cancel_left _ (show 0 < c by omega)]
  · intro q hq
    simp only [mem_filter, mem_sigma, mem_Icc] at hq
    obtain ⟨⟨⟨hx1, hxT⟩, hy1, hy2⟩, hd⟩ := hq
    obtain ⟨k, hk⟩ := hd
    have hk' : (q.1 + q.2) / c = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    simp only [hk']
    ext <;> simp; omega
  · intro p hp; rfl

end AxayU6
