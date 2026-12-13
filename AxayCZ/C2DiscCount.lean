/-
  AxayCZ.C2DiscCount — the count for a x + a y = 2 z (a odd ≥ 3).
  Solutions ↔ pairs (t, x) with 1 ≤ t ≤ N = ⌊n/a⌋, 1 ≤ x < 2t  (y = 2t − x, z = a t).
  With the cubic cancellation the count is
        Σ_{(t,x)} g(x) g(2t − x)  +  Σ_{t ≤ N} f(a t) (2 F(2t − 1) − (2t − 1)),
  and the blue part is at least the two class sums (even numbers x = 2u, odd numbers x = 2u − 1),
  each of the c = 1 form  Σ_u gⱼ(u) Gⱼ(N − u).
-/
import Asym.DiscCount
import AxayCZ.Defs

open Finset Asym

noncomputable section

namespace AxayC2

/-- pairs `(t, x)` with `1 ≤ t ≤ N`, `1 ≤ x < 2t` -/
def S2 (N : ℕ) : Finset (ℕ × ℕ) := (Icc 1 N ×ˢ Icc 1 (2 * N)).filter (fun p => p.2 < 2 * p.1)

lemma sum_S2 (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ p ∈ S2 N, φ p.1 p.2 = ∑ t ∈ Icc 1 N, ∑ x ∈ Icc 1 (2 * t - 1), φ t x := by
  unfold S2
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [mem_Icc] at ht
  rw [← Finset.sum_filter]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp only [mem_filter, mem_Icc]; omega

theorem monoC2_eq {a : ℕ} (hao : Odd a) (ha : 2 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    AxayCZ.monoC a 2 n col
      = ((S2 (n / a)).filter (fun p => col p.2 = col (2 * p.1 - p.2)
          ∧ col (2 * p.1 - p.2) = col (a * p.1))).card := by
  unfold AxayCZ.monoC
  symm
  apply Finset.card_bij (fun p _ => (p.2, 2 * p.1 - p.2, a * p.1))
  · intro p hp
    simp only [S2, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨t1, t2⟩, ⟨x1, x2⟩⟩, hx⟩, c1, c2⟩ := hp
    have htn : p.1 * a ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp t2
    have h2 : 2 * p.1 ≤ n := by nlinarith
    have hz1 : 1 ≤ a * p.1 := Nat.mul_pos (by omega) (by omega)
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hz1, by linarith [mul_comm a p.1]⟩⟩,
      ?_, c1, c2⟩
    calc a * p.2 + a * (2 * p.1 - p.2) = a * (p.2 + (2 * p.1 - p.2)) := by ring
      _ = a * (2 * p.1) := by rw [Nat.add_sub_cancel' (by omega)]
      _ = 2 * (a * p.1) := by ring
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, -, h3⟩ := h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) h3) h1
  · intro w hw
    simp only [mem_filter, mem_product, mem_Icc] at hw
    obtain ⟨⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩, heq, c1, c2⟩ := hw
    have hev : Even (w.1 + w.2.1) := by
      have h : Even (a * (w.1 + w.2.1)) := ⟨w.2.2, by rw [mul_add, heq]; ring⟩
      rcases Nat.even_mul.mp h with h | h
      · exact absurd h (Nat.not_even_iff_odd.mpr hao)
      · exact h
    obtain ⟨t, ht⟩ := hev
    have hz : w.2.2 = a * t := by
      have : 2 * w.2.2 = 2 * (a * t) := by rw [← heq, ← mul_add, ht]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
    have e : 2 * t - w.1 = w.2.1 := by omega
    refine ⟨(t, w.1), ?_, ?_⟩
    · simp only [S2, mem_filter, mem_product, mem_Icc]
      have ht1 : t ≤ n / a := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hz]; exact z2
      refine ⟨⟨⟨⟨by omega, ht1⟩, by omega, by omega⟩, by omega⟩, ?_⟩
      rw [e, ← hz]; exact ⟨c1, c2⟩
    · simp only [e, ← hz]

/-- **the count** (`N = ⌊n/a⌋`) -/
theorem mono2_decomp {a : ℕ} (hao : Odd a) (ha : 2 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (AxayCZ.monoC a 2 n col : ℝ)
      = ∑ p ∈ S2 (n / a), (1 - fr col p.2) * (1 - fr col (2 * p.1 - p.2))
        + ∑ t ∈ range (n / a), fr col (a * (t + 1)) * (2 * Fs col (2 * t + 1) - (2 * t + 1)) := by
  rw [monoC2_eq hao ha, ← Finset.sum_boole]
  have e1 : ∀ p : ℕ × ℕ,
      (if col p.2 = col (2 * p.1 - p.2) ∧ col (2 * p.1 - p.2) = col (a * p.1) then (1:ℝ) else 0)
      = (1 - fr col p.2) * (1 - fr col (2 * p.1 - p.2))
        + fr col (a * p.1) * (fr col p.2 + fr col (2 * p.1 - p.2) - 1) := by
    intro p; unfold fr; exact mono_ind _ _ _
  simp_rw [e1, Finset.sum_add_distrib]
  congr 1
  rw [sum_S2 (n / a) (fun t x => fr col (a * t) * (fr col x + fr col (2 * t - x) - 1)),
    sum_Icc_range]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hr := sum_reflect (2 * (t + 1)) (fun x => fr col x)
  have e : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [e] at hr
  rw [e, hr, sum_Icc_range]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  unfold Fs; push_cast; ring

/-- the even class `u ↦ 2u` and the odd class `u ↦ 2u − 1` -/
def colE (col : ℕ → Bool) (u : ℕ) : Bool := col (2 * u)
def colO (col : ℕ → Bool) (u : ℕ) : Bool := col (2 * u - 1)

lemma class_sum (N : ℕ) (c : ℕ → Bool) :
    ∑ i ∈ range N, (1 - fr c (i + 1)) * Gs c (N - (i + 1))
      = ∑ p ∈ solP 1 N, (1 - fr c p.1) * (1 - fr c p.2) := by
  rw [sum_solP (φ := fun x y => (1 - fr c x) * (1 - fr c y)) (by norm_num), Nat.div_one,
    sum_Icc_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, sum_Icc_range]
  rfl

/-- **the blue pairs dominate the two class sums** -/
theorem S2_blue_ge (N : ℕ) (col : ℕ → Bool) :
    ∑ i ∈ range N, (1 - fr (colE col) (i + 1)) * Gs (colE col) (N - (i + 1))
      + ∑ i ∈ range N, (1 - fr (colO col) (i + 1)) * Gs (colO col) (N - (i + 1))
    ≤ ∑ p ∈ S2 N, (1 - fr col p.2) * (1 - fr col (2 * p.1 - p.2)) := by
  rw [class_sum, class_sum]
  set ψ : ℕ × ℕ → ℝ := fun p => (1 - fr col p.2) * (1 - fr col (2 * p.1 - p.2)) with hψ
  have hψ0 : ∀ p, 0 ≤ ψ p := fun p =>
    mul_nonneg (by linarith [fr_le_one col p.2]) (by linarith [fr_le_one col (2 * p.1 - p.2)])
  set eM : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + p.2, 2 * p.1) with heM
  set oM : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + p.2 - 1, 2 * p.1 - 1) with hoM
  have memT : ∀ p ∈ solP 1 N, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ N := by
    intro p hp
    simp only [solP, mem_filter, mem_product, mem_Icc, one_mul] at hp
    omega
  have hE : ∀ p ∈ solP 1 N, (1 - fr (colE col) p.1) * (1 - fr (colE col) p.2) = ψ (eM p) := by
    intro p hp
    have e : 2 * (p.1 + p.2) - 2 * p.1 = 2 * p.2 := by omega
    simp only [hψ, heM, e]; rfl
  have hO : ∀ p ∈ solP 1 N, (1 - fr (colO col) p.1) * (1 - fr (colO col) p.2) = ψ (oM p) := by
    intro p hp
    have := memT p hp
    have e : 2 * (p.1 + p.2 - 1) - (2 * p.1 - 1) = 2 * p.2 - 1 := by omega
    simp only [hψ, hoM, e]; rfl
  rw [Finset.sum_congr rfl hE, Finset.sum_congr rfl hO]
  have iE : Set.InjOn eM (solP 1 N) := by
    intro p hp q hq h
    simp only [heM, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have iO : Set.InjOn oM (solP 1 N) := by
    intro p hp q hq h
    have := memT p hp; have := memT q hq
    simp only [hoM, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  rw [← Finset.sum_image iE, ← Finset.sum_image iO]
  have hdisj : Disjoint ((solP 1 N).image eM) ((solP 1 N).image oM) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_image] at hw1 hw2
    obtain ⟨p, hp, rfl⟩ := hw1
    obtain ⟨q, hq, hpq⟩ := hw2
    have := memT q hq
    simp only [heM, hoM, Prod.mk.injEq] at hpq
    omega
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    rw [mem_union] at hw
    simp only [S2, mem_filter, mem_product, mem_Icc]
    rcases hw with hw | hw
    · simp only [mem_image] at hw
      obtain ⟨p, hp, rfl⟩ := hw
      have := memT p hp
      simp only [heM]; omega
    · simp only [mem_image] at hw
      obtain ⟨p, hp, rfl⟩ := hw
      have := memT p hp
      simp only [hoM]; omega
  · intro w _ _; exact hψ0 w

end AxayC2
