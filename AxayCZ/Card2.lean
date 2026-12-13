import AxayCZ.SumBound

open Finset

namespace AxayCZ

/-- pairwise congruent numbers in `(L, U]`: `d · #F ≤ U + d - (L + 1)` -/
theorem card_le_of_cong (d : ℕ) (hd : 1 ≤ d) (L : ℕ) (F : Finset ℕ) :
    ∀ U : ℕ, (∀ x ∈ F, L < x ∧ x ≤ U) → (∀ x ∈ F, ∀ y ∈ F, x % d = y % d) →
      d * F.card ≤ U + d - (L + 1) := by
  induction F using Finset.induction_on_max with
  | empty => intro U _ _; simp
  | insert M F hlt ih =>
    intro U hU hcong
    have hMF : M ∉ F := fun h => lt_irrefl M (hlt M h)
    rw [card_insert_of_notMem hMF, mul_add, mul_one]
    have hM := hU M (mem_insert_self M F)
    have hsmall : ∀ x ∈ F, x + d ≤ M := by
      intro x hx
      have h1 := hlt x hx
      have h2 := hcong x (mem_insert_of_mem hx) M (mem_insert_self M F)
      have hmod : (M - x) % d = 0 := Nat.sub_mod_eq_zero_of_mod_eq h2.symm
      have : d ≤ M - x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
      omega
    by_cases hF : F = ∅
    · subst hF; simp; omega
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      have hx0L := (hU x0 (mem_insert_of_mem hx0)).1
      have hx0M := hsmall x0 hx0
      have ih' := ih (M - d) (fun x hx => ⟨(hU x (mem_insert_of_mem hx)).1,
          by have := hsmall x hx; omega⟩)
        (fun x hx y hy => hcong x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      generalize d * F.card = k at *
      omega

/-- pairwise congruent numbers in `(L, U]`: `2d · Σ (U - x) ≤ (U-L)² + 2d(U-L) + 2d²` -/
theorem sum_dist_le_of_cong (d : ℕ) (hd : 1 ≤ d) (L U : ℕ) (F : Finset ℕ)
    (hF : ∀ x ∈ F, L < x ∧ x ≤ U) (hcong : ∀ x ∈ F, ∀ y ∈ F, x % d = y % d) :
    2 * d * (∑ x ∈ F, (U - x)) ≤ (U - L) ^ 2 + 2 * d * (U - L) + 2 * d ^ 2 := by
  have hinj : Set.InjOn (fun x => U - x) (F : Set ℕ) := by
    intro x hx y hy hxy
    have := (hF x hx).2; have := (hF y hy).2
    simp only at hxy; omega
  rw [← sum_image (f := fun w => w) hinj]
  apply sum_le_of_cong d hd
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    have := hF x hx; omega
  · intro w hw w' hw'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw'
    have hxU := (hF x hx).2; have hyU := (hF y hy).2
    have e1 : x ≡ y [MOD d] := hcong x hx y hy
    have e2 : (U - x) + x ≡ (U - y) + y [MOD d] := by
      rw [Nat.sub_add_cancel hxU, Nat.sub_add_cancel hyU]
    exact Nat.ModEq.add_right_cancel e1 e2

/-- cardinality of a filtered product -/
lemma card_filter_prod (S T : Finset ℕ) (p : ℕ → ℕ → Prop) [∀ x y, Decidable (p x y)] :
    ((S ×ˢ T).filter (fun q => p q.1 q.2)).card = ∑ x ∈ S, (T.filter (p x)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

end AxayCZ
