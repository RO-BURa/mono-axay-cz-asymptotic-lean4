import Mathlib

open Finset

namespace AxayCZ

/-- A finite set of naturals, all `≤ T` and pairwise congruent mod `d`, has
  `2d · Σ ≤ T² + 2dT + 2d²`. -/
theorem sum_le_of_cong (d : ℕ) (hd : 1 ≤ d) (F : Finset ℕ) :
    ∀ T : ℕ, (∀ x ∈ F, x ≤ T) → (∀ x ∈ F, ∀ y ∈ F, x % d = y % d) →
      2 * d * (∑ x ∈ F, x) ≤ T ^ 2 + 2 * d * T + 2 * d ^ 2 := by
  induction F using Finset.induction_on_max with
  | empty => intro T _ _; simp
  | insert M F hlt ih =>
    intro T hT hcong
    have hMF : M ∉ F := fun h => lt_irrefl M (hlt M h)
    rw [sum_insert hMF]
    have hMT : M ≤ T := hT M (mem_insert_self M F)
    -- every element of F is ≤ M - d
    have hsmall : ∀ x ∈ F, x + d ≤ M := by
      intro x hx
      have h1 := hlt x hx
      have h2 := hcong x (mem_insert_of_mem hx) M (mem_insert_self M F)
      have hmod : (M - x) % d = 0 := by
        have := Nat.sub_mod_eq_zero_of_mod_eq h2.symm
        exact this
      have hpos : 0 < M - x := by omega
      have : d ≤ M - x := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
      omega
    by_cases hF : F = ∅
    · subst hF
      simp only [sum_empty, add_zero]
      nlinarith
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      have hdM : d ≤ M := by have := hsmall x0 hx0; omega
      have ih' := ih (M - d) (fun x hx => by have := hsmall x hx; omega)
        (fun x hx y hy => hcong x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      obtain ⟨k, rfl⟩ : ∃ k, M = k + d := ⟨M - d, by omega⟩
      have e : k + d - d = k := by omega
      rw [e] at ih'
      have hk : k + d ≤ T := hMT
      nlinarith

end AxayCZ
