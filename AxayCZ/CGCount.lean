/-
  AxayCZ.CGCount — even c = 2h: the self-paired residues of a x + a y = c z.
  The multiples of h, x = h·w, form the self-paired classes 0 and c/2 (mod c).
  Pairs (x, y) = (h w, h (2t − w)) with 1 ≤ w < 2t, t ≤ N = ⌊n/a⌋, together with z = a t,
  are solutions of a x + a y = c z, so their monochromatic count is at most monoC a c n col.
  The count has the same shape as for c = 2 (colour colS w = col (h w)),
  except that the z-colour is col (a t).
-/
import AxayCZ.C2DiscCount

open Finset Asym AxayC2

noncomputable section

namespace AxayCG

/-- the recoded colouring of the multiples of `h` -/
def colS (h : ℕ) (col : ℕ → Bool) (w : ℕ) : Bool := col (h * w)

/-- monochromatic self-paired triples -/
def cntS (a h N : ℕ) (col : ℕ → Bool) : ℕ :=
  ((S2 N).filter (fun p => colS h col p.2 = colS h col (2 * p.1 - p.2)
      ∧ colS h col (2 * p.1 - p.2) = col (a * p.1))).card

theorem cntS_le {a h : ℕ} (h1 : 1 ≤ h) (ha : 2 * h ≤ a) (n : ℕ) (col : ℕ → Bool) :
    cntS a h (n / a) col ≤ AxayCZ.monoC a (2 * h) n col := by
  unfold cntS AxayCZ.monoC
  apply Finset.card_le_card_of_injOn (fun p => (h * p.2, h * (2 * p.1 - p.2), a * p.1))
  · intro p hp
    simp only [Finset.mem_coe, S2, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨t1, t2⟩, ⟨x1, x2⟩⟩, hx⟩, c1, c2⟩ := hp
    have hdiv : a * (n / a) ≤ n := Nat.mul_div_le n a
    have hat : a * p.1 ≤ n := le_trans (Nat.mul_le_mul_left a t2) hdiv
    have h2t : 2 * h * p.1 ≤ a * p.1 := Nat.mul_le_mul_right _ ha
    have hx' : h * p.2 ≤ n := by
      have : h * p.2 ≤ h * (2 * p.1) := Nat.mul_le_mul_left h (by omega)
      nlinarith
    have hy' : h * (2 * p.1 - p.2) ≤ n := by
      have : h * (2 * p.1 - p.2) ≤ h * (2 * p.1) := Nat.mul_le_mul_left h (by omega)
      nlinarith
    have hz1 : 1 ≤ a * p.1 := Nat.mul_pos (by omega) (by omega)
    refine ⟨⟨⟨Nat.mul_pos (by omega) (by omega), hx'⟩,
      ⟨Nat.mul_pos (by omega) (by omega), hy'⟩, ⟨hz1, hat⟩⟩, ?_, c1, c2⟩
    calc a * (h * p.2) + a * (h * (2 * p.1 - p.2)) = a * h * (p.2 + (2 * p.1 - p.2)) := by ring
      _ = a * h * (2 * p.1) := by rw [Nat.add_sub_cancel' (by omega)]
      _ = 2 * h * (a * p.1) := by ring
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, S2, mem_filter, mem_product, mem_Icc] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨e1, -, e3⟩ := hpq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) e3)
      (Nat.eq_of_mul_eq_mul_left (by omega) e1)

/-- **the count** -/
theorem cntS_decomp (a h N : ℕ) (col : ℕ → Bool) :
    (cntS a h N col : ℝ)
      = ∑ p ∈ S2 N, (1 - fr (colS h col) p.2) * (1 - fr (colS h col) (2 * p.1 - p.2))
        + ∑ t ∈ range N, fr col (a * (t + 1)) * (2 * Fs (colS h col) (2 * t + 1) - (2 * t + 1)) := by
  unfold cntS
  rw [← Finset.sum_boole]
  have e1 : ∀ p : ℕ × ℕ,
      (if colS h col p.2 = colS h col (2 * p.1 - p.2) ∧ colS h col (2 * p.1 - p.2) = col (a * p.1)
        then (1:ℝ) else 0)
      = (1 - fr (colS h col) p.2) * (1 - fr (colS h col) (2 * p.1 - p.2))
        + fr col (a * p.1) * (fr (colS h col) p.2 + fr (colS h col) (2 * p.1 - p.2) - 1) := by
    intro p; unfold fr; exact mono_ind _ _ _
  simp_rw [e1, Finset.sum_add_distrib]
  congr 1
  rw [sum_S2 N (fun t x => fr col (a * t) * (fr (colS h col) x + fr (colS h col) (2 * t - x) - 1)),
    sum_Icc_range]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hr := sum_reflect (2 * (t + 1)) (fun x => fr (colS h col) x)
  have e : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [e] at hr
  rw [e, hr, sum_Icc_range]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  unfold Fs; push_cast; ring

end AxayCG
