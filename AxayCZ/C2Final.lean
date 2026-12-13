import AxayCZ.C2DiscMain
import AxayCZ.Upper

/-!
# `a x + a y = 2 z`: matching two-sided bound

For every odd `a ≥ 2¹⁸` and every `n`,
`(1 − 1600/a) · 4n²/a⁶ − 8n ≤ M_{a,2}(n) ≤ 4n²/a⁶ + 8n/a³ + 6`.
So `M_{a,2}(n) = (4 + O(1/a)) n²/a⁶ + O(n)`.
-/

namespace AxayC2

theorem MminC_c2_two_sided {a : ℕ} (hao : Odd a) (ha : 262144 ≤ a) (n : ℕ) :
    (1 - 1600 / (a:ℝ)) * 4 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 - 8 * n ≤ (AxayCZ.MminC a 2 n : ℝ) ∧
    (AxayCZ.MminC a 2 n : ℝ) ≤ 4 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 + 8 * n / (a:ℝ) ^ 3 + 6 := by
  refine ⟨MminC_lower_c2 hao ha n, ?_⟩
  have hcop : Nat.Coprime a 2 := Nat.Coprime.symm ((Nat.coprime_two_left).2 hao)
  have h := AxayCZ.MminC_upper (a := a) (c := 2) (by omega) (by norm_num) hcop n
  have hs : AxayCZ.sC 2 = 2 := by decide
  rw [hs] at h
  push_cast at h
  have e : (2:ℝ) * (2 * 2 - 2) * 2 ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) = 4 * (n:ℝ) ^ 2 / (a:ℝ) ^ 6 := by
    ring
  linarith

end AxayC2
