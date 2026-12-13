/-
  AxayCZ.AllCOddDisc — **the sharp asymptotic for odd c**: for odd `c ≥ 3` coprime to `a` with
  `a ≥ 2²⁶ c⁵` and every `n`,
      (1 − η) · (2c − 1) c³ n² / (8 a⁶) − (9 + 7c) n  ≤  M_{a,c}(n)
        ≤ (2c − 1) c³ n² / (8 a⁶) + c³ n / a³ + c (c + 1),          η = 12 · 2²² c⁵ / a.
  So `M_{a,c}(n) ~ (2c − 1) c³ n² / (8 a⁶)` as `a → ∞` (c fixed, odd, coprime to a).
-/
import AxayCZ.AllCOdd
import AxayCZ.COFinal
import AxayCZ.Upper

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- passing from `x = a² m ≤ n ≤ x + a²` to `n` -/
lemma extend_n {W η E a n x Mx M : ℝ} (hη0 : 0 ≤ 1 - η) (hη1 : 1 - η ≤ 1) (hW0 : 0 ≤ W)
    (hW : W ≤ 2 * a ^ 4) (ha0 : 0 < a) (hx0 : 0 ≤ x) (hxn : x ≤ n) (hxn2 : n - a ^ 2 ≤ x)
    (hE : 0 ≤ E) (hblock : (1 - η) * W * x ^ 2 / (8 * a ^ 6) - E * x ≤ Mx) (hmono : Mx ≤ M) :
    (1 - η) * W * n ^ 2 / (8 * a ^ 6) - (E + 1) * n ≤ M := by
  have hn0 : 0 ≤ n := le_trans hx0 hxn
  have hA6 : 0 < 8 * a ^ 6 := by positivity
  have key : (1 - η) * W * n ^ 2 / (8 * a ^ 6) - (1 - η) * W * x ^ 2 / (8 * a ^ 6) ≤ n := by
    rw [← sub_div, div_le_iff₀ hA6]
    have hd : n ^ 2 - x ^ 2 ≤ 2 * a ^ 2 * n := by nlinarith
    have hd0 : 0 ≤ n ^ 2 - x ^ 2 := by nlinarith
    have h1 : (1 - η) * W * n ^ 2 - (1 - η) * W * x ^ 2 ≤ W * (n ^ 2 - x ^ 2) := by
      have e : (1 - η) * W * n ^ 2 - (1 - η) * W * x ^ 2 = (1 - η) * (W * (n ^ 2 - x ^ 2)) := by
        ring
      rw [e]
      have : 0 ≤ W * (n ^ 2 - x ^ 2) := mul_nonneg hW0 hd0
      nlinarith
    have h2 : W * (n ^ 2 - x ^ 2) ≤ W * (2 * a ^ 2 * n) := mul_le_mul_of_nonneg_left hd hW0
    have h3 : W * (2 * a ^ 2 * n) ≤ 2 * a ^ 4 * (2 * a ^ 2 * n) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    have h4 : 2 * a ^ 4 * (2 * a ^ 2 * n) ≤ n * (8 * a ^ 6) := by
      have e : 2 * a ^ 4 * (2 * a ^ 2 * n) = 4 * a ^ 6 * n := by ring
      rw [e]; nlinarith [pow_pos ha0 6]
    linarith
  have hEx : E * x ≤ E * n := mul_le_mul_of_nonneg_left hxn hE
  linarith

/-- the block bound at `n = a² m` -/
theorem disc_lower_odd_block {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha : 2 ^ 26 * c ^ 5 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((2 * c - 1) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2
        / (8 * (a:ℝ) ^ 6) - (8 + 7 * (c:ℝ)) * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 5 := Nat.le_self_pow (by norm_num) c
    have : c ^ 5 ≤ 2 ^ 26 * c ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hc1 : 1 ≤ c := by omega
  have hL := ledger_lower_odd hco hch hc3 ha hm col
  have hT := tot_ge_ledger hco hch hca ha2 hm col
  have hD := disc_all_C hc1 hca ha2 hm col
  have hc3r : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have ha2r : (2:ℝ) ≤ a := by exact_mod_cast ha2
  have hcr : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hM2 : ((c * m : ℕ) : ℝ) ^ 2 = (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hD
  have hpos : (0:ℝ) ≤ (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by positivity
  have k := mul_le_mul_of_nonneg_left (hL.trans hT) hpos
  have e : (c:ℝ) ^ 2 * (m:ℝ) ^ 2 * ((1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * (2 * c - 1)
        / (8 * c * ((a:ℝ) / c) ^ 2))
      = (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((2 * c - 1) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2
        / (8 * (a:ℝ) ^ 6) := by
    field_simp
  rw [e] at k
  linarith

/-- **the discrete lower bound for odd `c`, every `n`** -/
theorem disc_lower_odd {a c : ℕ} (hco : Nat.Coprime a c) (hodd : Odd c) (hc3 : 3 ≤ c)
    (ha : 2 ^ 26 * c ^ 5 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((2 * c - 1) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.monoC a c n col : ℝ) := by
  obtain ⟨h, hch⟩ := hodd
  have hch' : c = 2 * h + 1 := by omega
  have hca : c ≤ a := by
    have : c ≤ c ^ 5 := Nat.le_self_pow (by norm_num) c
    have : c ^ 5 ≤ 2 ^ 26 * c ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have har : (2:ℝ) ^ 26 * (c:ℝ) ^ 5 ≤ a := by exact_mod_cast ha
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have ha0 : (0:ℝ) < a := by linarith
  have hc5 : (0:ℝ) < (c:ℝ) ^ 5 := by positivity
  have hη1 : 1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a) ≤ 1 := by
    have : 0 ≤ 2 ^ 22 * (c:ℝ) ^ 5 / a := by positivity
    linarith
  have hη0 : 0 ≤ 1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a) := by
    have : 2 ^ 22 * (c:ℝ) ^ 5 / a ≤ 1 / 16 := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hW0 : (0:ℝ) ≤ (2 * c - 1) * (c:ℝ) ^ 3 := by
    have : (0:ℝ) ≤ 2 * c - 1 := by linarith
    positivity
  have hW : (2 * c - 1) * (c:ℝ) ^ 3 ≤ 2 * (a:ℝ) ^ 4 := by
    have h1 : (c:ℝ) ^ 3 ≤ (a:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hcar 3
    have h2 : (2 * c - 1) * (c:ℝ) ^ 3 ≤ 2 * a * (a:ℝ) ^ 3 := by
      apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have e : 2 * (a:ℝ) * (a:ℝ) ^ 3 = 2 * (a:ℝ) ^ 4 := by ring
    linarith
  have hE : (0:ℝ) ≤ 8 + 7 * c := by positivity
  have e9 : (9:ℝ) + 7 * c = (8 + 7 * c) + 1 := by ring
  rw [e9]
  set m := n / (a ^ 2) with hmdef
  have hdm : a ^ 2 * m + n % (a ^ 2) = n := by rw [hmdef]; exact Nat.div_add_mod n (a ^ 2)
  have ha1n : 0 < a := by omega
  have hmod := Nat.mod_lt n (show 0 < a ^ 2 from Nat.pow_pos ha1n)
  have hle : a ^ 2 * m ≤ n := Nat.le.intro hdm
  have hle2 : n ≤ a ^ 2 * m + a ^ 2 := by omega
  have hxn : (a:ℝ) ^ 2 * m ≤ n := by exact_mod_cast hle
  have hxn2 : (n:ℝ) - (a:ℝ) ^ 2 ≤ (a:ℝ) ^ 2 * m := by
    have : (n:ℝ) ≤ ((a ^ 2 * m + a ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle2
    push_cast at this; linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hx : (a:ℝ) ^ 2 * m = 0 := by rw [hm]; simp
    rw [hx] at hxn hxn2
    refine extend_n hη0 hη1 hW0 hW ha0 le_rfl hxn hxn2 hE (Mx := 0) ?_
      (by exact_mod_cast Nat.zero_le _)
    simp
  · refine extend_n hη0 hη1 hW0 hW ha0 (by positivity) hxn hxn2 hE
      (disc_lower_odd_block hco hch' hc3 ha hm col) ?_
    exact_mod_cast monoC_mono a c hle col

/-- **sharp two-sided bound for odd `c`** -/
theorem MminC_sharp_odd {a c : ℕ} (hco : Nat.Coprime a c) (hodd : Odd c) (hc3 : 3 ≤ c)
    (ha : 2 ^ 26 * c ^ 5 ≤ a) (n : ℕ) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((2 * c - 1) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (9 + 7 * (c:ℝ)) * n ≤ (AxayCZ.MminC a c n : ℝ)
      ∧ (AxayCZ.MminC a c n : ℝ) ≤ ((2 * c - 1) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        + (c:ℝ) ^ 3 * n / (a:ℝ) ^ 3 + c * (c + 1) := by
  constructor
  · obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = AxayCZ.MminC a c n :=
      Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = k}) ⟨_, fun _ => true, rfl⟩
    rw [← hcol]
    exact disc_lower_odd hco hodd hc3 ha n col
  · have hca : 1 ≤ a := by
      have : 1 ≤ c ^ 5 := Nat.one_le_pow _ _ (by omega)
      omega
    have hU := AxayCZ.MminC_upper hca (by omega) hco n
    have hs : AxayCZ.sC c = 1 := by
      have h2 : c % 2 = 1 := Nat.odd_iff.mp hodd
      unfold AxayCZ.sC; rw [if_neg (by omega)]
    rw [hs] at hU; push_cast at hU
    have e : (1:ℝ) * (2 * c - 1) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        = ((2 * c - 1) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by ring
    linarith

end AxayCO
