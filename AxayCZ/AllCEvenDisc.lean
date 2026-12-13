/-
  AxayCZ.AllCEvenDisc — **the sharp asymptotic for even c**: for even `c ≥ 2` coprime to `a`
  with `a ≥ 2²⁶ c⁵` and every `n`,
      (1 − η) · (4c − 4) c³ n² / (8 a⁶) − (9 + 7c) n  ≤  M_{a,c}(n)
        ≤ (4c − 4) c³ n² / (8 a⁶) + c³ n / a³ + c (c + 1),          η = 12 · 2²² c⁵ / a.
  Together with the odd case: for every `c ≥ 2` coprime to `a` (and `c ≥ 3` when odd),
  `M_{a,c}(n) ~ s(2c − s) c³ n² / (8 a⁶)` with `s = 1` for odd `c` and `s = 2` for even `c`.
  The gcd versions drop the coprimality condition.
-/
import AxayCZ.AllCEven
import AxayCZ.AllCOddDisc
import AxayCZ.AllCOddGcd

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the block bound at `n = a² m`, even `c` -/
theorem disc_lower_even_block {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h)
    (hh : 1 ≤ h) (ha : 2 ^ 26 * c ^ 5 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((4 * c - 4) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2
        / (8 * (a:ℝ) ^ 6) - (8 + 7 * (c:ℝ)) * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 5 := Nat.le_self_pow (by norm_num) c
    have : c ^ 5 ≤ 2 ^ 26 * c ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hc1 : 1 ≤ c := by omega
  have hL := ledger_lower_even hco hch hh ha hm col
  have hT := tot_ge_ledgerE hco hch hh hca ha2 hm col
  have hD := disc_all_C hc1 hca ha2 hm col
  have hc2r : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have ha2r : (2:ℝ) ≤ a := by exact_mod_cast ha2
  have hcr : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hM2 : ((c * m : ℕ) : ℝ) ^ 2 = (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hD
  have hpos : (0:ℝ) ≤ (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by positivity
  have k := mul_le_mul_of_nonneg_left (hL.trans hT) hpos
  have e : (c:ℝ) ^ 2 * (m:ℝ) ^ 2 * ((1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * (4 * c - 4)
        / (8 * c * ((a:ℝ) / c) ^ 2))
      = (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((4 * c - 4) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2
        / (8 * (a:ℝ) ^ 6) := by
    field_simp
  rw [e] at k
  linarith

/-- **the discrete lower bound for even `c`, every `n`** -/
theorem disc_lower_even {a c : ℕ} (hco : Nat.Coprime a c) (hev : Even c) (hc2 : 2 ≤ c)
    (ha : 2 ^ 26 * c ^ 5 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.monoC a c n col : ℝ) := by
  obtain ⟨h, hch⟩ := hev
  have hch' : c = 2 * h := by omega
  have hh : 1 ≤ h := by omega
  have hca : c ≤ a := by
    have : c ≤ c ^ 5 := Nat.le_self_pow (by norm_num) c
    have : c ^ 5 ≤ 2 ^ 26 * c ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc2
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
  have hW0 : (0:ℝ) ≤ (4 * c - 4) * (c:ℝ) ^ 3 := by
    have : (0:ℝ) ≤ 4 * c - 4 := by linarith
    positivity
  have hW : (4 * c - 4) * (c:ℝ) ^ 3 ≤ 2 * (a:ℝ) ^ 4 := by
    have h1 : (c:ℝ) ^ 3 ≤ (a:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hcar 3
    have hc5' : (c:ℝ) ≤ (c:ℝ) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have hc4 : 4 * (c:ℝ) ≤ a := by linarith
    have h2 : (4 * c - 4) * (c:ℝ) ^ 3 ≤ 2 * a * (a:ℝ) ^ 3 := by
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
      (disc_lower_even_block hco hch' hh ha hm col) ?_
    exact_mod_cast monoC_mono a c hle col

/-- **sharp two-sided bound for even `c`** -/
theorem MminC_sharp_even {a c : ℕ} (hco : Nat.Coprime a c) (hev : Even c) (hc2 : 2 ≤ c)
    (ha : 2 ^ 26 * c ^ 5 ≤ a) (n : ℕ) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a)) * ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (9 + 7 * (c:ℝ)) * n ≤ (AxayCZ.MminC a c n : ℝ)
      ∧ (AxayCZ.MminC a c n : ℝ) ≤ ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        + (c:ℝ) ^ 3 * n / (a:ℝ) ^ 3 + c * (c + 1) := by
  constructor
  · obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = AxayCZ.MminC a c n :=
      Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = k}) ⟨_, fun _ => true, rfl⟩
    rw [← hcol]
    exact disc_lower_even hco hev hc2 ha n col
  · have hca : 1 ≤ a := by
      have : 1 ≤ c ^ 5 := Nat.one_le_pow _ _ (by omega)
      omega
    have hU := AxayCZ.MminC_upper hca (by omega) hco n
    have hs : AxayCZ.sC c = 2 := by
      have h2 : c % 2 = 0 := Nat.even_iff.mp hev
      unfold AxayCZ.sC; rw [if_pos h2]
    rw [hs] at hU; push_cast at hU
    have e : (2:ℝ) * (2 * c - 2) * (c:ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        = ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by ring
    linarith

/-- **the sharp constant for every `c ≥ 2`** (coprime to `a`; `c ≥ 3` when `c` is odd):
  with `s = sC c` (1 for odd `c`, 2 for even `c`) and `K = s (2c − s)`,
  `(1 − η) K c³ n²/(8a⁶) − (9 + 7c) n ≤ M_{a,c}(n) ≤ K c³ n²/(8a⁶) + c³ n/a³ + c(c + 1)`. -/
theorem MminC_sharp_all {a c : ℕ} (hco : Nat.Coprime a c) (hc2 : 2 ≤ c)
    (hc3 : Odd c → 3 ≤ c) (ha : 2 ^ 26 * c ^ 5 ≤ a) (n : ℕ) :
    (1 - 12 * (2 ^ 22 * (c:ℝ) ^ 5 / a))
        * ((AxayCZ.sC c : ℝ) * (2 * c - AxayCZ.sC c) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (9 + 7 * (c:ℝ)) * n ≤ (AxayCZ.MminC a c n : ℝ)
      ∧ (AxayCZ.MminC a c n : ℝ)
        ≤ ((AxayCZ.sC c : ℝ) * (2 * c - AxayCZ.sC c) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
          + (c:ℝ) ^ 3 * n / (a:ℝ) ^ 3 + c * (c + 1) := by
  rcases Nat.even_or_odd c with hev | hodd
  · have hs : AxayCZ.sC c = 2 := by
      have h2 : c % 2 = 0 := Nat.even_iff.mp hev
      unfold AxayCZ.sC; rw [if_pos h2]
    rw [hs]; push_cast
    have e : (2:ℝ) * (2 * c - 2) * (c:ℝ) ^ 3 = (4 * c - 4) * (c:ℝ) ^ 3 := by ring
    rw [e]
    exact MminC_sharp_even hco hev hc2 ha n
  · have hs : AxayCZ.sC c = 1 := by
      have h2 : c % 2 = 1 := Nat.odd_iff.mp hodd
      unfold AxayCZ.sC; rw [if_neg (by omega)]
    rw [hs]; push_cast
    have e : (1:ℝ) * (2 * c - 1) * (c:ℝ) ^ 3 = (2 * c - 1) * (c:ℝ) ^ 3 := by ring
    rw [e]
    exact MminC_sharp_odd hco hodd (hc3 hodd) ha n

end AxayCO

namespace AxayAll

open AxayCZ

/-- the even-c sharp asymptotic without the coprimality condition -/
theorem MminC_sharp_even_gcd {a c : ℕ} (hc0 : 0 < c) (hev : Even (c / Nat.gcd a c))
    (hc2 : 2 ≤ c / Nat.gcd a c) (ha : 2 ^ 26 * (c / Nat.gcd a c) ^ 5 ≤ a / Nat.gcd a c) (n : ℕ) :
    let a' : ℝ := ((a / Nat.gcd a c : ℕ) : ℝ); let c' : ℝ := ((c / Nat.gcd a c : ℕ) : ℝ)
    (1 - 12 * (2 ^ 22 * c' ^ 5 / a')) * ((4 * c' - 4) * c' ^ 3) * (n:ℝ) ^ 2 / (8 * a' ^ 6)
        - (9 + 7 * c') * n ≤ (MminC a c n : ℝ)
      ∧ (MminC a c n : ℝ) ≤ ((4 * c' - 4) * c' ^ 3) * (n:ℝ) ^ 2 / (8 * a' ^ 6)
        + c' ^ 3 * n / a' ^ 3 + c' * (c' + 1) := by
  intro a' c'
  set d := Nat.gcd a c with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    rw [hd]; exact Nat.gcd_ne_zero_right (by omega))
  have hcop : Nat.Coprime (a / d) (c / d) := Nat.coprime_div_gcd_div_gcd (by omega)
  have ea : a = d * (a / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)).symm
  have ec : c = d * (c / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)).symm
  have hM : MminC a c n = MminC (a / d) (c / d) n := by
    conv_lhs => rw [ea, ec]
    exact MminC_scale hd1 _ _ n
  rw [hM]
  exact AxayCO.MminC_sharp_even hcop hev hc2 ha n

end AxayAll
