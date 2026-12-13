/-
  AxayCZ.SOOddFinal — **the second-order lower bound for odd c** (gcd(a, c) = 1, c ≥ 3,
  a ≥ 2³⁴c⁷):
    MminC a c n ≥ (θ − η′)·(2c − 1)c³n²/(8a⁶) − (9 + 7c)n,
  θ = 2a/(2a + c), η′ = (4c⁵ + 552c³)/(a²(2c − 1)) = O(c⁴/a²).
  With the upper bound of the family this gives the ratio 1 − c/(2a) + O_c(1/a²).

  Continuous step `odd_J_lower`: every colouring has `JOC + ΣJPC ≥ P − c⁶/(2a⁴) − 69c⁴/a⁴`,
  `P = (2c − 1)c/(4a(2a + c))`. Either the ledger is above `(1 + ζ)·(leading)` (then so is the
  cost) or the colouring is near-optimal, and `odd_near_lower` with `SOOddMin` applies.
-/
import AxayCZ.SOOddLower
import AxayCZ.SOOddMin
import AxayCZ.AllCOddDisc

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
theorem odd_J_lower (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c)) - (c:ℝ) ^ 6 / (2 * (a:ℝ) ^ 4)
        - 69 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hh : 1 ≤ h := by omega
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have hchr : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hE0 : 0 ≤ (c:ℝ) ^ 6 / (2 * (a:ℝ) ^ 4) + 69 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4 := by positivity
  set ζ : ℝ := 1 / (100 * h * (2 * c - 1)) with hζd
  have hK : (0:ℝ) < 2 * c - 1 := by linarith
  have hζ0 : 0 ≤ ζ := by positivity
  have hζe : ζ * (2 * c - 1) = 1 / (100 * h) := by rw [hζd]; field_simp
  have hζ : ζ * (2 * c - 1) ≤ 1 / 100 := by
    rw [hζe, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hζh : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 100 := by
    rw [hζe]; field_simp; rfl
  by_cases hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)
  · obtain ⟨γ, hγ1, hγ2, hd⟩ := odd_near_lower hco hch hc3 ha34 hm col hζ0 hζ hζh hN
    rcases hd with ⟨hlt, hJ⟩ | ⟨hge, hJ⟩
    · have := oddLT_ge hch hh hca (γ := γ) (by linarith) hlt.le
      linarith
    · have := oddGE_ge hch hh hca hge
      have h6 : 0 ≤ (c:ℝ) ^ 6 / (2 * (a:ℝ) ^ 4) := by positivity
      linarith
  · push Not at hN
    have hT := tot_ge_ledger hco hch hca ha2 hm col
    have e1 : (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)
        = (1 + ζ) * ((2 * (c:ℝ) - 1) * c / (8 * (a:ℝ) ^ 2)) := by field_simp
    have e2 : (2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c)) ≤ (2 * (c:ℝ) - 1) * c / (8 * (a:ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
    have e3 : (2 * (c:ℝ) - 1) * c / (8 * (a:ℝ) ^ 2)
        ≤ (1 + ζ) * ((2 * (c:ℝ) - 1) * c / (8 * (a:ℝ) ^ 2)) := by
      have : 0 ≤ (2 * (c:ℝ) - 1) * c / (8 * (a:ℝ) ^ 2) := by positivity
      nlinarith
    linarith

set_option maxHeartbeats 4000000 in
/-- the block form, `n = a² m` -/
theorem odd_block2 (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
        * ((2 * c - 1) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (8 + 7 * (c:ℝ)) * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hc1 : 1 ≤ c := by omega
  have hJ := odd_J_lower hco hch hc3 ha34 hm col
  have hD := disc_all_C hc1 hca ha2 hm col
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hM2 : ((c * m : ℕ) : ℝ) ^ 2 = (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hD
  have hpos : (0:ℝ) ≤ (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by positivity
  have k := mul_le_mul_of_nonneg_left hJ hpos
  have hK : (0:ℝ) < 2 * c - 1 := by linarith
  have hK' : (2 * (c:ℝ) - 1) ≠ 0 := hK.ne'
  have e : (c:ℝ) ^ 2 * (m:ℝ) ^ 2 * ((2 * (c:ℝ) - 1) * c / (4 * a * (2 * a + c))
      - (c:ℝ) ^ 6 / (2 * (a:ℝ) ^ 4) - 69 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4)
      = (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
        * ((2 * c - 1) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2 / (8 * (a:ℝ) ^ 6) := by
    have hηW : (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)) * ((2 * c - 1) * (c:ℝ) ^ 3)
        = (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) * (c:ℝ) ^ 3 / (a:ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
    have e0 : (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
        * ((2 * c - 1) * (c:ℝ) ^ 3)
        = 2 * (a:ℝ) / (2 * a + c) * ((2 * c - 1) * (c:ℝ) ^ 3)
          - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) * (c:ℝ) ^ 3 / (a:ℝ) ^ 2 := by
      rw [sub_mul, hηW]
    rw [e0]
    have hd : (0:ℝ) < 2 * a + c := by linarith
    field_simp; ring
  rw [e] at k
  linarith

set_option maxHeartbeats 4000000 in
/-- **second-order lower bound, odd c, every n** -/
theorem disc_second_order_odd {a c : ℕ} (hco : Nat.Coprime a c) (hodd : Odd c) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
        * ((2 * c - 1) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.monoC a c n col : ℝ) := by
  obtain ⟨h, hch⟩ := hodd
  have hch' : c = 2 * h + 1 := by omega
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hcr : (3:ℝ) ≤ c := by exact_mod_cast hc3
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have ha0 : (0:ℝ) < a := by linarith
  have hK : (0:ℝ) < 2 * c - 1 := by linarith
  set η : ℝ := 1 - (2 * (a:ℝ) / (2 * a + c)
    - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1))) with hηd
  have hθ1 : 2 * (a:ℝ) / (2 * a + c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hθ0 : 2 / 3 ≤ 2 * (a:ℝ) / (2 * a + c) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hc5 : (243:ℝ) ≤ (c:ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hcr 5
    norm_num at this; linarith
  have hc2 : (9:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have hη' : (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hc3' : (c:ℝ) ^ 3 ≤ (c:ℝ) ^ 5 := by nlinarith [pow_pos (show (0:ℝ) < c by linarith) 3]
    have ha5 : (c:ℝ) ^ 5 ≤ a := by
      have : (c:ℝ) ^ 7 = (c:ℝ) ^ 5 * (c:ℝ) ^ 2 := by ring
      nlinarith
    have : 556 * (c:ℝ) ^ 5 ≤ (a:ℝ) ^ 2 * (2 * c - 1) / 3 := by
      have : (a:ℝ) * 1 ≤ (a:ℝ) * a := by nlinarith
      nlinarith
    linarith
  have hη'0 : 0 ≤ (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)) := by positivity
  have hη0 : 0 ≤ 1 - η := by rw [hηd]; linarith
  have hη1 : 1 - η ≤ 1 := by rw [hηd]; linarith
  have hW0 : (0:ℝ) ≤ (2 * c - 1) * (c:ℝ) ^ 3 := by positivity
  have hW : (2 * c - 1) * (c:ℝ) ^ 3 ≤ 2 * (a:ℝ) ^ 4 := by
    have h1 : (c:ℝ) ^ 3 ≤ (a:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hcar 3
    have h2 : (2 * c - 1) * (c:ℝ) ^ 3 ≤ 2 * a * (a:ℝ) ^ 3 := by
      apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have e : 2 * (a:ℝ) * (a:ℝ) ^ 3 = 2 * (a:ℝ) ^ 4 := by ring
    linarith
  have hE : (0:ℝ) ≤ 8 + 7 * c := by positivity
  have e9 : (9:ℝ) + 7 * c = (8 + 7 * c) + 1 := by ring
  rw [e9]
  have hrw : (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
      = 1 - η := by rw [hηd]; ring
  rw [hrw]
  set m := n / (a ^ 2) with hmdef
  have hdm : a ^ 2 * m + n % (a ^ 2) = n := by rw [hmdef]; exact Nat.div_add_mod n (a ^ 2)
  have ha1n : 0 < a := by omega
  have hle : a ^ 2 * m ≤ n := Nat.le.intro hdm
  have hmod := Nat.mod_lt n (show 0 < a ^ 2 from Nat.pow_pos ha1n)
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
  · have hb := odd_block2 hco hch' hc3 ha34 hm col
    rw [hrw] at hb
    refine extend_n hη0 hη1 hW0 hW ha0 (by positivity) hxn hxn2 hE hb ?_
    exact_mod_cast monoC_mono a c hle col

/-- **second-order lower bound for the minimum, odd c** -/
theorem MminC_second_order_odd {a c : ℕ} (hco : Nat.Coprime a c) (hodd : Odd c) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) :
    (2 * (a:ℝ) / (2 * a + c) - (4 * (c:ℝ) ^ 5 + 552 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * (2 * c - 1)))
        * ((2 * c - 1) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.MminC a c n : ℝ) := by
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = AxayCZ.MminC a c n :=
    Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = k}) ⟨_, fun _ => true, rfl⟩
  rw [← hcol]
  exact disc_second_order_odd hco hodd hc3 ha34 n col

end AxayCO
