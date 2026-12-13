/-
  AxayCZ.SOEvenFinal — **the second-order lower bound for even c ≥ 4** (gcd(a, c) = 1,
  a ≥ 2³⁴c⁷):
    MminC a c n ≥ (θ − η′)·(4c − 4)c³n²/(8a⁶) − (9 + 7c)n,
  θ = a/(a + c), η′ = (c⁴ + 290c³)/(a²(c − 1)) = O(c³/a²).

  Continuous step `even_J_lower`: every colouring has `JOC + ΣJPC ≥ evenLow a c`,
  `evenLow = (c − 1)c/(2a(a + c)) − c⁵/(2a⁴) − 145c⁴/a⁴`. Either the even ledger is above
  `(1 + ζ)·(leading)` (then so is the cost, `tot_ge_ledgerE2`) or the colouring is
  near-optimal, and `even_near_lower` applies.
-/
import AxayCZ.SOEvenLower
import AxayCZ.SOOddFinal
import AxayCZ.PairLedgerE2

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

set_option maxHeartbeats 4000000 in
theorem even_J_lower (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh2 : 2 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    evenLow a c ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hh : 1 ≤ h := by omega
  have hchr : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh2r : (2:ℝ) ≤ h := by exact_mod_cast hh2
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  set ζ : ℝ := 1 / (100 * h * ((c:ℝ) - 1)) with hζd
  have hK : (0:ℝ) < (c:ℝ) - 1 := by linarith
  have hζ0 : 0 ≤ ζ := by positivity
  have hζe : ζ * ((c:ℝ) - 1) = 1 / (100 * h) := by rw [hζd]; field_simp
  have hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100 := by
    rw [hζe, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30 := by
    rw [hζe]
    have : (h:ℝ) * (1 / (100 * h)) = 1 / 100 := by field_simp
    rw [this]; norm_num
  by_cases hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)
  · exact even_near_lower hco hch hh2 ha34 hm col hζ0 hζ hζh hN
  · push Not at hN
    have hT := tot_ge_ledgerE2 hco hch hh hca ha2 hm col
    have e1 : (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)
        = (1 + ζ) * (((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2)) := by field_simp; ring
    have e2 : ((c:ℝ) - 1) * c / (2 * a * (a + c)) ≤ ((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
    have e3 : ((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2)
        ≤ (1 + ζ) * (((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2)) := by
      have : 0 ≤ ((c:ℝ) - 1) * c / (2 * (a:ℝ) ^ 2) := by positivity
      nlinarith
    have e4 : evenLow a c ≤ ((c:ℝ) - 1) * c / (2 * a * (a + c)) := by
      unfold evenLow
      have : 0 ≤ (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) := by positivity
      have : 0 ≤ 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4 := by positivity
      linarith
    linarith

set_option maxHeartbeats 4000000 in
/-- the block form, `n = a² m` -/
theorem even_block2 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh2 : 2 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) :
    ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2 / (8 * (a:ℝ) ^ 6)
        - (8 + 7 * (c:ℝ)) * ((a:ℝ) ^ 2 * m)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) := by
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  have hc1 : 1 ≤ c := by omega
  have hJ := even_J_lower hco hch hh2 ha34 hm col
  have hD := disc_all_C hc1 hca ha2 hm col
  have hc4 : (4:ℝ) ≤ c := by
    have : 4 ≤ c := by omega
    exact_mod_cast this
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hM2 : ((c * m : ℕ) : ℝ) ^ 2 = (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hM2] at hD
  have hpos : (0:ℝ) ≤ (c:ℝ) ^ 2 * (m:ℝ) ^ 2 := by positivity
  have k := mul_le_mul_of_nonneg_left hJ hpos
  have hK : (0:ℝ) < (c:ℝ) - 1 := by linarith
  have e : (c:ℝ) ^ 2 * (m:ℝ) ^ 2 * evenLow a c
      = ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * ((a:ℝ) ^ 2 * m) ^ 2 / (8 * (a:ℝ) ^ 6) := by
    unfold evenLow
    have hd : (0:ℝ) < a + c := by linarith
    field_simp; ring
  rw [e] at k
  linarith

set_option maxHeartbeats 4000000 in
/-- **second-order lower bound, even c ≥ 4, every n** -/
theorem disc_second_order_even {a c : ℕ} (hco : Nat.Coprime a c) (hev : Even c) (hc4 : 4 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.monoC a c n col : ℝ) := by
  obtain ⟨h, hch⟩ := hev
  have hch' : c = 2 * h := by omega
  have hh2 : 2 ≤ h := by omega
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hcr : (4:ℝ) ≤ c := by exact_mod_cast hc4
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have ha0 : (0:ℝ) < a := by linarith
  have hK : (0:ℝ) < (c:ℝ) - 1 := by linarith
  set η : ℝ := 1 - ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
    with hηd
  have hc7 : (c:ℝ) ^ 4 ≤ (c:ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have ha2c : 2 * (c:ℝ) ≤ a := by
    have : (c:ℝ) ≤ (c:ℝ) ^ 7 := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ c by linarith) (show 1 ≤ 7 by norm_num)
      simpa using this
    nlinarith
  have hθ1 : (a:ℝ) / (a + c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hθ0 : 2 / 3 ≤ (a:ℝ) / (a + c) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hη' : ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hc3' : (c:ℝ) ^ 3 ≤ (c:ℝ) ^ 4 := by nlinarith [pow_pos (show (0:ℝ) < c by linarith) 3]
    have ha4 : (c:ℝ) ^ 4 ≤ a := by nlinarith
    have : 291 * (c:ℝ) ^ 4 ≤ (a:ℝ) ^ 2 * ((c:ℝ) - 1) / 3 := by
      have : (a:ℝ) * 1 ≤ (a:ℝ) * a := by nlinarith
      nlinarith
    linarith
  have hη'0 : 0 ≤ ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)) := by positivity
  have hη0 : 0 ≤ 1 - η := by rw [hηd]; linarith
  have hη1 : 1 - η ≤ 1 := by rw [hηd]; linarith
  have hW0 : (0:ℝ) ≤ (4 * c - 4) * (c:ℝ) ^ 3 := by
    have : (0:ℝ) ≤ 4 * c - 4 := by linarith
    positivity
  have hW : (4 * c - 4) * (c:ℝ) ^ 3 ≤ 2 * (a:ℝ) ^ 4 := by
    have h1 : (c:ℝ) ^ 3 ≤ (a:ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hcar 3
    have h2 : (4 * c - 4) * (c:ℝ) ^ 3 ≤ 2 * a * (a:ℝ) ^ 3 := by
      apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have e : 2 * (a:ℝ) * (a:ℝ) ^ 3 = 2 * (a:ℝ) ^ 4 := by ring
    linarith
  have hE : (0:ℝ) ≤ 8 + 7 * c := by positivity
  have e9 : (9:ℝ) + 7 * c = (8 + 7 * c) + 1 := by ring
  rw [e9]
  have hrw : ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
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
  · have hb := even_block2 hco hch' hh2 ha34 hm col
    rw [hrw] at hb
    refine extend_n hη0 hη1 hW0 hW ha0 (by positivity) hxn hxn2 hE hb ?_
    exact_mod_cast monoC_mono a c hle col

/-- **second-order lower bound for the minimum, even c ≥ 4** -/
theorem MminC_second_order_even {a c : ℕ} (hco : Nat.Coprime a c) (hev : Even c) (hc4 : 4 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (n : ℕ) :
    ((a:ℝ) / (a + c) - ((c:ℝ) ^ 4 + 290 * (c:ℝ) ^ 3) / ((a:ℝ) ^ 2 * ((c:ℝ) - 1)))
        * ((4 * c - 4) * (c:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) - (9 + 7 * (c:ℝ)) * n
      ≤ (AxayCZ.MminC a c n : ℝ) := by
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = AxayCZ.MminC a c n :=
    Nat.sInf_mem (s := {k | ∃ col : ℕ → Bool, AxayCZ.monoC a c n col = k}) ⟨_, fun _ => true, rfl⟩
  rw [← hcol]
  exact disc_second_order_even hco hev hc4 ha34 n col

end AxayCO
