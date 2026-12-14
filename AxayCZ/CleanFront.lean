import AxayCZ.CleanExists

/-!
Prepared with an AI Assistant.

# The front of a cleaned class: `q` is exactly 1 (or 0)

In a block of a class `i` all members but one are non-multiples of `a` (the one multiple sits
at `mult_in_block`). If every non-multiple of the block has colour `v`, the rest-average `qC`
of that block is exactly `1` (`v = true`) or `0` (`v = false`).

Applied to the cleaned colourings of `clean_exists_odd` / `clean_exists_even`: on the cleaned
blocks the non-multiple colour `q` of the self class and of every class of `T` is exactly 1 in
the red-first branch and exactly 0 in the blue-first branch.
-/

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

namespace AxayCO

/-- the only multiple of `a` among the members of a block is the one of `mult_in_block` -/
lemma block_nonmult {a c i k j j₀ : ℕ} (hco : Nat.Coprime a c) (hj : j < a) (hj₀ : j₀ < a)
    (h₀ : a ∣ c * (a * k + j₀) + i) (hjj : j ≠ j₀) : ¬ a ∣ c * (a * k + j) + i := by
  intro h
  have e1 : c * (a * k + j) + i ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr h
  have e2 : c * (a * k + j₀) + i ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr h₀
  have e3 : c * (a * k + j) + i ≡ c * (a * k + j₀) + i [MOD a] := e1.trans e2.symm
  have e4 : c * (a * k + j) ≡ c * (a * k + j₀) [MOD a] := Nat.ModEq.add_right_cancel' i e3
  have e5 : a * k + j ≡ a * k + j₀ [MOD a] :=
    Nat.ModEq.cancel_left_of_coprime (c := c) (m := a) hco e4
  have e6 : j ≡ j₀ [MOD a] := Nat.ModEq.add_left_cancel' (a * k) e5
  unfold Nat.ModEq at e6
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj₀] at e6
  exact hjj e6

/-- **a block whose non-multiples all have colour `v` has `qC = [v]`** -/
lemma qC_of_block (hco : Nat.Coprime a c) {i : ℕ} (hi1 : 1 ≤ i) (hic : i ≤ c) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (M : ℕ) (col : ℕ → Bool) (ξ : ℝ) (v : Bool)
    (hv : ∀ u, a * (blk a M ξ - 1) < u → u ≤ a * (blk a M ξ - 1) + a →
      ¬ a ∣ c * (u - 1) + i → col (c * (u - 1) + i) = v) :
    qC a c i M col ξ = if v then 1 else 0 := by
  set k := blk a M ξ - 1 with hk
  obtain ⟨j₀, hj₀, hx⟩ := mult_in_block hco hi1 hic hca k
  have hmem : j₀ ∈ range a := Finset.mem_range.mpr hj₀
  have hterm : fr (colC c i col) (a * k + j₀ + 1) = muC a c i M col ξ := by
    unfold muC fr
    show (if col (c * (a * k + j₀ + 1 - 1) + i) = true then (1:ℝ) else 0) = _
    rw [show a * k + j₀ + 1 - 1 = a * k + j₀ by omega, ← hx]
  have hdiv0 : a ∣ c * (a * k + j₀) + i := by rw [← hx]; exact Dvd.intro _ rfl
  have hrest : ∀ j ∈ (range a).erase j₀, fr (colC c i col) (a * k + j + 1) = if v then 1 else 0 := by
    intro j hj
    obtain ⟨hjj, hjr⟩ := Finset.mem_erase.mp hj
    have hjr' := Finset.mem_range.mp hjr
    have hnm := block_nonmult (k := k) (i := i) hco hjr' hj₀ hdiv0 hjj
    have hcol := hv (a * k + j + 1) (by omega) (by omega)
      (by rw [show a * k + j + 1 - 1 = a * k + j by omega]; exact hnm)
    rw [show a * k + j + 1 - 1 = a * k + j by omega] at hcol
    unfold fr colC
    rw [show a * k + j + 1 - 1 = a * k + j by omega, hcol]
  have hcard : ((range a).erase j₀).card = a - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_range]
  have hsum : (a:ℝ) * rb a (colC c i col) (blk a M ξ) - muC a c i M col ξ
      = ((a:ℝ) - 1) * (if v then 1 else 0) := by
    rw [rb_eq, ← hk, ← Finset.add_sum_erase _ _ hmem, hterm, Finset.sum_congr rfl hrest,
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ a)]
    push_cast; ring
  have hpos : (a:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha2
    linarith
  unfold qC
  rw [hsum, mul_div_cancel_left₀ _ hpos]

/-- the blocks reached by a cleaning with cut-off `K`: `0 < ξ` and `M ξ / a ≤ K` -/
lemma blk_clean {a M K : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hM : 0 < M)
    (hK : (M:ℝ) * ξ / a ≤ K) : 1 ≤ blk a M ξ ∧ blk a M ξ ≤ K := by
  unfold blk
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity))),
    Nat.ceil_le.mpr hK⟩

/-- **odd c: the cleaned colouring has `q = [v]` on the cleaned front of every cleaned class** -/
theorem clean_front_odd {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ (T : Finset ℕ) (v : Bool), (∀ t ∈ T, 1 ≤ t ∧ t < c) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) ∧
      ∀ K : ℕ → ℕ, (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 10 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        ∃ col' : ℕ → Bool,
          JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
            ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col
          ∧ (∀ k, col' (a * k) = col (a * k))
          ∧ (∀ s ∈ insert c T, ∀ ξ : ℝ, 0 < ξ → ((c * m : ℕ) : ℝ) * ξ / a ≤ K s →
              qC a c s (c * m) col' ξ = if v then 1 else 0) := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  obtain ⟨T, v, hT1, hT2, hT3, H⟩ := clean_exists_odd hco hch hc3 ha34 hm col hζ0 hζ hζh hN
  refine ⟨T, v, hT1, hT2, hT3, fun K hKc hKT => ?_⟩
  obtain ⟨col', hcost, hmul, hfront⟩ := H K hKc hKT
  refine ⟨col', hcost, hmul, fun s hs ξ hξ hK => ?_⟩
  have hs1 : 1 ≤ s ∧ s ≤ c := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨by omega, le_rfl⟩
    · exact ⟨(hT1 s hs).1, (hT1 s hs).2.le⟩
  have hcm : 0 < c * m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hb1, hbK⟩ := blk_clean hξ (by omega) hcm hK
  apply qC_of_block hco hs1.1 hs1.2 hca ha2 _ col' ξ v
  intro u hu1 hu2 hna
  apply hfront s hs u (by omega) _ hna
  calc u ≤ a * (blk a (c * m) ξ - 1) + a := hu2
    _ = a * blk a (c * m) ξ := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right a hb1)]
    _ ≤ a * K s := Nat.mul_le_mul_left a hbK

/-- **even c: the same for the classes of `T`** -/
theorem clean_front_even {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * ((c:ℝ) - 1)) ≤ 1 / 30)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ (T : Finset ℕ) (v : Bool), (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 h, j ∈ T ∨ c - j ∈ T) ∧
      ∀ K : ℕ → ℕ, K c = 0 → K h = 0 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        ∃ col' : ℕ → Bool,
          JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
            ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col
          ∧ (∀ k, col' (a * k) = col (a * k))
          ∧ (∀ s ∈ T, ∀ ξ : ℝ, 0 < ξ → ((c * m : ℕ) : ℝ) * ξ / a ≤ K s →
              qC a c s (c * m) col' ξ = if v then 1 else 0) := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  obtain ⟨T, v, hT1, hT2, hT3, H⟩ := clean_exists_even hco hch hh ha34 hm col hζ0 hζ hζh hN
  refine ⟨T, v, hT1, hT2, hT3, fun K hKc hKh hKT => ?_⟩
  obtain ⟨col', hcost, hmul, hfront⟩ := H K hKc hKh hKT
  refine ⟨col', hcost, hmul, fun s hs ξ hξ hK => ?_⟩
  have hs1 : 1 ≤ s ∧ s ≤ c := ⟨(hT1 s hs).1, (hT1 s hs).2.1.le⟩
  have hcm : 0 < c * m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hb1, hbK⟩ := blk_clean hξ (by omega) hcm hK
  apply qC_of_block hco hs1.1 hs1.2 hca ha2 _ col' ξ v
  intro u hu1 hu2 hna
  apply hfront s hs u (by omega) _ hna
  calc u ≤ a * (blk a (c * m) ξ - 1) + a := hu2
    _ = a * blk a (c * m) ξ := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right a hb1)]
    _ ≤ a * K s := Nat.mul_le_mul_left a hbK


/-! ## The summand density on the cleaned front (odd c) -/

lemma rC_ge_of_q {a c i M : ℕ} {col : ℕ → Bool} {ξ : ℝ} (ha2 : 2 ≤ a)
    (hq : qC a c i M col ξ = 1) : 1 - 1 / (a:ℝ) ≤ rC a c i M col ξ := by
  have hμ := (col_muC a c i M col).nonneg ξ
  have ha : (0:ℝ) < a := by have : (2:ℝ) ≤ a := by exact_mod_cast ha2
                            linarith
  unfold rC rd
  rw [hq]
  have : 0 ≤ muC a c i M col ξ / a := div_nonneg hμ ha.le
  linarith

lemma rC_le_of_q {a c i M : ℕ} {col : ℕ → Bool} {ξ : ℝ} (ha2 : 2 ≤ a)
    (hq : qC a c i M col ξ = 0) : rC a c i M col ξ ≤ 1 / (a:ℝ) := by
  have hμ := (col_muC a c i M col).le_one ξ
  have ha : (0:ℝ) < a := by have : (2:ℝ) ≤ a := by exact_mod_cast ha2
                            linarith
  unfold rC rd
  rw [hq, mul_zero, add_zero]
  exact div_le_div_of_nonneg_right hμ ha.le

lemma sum_red_lower {c h : ℕ} (hch : c = 2 * h + 1) {f : ℕ → ℝ}
    (hf0 : ∀ i, 1 ≤ i → i ≤ c → 0 ≤ f i) {T : Finset ℕ}
    (hT3 : ∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) {L : ℝ}
    (hL : ∀ s ∈ insert c T, L ≤ f s) :
    ((h:ℝ) + 1) * L ≤ ∑ i ∈ Finset.Icc 1 c, f i := by
  rw [sum_Icc_pairsT hch]
  have hc := hL c (Finset.mem_insert_self _ _)
  have hp : ∀ j ∈ Finset.Ico 1 (h + 1), L ≤ f j + f (c - j) := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have h1 := hf0 j hj'.1 (by omega)
    have h2 := hf0 (c - j) (by omega) (by omega)
    rcases hT3 j hj with hT | hT
    · have := hL j (Finset.mem_insert_of_mem hT); linarith
    · have := hL (c - j) (Finset.mem_insert_of_mem hT); linarith
  have hs := Finset.sum_le_sum hp
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hs
  rw [show h + 1 - 1 = h by omega] at hs
  linarith

lemma sum_blue_upper {c h : ℕ} (hch : c = 2 * h + 1) {f : ℕ → ℝ}
    (hf1 : ∀ i, 1 ≤ i → i ≤ c → f i ≤ 1) {T : Finset ℕ}
    (hT3 : ∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) {U : ℝ}
    (hU : ∀ s ∈ insert c T, f s ≤ U) :
    ∑ i ∈ Finset.Icc 1 c, f i ≤ ((h:ℝ) + 1) * U + h := by
  rw [sum_Icc_pairsT hch]
  have hc := hU c (Finset.mem_insert_self _ _)
  have hp : ∀ j ∈ Finset.Ico 1 (h + 1), f j + f (c - j) ≤ U + 1 := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have h1 := hf1 j hj'.1 (by omega)
    have h2 := hf1 (c - j) (by omega) (by omega)
    rcases hT3 j hj with hT | hT
    · have := hU j (Finset.mem_insert_of_mem hT); linarith
    · have := hU (c - j) (Finset.mem_insert_of_mem hT); linarith
  have hs := Finset.sum_le_sum hp
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hs
  rw [show h + 1 - 1 = h by omega] at hs
  linarith

/-- **odd c, (S2) on the cleaned front**: in the cleaned colouring the mean summand density
`(1/c) Σ_i r_i` is at least `1/2` (red-first branch) or at most `1/2` (blue-first branch) at
every `ξ` of the cleaned front of all cleaned classes. -/
theorem clean_density_odd {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
    (hc3 : 3 ≤ c) (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100) (hζh : (h:ℝ) * (ζ * (2 * c - 1)) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ (T : Finset ℕ) (v : Bool), (∀ t ∈ T, 1 ≤ t ∧ t < c) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) ∧
      ∀ K : ℕ → ℕ, (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 10 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        ∃ col' : ℕ → Bool,
          JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
            ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col
          ∧ (∀ k, col' (a * k) = col (a * k))
          ∧ ∀ ξ : ℝ, 0 < ξ → (∀ s ∈ insert c T, ((c * m : ℕ) : ℝ) * ξ / a ≤ K s) →
              (v = true → 1 / 2 ≤ (1 / (c:ℝ)) * ∑ i ∈ Finset.Icc 1 c, rC a c i (c * m) col' ξ)
              ∧ (v = false → (1 / (c:ℝ)) * ∑ i ∈ Finset.Icc 1 c, rC a c i (c * m) col' ξ ≤ 1 / 2) := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  obtain ⟨T, v, hT1, hT2, hT3, H⟩ := clean_front_odd hco hch hc3 ha34 hm col hζ0 hζ hζh hN
  refine ⟨T, v, hT1, hT2, hT3, fun K hKc hKT => ?_⟩
  obtain ⟨col', hcost, hmul, hq⟩ := H K hKc hKT
  refine ⟨col', hcost, hmul, fun ξ hξ hK => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have hcr : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
    have hcar : (c:ℝ) + 1 ≤ a := by
      have : c + 1 ≤ a := by
        have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
        have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
        have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
        omega
      exact_mod_cast this
    have hs := sum_red_lower hch (f := fun i => rC a c i (c * m) col' ξ)
      (fun i h1 h2 => (col_rC hco h1 h2 hca ha2 (c * m) col').nonneg ξ) hT3
      (L := 1 - 1 / (a:ℝ)) (fun s hs => rC_ge_of_q ha2 (by rw [hq s hs ξ hξ (hK s hs), hv]; simp))
    have ha0 : (0:ℝ) < a := by linarith
    rw [show (1:ℝ) / c * ∑ i ∈ Finset.Icc 1 c, rC a c i (c * m) col' ξ
        = (∑ i ∈ Finset.Icc 1 c, rC a c i (c * m) col' ξ) / c by ring, le_div_iff₀ (by linarith)]
    have key : (1:ℝ) / 2 * c ≤ ((h:ℝ) + 1) * (1 - 1 / a) := by
      rw [hcr]
      have : ((h:ℝ) + 1) * (1 - 1 / a) = ((h:ℝ) + 1) - ((h:ℝ) + 1) / a := by ring
      rw [this]
      have : ((h:ℝ) + 1) / a ≤ 1 / 2 := by
        rw [div_le_iff₀ ha0]; linarith
      linarith
    linarith
  · have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have hcr : (c:ℝ) = 2 * h + 1 := by exact_mod_cast hch
    have hcar : (c:ℝ) + 1 ≤ a := by
      have : c + 1 ≤ a := by
        have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
        have : c ^ 7 ≤ 2 ^ 34 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
        have : 1 ≤ c ^ 7 := Nat.one_le_pow _ _ (by omega)
        omega
      exact_mod_cast this
    have hs := sum_blue_upper hch (f := fun i => rC a c i (c * m) col' ξ)
      (fun i h1 h2 => (col_rC hco h1 h2 hca ha2 (c * m) col').le_one ξ) hT3
      (U := 1 / (a:ℝ)) (fun s hs => rC_le_of_q ha2 (by rw [hq s hs ξ hξ (hK s hs), hv]; simp))
    have ha0 : (0:ℝ) < a := by linarith
    rw [show (1:ℝ) / c * ∑ i ∈ Finset.Icc 1 c, rC a c i (c * m) col' ξ
        = (∑ i ∈ Finset.Icc 1 c, rC a c i (c * m) col' ξ) / c by ring, div_le_iff₀ (by linarith)]
    have key : ((h:ℝ) + 1) * (1 / a) + h ≤ 1 / 2 * c := by
      rw [hcr]
      have : ((h:ℝ) + 1) * (1 / a) = ((h:ℝ) + 1) / a := by ring
      rw [this]
      have : ((h:ℝ) + 1) / a ≤ 1 / 2 := by
        rw [div_le_iff₀ ha0]; linarith
      linarith
    linarith

end AxayCO
