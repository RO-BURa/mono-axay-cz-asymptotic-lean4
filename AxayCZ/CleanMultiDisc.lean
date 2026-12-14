/-
Prepared with an AI Assistant.

Cleaning several classes of an actual colouring at once.  A recolouring that changes only
non-multiples of `a`, only in the self class (classes `c`, `h` for even `c`) and the classes of
the set `T` of `tot_clean_odd_all` / `tot_clean_even_all`, only in their first blocks and only
in one direction, does not make the model cost larger.
-/
import AxayCZ.CleanMultiE

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h : ℕ}

/-- a class outside the recoloured set keeps its density -/
lemma dens_keepS (ha2 : 2 ≤ a) {col col' : ℕ → Bool} {S : Finset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ c) (hcls : ∀ x, col' x ≠ col x → ∃ s ∈ S, x % c = s % c)
    (M : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ c) (hi : i ∉ S) :
    rC a c i M col' = rC a c i M col := by
  apply rC_keep ha2 _ M
  intro x hx hres
  obtain ⟨s, hs, hxs⟩ := hcls x hx
  have := res_inj h1 h2 (hS s hs).1 (hS s hs).2 (by rw [← hres, hxs])
  exact hi (this ▸ hs)

/-- **discrete cleaning of all classes at once** (odd `c`, red-first) -/
theorem disc_clean_odd_all (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b X₁ X₂ : ℝ}
    {B : ℕ → ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48)
    (hCQ : ∀ j ∈ Finset.Ico 1 (h + 1), CoarseQc ((a:ℝ) / c) (B j) X₁ X₂ (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col)) :
    ∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col x = true → col' x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c T, x % c = s % c) →
        (∀ s ∈ insert c T, ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 10 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨T, hT1, hT2, hT3, H⟩ := tot_clean_odd_all hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hCQ
  refine ⟨T, hT1, hT2, hT3, ?_⟩
  intro col' K hmono hmul hcls hK hKc hKT
  set R := fun i => rC a c i (c * m) col with hR
  set R' := fun i => rC a c i (c * m) col' with hR'
  have hS : ∀ s ∈ insert c T, 1 ≤ s ∧ s ≤ c := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨hc, le_rfl⟩
    · exact ⟨(hT1 s hs).1, (hT1 s hs).2.le⟩
  have hcT : c ∉ T := fun h' => by have := (hT1 c h').2; omega
  have H' := H (fun t x => rC a c t (c * m) col' x - rC a c t (c * m) col x) (fun x => rC a c c (c * m) col' x - rC a c c (c * m) col x) ((K c : ℝ) * a / (c * m : ℕ))
    (fun t ht => ⟨col_bump hco hca ha2 (hT1 t ht).1 (hT1 t ht).2.le hmono (c * m),
      by have := col_rC hco (hT1 t ht).1 (hT1 t ht).2.le hca ha2 (c * m) col'
         convert this using 1; funext x; ring,
      fun x hx => bump_supp ha2 hcm (hK t (Finset.mem_insert_of_mem ht)) x (by linarith [hKT t ht])⟩)
    (col_bump hco hca ha2 hc le_rfl hmono (c * m))
    (by have := col_rC hco hc le_rfl hca ha2 (c * m) col'
        convert this using 1; funext x; ring)
    (by positivity) hKc (fun x hx => bump_supp ha2 hcm (hK c (Finset.mem_insert_self c T)) x hx)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  refine le_trans (le_of_eq ?_) H'
  apply TotF_congr hc
  intro i h1 h2
  rcases eq_or_ne i c with rfl | hic
  · rw [Function.update_self]; funext x; ring
  · rw [Function.update_of_ne hic]
    by_cases hiT : i ∈ T
    · simp only [updF, hiT, if_true]; funext x; ring
    · rw [updF_out hiT]
      exact dens_keepS ha2 hS hcls (c * m) h1 h2 (by
        intro hm; rcases Finset.mem_insert.mp hm with h' | h'
        · exact hic h'
        · exact hiT h')

/-- **discrete cleaning of all classes at once** (odd `c`, blue-first) -/
theorem disc_clean_odd_allB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b X₁ X₂ : ℝ}
    {B : ℕ → ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
      (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48)
    (hCQ : ∀ j ∈ Finset.Ico 1 (h + 1), CoarseQc ((a:ℝ) / c) (B j) X₁ X₂
      (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
      (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
        (fun x => 1 - qC a c (c - j) (c * m) col x))) :
    ∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col' x = true → col x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c T, x % c = s % c) →
        (∀ s ∈ insert c T, ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 10 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨T, hT1, hT2, hT3, H⟩ := tot_clean_odd_allB hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hCQ
  refine ⟨T, hT1, hT2, hT3, ?_⟩
  intro col' K hmono hmul hcls hK hKc hKT
  set R := fun i => rC a c i (c * m) col with hR
  set R' := fun i => rC a c i (c * m) col' with hR'
  have hS : ∀ s ∈ insert c T, 1 ≤ s ∧ s ≤ c := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨hc, le_rfl⟩
    · exact ⟨(hT1 s hs).1, (hT1 s hs).2.le⟩
  have hcT : c ∉ T := fun h' => by have := (hT1 c h').2; omega
  have H' := H (fun t x => rC a c t (c * m) col x - rC a c t (c * m) col' x) (fun x => rC a c c (c * m) col x - rC a c c (c * m) col' x) ((K c : ℝ) * a / (c * m : ℕ))
    (fun t ht => ⟨col_bump hco hca ha2 (hT1 t ht).1 (hT1 t ht).2.le hmono (c * m),
      by have := col_rC hco (hT1 t ht).1 (hT1 t ht).2.le hca ha2 (c * m) col'
         convert this using 1; funext x; ring,
      fun x hx => bump_supp ha2 hcm (fun u hu => (hK t (Finset.mem_insert_of_mem ht) u hu).symm) x (by linarith [hKT t ht])⟩)
    (col_bump hco hca ha2 hc le_rfl hmono (c * m))
    (by have := col_rC hco hc le_rfl hca ha2 (c * m) col'
        convert this using 1; funext x; ring)
    (by positivity) hKc (fun x hx => bump_supp ha2 hcm (fun u hu => (hK c (Finset.mem_insert_self c T) u hu).symm) x hx)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  refine le_trans (le_of_eq ?_) H'
  apply TotF_congr hc
  intro i h1 h2
  rcases eq_or_ne i c with rfl | hic
  · rw [Function.update_self]; funext x; ring
  · rw [Function.update_of_ne hic]
    by_cases hiT : i ∈ T
    · simp only [updF, hiT, if_true]; funext x; ring
    · rw [updF_out hiT]
      exact dens_keepS ha2 hS hcls (c * m) h1 h2 (by
        intro hm; rcases Finset.mem_insert.mp hm with h' | h'
        · exact hic h'
        · exact hiT h')

/-- **discrete cleaning of all classes at once** (even `c`, red-first) -/
theorem disc_clean_even_all (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b X₁ X₂ : ℝ}
    {B : ℕ → ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (qC a c c (c * m) col) (qC a c h (c * m) col)) ((a:ℝ) / c / 2) b
      (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48)
    (hCQ : ∀ j ∈ Finset.Ico 1 h, CoarseQc ((a:ℝ) / c) (B j) X₁ X₂ (rC a c j (c * m) col)
      (rC a c (c - j) (c * m) col)) :
    ∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 h, j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col x = true → col' x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c (insert h T), x % c = s % c) →
        (∀ s ∈ insert c (insert h T), ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (∀ ξ, rC a c c (c * m) col' ξ - rC a c c (c * m) col ξ = rC a c h (c * m) col' ξ - rC a c h (c * m) col ξ) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 20 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hc : 1 ≤ c := by omega
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨T, hT1, hT2, hT3, H⟩ := tot_clean_even_all hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hCQ
  refine ⟨T, hT1, hT2, hT3, ?_⟩
  intro col' K hmono hmul hcls hK heq hKc hKT
  have hS : ∀ s ∈ insert c (insert h T), 1 ≤ s ∧ s ≤ c := by
    intro s hs
    simp only [Finset.mem_insert] at hs
    rcases hs with rfl | rfl | hs
    · exact ⟨hc, le_rfl⟩
    · exact ⟨hh, by omega⟩
    · exact ⟨(hT1 s hs).1, (hT1 s hs).2.1.le⟩
  have hhc : h ≠ c := by omega
  have H' := H (fun t x => rC a c t (c * m) col' x - rC a c t (c * m) col x) (fun x => rC a c c (c * m) col' x - rC a c c (c * m) col x) ((K c : ℝ) * a / (c * m : ℕ))
    (fun t ht => ⟨col_bump hco hca ha2 (hT1 t ht).1 (hT1 t ht).2.1.le hmono (c * m),
      by have := col_rC hco (hT1 t ht).1 (hT1 t ht).2.1.le hca ha2 (c * m) col'
         convert this using 1; funext x; ring,
      fun x hx => bump_supp ha2 hcm (hK t (by simp [ht])) x (by linarith [hKT t ht])⟩)
    (col_bump hco hca ha2 hc le_rfl hmono (c * m))
    (by have := col_rC hco hc le_rfl hca ha2 (c * m) col'
        convert this using 1; funext x; ring)
    (by have := col_rC hco hh (by omega) hca ha2 (c * m) col'
        convert this using 1; funext x; rw [heq]; ring)
    (by positivity) hKc (fun x hx => bump_supp ha2 hcm (hK c (Finset.mem_insert_self _ _)) x hx)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  refine le_trans (le_of_eq ?_) H'
  apply TotF_congr hc
  intro i h1 h2
  rcases eq_or_ne i h with rfl | hih
  · rw [Function.update_self]; funext x; rw [heq]; ring
  · rw [Function.update_of_ne hih]
    rcases eq_or_ne i c with rfl | hic
    · rw [Function.update_self]; funext x; ring
    · rw [Function.update_of_ne hic]
      by_cases hiT : i ∈ T
      · simp only [updF, hiT, if_true]; funext x; ring
      · rw [updF_out hiT]
        exact dens_keepS ha2 hS hcls (c * m) h1 h2 (by
          intro hm; simp only [Finset.mem_insert] at hm
          rcases hm with h' | h' | h'
          · exact hic h'
          · exact hih h'
          · exact hiT h')

/-- **discrete cleaning of all classes at once** (even `c`, blue-first) -/
theorem disc_clean_even_allB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b X₁ X₂ : ℝ}
    {B : ℕ → ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (avg (fun y => 1 - qC a c c (c * m) col y) (fun y => 1 - qC a c h (c * m) col y))
      ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48)
    (hCQ : ∀ j ∈ Finset.Ico 1 h, CoarseQc ((a:ℝ) / c) (B j) X₁ X₂
      (fun x => 1 - rC a c j (c * m) col x) (fun x => 1 - rC a c (c - j) (c * m) col x)) :
    ∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 h, j ∈ T ∨ c - j ∈ T) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ → ℕ), (∀ x, col' x = true → col x = true) →
        (∀ k, col' (a * k) = col (a * k)) →
        (∀ x, col' x ≠ col x → ∃ s ∈ insert c (insert h T), x % c = s % c) →
        (∀ s ∈ insert c (insert h T), ∀ u, a * K s < u → col' (c * (u - 1) + s) = col (c * (u - 1) + s)) →
        (∀ ξ, rC a c c (c * m) col ξ - rC a c c (c * m) col' ξ = rC a c h (c * m) col ξ - rC a c h (c * m) col' ξ) →
        (K c : ℝ) * a / (c * m : ℕ) ≤ 1 / 20 →
        (∀ t ∈ T, (K t : ℝ) * a / (c * m : ℕ) ≤ 4 / 5) →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hc : 1 ≤ c := by omega
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨T, hT1, hT2, hT3, H⟩ := tot_clean_even_allB hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hCQ
  refine ⟨T, hT1, hT2, hT3, ?_⟩
  intro col' K hmono hmul hcls hK heq hKc hKT
  have hS : ∀ s ∈ insert c (insert h T), 1 ≤ s ∧ s ≤ c := by
    intro s hs
    simp only [Finset.mem_insert] at hs
    rcases hs with rfl | rfl | hs
    · exact ⟨hc, le_rfl⟩
    · exact ⟨hh, by omega⟩
    · exact ⟨(hT1 s hs).1, (hT1 s hs).2.1.le⟩
  have hhc : h ≠ c := by omega
  have H' := H (fun t x => rC a c t (c * m) col x - rC a c t (c * m) col' x) (fun x => rC a c c (c * m) col x - rC a c c (c * m) col' x) ((K c : ℝ) * a / (c * m : ℕ))
    (fun t ht => ⟨col_bump hco hca ha2 (hT1 t ht).1 (hT1 t ht).2.1.le hmono (c * m),
      by have := col_rC hco (hT1 t ht).1 (hT1 t ht).2.1.le hca ha2 (c * m) col'
         convert this using 1; funext x; ring,
      fun x hx => bump_supp ha2 hcm (fun u hu => (hK t (by simp [ht]) u hu).symm) x (by linarith [hKT t ht])⟩)
    (col_bump hco hca ha2 hc le_rfl hmono (c * m))
    (by have := col_rC hco hc le_rfl hca ha2 (c * m) col'
        convert this using 1; funext x; ring)
    (by have := col_rC hco hh (by omega) hca ha2 (c * m) col'
        convert this using 1; funext x; rw [heq]; ring)
    (by positivity) hKc (fun x hx => bump_supp ha2 hcm (fun u hu => (hK c (Finset.mem_insert_self _ _) u hu).symm) x hx)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  refine le_trans (le_of_eq ?_) H'
  apply TotF_congr hc
  intro i h1 h2
  rcases eq_or_ne i h with rfl | hih
  · rw [Function.update_self]; funext x; rw [heq]; ring
  · rw [Function.update_of_ne hih]
    rcases eq_or_ne i c with rfl | hic
    · rw [Function.update_self]; funext x; ring
    · rw [Function.update_of_ne hic]
      by_cases hiT : i ∈ T
      · simp only [updF, hiT, if_true]; funext x; ring
      · rw [updF_out hiT]
        exact dens_keepS ha2 hS hcls (c * m) h1 h2 (by
          intro hm; simp only [Finset.mem_insert] at hm
          rcases hm with h' | h' | h'
          · exact hic h'
          · exact hih h'
          · exact hiT h')

end AxayCO
