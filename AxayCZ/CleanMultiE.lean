/-
Prepared with an AI Assistant.

Cleaning several classes at once, even `c`: the two self classes `c`, `h` (by one common bump)
and one class of every pair `(j, c − j)`, `1 ≤ j < h`.
-/
import AxayCZ.CleanMulti

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c h : ℕ}

/-- a choice of one class from each pair (even `c`) -/
lemma pick_setE (hch : c = 2 * h) (P : ℕ → Prop)
    (hP : ∀ j ∈ Finset.Ico 1 h, P j ∨ P (c - j)) :
    ∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h ∧ P t) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 h, j ∈ T ∨ c - j ∈ T) := by
  classical
  let f : ℕ → ℕ := fun j => if P j then j else c - j
  refine ⟨(Finset.Ico 1 h).image f, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_Ico] at hj
    simp only [f]
    split_ifs with hpj
    · exact ⟨by omega, by omega, by omega, hpj⟩
    · exact ⟨by omega, by omega, by omega, (hP j (Finset.mem_Ico.mpr hj)).resolve_left hpj⟩
  · intro t ht ht'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp ht'
    simp only [Finset.mem_Ico] at hj hk
    by_cases hj1 : P j <;> by_cases hk1 : P k <;> simp only [f, hj1, hk1, if_true, if_false] at hk' <;>
      first | omega | (have hkj : k = j := by omega
                       subst hkj; contradiction)
  · intro j hj
    by_cases hpj : P j
    · left; exact Finset.mem_image.mpr ⟨j, hj, by simp [f, hpj]⟩
    · right; exact Finset.mem_image.mpr ⟨j, hj, by simp [f, hpj]⟩

/-- the `J₊` bracket of a pair as a choice (even `c`, red-first) -/
theorem even_plus_choice (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ} {j : ℕ}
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
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) :
    (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - j) (c * m) col) ((a:ℝ) / c) x)
    ∨ (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - (c - j)) (c * m) col) ((a:ℝ) / c) x) := by
  obtain ⟨hca, ha2, hε, n2, hX1'⟩ := near_setupE hch hh ha34 hζ0 hζ hb53 hX1
  have hc : 1 ≤ c := by omega
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hcj : c - (c - j) = j := by omega
  rcases even_plus_unif hco hch hh hca ha2 m col hRF (by linarith) hε hN n2 hj hCQ hX1' hX2 with
    ⟨-, hB⟩ | ⟨-, hB⟩
  · left
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => t)
    beta_reduce at hi
    rw [Brk_eq hν, hi]
    linarith [hx.2]
  · right
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => t)
    beta_reduce at hi
    rw [hcj, Brk_eq hν, hi]
    linarith [hx.2]

/-- the `J₊` bracket of a pair as a choice (even `c`, blue-first) -/
theorem even_plus_choiceB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ} {j : ℕ}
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
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 h)
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (fun x => 1 - rC a c j (c * m) col x)
      (fun x => 1 - rC a c (c - j) (c * m) col x)) :
    (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω) (fun y => 1 - rC a c (c - j) (c * m) col y)
        ((a:ℝ) / c) x)
    ∨ (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
        (fun y => 1 - rC a c (c - (c - j)) (c * m) col y) ((a:ℝ) / c) x) := by
  obtain ⟨hca, ha2, hε, n2, hX1'⟩ := near_setupE hch hh ha34 hζ0 hζ hb53 hX1
  have hc : 1 ≤ c := by omega
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hcj : c - (c - j) = j := by omega
  have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
      = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  rcases even_plus_unifB hco hch hh hca ha2 m col hRF (by linarith) hε hN n2 hj hCQ hX1' hX2 with
    ⟨-, hB⟩ | ⟨-, hB⟩
  · left
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    beta_reduce at hi
    rw [Brk_eq hν.compl, hS, hi]
    linarith [hx.2]
  · right
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    beta_reduce at hi
    rw [hcj, Brk_eq hν.compl, hS, hi]
    linarith [hx.2]

/-- **cleaning both self classes and one class of every pair at once** (even `c`, red-first) -/
theorem tot_clean_even_all (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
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
      ∀ (E : ℕ → ℝ → ℝ) (e : ℝ → ℝ) (ℓ : ℝ),
        (∀ t ∈ T, Col (E t) ∧ Col (fun x => rC a c t (c * m) col x + E t x) ∧
          ∀ x, 4 / 5 < x → E t x = 0) →
        Col e → Col (fun x => rC a c c (c * m) col x + e x) →
        Col (fun x => rC a c h (c * m) col x + e x) → 0 ≤ ℓ → ℓ ≤ 1 / 20 →
        (∀ x, ℓ < x → e x = 0) →
        TotF ((a:ℝ) / c) c (ccG a c m col)
          (Function.update (Function.update (updF T (fun i => rC a c i (c * m) col)
            (fun t x => rC a c t (c * m) col x + E t x)) c
            (fun x => rC a c c (c * m) col x + e x)) h (fun x => rC a c h (c * m) col x + e x))
        ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  set R := fun i => rC a c i (c * m) col with hR
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col (R i) := fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  obtain ⟨T, hT1, hT2, hT3⟩ := pick_setE hch
    (fun t => ∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (ccG a c m col) (R (c - t)) ((a:ℝ) / c) x)
    (fun j hj => even_plus_choice hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hj
      (hCQ j hj))
  refine ⟨T, fun t ht => ⟨(hT1 t ht).1, (hT1 t ht).2.1, (hT1 t ht).2.2.1⟩, hT2, hT3, ?_⟩
  intro E e ℓ hE he hrc hrh hℓ0 hℓ hsupp
  have hcT : c ∉ T := fun h' => by have := (hT1 c h').2.1; omega
  have hhT : h ∉ T := fun h' => (hT1 h h').2.2.1 rfl
  refine clean_multi_self2 hr T hcT hhT hT2 (fun t ht => (hE t ht).2.1) ?_ ?_
  · intro t ht r' hr' hrt hrc'
    obtain ⟨h1, h2, h3, hBr⟩ := hT1 t ht
    have hu : Function.update r' t (fun x => R t x + E t x)
        = Function.update r' t (fun x => r' t x + E t x) := by rw [hrt]
    rw [hu]
    refine clean_tot_cross (r := r') (j0 := t) h1 h2 (by omega) hν hr' (hE t ht).1
      (by rw [hrt]; exact (hE t ht).2.1) (by linarith) (hE t ht).2.2 ?_
    intro x hx
    rw [hrc']; exact hBr x hx
  · intro r' hr' hc' hh'
    have hu : Function.update (Function.update r' c (fun x => R c x + e x)) h
          (fun x => R h x + e x)
        = Function.update (Function.update r' c (fun x => r' c x + e x)) h
          (fun x => r' h x + e x) := by rw [hc', hh']
    rw [hu]
    refine clean_tot_both (κ0 := 1 / 20) (ℓ := ℓ) hch hh hν hr' he (by rw [hc']; exact hrc)
      (by rw [hh']; exact hrh) (by linarith) hsupp ?_ ?_
    · intro x hx
      have hb := even_bracket_near hco hch hh ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
        (by linarith [hx.2])
      have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
        (fun t => t)
      beta_reduce at hi
      rw [hc', hh']
      show 1 / 20 ≤ AxayBath.Brk (ccG a c m col)
        (avg (rC a c c (c * m) col) (rC a c h (c * m) col)) ((a:ℝ) / c) x
      rw [Brk_eq hν, hi]
      linarith [hx.2]
    · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
      linarith

/-- **cleaning both self classes and one class of every pair at once** (even `c`, blue-first) -/
theorem tot_clean_even_allB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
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
      ∀ (E : ℕ → ℝ → ℝ) (e : ℝ → ℝ) (ℓ : ℝ),
        (∀ t ∈ T, Col (E t) ∧ Col (fun x => rC a c t (c * m) col x - E t x) ∧
          ∀ x, 4 / 5 < x → E t x = 0) →
        Col e → Col (fun x => rC a c c (c * m) col x - e x) →
        Col (fun x => rC a c h (c * m) col x - e x) → 0 ≤ ℓ → ℓ ≤ 1 / 20 →
        (∀ x, ℓ < x → e x = 0) →
        TotF ((a:ℝ) / c) c (ccG a c m col)
          (Function.update (Function.update (updF T (fun i => rC a c i (c * m) col)
            (fun t x => rC a c t (c * m) col x - E t x)) c
            (fun x => rC a c c (c * m) col x - e x)) h (fun x => rC a c h (c * m) col x - e x))
        ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  set R := fun i => rC a c i (c * m) col with hR
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col (R i) := fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
      = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  obtain ⟨T, hT1, hT2, hT3⟩ := pick_setE hch
    (fun t => ∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω) (fun y => 1 - R (c - t) y)
        ((a:ℝ) / c) x)
    (fun j hj => even_plus_choiceB hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hj
      (hCQ j hj))
  refine ⟨T, fun t ht => ⟨(hT1 t ht).1, (hT1 t ht).2.1, (hT1 t ht).2.2.1⟩, hT2, hT3, ?_⟩
  intro E e ℓ hE he hrc hrh hℓ0 hℓ hsupp
  have hcT : c ∉ T := fun h' => by have := (hT1 c h').2.1; omega
  have hhT : h ∉ T := fun h' => (hT1 h h').2.2.1 rfl
  refine clean_multi_self2 hr T hcT hhT hT2 (fun t ht => (hE t ht).2.1) ?_ ?_
  · intro t ht r' hr' hrt hrc'
    obtain ⟨h1, h2, h3, hBr⟩ := hT1 t ht
    have hu : Function.update r' t (fun x => R t x - E t x)
        = Function.update r' t (fun x => r' t x - E t x) := by rw [hrt]
    rw [hu]
    refine clean_tot_crossB (r := r') (j0 := t) h1 h2 (by omega) hν hr' (hE t ht).1
      (by rw [hrt]; exact (hE t ht).2.1) (by linarith) (hE t ht).2.2 ?_
    intro x hx
    rw [hrc']; exact hBr x hx
  · intro r' hr' hc' hh'
    have hu : Function.update (Function.update r' c (fun x => R c x - e x)) h
          (fun x => R h x - e x)
        = Function.update (Function.update r' c (fun x => r' c x - e x)) h
          (fun x => r' h x - e x) := by rw [hc', hh']
    rw [hu]
    refine clean_tot_bothB (κ0 := 1 / 20) (ℓ := ℓ) hch hh hν hr' he (by rw [hc']; exact hrc)
      (by rw [hh']; exact hrh) (by linarith) hsupp ?_ ?_
    · intro x hx
      have hb := even_bracketB_near hco hch hh ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
        (by linarith [hx.2])
      have hi := int_ccG_ccEven hco hch hh (by omega) hm1 col (x := x) (by linarith [hx.2])
        (fun t => 1 - t)
      beta_reduce at hi
      rw [hc', hh']
      show 1 / 20 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
        (avg (fun y => 1 - rC a c c (c * m) col y) (fun y => 1 - rC a c h (c * m) col y))
        ((a:ℝ) / c) x
      rw [Brk_eq hν.compl, hS, hi]
      linarith [hx.2]
    · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
      linarith

end AxayCO
