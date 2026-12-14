/-
Prepared with an AI Assistant.

Cleaning several classes at once.

The bracket of a `J₊` class `t` reads only the z-colours and its partner `c − t`; the bracket of
a self class reads only the z-colours and itself.  So when the partners are never cleaned, the
one-class statements can be applied one after another, and every class of a set `T` (and then
the self class) can be cleaned together (`clean_multi`, `clean_multi_self`).
-/
import AxayCZ.CleanDisc

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {c : ℕ}

/-- replace the classes of `T` -/
def updF (T : Finset ℕ) (r F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ := fun i => if i ∈ T then F i else r i

lemma updF_empty (r F : ℕ → ℝ → ℝ) : updF ∅ r F = r := by
  funext i; simp [updF]

lemma updF_insert {T : Finset ℕ} {t : ℕ} (ht : t ∉ T) (r F : ℕ → ℝ → ℝ) :
    updF (insert t T) r F = Function.update (updF T r F) t (F t) := by
  funext i
  by_cases hi : i = t
  · subst hi; simp [updF]
  · rw [Function.update_of_ne hi]; simp [updF, hi]

lemma updF_out {T : Finset ℕ} {i : ℕ} (hi : i ∉ T) (r F : ℕ → ℝ → ℝ) : updF T r F i = r i := by
  simp [updF, hi]

lemma col_updF {T : Finset ℕ} {r F : ℕ → ℝ → ℝ} (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i))
    (hF : ∀ t ∈ T, Col (F t)) : ∀ i, 1 ≤ i → i ≤ c → Col (updF T r F i) := by
  intro i h1 h2
  unfold updF
  split_ifs with hi
  · exact hF i hi
  · exact hr i h1 h2

/-- **cleaning a set of classes one after another**: each step only needs the class and its
    partner to be as in `r`. -/
theorem clean_multi {Λ : ℝ} {ν : ℝ → ℝ} {r F : ℕ → ℝ → ℝ} (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i))
    (T : Finset ℕ) (hT : ∀ t ∈ T, c - t ∉ T) (hF : ∀ t ∈ T, Col (F t))
    (hstep : ∀ t ∈ T, ∀ r' : ℕ → ℝ → ℝ, (∀ i, 1 ≤ i → i ≤ c → Col (r' i)) → r' t = r t →
      r' (c - t) = r (c - t) → TotF Λ c ν (Function.update r' t (F t)) ≤ TotF Λ c ν r') :
    TotF Λ c ν (updF T r F) ≤ TotF Λ c ν r := by
  induction T using Finset.induction_on with
  | empty => rw [updF_empty]
  | insert t T ht ih =>
    have hT' : ∀ s ∈ T, c - s ∉ T := fun s hs h =>
      hT s (Finset.mem_insert_of_mem hs) (Finset.mem_insert_of_mem h)
    have hF' : ∀ s ∈ T, Col (F s) := fun s hs => hF s (Finset.mem_insert_of_mem hs)
    have hstep' := fun s (hs : s ∈ T) => hstep s (Finset.mem_insert_of_mem hs)
    have hct : c - t ∉ T := fun h => hT t (Finset.mem_insert_self t T) (Finset.mem_insert_of_mem h)
    rw [updF_insert ht]
    calc TotF Λ c ν (Function.update (updF T r F) t (F t))
        ≤ TotF Λ c ν (updF T r F) :=
          hstep t (Finset.mem_insert_self t T) _ (col_updF hr hF') (updF_out ht r F)
            (updF_out hct r F)
      _ ≤ TotF Λ c ν r := ih hT' hF' hstep'

/-- **then the self class** -/
theorem clean_multi_self {Λ : ℝ} {ν : ℝ → ℝ} {r F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (T : Finset ℕ) (hcT : c ∉ T)
    (hT : ∀ t ∈ T, c - t ∉ T) (hF : ∀ t ∈ T, Col (F t))
    (hstep : ∀ t ∈ T, ∀ r' : ℕ → ℝ → ℝ, (∀ i, 1 ≤ i → i ≤ c → Col (r' i)) → r' t = r t →
      r' (c - t) = r (c - t) → TotF Λ c ν (Function.update r' t (F t)) ≤ TotF Λ c ν r')
    (hself : ∀ r' : ℕ → ℝ → ℝ, (∀ i, 1 ≤ i → i ≤ c → Col (r' i)) → r' c = r c →
      TotF Λ c ν (Function.update r' c G) ≤ TotF Λ c ν r') :
    TotF Λ c ν (Function.update (updF T r F) c G) ≤ TotF Λ c ν r :=
  (hself _ (col_updF hr hF) (updF_out hcT r F)).trans (clean_multi hr T hT hF hstep)

/-- **then the two self classes** (even `c`) -/
theorem clean_multi_self2 {Λ : ℝ} {ν : ℝ → ℝ} {r F : ℕ → ℝ → ℝ} {G H : ℝ → ℝ} {h : ℕ}
    (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (T : Finset ℕ) (hcT : c ∉ T) (hhT : h ∉ T)
    (hT : ∀ t ∈ T, c - t ∉ T) (hF : ∀ t ∈ T, Col (F t))
    (hstep : ∀ t ∈ T, ∀ r' : ℕ → ℝ → ℝ, (∀ i, 1 ≤ i → i ≤ c → Col (r' i)) → r' t = r t →
      r' (c - t) = r (c - t) → TotF Λ c ν (Function.update r' t (F t)) ≤ TotF Λ c ν r')
    (hself : ∀ r' : ℕ → ℝ → ℝ, (∀ i, 1 ≤ i → i ≤ c → Col (r' i)) → r' c = r c → r' h = r h →
      TotF Λ c ν (Function.update (Function.update r' c G) h H) ≤ TotF Λ c ν r') :
    TotF Λ c ν (Function.update (Function.update (updF T r F) c G) h H) ≤ TotF Λ c ν r :=
  (hself _ (col_updF hr hF) (updF_out hcT r F) (updF_out hhT r F)).trans
    (clean_multi hr T hT hF hstep)

section Odd
variable {a h : ℕ}

/-- the `J₊` bracket of a pair, as a choice between the two classes (odd `c`, red-first) -/
theorem odd_plus_choice (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ}
    {j : ℕ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) :
    (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - j) (c * m) col) ((a:ℝ) / c) x)
    ∨ (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (ccG a c m col) (rC a c (c - (c - j)) (c * m) col) ((a:ℝ) / c) x) := by
  obtain ⟨hca, ha2, n1, n3, hX1', hX2'⟩ := near_setup hch hc3 ha34 hζ0 hζ hb53 hX1 hX2
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hcj : c - (c - j) = j := by omega
  rcases odd_plus_unif hco hch hca ha2 m col hRF (by linarith) n1 hN n3 hj hCQ hX1' hX2' with
    ⟨-, hB⟩ | ⟨-, hB⟩
  · left
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2]) (fun t => t)
    rw [Brk_eq hν, hi]
    linarith [hx.2]
  · right
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2]) (fun t => t)
    rw [hcj, Brk_eq hν, hi]
    linarith [hx.2]

/-- a choice of one class from each pair -/
lemma pick_set (hch : c = 2 * h + 1) (P : ℕ → Prop) (hP : ∀ j ∈ Finset.Ico 1 (h + 1), P j ∨ P (c - j)) :
    ∃ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ P t) ∧ (∀ t ∈ T, c - t ∉ T) ∧
      (∀ j ∈ Finset.Ico 1 (h + 1), j ∈ T ∨ c - j ∈ T) := by
  classical
  let f : ℕ → ℕ := fun j => if P j then j else c - j
  refine ⟨(Finset.Ico 1 (h + 1)).image f, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_Ico] at hj
    simp only [f]
    split_ifs with hpj
    · exact ⟨by omega, by omega, hpj⟩
    · exact ⟨by omega, by omega, (hP j (Finset.mem_Ico.mpr hj)).resolve_left hpj⟩
  · intro t ht ht'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp ht'
    simp only [Finset.mem_Ico] at hj hk
    by_cases hj1 : P j <;> by_cases hk1 : P k <;> simp only [f, hj1, hk1, if_true, if_false] at hk' <;>
      first | omega | (have hkj : k = j := by omega
                       subst hkj; contradiction)
  · intro j hj
    have hj' := hj; simp only [Finset.mem_Ico] at hj'
    by_cases hpj : P j
    · left; exact Finset.mem_image.mpr ⟨j, hj, by simp [f, hpj]⟩
    · right; exact Finset.mem_image.mpr ⟨j, hj, by simp [f, hpj]⟩

/-- **cleaning the self class and one class of every pair at once** (odd `c`, red-first).
    There is a set `T` with one class of each pair `(j, c − j)` such that raising every class
    of `T` on `[0, 4/5]` and the self class on `[0, ℓ]`, `ℓ ≤ 1/10`, by any admissible bumps
    does not increase the true total cost. -/
theorem tot_clean_odd_all (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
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
      ∀ (E : ℕ → ℝ → ℝ) (e : ℝ → ℝ) (ℓ : ℝ),
        (∀ t ∈ T, Col (E t) ∧ Col (fun x => rC a c t (c * m) col x + E t x) ∧
          ∀ x, 4 / 5 < x → E t x = 0) →
        Col e → Col (fun x => rC a c c (c * m) col x + e x) → 0 ≤ ℓ → ℓ ≤ 1 / 10 →
        (∀ x, ℓ < x → e x = 0) →
        TotF ((a:ℝ) / c) c (ccG a c m col)
          (Function.update (updF T (fun i => rC a c i (c * m) col)
            (fun t x => rC a c t (c * m) col x + E t x)) c
            (fun x => rC a c c (c * m) col x + e x))
        ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  set R := fun i => rC a c i (c * m) col with hR
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col (R i) := fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  obtain ⟨T, hT1, hT2, hT3⟩ := pick_set hch
    (fun t => ∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (ccG a c m col) (R (c - t)) ((a:ℝ) / c) x)
    (fun j hj => odd_plus_choice hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hj
      (hCQ j hj))
  refine ⟨T, fun t ht => ⟨(hT1 t ht).1, (hT1 t ht).2.1⟩, hT2, hT3, ?_⟩
  intro E e ℓ hE he hre hℓ0 hℓ hsupp
  have hcT : c ∉ T := fun h => by have := (hT1 c h).2.1; omega
  refine clean_multi_self hr T hcT hT2 (fun t ht => (hE t ht).2.1) ?_ ?_
  · intro t ht r' hr' hrt hrc
    obtain ⟨h1, h2, hBr⟩ := hT1 t ht
    have hu : Function.update r' t (fun x => R t x + E t x)
        = Function.update r' t (fun x => r' t x + E t x) := by rw [hrt]
    rw [hu]
    refine clean_tot_cross (r := r') (j0 := t) h1 h2 (by omega) hν hr' (hE t ht).1
      (by rw [hrt]; exact (hE t ht).2.1) (by linarith) (hE t ht).2.2 ?_
    intro x hx
    rw [hrc]; exact hBr x hx
  · intro r' hr' hrc
    have hu : Function.update r' c (fun x => R c x + e x)
        = Function.update r' c (fun x => r' c x + e x) := by rw [hrc]
    rw [hu]
    refine clean_tot_self (κ0 := 1 / 10) (ℓ := ℓ) hν hr' hc he (by rw [hrc]; exact hre)
      (by linarith) hsupp ?_ ?_
    · intro x hx
      have hb := odd_bracket_near hco hch hc3 ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
        (by linarith [hx.2])
      have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2])
        (fun t => t)
      rw [hrc]
      show 1 / 10 ≤ AxayBath.Brk (ccG a c m col) (rC a c c (c * m) col) ((a:ℝ) / c) x
      rw [Brk_eq hν, hi]
      linarith [hx.2]
    · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
      linarith

/-- the `J₊` bracket of a pair, as a choice between the two classes (odd `c`, red-first) -/
theorem odd_plus_choiceB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b B X₁ X₂ : ℝ}
    {j : ℕ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
      (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    (hX1 : X₁ ≤ 1 / (128 * h)) (hX2 : (h:ℝ) * X₂ ≤ 1 / 48) (hj : j ∈ Finset.Ico 1 (h + 1))
    (hCQ : CoarseQc ((a:ℝ) / c) B X₁ X₂
      (rd a (fun x => 1 - muC a c j (c * m) col x) (fun x => 1 - qC a c j (c * m) col x))
      (rd a (fun x => 1 - muC a c (c - j) (c * m) col x)
        (fun x => 1 - qC a c (c - j) (c * m) col x))) :
    (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω) (fun y => 1 - rC a c (c - j) (c * m) col y)
        ((a:ℝ) / c) x)
    ∨ (∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
        (fun y => 1 - rC a c (c - (c - j)) (c * m) col y) ((a:ℝ) / c) x) := by
  obtain ⟨hca, ha2, n1, n3, hX1', hX2'⟩ := near_setup hch hc3 ha34 hζ0 hζ hb53 hX1 hX2
  have hν := col_ccG a c m col
  have hj' := hj; simp only [Finset.mem_Ico] at hj'
  have hcj : c - (c - j) = j := by omega
  have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
      = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
    congr 1; funext ω; ring
  rcases odd_plus_unifB hco hch hca ha2 m col hRF (by linarith) n1 hN n3 hj hCQ hX1' hX2' with
    ⟨-, hB⟩ | ⟨-, hB⟩
  · left
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    rw [Brk_eq hν.compl, hS]
    beta_reduce at hi
    rw [hi]
    linarith [hx.2]
  · right
    intro x hx
    have hb := hB x hx.1 (by linarith [hx.2])
    have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2])
      (fun t => 1 - t)
    rw [hcj, Brk_eq hν.compl, hS]
    beta_reduce at hi
    rw [hi]
    linarith [hx.2]

/-- **cleaning the self class and one class of every pair at once** (odd `c`, red-first).
    There is a set `T` with one class of each pair `(j, c − j)` such that lowering every class
    of `T` on `[0, 4/5]` and the self class on `[0, ℓ]`, `ℓ ≤ 1/10`, by any admissible bumps
    does not increase the true total cost. -/
theorem tot_clean_odd_allB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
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
      ∀ (E : ℕ → ℝ → ℝ) (e : ℝ → ℝ) (ℓ : ℝ),
        (∀ t ∈ T, Col (E t) ∧ Col (fun x => rC a c t (c * m) col x - E t x) ∧
          ∀ x, 4 / 5 < x → E t x = 0) →
        Col e → Col (fun x => rC a c c (c * m) col x - e x) → 0 ≤ ℓ → ℓ ≤ 1 / 10 →
        (∀ x, ℓ < x → e x = 0) →
        TotF ((a:ℝ) / c) c (ccG a c m col)
          (Function.update (updF T (fun i => rC a c i (c * m) col)
            (fun t x => rC a c t (c * m) col x - E t x)) c
            (fun x => rC a c c (c * m) col x - e x))
        ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col) := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hΛ1 := Lam_ge_one hc hca
  have hν := col_ccG a c m col
  set R := fun i => rC a c i (c * m) col with hR
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col (R i) := fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  obtain ⟨T, hT1, hT2, hT3⟩ := pick_set hch
    (fun t => ∀ x ∈ Icc (0:ℝ) (4 / 5),
      0 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω) (fun y => 1 - R (c - t) y)
        ((a:ℝ) / c) x)
    (fun j hj => odd_plus_choiceB hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2 hj
      (hCQ j hj))
  refine ⟨T, fun t ht => ⟨(hT1 t ht).1, (hT1 t ht).2.1⟩, hT2, hT3, ?_⟩
  intro E e ℓ hE he hre hℓ0 hℓ hsupp
  have hcT : c ∉ T := fun h => by have := (hT1 c h).2.1; omega
  refine clean_multi_self hr T hcT hT2 (fun t ht => (hE t ht).2.1) ?_ ?_
  · intro t ht r' hr' hrt hrc
    obtain ⟨h1, h2, hBr⟩ := hT1 t ht
    have hu : Function.update r' t (fun x => R t x - E t x)
        = Function.update r' t (fun x => r' t x - E t x) := by rw [hrt]
    rw [hu]
    refine clean_tot_crossB (r := r') (j0 := t) h1 h2 (by omega) hν hr' (hE t ht).1
      (by rw [hrt]; exact (hE t ht).2.1) (by linarith) (hE t ht).2.2 ?_
    intro x hx
    rw [hrc]; exact hBr x hx
  · intro r' hr' hrc
    have hu : Function.update r' c (fun x => R c x - e x)
        = Function.update r' c (fun x => r' c x - e x) := by rw [hrc]
    rw [hu]
    refine clean_tot_selfB (κ0 := 1 / 10) (ℓ := ℓ) hν hr' hc he (by rw [hrc]; exact hre)
      (by linarith) hsupp ?_ ?_
    · intro x hx
      have hb := odd_bracketB_near hco hch hc3 ha34 m col hζ0 hζ hN hRF hb48 hb53 hx.1
        (by linarith [hx.2])
      have hi := int_ccG_ccOdd hco hch (by omega) hm1 col (x := x) (by linarith [hx.2])
        (fun t => 1 - t)
      have hS : ∫ ω in (1:ℝ)..((a:ℝ) / c), (1 - (1 - ccG a c m col ω))
          = ∫ ω in (1:ℝ)..((a:ℝ) / c), ccG a c m col ω := by
        congr 1; funext ω; ring
      rw [hrc]
      show 1 / 10 ≤ AxayBath.Brk (fun ω => 1 - ccG a c m col ω)
        (fun y => 1 - rC a c c (c * m) col y) ((a:ℝ) / c) x
      rw [Brk_eq hν.compl, hS]
      beta_reduce at hi
      rw [hi]
      linarith [hx.2]
    · have := mass_le he hℓ0 (by linarith) hsupp (Λ := (a:ℝ) / c)
      linarith

end Odd

end AxayCO
