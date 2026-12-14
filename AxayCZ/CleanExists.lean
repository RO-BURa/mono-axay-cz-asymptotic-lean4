import AxayCZ.CleanBridge

/-!
Prepared with an AI Assistant.

# A cleaned colouring exists

For a near-optimal colouring (ledger bound `hN`), `odd_clean_from_near` gives a set `T` of
classes, one from every pair (j, c − j), such that every allowed recolouring costs no more.
Here the recolouring is written down: on the first `K s` blocks of the self class `c` and of
every class `s ∈ T`, every non-multiple of `a` gets one fixed colour `v` (red in the red-first
branch, blue in the blue-first branch). The cleaned colouring costs no more, has the same
colour at every multiple of `a`, and has colour `v` there.

For even `c` the same holds for the classes of `T` (the two self classes are left as they are,
since the even self step needs the two self classes to move by the same amount).
-/

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

namespace AxayCO

/-- the places that are recoloured: non-multiples of `a` in the first `K s` blocks of a class
`s ∈ S` -/
def cleanSet (a c : ℕ) (S : Finset ℕ) (K : ℕ → ℕ) (x : ℕ) : Prop :=
  ¬ a ∣ x ∧ ∃ s ∈ S, ∃ u, 1 ≤ u ∧ u ≤ a * K s ∧ x = c * (u - 1) + s

open Classical in
/-- recolour the places of `P` with the colour `v` -/
noncomputable def colV (col : ℕ → Bool) (P : ℕ → Prop) (v : Bool) : ℕ → Bool :=
  fun x => if P x then v else col x

lemma colV_of {col : ℕ → Bool} {P : ℕ → Prop} {v : Bool} {x : ℕ} (hx : P x) :
    colV col P v x = v := by
  classical
  unfold colV; rw [if_pos hx]

lemma colV_not {col : ℕ → Bool} {P : ℕ → Prop} {v : Bool} {x : ℕ} (hx : ¬ P x) :
    colV col P v x = col x := by
  classical
  unfold colV; rw [if_neg hx]

lemma colV_ne {col : ℕ → Bool} {P : ℕ → Prop} {v : Bool} {x : ℕ}
    (h : colV col P v x ≠ col x) : P x := by
  by_contra hx; exact h (colV_not hx)

lemma colV_red {col : ℕ → Bool} {P : ℕ → Prop} (x : ℕ) (h : col x = true) :
    colV col P true x = true := by
  by_cases hx : P x
  · exact colV_of hx
  · rw [colV_not hx]; exact h

lemma colV_blue {col : ℕ → Bool} {P : ℕ → Prop} (x : ℕ) (h : colV col P false x = true) :
    col x = true := by
  by_cases hx : P x
  · rw [colV_of hx] at h; exact absurd h (by simp)
  · rwa [colV_not hx] at h

lemma cs_res {a c : ℕ} {S : Finset ℕ} {K : ℕ → ℕ} {x : ℕ} (hx : cleanSet a c S K x) :
    ∃ s ∈ S, x % c = s % c := by
  obtain ⟨-, s, hs, u, -, -, rfl⟩ := hx
  exact ⟨s, hs, by rw [Nat.mul_add_mod]⟩

lemma cs_mul {a c : ℕ} {S : Finset ℕ} {K : ℕ → ℕ} (k : ℕ) : ¬ cleanSet a c S K (a * k) :=
  fun h => h.1 (Dvd.intro k rfl)

lemma cs_out {a c : ℕ} {S : Finset ℕ} {K : ℕ → ℕ} (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ c)
    {s : ℕ} (hs : s ∈ S) {u : ℕ} (hu : a * K s < u) : ¬ cleanSet a c S K (c * (u - 1) + s) := by
  rintro ⟨-, s', hs', u', hu1, huK, he⟩
  have hc : 0 < c := by have := hS s hs; omega
  have hres : s % c = s' % c := by
    have := congrArg (· % c) he
    simpa [Nat.mul_add_mod] using this
  have hss := res_inj (hS s hs).1 (hS s hs).2 (hS s' hs').1 (hS s' hs').2 hres
  subst hss
  have h2 : c * (u - 1) = c * (u' - 1) := by omega
  have h3 := Nat.eq_of_mul_eq_mul_left hc h2
  omega

lemma cs_mem {a c : ℕ} {S : Finset ℕ} {K : ℕ → ℕ} {s : ℕ} (hs : s ∈ S) {u : ℕ} (hu1 : 1 ≤ u)
    (huK : u ≤ a * K s) (hna : ¬ a ∣ c * (u - 1) + s) : cleanSet a c S K (c * (u - 1) + s) :=
  ⟨hna, s, hs, u, hu1, huK, rfl⟩

/-- **odd c: a cleaned colouring exists.** -/
theorem clean_exists_odd {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h + 1)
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
          ∧ (∀ s ∈ insert c T, ∀ u, 1 ≤ u → u ≤ a * K s → ¬ a ∣ c * (u - 1) + s →
              col' (c * (u - 1) + s) = v) := by
  have hS : ∀ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c) → ∀ s ∈ insert c T, 1 ≤ s ∧ s ≤ c := by
    intro T hT s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨by omega, le_rfl⟩
    · exact ⟨(hT s hs).1, (hT s hs).2.le⟩
  rcases odd_clean_from_near hco hch hc3 ha34 hm col hζ0 hζ hζh hN with
      ⟨T, hT1, hT2, hT3, H⟩ | ⟨T, hT1, hT2, hT3, H⟩
  · refine ⟨T, true, hT1, hT2, hT3, ?_⟩
    intro K hKc hKT
    set P := cleanSet a c (insert c T) K
    refine ⟨colV col P true, ?_, fun k => colV_not (cs_mul k), ?_⟩
    · apply H (colV col P true) K (fun x hx => colV_red x hx) (fun k => colV_not (cs_mul k))
        (fun x hx => cs_res (colV_ne hx))
        (fun s hs u hu => colV_not (cs_out (hS T hT1) hs hu)) hKc hKT
    · intro s hs u hu1 huK hna
      exact colV_of (cs_mem hs hu1 huK hna)
  · refine ⟨T, false, hT1, hT2, hT3, ?_⟩
    intro K hKc hKT
    set P := cleanSet a c (insert c T) K
    refine ⟨colV col P false, ?_, fun k => colV_not (cs_mul k), ?_⟩
    · apply H (colV col P false) K (fun x hx => colV_blue x hx) (fun k => colV_not (cs_mul k))
        (fun x hx => cs_res (colV_ne hx))
        (fun s hs u hu => colV_not (cs_out (hS T hT1) hs hu)) hKc hKT
    · intro s hs u hu1 huK hna
      exact colV_of (cs_mem hs hu1 huK hna)

/-- **even c: a colouring cleaned on the classes of `T` exists.** -/
theorem clean_exists_even {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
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
          ∧ (∀ s ∈ T, ∀ u, 1 ≤ u → u ≤ a * K s → ¬ a ∣ c * (u - 1) + s →
              col' (c * (u - 1) + s) = v) := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hS : ∀ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h) →
      ∀ s ∈ insert c (insert h T), 1 ≤ s ∧ s ≤ c := by
    intro T hT s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨by omega, le_rfl⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨hh, by omega⟩
    · exact ⟨(hT s hs).1, (hT s hs).2.1.le⟩
  -- the self classes do not move when `K c = K h = 0`
  have hkeep : ∀ (T : Finset ℕ) (K : ℕ → ℕ), (∀ t ∈ T, 1 ≤ t ∧ t < c ∧ t ≠ h) → K c = 0 →
      K h = 0 → ∀ (v : Bool) (i : ℕ), (i = c ∨ i = h) →
      ∀ M, rC a c i M (colV col (cleanSet a c (insert c (insert h T)) K) v)
        = rC a c i M col := by
    intro T K hT hKc hKh v i hi M
    apply rC_keep ha2 _ M
    intro x hx hres
    obtain ⟨-, s, hs, u, hu1, huK, rfl⟩ := colV_ne hx
    have hs' := hS T hT s hs
    have hi' : 1 ≤ i ∧ i ≤ c := by rcases hi with rfl | rfl <;> omega
    have hsi := res_inj hs'.1 hs'.2 hi'.1 hi'.2 (by rw [← hres, Nat.mul_add_mod])
    subst hsi
    rcases hi with rfl | rfl
    · rw [hKc] at huK; omega
    · rw [hKh] at huK; omega
  rcases even_clean_from_near hco hch hh ha34 hm col hζ0 hζ hζh hN with
      ⟨T, hT1, hT2, hT3, H⟩ | ⟨T, hT1, hT2, hT3, H⟩
  · refine ⟨T, true, hT1, hT2, hT3, ?_⟩
    intro K hKc hKh hKT
    set P := cleanSet a c (insert c (insert h T)) K
    refine ⟨colV col P true, ?_, fun k => colV_not (cs_mul k), ?_⟩
    · apply H (colV col P true) K (fun x hx => colV_red x hx) (fun k => colV_not (cs_mul k))
        (fun x hx => cs_res (colV_ne hx))
        (fun s hs u hu => colV_not (cs_out (hS T hT1) hs hu))
      · intro ξ
        rw [hkeep T K hT1 hKc hKh true c (Or.inl rfl), hkeep T K hT1 hKc hKh true h (Or.inr rfl)]; ring
      · rw [hKc]; norm_num
      · exact hKT
    · intro s hs u hu1 huK hna
      exact colV_of (cs_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)) hu1 huK hna)
  · refine ⟨T, false, hT1, hT2, hT3, ?_⟩
    intro K hKc hKh hKT
    set P := cleanSet a c (insert c (insert h T)) K
    refine ⟨colV col P false, ?_, fun k => colV_not (cs_mul k), ?_⟩
    · apply H (colV col P false) K (fun x hx => colV_blue x hx) (fun k => colV_not (cs_mul k))
        (fun x hx => cs_res (colV_ne hx))
        (fun s hs u hu => colV_not (cs_out (hS T hT1) hs hu))
      · intro ξ
        rw [hkeep T K hT1 hKc hKh false c (Or.inl rfl), hkeep T K hT1 hKc hKh false h (Or.inr rfl)]; ring
      · rw [hKc]; norm_num
      · exact hKT
    · intro s hs u hu1 huK hna
      exact colV_of (cs_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)) hu1 huK hna)

end AxayCO
