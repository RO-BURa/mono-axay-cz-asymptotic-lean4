/-
  AxayCZ.SOChain — the chain argument (normalized units).
  If `Kb σ + Kr (σ + δ) ≥ P` for every `σ` in `(1 - δ, S + 2 - δ]`, then the
  gains `∫ min(2 Kb, 1 - σ)` near `1` and `∫ min(4 Kr, 2(σ - 1 - S)₊ + 4 Kb)` on `[1, S + 2]`
  together are at least `∫_{1-δ}^1 min(4P/3, 1 - σ, 2(1 - δ))`.
-/
import Mathlib

open MeasureTheory Set

noncomputable section

namespace AxayCO

/-- the gain profile used by the chain argument. -/
def chainG (Kb Kr : ℝ → ℝ) (δ S σ : ℝ) : ℝ :=
  if σ ≤ 1 - δ then 0
  else if σ ≤ 1 then min (2 * Kb σ) (1 - σ)
  else if σ ≤ S + 2 then min (4 * Kr σ) (2 * max (σ - 1 - S) 0 + 4 * Kb σ)
  else 0

lemma ii_bdd {g : ℝ → ℝ} (hg : Measurable g) {a b C : ℝ} (hb : ∀ x ∈ uIoc a b, |g x| ≤ C) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall (fun x hx => by
      show ‖g x‖ ≤ C; rw [Real.norm_eq_abs]; exact hb x hx)))

section
variable {Kb Kr : ℝ → ℝ}

lemma chainG_nonneg (hKb : ∀ σ, 0 ≤ Kb σ) (hKr : ∀ σ, 0 ≤ Kr σ) (δ S σ : ℝ) :
    0 ≤ chainG Kb Kr δ S σ := by
  unfold chainG
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact le_min (by linarith [hKb σ]) (by linarith)
  · exact le_min (by linarith [hKr σ]) (by linarith [le_max_right (σ - 1 - S) 0, hKb σ])
  · exact le_rfl

lemma chainG_le (hKb1 : ∀ σ, Kb σ ≤ 1) (hKr1 : ∀ σ, Kr σ ≤ 1) (δ S σ : ℝ) :
    chainG Kb Kr δ S σ ≤ 4 := by
  unfold chainG
  split_ifs
  · norm_num
  · exact (min_le_left _ _).trans (by linarith [hKb1 σ])
  · exact (min_le_left _ _).trans (by linarith [hKr1 σ])
  · norm_num

lemma chainG_meas (hmb : Measurable Kb) (hmr : Measurable Kr) (δ S : ℝ) :
    Measurable (chainG Kb Kr δ S) := by
  have e : chainG Kb Kr δ S = fun σ => if σ ≤ 1 - δ then 0
      else if σ ≤ 1 then min (2 * Kb σ) (1 - σ)
      else if σ ≤ S + 2 then min (4 * Kr σ) (2 * max (σ - 1 - S) 0 + 4 * Kb σ) else 0 := rfl
  rw [e]
  refine Measurable.ite (measurableSet_Iic (a := 1 - δ)) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic (a := (1:ℝ))) ?_ ?_
  · exact (measurable_const.mul hmb).min (measurable_const.sub measurable_id)
  refine Measurable.ite (measurableSet_Iic (a := S + 2)) ?_ measurable_const
  exact (measurable_const.mul hmr).min
    ((measurable_const.mul (((measurable_id.sub measurable_const).sub measurable_const).max
      measurable_const)).add (measurable_const.mul hmb))

/-- **one chain**: along `σ₀, σ₀ + δ, σ₀ + 2δ, …` one of the gains is at least
  `min(4P/3, 1 - σ₀, 2(1 - δ))`. -/
theorem chain_point (hKb : ∀ σ, 0 ≤ Kb σ) (hKr : ∀ σ, 0 ≤ Kr σ)
    {δ S P σ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hdich : ∀ σ, 1 - δ < σ → σ ≤ S + 2 - δ → P ≤ Kb σ + Kr (σ + δ))
    (hσ0 : 1 - δ < σ₀) (hσ1 : σ₀ ≤ 1) {N : ℕ} (hN : S + 2 < σ₀ + N * δ) :
    min (min (4 * P / 3) (1 - σ₀)) (2 * (1 - δ))
      ≤ ∑ k ∈ Finset.range (N + 1), chainG Kb Kr δ S (σ₀ + k * δ) := by
  classical
  set m := min (min (4 * P / 3) (1 - σ₀)) (2 * (1 - δ)) with hm
  have hm1 : m ≤ 4 * P / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ 1 - σ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ 2 * (1 - δ) := min_le_right _ _
  set p : ℕ → ℝ := fun k => σ₀ + k * δ with hp
  suffices hex : ∃ k ≤ N, m ≤ chainG Kb Kr δ S (p k) by
    obtain ⟨k, hkN, hk⟩ := hex
    exact hk.trans (Finset.single_le_sum (f := fun k : ℕ => chainG Kb Kr δ S (σ₀ + k * δ))
      (fun i _ => chainG_nonneg hKb hKr δ S _) (Finset.mem_range.2 (Nat.lt_succ_of_le hkN)))
  have hG0 : chainG Kb Kr δ S σ₀ = min (2 * Kb σ₀) (1 - σ₀) := by
    unfold chainG; rw [if_neg (not_le.2 hσ0), if_pos hσ1]
  have hGk : ∀ σ, 1 < σ → σ ≤ S + 2 →
      chainG Kb Kr δ S σ = min (4 * Kr σ) (2 * max (σ - 1 - S) 0 + 4 * Kb σ) := by
    intro σ h1 h2; unfold chainG
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 h1), if_pos h2]
  have hp0 : p 0 = σ₀ := by simp [hp]
  have hpsucc : ∀ k : ℕ, p (k + 1) = p k + δ := by intro k; simp only [hp]; push_cast; ring
  have hpge : ∀ k : ℕ, 1 ≤ k → 1 < p k := by
    intro k hk
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    simp only [hp]; nlinarith
  have hexs : ∃ k : ℕ, S + 2 < p (k + 1) := ⟨N, by rw [hpsucc]; simp only [hp]; linarith⟩
  set M := Nat.find hexs with hMdef
  have hM : S + 2 < p (M + 1) := Nat.find_spec hexs
  have hMmin : ∀ k < M, ¬ S + 2 < p (k + 1) := fun k hk => Nat.find_min hexs hk
  have hMN : M ≤ N := Nat.find_min' hexs (by rw [hpsucc]; simp only [hp]; linarith)
  have hM1 : 1 ≤ M := by
    by_contra h
    have h0 : M = 0 := by omega
    rw [h0, hpsucc, hp0] at hM
    linarith
  have hpM : p M ≤ S + 2 := by
    obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    have := hMmin k (by omega)
    rw [hk]; exact not_lt.1 this
  have hple : ∀ k, k < M → p k ≤ S + 2 - δ := by
    intro k hk
    have := not_lt.1 (hMmin k hk)
    rw [hpsucc] at this; linarith
  -- the inductive claim
  have claim : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      (∃ j ≤ k, m ≤ chainG Kb Kr δ S (p j)) ∨ P / 3 ≤ Kr (p k) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      by_cases h : m ≤ chainG Kb Kr δ S (p 0)
      · exact Or.inl ⟨0, by omega, h⟩
      · right
        have hb : Kb σ₀ < 2 * P / 3 := by
          by_contra hc
          apply h; rw [hp0, hG0]
          exact le_min (hm1.trans (by linarith)) hm2
        have hd := hdich σ₀ hσ0 (by linarith)
        have e1 : p 1 = σ₀ + δ := by rw [show (1:ℕ) = 0 + 1 from rfl, hpsucc, hp0]
        rw [e1]; linarith
    | succ k hk ih =>
      intro hkM
      rcases ih (by omega) with ⟨j, hj, hjm⟩ | hr
      · exact Or.inl ⟨j, by omega, hjm⟩
      · have hk1 : 1 < p k := hpge k hk
        have hkS : p k ≤ S + 2 - δ := hple k (by omega)
        by_cases hb : 2 * P / 3 ≤ Kb (p k)
        · left; refine ⟨k, by omega, ?_⟩
          rw [hGk (p k) hk1 (by linarith)]
          exact le_min (hm1.trans (by linarith))
            (hm1.trans (by linarith [le_max_right (p k - 1 - S) 0]))
        · right
          have hd := hdich (p k) (by linarith) hkS
          rw [hpsucc]; linarith
  rcases claim M hM1 le_rfl with ⟨j, hj, hjm⟩ | hr
  · exact ⟨j, hj.trans hMN, hjm⟩
  · refine ⟨M, hMN, ?_⟩
    have hM1' : 1 < p M := hpge M hM1
    rw [hGk (p M) hM1' hpM]
    rw [hpsucc] at hM
    exact le_min (hm1.trans (by linarith))
      (hm3.trans (by linarith [le_max_left (p M - 1 - S) 0, hKb (p M)]))

end

section
variable {Kb Kr : ℝ → ℝ}

/-- **the chain bound, integrated**. -/
theorem chain_int (hKb : ∀ σ, 0 ≤ Kb σ) (hKr : ∀ σ, 0 ≤ Kr σ) (hKb1 : ∀ σ, Kb σ ≤ 1)
    (hKr1 : ∀ σ, Kr σ ≤ 1) (hmb : Measurable Kb) (hmr : Measurable Kr)
    {δ S P : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hdich : ∀ σ, 1 - δ < σ → σ ≤ S + 2 - δ → P ≤ Kb σ + Kr (σ + δ)) :
    ∫ σ in (1 - δ)..1, min (min (4 * P / 3) (1 - σ)) (2 * (1 - δ))
      ≤ (∫ σ in (1 - δ)..1, min (2 * Kb σ) (1 - σ))
        + ∫ σ in (1:ℝ)..(S + 2), min (4 * Kr σ) (2 * max (σ - 1 - S) 0 + 4 * Kb σ) := by
  set G := chainG Kb Kr δ S with hG
  have hGm : Measurable G := chainG_meas hmb hmr δ S
  have hG0 : ∀ σ, 0 ≤ G σ := chainG_nonneg hKb hKr δ S
  have hG4 : ∀ σ, G σ ≤ 4 := chainG_le hKb1 hKr1 δ S
  have hGii : ∀ a b, IntervalIntegrable G volume a b := fun a b =>
    ii_bdd hGm (C := 4) (fun x _ => by rw [abs_of_nonneg (hG0 x)]; exact hG4 x)
  set N : ℕ := ⌈(S + 3) / δ⌉₊ with hNdef
  have hNδ : S + 3 ≤ N * δ := by
    have := Nat.le_ceil ((S + 3) / δ); rwa [div_le_iff₀ hδ] at this
  set H : ℝ → ℝ := fun σ => ∑ k ∈ Finset.range (N + 1), G (σ + k * δ) with hH
  have hHm : Measurable H :=
    Finset.measurable_sum _ (fun k _ => hGm.comp (measurable_id.add_const _))
  have hH0 : ∀ σ, 0 ≤ H σ := fun σ => Finset.sum_nonneg (fun k _ => hG0 _)
  have hHle : ∀ σ, H σ ≤ 4 * ((N:ℝ) + 1) := fun σ => by
    calc H σ ≤ ∑ k ∈ Finset.range (N + 1), (4:ℝ) := Finset.sum_le_sum (fun k _ => hG4 _)
      _ = 4 * ((N:ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hLii : IntervalIntegrable (fun σ => min (min (4 * P / 3) (1 - σ)) (2 * (1 - δ)))
      volume (1 - δ) 1 :=
    (by fun_prop : Continuous fun σ : ℝ => min (min (4 * P / 3) (1 - σ)) (2 * (1 - δ))).intervalIntegrable _ _
  have hHii : IntervalIntegrable H volume (1 - δ) 1 :=
    ii_bdd hHm (C := 4 * ((N:ℝ) + 1)) (fun x _ => by rw [abs_of_nonneg (hH0 x)]; exact hHle x)
  have h1 : ∫ σ in (1 - δ)..1, min (min (4 * P / 3) (1 - σ)) (2 * (1 - δ))
      ≤ ∫ σ in (1 - δ)..1, H σ := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hLii hHii
    intro σ hσ
    exact chain_point hKb hKr hδ hδ1 hS hP hdich hσ.1 hσ.2.le (N := N) (by linarith [hσ.1])
  have hsh : ∀ k : ℕ, IntervalIntegrable (fun σ => G (σ + k * δ)) volume (1 - δ) 1 := fun k =>
    ii_bdd (hGm.comp (measurable_id.add_const ((k:ℝ) * δ))) (C := 4)
      (fun x _ => by show |G (x + k * δ)| ≤ 4; rw [abs_of_nonneg (hG0 _)]; exact hG4 _)
  have hsum : ∑ k ∈ Finset.range (N + 1),
      ∫ σ in (1 - δ + (k:ℝ) * δ)..(1 - δ + ((k + 1 : ℕ) : ℝ) * δ), G σ
      = ∫ σ in (1 - δ + ((0:ℕ):ℝ) * δ)..(1 - δ + ((N + 1 : ℕ) : ℝ) * δ), G σ :=
    intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => 1 - δ + (k:ℝ) * δ)
      (fun k _ => hGii _ _)
  have h2 : ∫ σ in (1 - δ)..1, H σ = ∫ σ in (1 - δ)..(1 - δ + ((N + 1 : ℕ) : ℝ) * δ), G σ := by
    rw [hH, intervalIntegral.integral_finsetSum (fun k _ => hsh k)]
    have e : ∀ k : ℕ, ∫ σ in (1 - δ)..1, G (σ + k * δ)
        = ∫ σ in (1 - δ + (k:ℝ) * δ)..(1 - δ + ((k + 1 : ℕ) : ℝ) * δ), G σ := by
      intro k
      rw [intervalIntegral.integral_comp_add_right G ((k:ℝ) * δ)]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl (fun k _ => e k), hsum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  set T : ℝ := 1 - δ + ((N + 1 : ℕ) : ℝ) * δ with hT
  have hT2 : S + 2 ≤ T := by rw [hT]; push_cast; linarith
  have hA : ∫ σ in (1 - δ)..1, G σ ≤ ∫ σ in (1 - δ)..1, min (2 * Kb σ) (1 - σ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hGii _ _)
    · refine ii_bdd ((measurable_const.mul hmb).min (measurable_const.sub measurable_id)) (C := 2) ?_
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      show |min (2 * Kb x) (1 - x)| ≤ 2
      rw [abs_le]
      constructor
      · have := le_min (show (0:ℝ) ≤ 2 * Kb x by linarith [hKb x]) (show (0:ℝ) ≤ 1 - x by linarith [hx.2])
        linarith
      · exact (min_le_left _ _).trans (by linarith [hKb1 x])
    · intro σ hσ
      apply le_of_eq
      show chainG Kb Kr δ S σ = _
      unfold chainG; rw [if_neg (not_le.2 hσ.1), if_pos hσ.2.le]
  have hB : ∫ σ in (1:ℝ)..(S + 2), G σ
      ≤ ∫ σ in (1:ℝ)..(S + 2), min (4 * Kr σ) (2 * max (σ - 1 - S) 0 + 4 * Kb σ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hGii _ _)
    · refine ii_bdd ((measurable_const.mul hmr).min
        ((measurable_const.mul (((measurable_id.sub measurable_const).sub measurable_const).max
          measurable_const)).add (measurable_const.mul hmb))) (C := 4) ?_
      intro x _
      show |min (4 * Kr x) (2 * max (x - 1 - S) 0 + 4 * Kb x)| ≤ 4
      rw [abs_le]
      constructor
      · have := le_min (show (0:ℝ) ≤ 4 * Kr x by linarith [hKr x])
          (show (0:ℝ) ≤ 2 * max (x - 1 - S) 0 + 4 * Kb x by
            linarith [le_max_right (x - 1 - S) 0, hKb x])
        linarith
      · exact (min_le_left _ _).trans (by linarith [hKr1 x])
    · intro σ hσ
      apply le_of_eq
      show chainG Kb Kr δ S σ = _
      unfold chainG
      rw [if_neg (not_le.2 (by linarith [hσ.1])), if_neg (not_le.2 hσ.1), if_pos hσ.2.le]
  have hC : ∫ σ in (S + 2)..T, G σ ≤ 0 := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (a := S + 2) (b := T) (f := G)
      (g := fun _ => (0:ℝ)) hT2 (hGii _ _) intervalIntegrable_const (fun σ hσ => by
        apply le_of_eq
        show chainG Kb Kr δ S σ = 0
        unfold chainG
        rw [if_neg (not_le.2 (by linarith [hσ.1])), if_neg (not_le.2 (by linarith [hσ.1])),
          if_neg (not_le.2 hσ.1)])
    simpa using this
  have hsplit : ∫ σ in (1 - δ)..T, G σ
      = (∫ σ in (1 - δ)..1, G σ) + (∫ σ in (1:ℝ)..(S + 2), G σ) + ∫ σ in (S + 2)..T, G σ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hGii _ _) (hGii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hGii _ _) (hGii _ _)]
  rw [h2] at h1
  linarith

end

end AxayCO
