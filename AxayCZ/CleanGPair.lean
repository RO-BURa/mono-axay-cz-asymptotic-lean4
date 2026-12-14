/-
  AxayCZ.CleanGPair — the z-colour weight of the (S1) step from the class pairs.
  Prepared with an AI Assistant.

  `RRx r s − BBx r s = Q r + Q s − ω` (`PairSplit.RRx_sub_BBx`, with `Asym.RR_sub_BB` for the self class), so

      GallF c r ω = (2 Q r_c(ω) − ω) + Σ_{j=1}^{c−1} (Q r_j(ω) + Q r_{c−j}(ω) − ω).

  A pair (j, c − j) whose J₊ member is red on [0, ω] up to a blue mass b contributes at least −b,
  and the self class at least −ω.  Hence (`GallF_ge_pairs`) `G ≥ −ω − Σ_j β_j` whenever
  `Q r_j(ω) + Q r_{c−j}(ω) ≥ ω − β_j`; e.g. `G ≥ −(1 + (c − 1) b) ω` when every pair loses at most
  `b ω`.  This replaces the crude `G ≥ −c ω` of `CleanS1W`: `disc_s1G` is `disc_s1W` with the weight
  `c/Λ` replaced by `γ/Λ` for any `γ ≥ 0` with `G ≥ −γ ω` on `[0, 1]` (the old colouring).  With
  `γ ≈ 1` the (S1) step reaches class positions up to about `2Λ·Q s(Λ − x)`, far beyond `2Λ/c`.
-/
import AxayCZ.CleanJPFront

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- **the pair lower bound for `G`** -/
lemma GallF_ge_pairs {r : ℕ → ℝ → ℝ} (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c)
    {ω : ℝ} (hω : 0 ≤ ω) (β : ℕ → ℝ)
    (hβ : ∀ j ∈ Finset.Ico 1 c, ω - β j ≤ Q (r j) ω + Q (r (c - j)) ω) :
    -ω - ∑ j ∈ Finset.Ico 1 c, β j ≤ GallF c r ω := by
  have hG : GallF c r ω = (RR (r c) ω - BB (r c) ω)
      + ∑ j ∈ Finset.Ico 1 c, (RRx (r j) (r (c - j)) ω - BBx (r j) (r (c - j)) ω) := by
    unfold GallF; rw [Finset.sum_sub_distrib]; ring
  rw [hG, RR_sub_BB (hr c hc le_rfl) ω]
  have hQ : 0 ≤ Q (r c) ω :=
    intervalIntegral.integral_nonneg hω (fun ξ _ => (hr c hc le_rfl).nonneg ξ)
  have hs : -∑ j ∈ Finset.Ico 1 c, β j
      ≤ ∑ j ∈ Finset.Ico 1 c, (RRx (r j) (r (c - j)) ω - BBx (r j) (r (c - j)) ω) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    rw [RRx_sub_BBx (hr j hj'.1 (by omega)) (hr (c - j) (by omega) (by omega)) ω]
    have := hβ j hj
    linarith
  linarith

/-- every pair loses at most `b ω`: `G ≥ −(1 + (c − 1) b) ω` -/
lemma GallF_ge_unif {r : ℕ → ℝ → ℝ} (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c)
    {ω b : ℝ} (hω : 0 ≤ ω)
    (hβ : ∀ j ∈ Finset.Ico 1 c, ω - b * ω ≤ Q (r j) ω + Q (r (c - j)) ω) :
    -((1 + ((c:ℝ) - 1) * b) * ω) ≤ GallF c r ω := by
  have := GallF_ge_pairs hr hc hω (fun _ => b * ω) hβ
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
  have e : ((c - 1 : ℕ) : ℝ) = (c:ℝ) - 1 := by rw [Nat.cast_sub hc]; simp
  rw [e] at this
  nlinarith

/-- **the (S1) step with the weight `γ/Λ`** (`G ≥ −γ ω` on `[0, 1]`, old colouring) -/
theorem disc_s1G (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hG : ∀ ω ∈ Icc (0:ℝ) 1, -(γ * ω) ≤ GallF c (fun i => rC a c i (c * m) col) ω)
    (hBrW : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      rC a c j0 (c * m) col' x ≠ rC a c j0 (c * m) col x →
      2 * AxayBath.Brk (ccG a c m col') (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x
        + γ / ((a:ℝ) / c) * x ≤ 0) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hca' : (c:ℝ) ≤ a := by exact_mod_cast hca
  set Λ := (a:ℝ) / c with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef, le_div_iff₀ hc0]; linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  set ℓ := (K:ℝ) * a / (c * m : ℕ) with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hℓΛ : ℓ ≤ Λ := by
    rw [hℓ, hΛdef]; push_cast
    rw [div_le_div_iff₀ (by positivity) hc0]
    have : (K:ℝ) ≤ m := by exact_mod_cast hKm
    have ha0 : (0:ℝ) ≤ a := by positivity
    have := mul_nonneg (mul_nonneg ha0 hc0.le) (sub_nonneg.2 this)
    nlinarith
  rw [tot_eq_TotF hco hc hca ha2 col', tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hj1 hjc.le hcls (c * m)
    (F := fun x => rC a c j0 (c * m) col x
      - (rC a c j0 (c * m) col x - rC a c j0 (c * m) col' x))
    (fun x => by ring) i h1 h2)]
  set d := fun ξ => rC a c j0 (c * m) col ξ - rC a c j0 (c * m) col' ξ with hddef
  have hr : ∀ i, 1 ≤ i → i ≤ c → Col ((fun i => rC a c i (c * m) col) i) :=
    fun i h1 h2 => col_rC hco h1 h2 hca ha2 (c * m) col
  have hd : Col d := col_bump hco hca ha2 hj1 hjc.le hblue (c * m)
  have hrd : Col (fun x => rC a c j0 (c * m) col x
      - (rC a c j0 (c * m) col x - rC a c j0 (c * m) col' x)) := by
    have := col_rC hco hj1 hjc.le hca ha2 (c * m) col'
    convert this using 1; funext x; ring
  have hsupp : ∀ x, ℓ < x → d x = 0 := bump_supp (c := c) ha2 hcm (K := K) (i := j0)
    (col := col') (col' := col) (fun u hu => (hK u hu).symm)
  have hpt : ∀ ω ∈ Icc (0:ℝ) Λ, ccG a c m col ω - ccG a c m col' ω ≤ Λ * d (Λ * ω) := by
    intro ω hω
    rcases le_or_gt ω 1 with h1 | h1
    · exact ccG_drop hco hc hca ha2 hm1 hj1 hjc.le hblue hcls h1
    · rw [ccG_far hca hc hm1 hjc hKm hcls hK h1, sub_self]
      exact mul_nonneg hΛ0 (hd.nonneg _)
  -- the z-colour part, weighted by `c·ω`
  have hz : TotF Λ c (ccG a c m col') (fun i => rC a c i (c * m) col)
      ≤ TotF Λ c (ccG a c m col) (fun i => rC a c i (c * m) col)
        + γ / Λ * ∫ x in (0:ℝ)..Λ, d x * x := by
    rw [← int_weight hd hΛ1 hℓΛ hsupp γ]
    have iw : IntervalIntegrable (fun ω => γ * ω * (Λ * d (Λ * ω))) volume 0 Λ := by
      have h1 : IntervalIntegrable (fun ω => Λ * d (Λ * ω)) volume 0 Λ :=
        ii_of_bound (f := fun ω => Λ * d (Λ * ω))
          ((hd.meas.comp (measurable_const_mul Λ)).const_mul Λ)
          (C := Λ) (fun ω => by
            show |Λ * d (Λ * ω)| ≤ Λ
            rw [abs_mul, abs_of_nonneg hΛ0]
            have := hd.abs_le (Λ * ω)
            nlinarith) 0 Λ
      exact h1.continuousOn_mul (g := fun ω => γ * ω)
        ((continuous_const.mul continuous_id).continuousOn)
    unfold TotF
    rw [← intervalIntegral.integral_add (ii_totI (col_ccG a c m col) hr hc hΛ0) iw]
    apply intervalIntegral.integral_mono_on hΛ0 (ii_totI (col_ccG a c m col') hr hc hΛ0)
      ((ii_totI (col_ccG a c m col) hr hc hΛ0).add iw)
    intro ω hω
    rw [totI_nu c (ccG a c m col) (ccG a c m col') (fun i => rC a c i (c * m) col) ω]
    have hmono := ccG_mono (a := a) (c := c) hblue m ω
    have hp := hpt ω hω
    have hw0 : 0 ≤ γ * ω := mul_nonneg hγ hω.1
    rcases le_or_gt ω 1 with h1 | h1
    · have hGω := hG ω ⟨hω.1, h1⟩
      have : (ccG a c m col' ω - ccG a c m col ω) * GallF c (fun i => rC a c i (c * m) col) ω
          ≤ (ccG a c m col ω - ccG a c m col' ω) * (γ * ω) := by nlinarith
      have : (ccG a c m col ω - ccG a c m col' ω) * (γ * ω) ≤ (Λ * d (Λ * ω)) * (γ * ω) :=
        mul_le_mul_of_nonneg_right hp hw0
      nlinarith
    · rw [ccG_far hca hc hm1 hjc hKm hcls hK h1, sub_self, zero_mul, add_zero]
      have := mul_nonneg (mul_nonneg hΛ0 (hd.nonneg (Λ * ω))) hw0
      nlinarith
  refine s1_tot_le3 (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col')
    hr hd hrd hΛ0 hz (fun x hx hdx => ?_)
  have hxℓ : x ≤ ℓ := by
    by_contra h
    rw [hsupp x (lt_of_not_ge h)] at hdx
    exact lt_irrefl _ hdx
  refine hBrW x ⟨hx.1, hxℓ⟩ (fun h => ?_)
  simp only [hddef, h, sub_self] at hdx
  exact lt_irrefl _ hdx

end AxayCO
