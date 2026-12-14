/-
  AxayCZ.CleanS1B — the (S1) step with only a bracket condition.
  Prepared with an AI Assistant.

  `CleanS1.disc_s1` needed `(ccG col' − ccG col)·G ≤ 0`.  Here that condition is removed:
  * a red-only-to-blue change of one class lowers each multiple colour by at most `a` times the
    density drop (`muC_drop`), so the z-colour drops by at most `Λ·d(Λω)` on `[0, 1]`
    (`ccG_drop`), and not at all beyond `1` when the change stays in the first `m` blocks
    (`ccG_far`); hence `∫(ν − ν') ≤ ∫ d` (`mass_drop`);
  * `G ≥ −c` on `[0, 1]` (`GallF_ge`).
  So the z-colour loss is at most `c ∫ d`, and the class drop gains `2 β ∫ d` when the bracket is
  `≤ −β`.  `disc_s1B` : with `Brk ≤ −c/2` on the changed front the cost does not increase.
-/
import AxayCZ.CleanS1

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

/-- the bracket is continuous in its point -/
lemma brk_cont {κ s : ℝ → ℝ} (hκ : Col κ) (hs : Col s) (Λ : ℝ) :
    Continuous (fun x => AxayBath.Brk κ s Λ x) := by
  unfold AxayBath.Brk Q
  have h1 : Continuous (fun L => ∫ ξ in (0:ℝ)..L, s ξ) :=
    intervalIntegral.continuous_primitive (fun u v => ii_col hs u v) 0
  have h2 : Continuous (fun x => ∫ ω in x..Λ, κ ω) := by
    have := (intervalIntegral.continuous_primitive (fun u v => ii_col hκ u v) Λ).neg
    convert this using 1
    funext x
    simp only [Pi.neg_apply]
    rw [intervalIntegral.integral_symm]
  exact ((continuous_const.sub continuous_id).sub
    (h1.comp (continuous_const.sub continuous_id))).sub h2

/-- a function vanishing beyond `ℓ` has the same integral on `[0, L]` for `L ≥ ℓ` -/
lemma int_supp {d : ℝ → ℝ} (hd : Col d) {ℓ L : ℝ} (hsupp : ∀ x, ℓ < x → d x = 0)
    (hL : ℓ ≤ L) : ∫ x in (0:ℝ)..L, d x = ∫ x in (0:ℝ)..ℓ, d x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hd 0 ℓ) (ii_col hd ℓ L)]
  have : ∫ x in ℓ..L, d x = ∫ x in ℓ..L, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    exact Filter.Eventually.of_forall (fun x hx => by
      rw [Set.uIoc_of_le hL] at hx; exact hsupp x hx.1)
  rw [this]; simp

variable {ν ν' : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **the (S1) step in the continuum model, bracket form** -/
theorem s1_tot_le2 {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c) (hjj : j0 ≠ c - j0)
    (hν : Col ν) (hν' : Col ν') (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) {d : ℝ → ℝ} (hd : Col d)
    (hrd : Col (fun x => r j0 x - d x)) {Λ ℓ β C : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x, ℓ < x → d x = 0)
    (hBr : ∀ x ∈ Icc 0 ℓ, AxayBath.Brk ν' (r (c - j0)) Λ x ≤ -β)
    (hle : ∀ ω ∈ Icc 0 Λ, ν' ω ≤ ν ω)
    (hGC : ∀ ω ∈ Icc 0 Λ, ν' ω < ν ω → -C ≤ GallF c r ω)
    (hC0 : 0 ≤ C) (hC : C ≤ 2 * β)
    (hmass : ∫ ω in (0:ℝ)..Λ, (ν ω - ν' ω) ≤ ∫ x in (0:ℝ)..Λ, d x) :
    TotF Λ c ν' (Function.update r j0 (fun x => r j0 x - d x)) ≤ TotF Λ c ν r := by
  have hc : 1 ≤ c := by omega
  rw [s1_tot_exact hj1 hjc hjj hν' hr hd hrd hΛ]
  have iνν : IntervalIntegrable (fun ω => ν ω - ν' ω) volume 0 Λ :=
    (ii_col hν 0 Λ).sub (ii_col hν' 0 Λ)
  -- the z-colour part
  have hz : TotF Λ c ν' r ≤ TotF Λ c ν r + C * ∫ ω in (0:ℝ)..Λ, (ν ω - ν' ω) := by
    unfold TotF
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ii_totI hν hr hc hΛ) (iνν.const_mul C)]
    apply intervalIntegral.integral_mono_on hΛ (ii_totI hν' hr hc hΛ)
      ((ii_totI hν hr hc hΛ).add (iνν.const_mul C))
    intro ω hω
    rw [totI_nu c ν ν' r ω]
    rcases lt_or_eq_of_le (hle ω hω) with h | h
    · have := hGC ω hω h
      nlinarith
    · rw [h]; simp
  -- the class part
  have idB : IntervalIntegrable (fun x => d x * AxayBath.Brk ν' (r (c - j0)) Λ x) volume 0 Λ :=
    (ii_col hd 0 Λ).mul_continuousOn
      (brk_cont hν' (hr (c - j0) (by omega) (by omega)) Λ).continuousOn
  have hcl : ∫ x in (0:ℝ)..Λ, d x * AxayBath.Brk ν' (r (c - j0)) Λ x
      ≤ ∫ x in (0:ℝ)..Λ, (-β) * d x := by
    apply intervalIntegral.integral_mono_on hΛ idB ((ii_col hd 0 Λ).const_mul (-β))
    intro x hx
    rcases le_or_gt x ℓ with h | h
    · have := hBr x ⟨hx.1, h⟩
      have := hd.nonneg x
      nlinarith
    · rw [hsupp x h]; simp
  rw [intervalIntegral.integral_const_mul] at hcl
  have hd0 : 0 ≤ ∫ x in (0:ℝ)..Λ, d x :=
    intervalIntegral.integral_nonneg hΛ (fun x _ => hd.nonneg x)
  have h3 : C * ∫ ω in (0:ℝ)..Λ, (ν ω - ν' ω) ≤ C * ∫ x in (0:ℝ)..Λ, d x :=
    mul_le_mul_of_nonneg_left hmass hC0
  nlinarith

/-! ## The discrete pieces -/

/-- red-only-to-blue: the multiple colour drops by at most `a` times the density drop -/
lemma muC_drop (hco : Nat.Coprime a c) (ha2 : 2 ≤ a) {i : ℕ} (hi1 : 1 ≤ i) (hic : i ≤ c)
    (hca : c ≤ a) {col col' : ℕ → Bool} (hblue : ∀ x, col' x = true → col x = true)
    (M : ℕ) (ξ : ℝ) :
    muC a c i M col ξ - muC a c i M col' ξ
      ≤ (a:ℝ) * (rC a c i M col ξ - rC a c i M col' ξ) := by
  set k := blk a M ξ - 1 with hk
  obtain ⟨j₀, hj₀, hx⟩ := mult_in_block hco hi1 hic hca k
  have ht : ∀ cl : ℕ → Bool, fr (colC c i cl) (a * k + j₀ + 1) = muC a c i M cl ξ := by
    intro cl
    unfold muC fr
    show (if cl (c * (a * k + j₀ + 1 - 1) + i) = true then (1:ℝ) else 0) = _
    rw [show a * k + j₀ + 1 - 1 = a * k + j₀ by omega, ← hx]
  rw [rC_eq_rb ha2, rC_eq_rb ha2, mul_sub, rb_eq, rb_eq, ← Finset.sum_sub_distrib, ← ht col,
    ← ht col']
  exact Finset.single_le_sum
    (f := fun j => fr (colC c i col) (a * k + j + 1) - fr (colC c i col') (a * k + j + 1))
    (fun j _ => sub_nonneg.2 (fr_mono (col := colC c i col') (col' := colC c i col)
      (fun x hx => hblue _ hx) _)) (Finset.mem_range.2 hj₀)

/-- red-only-to-blue lowers the z-colour -/
lemma ccG_mono {col col' : ℕ → Bool} (hblue : ∀ x, col' x = true → col x = true) (m : ℕ)
    (ω : ℝ) : ccG a c m col' ω ≤ ccG a c m col ω := by
  unfold ccG
  split_ifs
  · unfold nuG
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum (fun j _ => fr_mono hblue _)
  · unfold rhoS
    exact fr_mono hblue _

/-- **the z-colour drop on the coupled range** -/
lemma ccG_drop (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) {m : ℕ}
    (hm : 1 ≤ m) {col col' : ℕ → Bool} {j0 : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 ≤ c)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c) {ω : ℝ} (hω1 : ω ≤ 1) :
    ccG a c m col ω - ccG a c m col' ω
      ≤ (a:ℝ) / c * (rC a c j0 (c * m) col ((a:ℝ) / c * ω)
          - rC a c j0 (c * m) col' ((a:ℝ) / c * ω)) := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  rw [ccG_split hco hc (by omega) hm col hω1, ccG_split hco hc (by omega) hm col' hω1,
    ← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hc0]
  set ξ := (a:ℝ) / c * ω
  have hsum : ∑ i ∈ Finset.Icc 1 c, (muC a c i (c * m) col ξ - muC a c i (c * m) col' ξ)
      ≤ ∑ i ∈ Finset.Icc 1 c,
          (a:ℝ) * (rC a c i (c * m) col ξ - rC a c i (c * m) col' ξ) := by
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_Icc] at hi
    exact muC_drop hco ha2 hi.1 hi.2 hca hblue (c * m) ξ
  have hone : ∑ i ∈ Finset.Icc 1 c,
      (a:ℝ) * (rC a c i (c * m) col ξ - rC a c i (c * m) col' ξ)
      = (a:ℝ) * (rC a c j0 (c * m) col ξ - rC a c j0 (c * m) col' ξ) := by
    apply Finset.sum_eq_single_of_mem j0 (by simp only [Finset.mem_Icc]; omega)
    intro i hi hne
    simp only [Finset.mem_Icc] at hi
    rw [rC_keep (c := c) ha2 (i := i) (col := col) (col' := col') (fun x hx hres => hne
      (res_inj hi.1 hi.2 hj1 hjc (by rw [← hres, hcls x hx]))) (c * m)]
    ring
  rw [hone] at hsum
  have : (a:ℝ) / c * (rC a c j0 (c * m) col ξ - rC a c j0 (c * m) col' ξ) * c
      = (a:ℝ) * (rC a c j0 (c * m) col ξ - rC a c j0 (c * m) col' ξ) := by
    field_simp
  rw [this]; exact hsum

/-- beyond the coupled range the z-colour is unchanged when the change stays in the first
    `m` blocks of the class -/
lemma ccG_far (hca : c ≤ a) (hc : 1 ≤ c) {m : ℕ} (hm : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ}
    (hjc : j0 < c) (hKm : K ≤ m)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    {ω : ℝ} (hω : 1 < ω) : ccG a c m col' ω = ccG a c m col ω := by
  unfold ccG
  rw [if_neg (by linarith), if_neg (by linarith)]
  unfold rhoS
  set t := ⌈((c * m : ℕ) : ℝ) * ω⌉₊ with ht
  have htm : c * m + 1 ≤ t := by
    rw [ht, Nat.add_one_le_iff, Nat.lt_ceil]
    have h0 : (0:ℝ) < ((c * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    nlinarith
  have heq : col' (a * t) = col (a * t) := by
    by_contra hne
    have hres := hcls (a * t) hne
    have hX : a * (c * m + 1) ≤ a * t := Nat.mul_le_mul_left a htm
    have hX2 : a * (c * m + 1) = c * (a * m) + a := by ring
    have hj0X : j0 ≤ a * t := by omega
    have hdvd : c ∣ a * t - j0 := by
      apply Nat.dvd_of_mod_eq_zero
      exact Nat.sub_mod_eq_zero_of_mod_eq hres
    obtain ⟨q, hq⟩ := hdvd
    have hcq : c * (a * m) < c * q := by omega
    have hqm : a * m < q := Nat.lt_of_mul_lt_mul_left hcq
    have hKq : a * K ≤ a * m := Nat.mul_le_mul_left a hKm
    have := hK (q + 1) (by omega)
    rw [show q + 1 - 1 = q by omega, show c * q + j0 = a * t by omega] at this
    exact hne this
  unfold fr; rw [heq]

/-- `G ≥ −c ω` -/
lemma GallF_ge (hr : ∀ i, 1 ≤ i → i ≤ c → Col (r i)) (hc : 1 ≤ c) {ω : ℝ} (hω : 0 ≤ ω) :
    -((c:ℝ) * ω) ≤ GallF c r ω := by
  unfold GallF
  have h1 := RR_nonneg (hr c hc le_rfl) hω
  have h2 := BB_le (hr c hc le_rfl) hω
  have h3 : 0 ≤ ∑ j ∈ Finset.Ico 1 c, RRx (r j) (r (c - j)) ω := by
    apply Finset.sum_nonneg
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact RRx_nonneg (hr j hj.1 (by omega)) (hr (c - j) (by omega) (by omega)) hω
  have h4 : ∑ j ∈ Finset.Ico 1 c, BBx (r j) (r (c - j)) ω ≤ ∑ j ∈ Finset.Ico 1 c, ω := by
    apply Finset.sum_le_sum
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact RRx_le (hr j hj.1 (by omega)).compl (hr (c - j) (by omega) (by omega)).compl hω
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h4
  have : ((c - 1 : ℕ) : ℝ) = (c:ℝ) - 1 := by rw [Nat.cast_sub hc]; simp
  rw [this] at h4
  nlinarith

/-- **the (S1) step for colourings, bracket form**: a red-to-blue change inside the cross
    class `j₀` and its first `K ≤ m` blocks, multiples of `a` included, does not raise the
    model cost when the bracket of the new z-colour against the partner class is `≤ −c/2` on
    the changed front. -/
theorem disc_s1B (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    (hBr : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      AxayBath.Brk (ccG a c m col') (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x
        ≤ -((c:ℝ) / 2)) :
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
  -- the z-colour drop, pointwise
  have hpt : ∀ ω ∈ Icc (0:ℝ) Λ, ccG a c m col ω - ccG a c m col' ω ≤ Λ * d (Λ * ω) := by
    intro ω hω
    rcases le_or_gt ω 1 with h1 | h1
    · exact ccG_drop hco hc hca ha2 hm1 hj1 hjc.le hblue hcls h1
    · rw [ccG_far hca hc hm1 hjc hKm hcls hK h1, sub_self]
      exact mul_nonneg hΛ0 (hd.nonneg _)
  have hmass : ∫ ω in (0:ℝ)..Λ, (ccG a c m col ω - ccG a c m col' ω) ≤ ∫ x in (0:ℝ)..Λ, d x := by
    have i1 : IntervalIntegrable (fun ω => ccG a c m col ω - ccG a c m col' ω) volume 0 Λ :=
      (ii_col (col_ccG a c m col) 0 Λ).sub (ii_col (col_ccG a c m col') 0 Λ)
    have i2 : IntervalIntegrable (fun ω => Λ * d (Λ * ω)) volume 0 Λ :=
      ii_of_bound (f := fun ω => Λ * d (Λ * ω))
        ((hd.meas.comp (measurable_const_mul Λ)).const_mul Λ)
        (C := Λ) (fun ω => by
          show |Λ * d (Λ * ω)| ≤ Λ
          rw [abs_mul, abs_of_nonneg hΛ0]
          have := hd.abs_le (Λ * ω)
          nlinarith) 0 Λ
    have := intervalIntegral.integral_mono_on hΛ0 i1 i2 hpt
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => d x) (by linarith : Λ ≠ 0),
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by linarith : Λ ≠ 0), one_mul,
      int_supp hd hsupp (by nlinarith : ℓ ≤ Λ * Λ), int_supp hd hsupp hℓΛ]
  refine s1_tot_le2 (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col)
    (col_ccG a c m col') hr hd hrd hΛ0 hsupp hBr (fun ω _ => ccG_mono hblue m ω)
    (C := c) (fun ω hω hlt => ?_) hc0.le (by linarith) hmass
  have hω1 : ω ≤ 1 := by
    by_contra h
    rw [ccG_far hca hc hm1 hjc hKm hcls hK (lt_of_not_ge h)] at hlt
    exact lt_irrefl _ hlt
  have := GallF_ge (r := fun i => rC a c i (c * m) col) hr hc hω.1
  nlinarith [hω.1]

/-- **the (S1) step for colourings, general form**: as `disc_s1B`, with the bracket `≤ −β`
    and a lower bound `G ≥ −C` on the coupled range `[0, 1]`, `0 ≤ C ≤ 2β`. -/
theorem disc_s1C (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {j0 K : ℕ} (hj1 : 1 ≤ j0) (hjc : j0 < c)
    (hjj : j0 ≠ c - j0) (hKm : K ≤ m)
    (hblue : ∀ x, col' x = true → col x = true)
    (hcls : ∀ x, col' x ≠ col x → x % c = j0 % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + j0) = col (c * (u - 1) + j0))
    {β C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 2 * β)
    (hBr : ∀ x ∈ Icc (0:ℝ) ((K:ℝ) * a / (c * m : ℕ)),
      AxayBath.Brk (ccG a c m col') (rC a c (c - j0) (c * m) col) ((a:ℝ) / c) x ≤ -β)
    (hGz : ∀ ω ∈ Icc (0:ℝ) 1, -C ≤ GallF c (fun i => rC a c i (c * m) col) ω) :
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
  -- the z-colour drop, pointwise
  have hpt : ∀ ω ∈ Icc (0:ℝ) Λ, ccG a c m col ω - ccG a c m col' ω ≤ Λ * d (Λ * ω) := by
    intro ω hω
    rcases le_or_gt ω 1 with h1 | h1
    · exact ccG_drop hco hc hca ha2 hm1 hj1 hjc.le hblue hcls h1
    · rw [ccG_far hca hc hm1 hjc hKm hcls hK h1, sub_self]
      exact mul_nonneg hΛ0 (hd.nonneg _)
  have hmass : ∫ ω in (0:ℝ)..Λ, (ccG a c m col ω - ccG a c m col' ω) ≤ ∫ x in (0:ℝ)..Λ, d x := by
    have i1 : IntervalIntegrable (fun ω => ccG a c m col ω - ccG a c m col' ω) volume 0 Λ :=
      (ii_col (col_ccG a c m col) 0 Λ).sub (ii_col (col_ccG a c m col') 0 Λ)
    have i2 : IntervalIntegrable (fun ω => Λ * d (Λ * ω)) volume 0 Λ :=
      ii_of_bound (f := fun ω => Λ * d (Λ * ω))
        ((hd.meas.comp (measurable_const_mul Λ)).const_mul Λ)
        (C := Λ) (fun ω => by
          show |Λ * d (Λ * ω)| ≤ Λ
          rw [abs_mul, abs_of_nonneg hΛ0]
          have := hd.abs_le (Λ * ω)
          nlinarith) 0 Λ
    have := intervalIntegral.integral_mono_on hΛ0 i1 i2 hpt
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => d x) (by linarith : Λ ≠ 0),
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by linarith : Λ ≠ 0), one_mul,
      int_supp hd hsupp (by nlinarith : ℓ ≤ Λ * Λ), int_supp hd hsupp hℓΛ]
  refine s1_tot_le2 (r := fun i => rC a c i (c * m) col) hj1 hjc hjj (col_ccG a c m col)
    (col_ccG a c m col') hr hd hrd hΛ0 hsupp hBr (fun ω _ => ccG_mono hblue m ω)
    (C := C) (fun ω hω hlt => ?_) hC0 hC hmass
  have hω1 : ω ≤ 1 := by
    by_contra h
    rw [ccG_far hca hc hm1 hjc hKm hcls hK (lt_of_not_ge h)] at hlt
    exact lt_irrefl _ hlt
  exact hGz ω ⟨hω.1, hω1⟩

end AxayCO
