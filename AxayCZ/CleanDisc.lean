/-
Prepared with an AI Assistant.

The discrete cleaning step.

A recolouring `col'` of `col` that changes only non-multiples of `a` in one residue class
`i₀ (mod c)` changes no z-colour (`ccG`), no multiple colour (`muC`) and no other class
density; the class `i₀` density becomes `rC col' = rC col + e` with `e` the block-wise change.
So the model cost of `col'` is `TotF` of the class densities of `col` with class `i₀` raised
by `e` (`cost_upd`).  If `col'` only turns blue into red, `e` is a colour bump (`col_bump`);
if the changes lie in the first `K` blocks, `e` vanishes beyond `K a / M` (`bump_supp`).
With the theorems of `CleanTotOdd` this gives the discrete statement: cleaning the self
class of a near-optimal colouring does not increase its model cost (`disc_clean_odd_self`).
-/
import AxayCZ.CleanTotEven

open MeasureTheory Set Finset Asym AxayC2 AxayCG AxayPair

noncomputable section

namespace AxayCO

variable {a c : ℕ}

lemma rC_eq_rb (ha2 : 2 ≤ a) (i M : ℕ) (col : ℕ → Bool) (ξ : ℝ) :
    rC a c i M col ξ = rb a (colC c i col) (blk a M ξ) := rd_C ha2 M col ξ

lemma ccG_congr {col col' : ℕ → Bool} (h : ∀ k, col' (a * k) = col (a * k)) (m : ℕ) :
    ccG a c m col' = ccG a c m col := by
  funext ω
  simp only [ccG, nuG, rhoS, fr, h]

lemma rC_congr (ha2 : 2 ≤ a) {col col' : ℕ → Bool} {i : ℕ}
    (h : ∀ u, 1 ≤ u → col' (c * (u - 1) + i) = col (c * (u - 1) + i)) (M : ℕ) :
    rC a c i M col' = rC a c i M col := by
  funext ξ
  rw [rC_eq_rb ha2, rC_eq_rb ha2]
  apply rb_congr
  intro u hu; unfold colC; exact h u hu

lemma res_inj {i j : ℕ} (hi1 : 1 ≤ i) (hic : i ≤ c) (hj1 : 1 ≤ j) (hjc : j ≤ c)
    (h : i % c = j % c) : i = j := by
  rcases Nat.lt_or_ge i c with hi | hi <;> rcases Nat.lt_or_ge j c with hj | hj
  · rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  · rw [Nat.mod_eq_of_lt hi, show j = c by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt hj, show i = c by omega, Nat.mod_self] at h; omega
  · omega

lemma TotF_congr {Λ : ℝ} {ν : ℝ → ℝ} {r r' : ℕ → ℝ → ℝ} (hc : 1 ≤ c)
    (h : ∀ i, 1 ≤ i → i ≤ c → r i = r' i) : TotF Λ c ν r = TotF Λ c ν r' := by
  unfold TotF
  congr 1; funext ω
  unfold totI
  have hs : ∀ j ∈ Finset.Ico 1 c, r j = r' j ∧ r (c - j) = r' (c - j) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨h j hj.1 hj.2.le, h (c - j) (by omega) (by omega)⟩
  have e1 : ∑ j ∈ Finset.Ico 1 c, RRx (r j) (r (c - j)) ω
      = ∑ j ∈ Finset.Ico 1 c, RRx (r' j) (r' (c - j)) ω :=
    Finset.sum_congr rfl (fun j hj => by rw [(hs j hj).1, (hs j hj).2])
  have e2 : ∑ j ∈ Finset.Ico 1 c, BBx (r j) (r (c - j)) ω
      = ∑ j ∈ Finset.Ico 1 c, BBx (r' j) (r' (c - j)) ω :=
    Finset.sum_congr rfl (fun j hj => by rw [(hs j hj).1, (hs j hj).2])
  rw [h c hc le_rfl, e1, e2]

/-- **the model cost of a recolouring that keeps the multiples of `a`** -/
theorem cost_col' (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    {col col' : ℕ → Bool} (hmul : ∀ k, col' (a * k) = col (a * k)) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      = TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col') := by
  rw [tot_eq_TotF hco hc hca ha2 col', ccG_congr hmul]

/-- a class other than the recoloured ones keeps its density -/
lemma rC_keep (ha2 : 2 ≤ a) {col col' : ℕ → Bool} {i : ℕ}
    (h : ∀ x, col' x ≠ col x → x % c ≠ i % c) (M : ℕ) :
    rC a c i M col' = rC a c i M col := by
  apply rC_congr ha2 _ M
  intro u _
  by_contra hne
  exact h _ hne (by rw [Nat.mul_add_mod])

lemma fr_mono {col col' : ℕ → Bool} (h : ∀ x, col x = true → col' x = true) (x : ℕ) :
    fr col x ≤ fr col' x := by
  unfold fr
  by_cases h1 : col x = true
  · rw [if_pos h1, if_pos (h x h1)]
  · rw [if_neg h1]; split_ifs <;> norm_num

lemma rC_mono (ha2 : 2 ≤ a) {col col' : ℕ → Bool} (h : ∀ x, col x = true → col' x = true)
    (i M : ℕ) (ξ : ℝ) : rC a c i M col ξ ≤ rC a c i M col' ξ := by
  rw [rC_eq_rb ha2, rC_eq_rb ha2]
  unfold rb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  unfold colC
  exact fr_mono h _

/-- the change of a class density under a red-only recolouring is a colour bump -/
lemma col_bump (hco : Nat.Coprime a c) (hca : c ≤ a) (ha2 : 2 ≤ a) {i : ℕ} (hi1 : 1 ≤ i)
    (hic : i ≤ c) {col col' : ℕ → Bool} (h : ∀ x, col x = true → col' x = true) (M : ℕ) :
    Col (fun ξ => rC a c i M col' ξ - rC a c i M col ξ) := by
  have h1 := col_rC hco hi1 hic hca ha2 M col
  have h2 := col_rC hco hi1 hic hca ha2 M col'
  refine ⟨h2.meas.sub h1.meas, fun ξ => ?_, fun ξ => ?_⟩
  · have := rC_mono (c := c) ha2 h i M ξ; linarith
  · have := h2.le_one ξ; have := h1.nonneg ξ; linarith

/-- changes in the first `K` blocks of the class leave the density beyond `K a / M` -/
lemma bump_supp (ha2 : 2 ≤ a) {M K i : ℕ} (hM : 1 ≤ M) {col col' : ℕ → Bool}
    (h : ∀ u, a * K < u → col' (c * (u - 1) + i) = col (c * (u - 1) + i)) :
    ∀ ξ, (K:ℝ) * a / M < ξ → rC a c i M col' ξ - rC a c i M col ξ = 0 := by
  intro ξ hξ
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hb : K < blk a M ξ := by
    unfold blk
    rw [Nat.lt_ceil]
    rw [div_lt_iff₀ hM0] at hξ
    rw [lt_div_iff₀ ha0]
    linarith
  rw [rC_eq_rb ha2, rC_eq_rb ha2, sub_eq_zero]
  unfold rb
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold fr colC
  rw [h _ (by
    have : a * K ≤ a * (blk a M ξ - 1) := Nat.mul_le_mul_left a (by omega)
    omega)]

/-- the recoloured class densities as an update of the old ones -/
lemma dens_upd (hco : Nat.Coprime a c) (hc : 1 ≤ c) (ha2 : 2 ≤ a) {col col' : ℕ → Bool}
    {i₀ : ℕ} (hi1 : 1 ≤ i₀) (hic : i₀ ≤ c) (hcls : ∀ x, col' x ≠ col x → x % c = i₀ % c)
    (M : ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c) :
    rC a c i M col' = Function.update (fun i => rC a c i M col) i₀
      (fun x => rC a c i₀ M col x + (rC a c i₀ M col' x - rC a c i₀ M col x)) i := by
  rcases eq_or_ne i i₀ with rfl | hne
  · rw [Function.update_self]; funext x; ring
  · rw [Function.update_of_ne hne]
    apply rC_keep ha2 _ M
    intro x hx hres
    exact hne (res_inj h1 h2 hi1 hic (by rw [← hres, hcls x hx]))

/-- **discrete cleaning, self class, odd `c`**: a colouring of the near-optimal kind of
    `odd_bracket_near` does not get dearer in the model when non-multiples of `a` of the
    class `c` in its first `K` blocks are turned red, as long as `K a / (c m) ≤ 1/10`. -/
theorem disc_clean_odd_self (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (qC a c c (c * m) col) ((a:ℝ) / c / 2) b (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    {col' : ℕ → Bool} {K : ℕ}
    (hred : ∀ x, col x = true → col' x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = 0)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + c) = col (c * (u - 1) + c))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ 1 / 10) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd hco hc ha2 hc (le_refl c)
    (fun x hx => by rw [hcls x hx, Nat.mod_self]) (c * m) i h1 h2)]
  have hsupp := bump_supp (c := c) (i := c) ha2 hcm hK
  refine tot_clean_odd_self hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53
    (col_bump hco hca ha2 hc (le_refl c) hred (c * m)) ?_ (by positivity) hKℓ hsupp
  have := col_rC hco hc (le_refl c) hca ha2 (c * m) col'
  convert this using 1; funext x; ring

/-- the class densities after a recolouring of one class, as an update by any `F` equal to the
    new density -/
lemma dens_upd_gen (ha2 : 2 ≤ a) {col col' : ℕ → Bool}
    {i₀ : ℕ} (hi1 : 1 ≤ i₀) (hic : i₀ ≤ c) (hcls : ∀ x, col' x ≠ col x → x % c = i₀ % c)
    (M : ℕ) {F : ℝ → ℝ} (hF : ∀ x, F x = rC a c i₀ M col' x) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c) :
    rC a c i M col' = Function.update (fun i => rC a c i M col) i₀ F i := by
  rcases eq_or_ne i i₀ with rfl | hne
  · rw [Function.update_self]; funext x; rw [hF]
  · rw [Function.update_of_ne hne]
    apply rC_keep ha2 _ M
    intro x hx hres
    exact hne (res_inj h1 h2 hi1 hic (by rw [← hres, hcls x hx]))

/-- **from the model step to the colouring, red** : a model statement for all small bumps
    of the class `i₀` gives the discrete statement for every red-only recolouring of the class
    `i₀` that keeps the multiples of `a` and touches only its first `K` blocks. -/
theorem disc_of_cont (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {i₀ K : ℕ} (hi1 : 1 ≤ i₀) (hic : i₀ ≤ c) {L : ℝ}
    (H : ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c i₀ (c * m) col x + e x) → 0 ≤ ℓ →
        ℓ ≤ L → (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) i₀
          (fun x => rC a c i₀ (c * m) col x + e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col))
    (hred : ∀ x, col x = true → col' x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = i₀ % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + i₀) = col (c * (u - 1) + i₀))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ L) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hi1 hic hcls (c * m)
    (F := fun x => rC a c i₀ (c * m) col x + (rC a c i₀ (c * m) col' x - rC a c i₀ (c * m) col x))
    (fun x => by ring) i h1 h2)]
  refine H _ _ (col_bump hco hca ha2 hi1 hic hred (c * m)) ?_ (by positivity) hKℓ
    (bump_supp ha2 hcm hK)
  have := col_rC hco hi1 hic hca ha2 (c * m) col'
  convert this using 1; funext x; ring

/-- **from the model step to the colouring, blue** -/
theorem disc_of_contB (hco : Nat.Coprime a c) (hc : 1 ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a) (m : ℕ)
    (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {i₀ K : ℕ} (hi1 : 1 ≤ i₀) (hic : i₀ ≤ c) {L : ℝ}
    (H : ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c i₀ (c * m) col x - e x) → 0 ≤ ℓ →
        ℓ ≤ L → (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (fun i => rC a c i (c * m) col) i₀
          (fun x => rC a c i₀ (c * m) col x - e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col))
    (hblue : ∀ x, col' x = true → col x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = i₀ % c)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + i₀) = col (c * (u - 1) + i₀))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ L) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd_gen ha2 hi1 hic hcls (c * m)
    (F := fun x => rC a c i₀ (c * m) col x - (rC a c i₀ (c * m) col x - rC a c i₀ (c * m) col' x))
    (fun x => by ring) i h1 h2)]
  have hK' : ∀ u, a * K < u → col (c * (u - 1) + i₀) = col' (c * (u - 1) + i₀) :=
    fun u hu => (hK u hu).symm
  have hs := bump_supp (c := c) ha2 hcm hK'
  refine H _ _ (col_bump hco hca ha2 hi1 hic hblue (c * m)) ?_ (by positivity) hKℓ hs
  have := col_rC hco hi1 hic hca ha2 (c * m) col'
  convert this using 1; funext x; ring

/-- **discrete cleaning, self class, odd `c`, blue-first branch** -/
theorem disc_clean_odd_selfB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (2 * c - 1) ≤ 1 / 100)
    (hN : (1 / (c:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c c (c * m) col) (qC a c c (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 (h + 1), LP ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
        ≤ (1 + ζ) * (2 * c - 1) / (8 * c * ((a:ℝ) / c) ^ 2))
    (hRF : RedFirst (fun y => 1 - qC a c c (c * m) col y) ((a:ℝ) / c / 2) b
      (2 * (2 * c) / ((a:ℝ) / c)))
    (hb48 : 48 / 100 ≤ b) (hb53 : b ≤ 53 / 100)
    {col' : ℕ → Bool} {K : ℕ}
    (hblue : ∀ x, col' x = true → col x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = 0)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + c) = col (c * (u - 1) + c))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ 1 / 10) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  refine disc_of_contB hco hc hca ha2 m hm1 hc (le_refl c) ?_ hblue hmul
    (fun x hx => by rw [hcls x hx, Nat.mod_self]) hK hKℓ
  intro e ℓ he hre hℓ0 hℓ hs
  exact tot_clean_odd_selfB hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 he hre hℓ0 hℓ hs

/-- **discrete cleaning, a pair class, odd `c`**: under the hypotheses of `tot_clean_odd_plus`,
    one of the two classes `j`, `c - j` can be turned red in its first `K` blocks
    (`K a / (c m) ≤ 4/5`) without making the colouring dearer in the model. -/
theorem disc_clean_odd_plus (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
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
    ∃ i₀, (i₀ = j ∨ i₀ = c - j) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ), (∀ x, col x = true → col' x = true) →
        (∀ k, col' (a * k) = col (a * k)) → (∀ x, col' x ≠ col x → x % c = i₀ % c) →
        (∀ u, a * K < u → col' (c * (u - 1) + i₀) = col (c * (u - 1) + i₀)) →
        (K:ℝ) * a / (c * m : ℕ) ≤ 4 / 5 →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  simp only [Finset.mem_Ico] at hj
  rcases tot_clean_odd_plus hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2
    (Finset.mem_Ico.mpr hj) hCQ with ⟨-, H⟩ | ⟨-, H⟩
  · refine ⟨j, Or.inl rfl, fun col' K hred hmul hcls hK hKℓ => ?_⟩
    exact disc_of_cont hco hc hca ha2 m hm1 hj.1 (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hred hmul hcls hK hKℓ
  · refine ⟨c - j, Or.inr rfl, fun col' K hred hmul hcls hK hKℓ => ?_⟩
    exact disc_of_cont hco hc hca ha2 m hm1 (by omega) (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hred hmul hcls hK hKℓ

/-- **discrete cleaning, a pair class, even `c`** -/
theorem disc_clean_even_plus (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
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
    ∃ i₀, (i₀ = j ∨ i₀ = c - j) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ), (∀ x, col x = true → col' x = true) →
        (∀ k, col' (a * k) = col (a * k)) → (∀ x, col' x ≠ col x → x % c = i₀ % c) →
        (∀ u, a * K < u → col' (c * (u - 1) + i₀) = col (c * (u - 1) + i₀)) →
        (K:ℝ) * a / (c * m : ℕ) ≤ 4 / 5 →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc2 : 2 ≤ c := by omega
  obtain ⟨hca, ha2⟩ := ca_of_34E hc2 ha34
  have hc : 1 ≤ c := by omega
  have hj' := hj
  simp only [Finset.mem_Ico] at hj'
  rcases tot_clean_even_plus hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2
    hj hCQ with ⟨-, H⟩ | ⟨-, H⟩
  · refine ⟨j, Or.inl rfl, fun col' K hred hmul hcls hK hKℓ => ?_⟩
    exact disc_of_cont hco hc hca ha2 m hm1 hj'.1 (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hred hmul hcls hK hKℓ
  · refine ⟨c - j, Or.inr rfl, fun col' K hred hmul hcls hK hKℓ => ?_⟩
    exact disc_of_cont hco hc hca ha2 m hm1 (by omega) (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hred hmul hcls hK hKℓ

/-- **discrete cleaning, a pair class, blue-first branch** -/
theorem disc_clean_odd_plusB (hco : Nat.Coprime a c) (hch : c = 2 * h + 1) (hc3 : 3 ≤ c)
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
    ∃ i₀, (i₀ = j ∨ i₀ = c - j) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ), (∀ x, col' x = true → col x = true) →
        (∀ k, col' (a * k) = col (a * k)) → (∀ x, col' x ≠ col x → x % c = i₀ % c) →
        (∀ u, a * K < u → col' (c * (u - 1) + i₀) = col (c * (u - 1) + i₀)) →
        (K:ℝ) * a / (c * m : ℕ) ≤ 4 / 5 →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34 hc3 ha34
  have hc : 1 ≤ c := by omega
  have hj' := hj
  simp only [Finset.mem_Ico] at hj'
  rcases tot_clean_odd_plusB hco hch hc3 ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2
    hj hCQ with ⟨-, H⟩ | ⟨-, H⟩
  · refine ⟨j, Or.inl rfl, fun col' K hblue hmul hcls hK hKℓ => ?_⟩
    exact disc_of_contB hco hc hca ha2 m hm1 hj'.1 (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hblue hmul hcls hK hKℓ
  · refine ⟨c - j, Or.inr rfl, fun col' K hblue hmul hcls hK hKℓ => ?_⟩
    exact disc_of_contB hco hc hca ha2 m hm1 (by omega) (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hblue hmul hcls hK hKℓ

/-- **discrete cleaning, a pair class, blue-first branch** -/
theorem disc_clean_even_plusB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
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
    ∃ i₀, (i₀ = j ∨ i₀ = c - j) ∧
      ∀ (col' : ℕ → Bool) (K : ℕ), (∀ x, col' x = true → col x = true) →
        (∀ k, col' (a * k) = col (a * k)) → (∀ x, col' x ≠ col x → x % c = i₀ % c) →
        (∀ u, a * K < u → col' (c * (u - 1) + i₀) = col (c * (u - 1) + i₀)) →
        (K:ℝ) * a / (c * m : ℕ) ≤ 4 / 5 →
        JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
          ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  have hc : 1 ≤ c := by omega
  have hj' := hj
  simp only [Finset.mem_Ico] at hj'
  rcases tot_clean_even_plusB hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 hX1 hX2
    hj hCQ with ⟨-, H⟩ | ⟨-, H⟩
  · refine ⟨j, Or.inl rfl, fun col' K hblue hmul hcls hK hKℓ => ?_⟩
    exact disc_of_contB hco hc hca ha2 m hm1 hj'.1 (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hblue hmul hcls hK hKℓ
  · refine ⟨c - j, Or.inr rfl, fun col' K hblue hmul hcls hK hKℓ => ?_⟩
    exact disc_of_contB hco hc hca ha2 m hm1 (by omega) (by omega) (L := 4 / 5)
      (fun e ℓ he hre _ hℓ hs => H e ℓ he hre hℓ hs) hblue hmul hcls hK hKℓ

/-- the densities after recolouring the classes `c` and `h` by the same block-wise amount -/
lemma dens_upd2 (ha2 : 2 ≤ a) (hch : c = 2 * h) (hh : 1 ≤ h) {col col' : ℕ → Bool}
    (hcls : ∀ x, col' x ≠ col x → x % c = 0 ∨ x % c = h) (M : ℕ) {Fc Fh : ℝ → ℝ}
    (hFc : ∀ x, Fc x = rC a c c M col' x) (hFh : ∀ x, Fh x = rC a c h M col' x)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c) :
    rC a c i M col' = Function.update (Function.update (fun i => rC a c i M col) c Fc) h Fh i := by
  have hhc : h ≠ c := by omega
  have hmh : h % c = h := Nat.mod_eq_of_lt (by omega)
  rcases eq_or_ne i h with rfl | hne
  · rw [Function.update_self]; funext x; rw [hFh]
  · rw [Function.update_of_ne hne]
    rcases eq_or_ne i c with rfl | hne2
    · rw [Function.update_self]; funext x; rw [hFc]
    · rw [Function.update_of_ne hne2]
      apply rC_keep ha2 _ M
      intro x hx hres
      rcases hcls x hx with h0 | h0
      · exact hne2 (res_inj h1 h2 (by omega) le_rfl (by rw [← hres, h0, Nat.mod_self]))
      · exact hne (res_inj h1 h2 hh (by omega) (by rw [← hres, h0, hmh]))

/-- **from the model step to the colouring, two classes, red** -/
theorem disc_of_cont2 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {K : ℕ} {L : ℝ}
    (H : ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c c (c * m) col x + e x) →
        Col (fun x => rC a c h (c * m) col x + e x) → 0 ≤ ℓ → ℓ ≤ L →
        (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (Function.update (fun i => rC a c i (c * m) col) c
          (fun x => rC a c c (c * m) col x + e x)) h (fun x => rC a c h (c * m) col x + e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col))
    (hred : ∀ x, col x = true → col' x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = 0 ∨ x % c = h)
    (heq : ∀ ξ, rC a c c (c * m) col' ξ - rC a c c (c * m) col ξ
      = rC a c h (c * m) col' ξ - rC a c h (c * m) col ξ)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + c) = col (c * (u - 1) + c))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ L) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc : 1 ≤ c := by omega
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd2 ha2 hch hh hcls (c * m)
    (Fc := fun x => rC a c c (c * m) col x + (rC a c c (c * m) col' x - rC a c c (c * m) col x))
    (Fh := fun x => rC a c h (c * m) col x + (rC a c c (c * m) col' x - rC a c c (c * m) col x))
    (fun x => by ring) (fun x => by rw [heq]; ring) i h1 h2)]
  refine H _ _ (col_bump hco hca ha2 hc le_rfl hred (c * m)) ?_ ?_ (by positivity) hKℓ
    (bump_supp ha2 hcm hK)
  · have := col_rC hco hc le_rfl hca ha2 (c * m) col'
    convert this using 1; funext x; ring
  · have := col_rC hco hh (by omega) hca ha2 (c * m) col'
    convert this using 1; funext x; rw [heq]; ring

/-- **from the model step to the colouring, two classes, blue** -/
theorem disc_of_cont2B (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a)
    (ha2 : 2 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) {col col' : ℕ → Bool} {K : ℕ} {L : ℝ}
    (H : ∀ (e : ℝ → ℝ) (ℓ : ℝ), Col e → Col (fun x => rC a c c (c * m) col x - e x) →
        Col (fun x => rC a c h (c * m) col x - e x) → 0 ≤ ℓ → ℓ ≤ L →
        (∀ x, ℓ < x → e x = 0) →
      TotF ((a:ℝ) / c) c (ccG a c m col)
        (Function.update (Function.update (fun i => rC a c i (c * m) col) c
          (fun x => rC a c c (c * m) col x - e x)) h (fun x => rC a c h (c * m) col x - e x))
      ≤ TotF ((a:ℝ) / c) c (ccG a c m col) (fun i => rC a c i (c * m) col))
    (hblue : ∀ x, col' x = true → col x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = 0 ∨ x % c = h)
    (heq : ∀ ξ, rC a c c (c * m) col ξ - rC a c c (c * m) col' ξ
      = rC a c h (c * m) col ξ - rC a c h (c * m) col' ξ)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + c) = col (c * (u - 1) + c))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ L) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have hc : 1 ≤ c := by omega
  have hcm : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [cost_col' hco hc hca ha2 m hmul, tot_eq_TotF hco hc hca ha2 col]
  rw [TotF_congr hc (fun i h1 h2 => dens_upd2 ha2 hch hh hcls (c * m)
    (Fc := fun x => rC a c c (c * m) col x - (rC a c c (c * m) col x - rC a c c (c * m) col' x))
    (Fh := fun x => rC a c h (c * m) col x - (rC a c c (c * m) col x - rC a c c (c * m) col' x))
    (fun x => by ring) (fun x => by rw [heq]; ring) i h1 h2)]
  have hK' : ∀ u, a * K < u → col (c * (u - 1) + c) = col' (c * (u - 1) + c) :=
    fun u hu => (hK u hu).symm
  refine H _ _ (col_bump hco hca ha2 hc le_rfl hblue (c * m)) ?_ ?_ (by positivity) hKℓ
    (bump_supp ha2 hcm hK')
  · have := col_rC hco hc le_rfl hca ha2 (c * m) col'
    convert this using 1; funext x; ring
  · have := col_rC hco hh (by omega) hca ha2 (c * m) col'
    convert this using 1; funext x; rw [heq]; ring

/-- **discrete cleaning, the two self classes `c`, `h`, even `c`** -/
theorem disc_clean_even_self (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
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
    {col' : ℕ → Bool} {K : ℕ}
    (hred : ∀ x, col x = true → col' x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = 0 ∨ x % c = h)
    (heq : ∀ ξ, rC a c c (c * m) col' ξ - rC a c c (c * m) col ξ
      = rC a c h (c * m) col' ξ - rC a c h (c * m) col ξ)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + c) = col (c * (u - 1) + c))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ 1 / 20) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  refine disc_of_cont2 hco hch hh hca ha2 m hm1 ?_ hred hmul hcls heq hK hKℓ
  intro e ℓ he hrc hrh hℓ0 hℓ hs
  exact tot_clean_even_self hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 he hrc hrh hℓ0 hℓ hs

/-- **discrete cleaning, the two self classes, even `c`, blue-first branch** -/
theorem disc_clean_even_selfB (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (m : ℕ) (hm1 : 1 ≤ m) (col : ℕ → Bool) {ζ b : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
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
    {col' : ℕ → Bool} {K : ℕ}
    (hblue : ∀ x, col' x = true → col x = true)
    (hmul : ∀ k, col' (a * k) = col (a * k))
    (hcls : ∀ x, col' x ≠ col x → x % c = 0 ∨ x % c = h)
    (heq : ∀ ξ, rC a c c (c * m) col ξ - rC a c c (c * m) col' ξ
      = rC a c h (c * m) col ξ - rC a c h (c * m) col' ξ)
    (hK : ∀ u, a * K < u → col' (c * (u - 1) + c) = col (c * (u - 1) + c))
    (hKℓ : (K:ℝ) * a / (c * m : ℕ) ≤ 1 / 20) :
    JOC a c m col' + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col'
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  obtain ⟨hca, ha2⟩ := ca_of_34E (by omega) ha34
  refine disc_of_cont2B hco hch hh hca ha2 m hm1 ?_ hblue hmul hcls heq hK hKℓ
  intro e ℓ he hrc hrh hℓ0 hℓ hs
  exact tot_clean_even_selfB hco hch hh ha34 m hm1 col hζ0 hζ hN hRF hb48 hb53 he hrc hrh hℓ0 hℓ hs

end AxayCO
