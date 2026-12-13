/-
  AxayCZ.PairMul — **the z-class split** (gcd(a, c) = 1).
  Class i ∈ [1, c] of x: u ↦ col (c (u − 1) + i)  (class c = the multiples of c).
  Each block k + 1 (u ∈ (a k, a (k + 1)]) of each class holds exactly one multiple of a,
  namely a t with t in the t-cell (c k, c k + c] and a t ≡ i (mod c).  Hence the cell average
  of the z-colours is the average over the classes of the colour of their multiple:
        ν(k) = (1/c) Σ_{i=1}^{c} μ_i(k + 1).
-/
import AxayCZ.PairAll

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- class `i` of `x`, 1-indexed -/
def colC (c i : ℕ) (col : ℕ → Bool) (u : ℕ) : Bool := col (c * (u - 1) + i)

/-- the predicate: `a (c k + d + 1)` lies in the residue class of `i` -/
def isM (a c i k d : ℕ) : Prop := (a * (c * k + d + 1)) % c = i % c

instance (a c i k d : ℕ) : Decidable (isM a c i k d) := by unfold isM; infer_instance

/-- the offset of the multiple of `a` of class `i` in the t-cell `k` -/
def dM (a c i k : ℕ) : ℕ := ∑ d ∈ (range c).filter (fun d => isM a c i k d), d

variable {a c : ℕ}

lemma isM_uniq (hco : Nat.Coprime a c) {i k d d' : ℕ} (hd : d < c) (hd' : d' < c)
    (h : isM a c i k d) (h' : isM a c i k d') : d = d' := by
  unfold isM at h h'
  have hm : a * (c * k + d + 1) ≡ a * (c * k + d' + 1) [MOD c] := by
    unfold Nat.ModEq; rw [h, h']
  have h2 := Nat.ModEq.cancel_left_of_coprime (by
    rw [Nat.gcd_comm]; exact hco) hm
  have h3 : d ≡ d' [MOD c] := Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_left_cancel' (c * k) h2)
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at h3

lemma isM_exists (hco : Nat.Coprime a c) (hc : 1 ≤ c) (i k : ℕ) :
    ∃ d ∈ range c, isM a c i k d := by
  have hinj : ∀ d ∈ range c, ∀ d' ∈ range c,
      (a * (c * k + d + 1)) % c = (a * (c * k + d' + 1)) % c → d = d' := by
    intro d hd d' hd' h
    simp only [Finset.mem_range] at hd hd'
    exact isM_uniq (i := (a * (c * k + d + 1)) % c) hco hd hd'
      (by unfold isM; rw [Nat.mod_mod]) (by unfold isM; rw [Nat.mod_mod]; exact h.symm)
  have hmaps : ∀ d ∈ range c, (fun d => (a * (c * k + d + 1)) % c) d ∈ range c := by
    intro d _; simp only [Finset.mem_range]; exact Nat.mod_lt _ (by omega)
  obtain ⟨d, hd, hdeq⟩ := Finset.surj_on_of_inj_on_of_card_le
    (s := range c) (t := range c) (fun d _ => (a * (c * k + d + 1)) % c) hmaps
    (fun d1 d2 h1 h2 h => hinj d1 h1 d2 h2 h) le_rfl (i % c)
    (by simp only [Finset.mem_range]; exact Nat.mod_lt _ (by omega))
  exact ⟨d, hd, by unfold isM; exact hdeq.symm⟩

lemma filter_isM (hco : Nat.Coprime a c) (hc : 1 ≤ c) (i k : ℕ) :
    (range c).filter (fun d => isM a c i k d) = {dM a c i k} ∧ dM a c i k < c
      ∧ isM a c i k (dM a c i k) := by
  obtain ⟨d, hd, hP⟩ := isM_exists hco hc i k
  have hs : (range c).filter (fun d => isM a c i k d) = {d} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range] at hd ⊢
    constructor
    · rintro ⟨hx, hPx⟩; exact isM_uniq hco hx hd hPx hP
    · rintro rfl; exact ⟨hd, hP⟩
  have hdM : dM a c i k = d := by unfold dM; rw [hs, Finset.sum_singleton]
  simp only [Finset.mem_range] at hd
  exact ⟨by rw [hs, hdM], by rw [hdM]; exact hd, by rw [hdM]; exact hP⟩

/-- the class of a residue: `0 ↦ c` -/
def cls (c r : ℕ) : ℕ := if r = 0 then c else r

/-- **the cell average is the class average of the multiples** -/
theorem cell_split (hco : Nat.Coprime a c) (hc : 1 ≤ c) (col : ℕ → Bool) (k : ℕ) :
    ∑ d ∈ range c, fr col (a * (c * k + d + 1))
      = ∑ i ∈ Finset.Icc 1 c, fr col (a * (c * k + dM a c i k + 1)) := by
  symm
  apply Finset.sum_nbij' (fun i => dM a c i k) (fun d => cls c ((a * (c * k + d + 1)) % c))
  · intro i _
    simp only [Finset.mem_coe, Finset.mem_range]
    exact (filter_isM hco hc i k).2.1
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_Icc, cls]
    have := Nat.mod_lt (a * (c * k + d + 1)) (show 0 < c by omega)
    split_ifs <;> omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    have hP := (filter_isM hco hc i k).2.2
    unfold isM at hP
    rw [hP]; unfold cls
    rcases Nat.lt_or_ge i c with h | h
    · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
    · have : i = c := by omega
      subst this; rw [Nat.mod_self, if_pos rfl]
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_range] at hd
    have hP : isM a c (cls c ((a * (c * k + d + 1)) % c)) k d := by
      unfold isM cls
      split_ifs with h0
      · rw [h0, Nat.mod_self]
      · rw [Nat.mod_mod]
    exact (isM_uniq hco (filter_isM hco hc _ k).2.1 hd (filter_isM hco hc _ k).2.2 hP)
  · intro i _; rfl

/-- **the multiple sits in block `k + 1` of its class**: `a (c k + dM + 1) = c (a k + j₀) + i` -/
lemma mult_in_block (hco : Nat.Coprime a c) (hi1 : 1 ≤ i) (hic : i ≤ c) (hca : c ≤ a) (k : ℕ) :
    ∃ j₀ < a, a * (c * k + dM a c i k + 1) = c * (a * k + j₀) + i := by
  have hc : 1 ≤ c := le_trans hi1 hic
  obtain ⟨-, hd, hP⟩ := filter_isM hco hc i k
  set d := dM a c i k
  set x := a * (c * k + d + 1) with hx
  unfold isM at hP
  have hlo : a * (c * k) + a ≤ x := by rw [hx]; nlinarith
  have hhi : x ≤ c * (a * (k + 1)) := by
    rw [hx]
    have : c * k + d + 1 ≤ c * (k + 1) := by nlinarith
    calc a * (c * k + d + 1) ≤ a * (c * (k + 1)) := Nat.mul_le_mul_left a this
      _ = c * (a * (k + 1)) := by ring
  have hix : i ≤ x := by
    have : a * (c * k) + a ≥ a := Nat.le_add_left a _
    omega
  have hdvd : c ∣ x - i := by
    apply Nat.dvd_of_mod_eq_zero
    exact Nat.sub_mod_eq_zero_of_mod_eq hP
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : c * (a * k) ≤ c * q := by
    have e : c * (a * k) = a * (c * k) := by ring
    omega
  have hq2 : c * q < c * (a * (k + 1)) := by omega
  have hk1 : a * k ≤ q := Nat.le_of_mul_le_mul_left hq1 (by omega)
  have hk2 : q < a * (k + 1) := Nat.lt_of_mul_lt_mul_left hq2
  refine ⟨q - a * k, by rw [Nat.mul_add, Nat.mul_one] at hk2; omega, ?_⟩
  rw [Nat.add_sub_cancel' hk1]
  omega

/-- the colour of the multiple of `a` in the block of `ξ`, class `i` -/
def muC (a c i M : ℕ) (col : ℕ → Bool) (ξ : ℝ) : ℝ :=
  fr col (a * (c * (blk a M ξ - 1) + dM a c i (blk a M ξ - 1) + 1))

/-- the average colour of the other members of that block -/
def qC (a c i M : ℕ) (col : ℕ → Bool) (ξ : ℝ) : ℝ :=
  ((a:ℝ) * rb a (colC c i col) (blk a M ξ) - muC a c i M col ξ) / ((a:ℝ) - 1)

lemma rb_eq (A : ℕ) (col : ℕ → Bool) (b : ℕ) :
    (A:ℝ) * rb A col b = ∑ j ∈ range A, fr col (A * (b - 1) + j + 1) := by
  unfold rb
  rcases Nat.eq_zero_or_pos A with h | h
  · subst h; simp
  · have : (A:ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

/-- the block sum minus the multiple lies in `[0, a − 1]` -/
lemma rest_bounds (hco : Nat.Coprime a c) (hi1 : 1 ≤ i) (hic : i ≤ c) (hca : c ≤ a)
    (M : ℕ) (col : ℕ → Bool) (ξ : ℝ) :
    0 ≤ (a:ℝ) * rb a (colC c i col) (blk a M ξ) - muC a c i M col ξ
      ∧ (a:ℝ) * rb a (colC c i col) (blk a M ξ) - muC a c i M col ξ ≤ (a:ℝ) - 1 := by
  set k := blk a M ξ - 1
  obtain ⟨j₀, hj₀, hx⟩ := mult_in_block hco hi1 hic hca k
  have hmem : j₀ ∈ range a := Finset.mem_range.mpr hj₀
  have hterm : fr (colC c i col) (a * k + j₀ + 1) = muC a c i M col ξ := by
    unfold muC fr
    show (if col (c * (a * k + j₀ + 1 - 1) + i) = true then (1:ℝ) else 0) = _
    rw [show a * k + j₀ + 1 - 1 = a * k + j₀ by omega, ← hx]
  rw [rb_eq]
  rw [← Finset.add_sum_erase _ _ hmem, hterm]
  have hcard : ((range a).erase j₀).card = a - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_range]
  have h0 : 0 ≤ ∑ j ∈ (range a).erase j₀, fr (colC c i col) (a * k + j + 1) :=
    Finset.sum_nonneg (fun _ _ => fr_nonneg _ _)
  have h1 : ∑ j ∈ (range a).erase j₀, fr (colC c i col) (a * k + j + 1) ≤ ((a - 1 : ℕ) : ℝ) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (range a).erase j₀) =>
      fr_le_one (colC c i col) (a * k + j + 1))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [hcard] at this; exact this
  have ha1 : 1 ≤ a := by omega
  rw [Nat.cast_sub ha1] at h1
  push_cast at h1
  constructor <;> linarith

lemma col_muC (a c i M : ℕ) (col : ℕ → Bool) : Col (muC a c i M col) := by
  refine ⟨?_, fun _ => fr_nonneg _ _, fun _ => fr_le_one _ _⟩
  exact (measurable_from_nat (f := fun b => fr col (a * (c * (b - 1) + dM a c i (b - 1) + 1)))).comp
    (measurable_blk a M)

lemma col_qC (hco : Nat.Coprime a c) (hi1 : 1 ≤ i) (hic : i ≤ c) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (M : ℕ) (col : ℕ → Bool) : Col (qC a c i M col) := by
  have hpos : (0:ℝ) < (a:ℝ) - 1 := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha2
    linarith
  refine ⟨?_, fun ξ => ?_, fun ξ => ?_⟩
  · exact (measurable_from_nat (f := fun b =>
      ((a:ℝ) * rb a (colC c i col) b - fr col (a * (c * (b - 1) + dM a c i (b - 1) + 1)))
        / ((a:ℝ) - 1))).comp (measurable_blk a M)
  · exact div_nonneg (rest_bounds hco hi1 hic hca M col ξ).1 hpos.le
  · rw [qC, div_le_one hpos]; exact (rest_bounds hco hi1 hic hca M col ξ).2

/-- the class density with the multiple read at the true multiple is the block average -/
lemma rd_C (ha2 : 2 ≤ a) (M : ℕ) (col : ℕ → Bool) (ξ : ℝ) :
    rd a (muC a c i M col) (qC a c i M col) ξ = rb a (colC c i col) (blk a M ξ) := by
  have hpos : (0:ℝ) < (a:ℝ) - 1 := by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha2
    linarith
  have ha0 : (0:ℝ) < a := by linarith
  unfold rd qC
  field_simp
  ring

/-- **the z-class split of the coupled z-colour** (`M = c m`, `0 < ω ≤ 1`) -/
theorem ccG_split (hco : Nat.Coprime a c) (hc : 1 ≤ c) (ha : 1 ≤ a) {m : ℕ} (hm : 1 ≤ m)
    (col : ℕ → Bool) {ω : ℝ} (hω1 : ω ≤ 1) :
    ccG a c m col ω = (∑ i ∈ Finset.Icc 1 c, muC a c i (c * m) col ((a:ℝ) / c * ω)) / c := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hb : blk a (c * m) ((a:ℝ) / c * ω) = ⌈(m:ℝ) * ω⌉₊ := by
    unfold blk; congr 1; push_cast; field_simp
  unfold ccG nuG
  rw [if_pos hω1, cell_split hco hc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold muC; rw [hb]

/-! ## Transfer to the class densities -/

/-- the class density, multiple read at the true multiple of `a` -/
def rC (a c i M : ℕ) (col : ℕ → Bool) : ℝ → ℝ := rd a (muC a c i M col) (qC a c i M col)

lemma rb_congr (A : ℕ) {c1 c2 : ℕ → Bool} (h : ∀ u, 1 ≤ u → c1 u = c2 u) {b : ℕ} :
    rb A c1 b = rb A c2 b := by
  unfold rb; congr 1
  apply Finset.sum_congr rfl
  intro j _; unfold fr; rw [h _ (by omega)]

lemma rO_C (ha2 : 2 ≤ a) {M : ℕ} (hM : 1 ≤ M) (j : ℕ) (col : ℕ → Bool) {ξ : ℝ} (hξ : 0 < ξ) :
    rO a M (colI c j col) ξ = rC a c j M col ξ := by
  unfold rO rC
  rw [rd_step (by omega) hM hξ, rd_C ha2]
  apply rb_congr
  intro u hu
  obtain ⟨i, rfl⟩ : ∃ i, u = i + 1 := ⟨u - 1, by omega⟩
  rw [colO_I]; unfold colJ colC; congr 2

lemma rE_C (ha2 : 2 ≤ a) {M : ℕ} (hM : 1 ≤ M) (j : ℕ) (col : ℕ → Bool) {ξ : ℝ} (hξ : 0 < ξ) :
    rE a M (colI c j col) ξ = rC a c (c - j) M col ξ := by
  unfold rE rC
  rw [rd_step (by omega) hM hξ, rd_C ha2]
  apply rb_congr
  intro u hu
  obtain ⟨i, rfl⟩ : ∃ i, u = i + 1 := ⟨u - 1, by omega⟩
  rw [colE_I]; unfold colJ colC; congr 2

lemma rT_C (ha2 : 2 ≤ a) {M : ℕ} (hM : 1 ≤ M) (col : ℕ → Bool) {ξ : ℝ} (hξ : 0 < ξ) :
    rE a M (colT c col) ξ = rC a c c M col ξ ∧ rO a M (colT c col) ξ = rC a c c M col ξ := by
  have h : rE a M (colT c col) ξ = rC a c c M col ξ := by
    unfold rE rC
    rw [rd_step (by omega) hM hξ, rd_C ha2]
    apply rb_congr
    intro u hu
    rw [colE_T]; unfold colY colC
    congr 1
    obtain ⟨i, rfl⟩ : ∃ i, u = i + 1 := ⟨u - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
  refine ⟨h, ?_⟩
  rw [rO_T]; exact h

/-- densities that agree on `(0, ∞)` give the same `Q` on `[0, ∞)` -/
lemma Q_congr_pos {r r' : ℝ → ℝ} (h : ∀ ξ, 0 < ξ → r ξ = r' ξ) {ω : ℝ} (hω : 0 ≤ ω) :
    Q r ω = Q r' ω := by
  unfold Q
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hω] at hξ
  exact h ξ hξ.1

/-- and the same `RRx` -/
lemma RRx_congr_pos {r r' s s' : ℝ → ℝ} (hr : ∀ ξ, 0 < ξ → r ξ = r' ξ)
    (hs : ∀ ξ, 0 < ξ → s ξ = s' ξ) {ω : ℝ} (hω : 0 ≤ ω) : RRx r s ω = RRx r' s' ω := by
  unfold RRx
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton ω).ae_notMem volume] with ξ hne hξ
  rw [Set.uIoc_of_le hω] at hξ
  have hne' : ξ ≠ ω := by simpa using hne
  have hlt : ξ < ω := lt_of_le_of_ne hξ.2 hne'
  rw [hr ξ hξ.1, hs (ω - ξ) (by linarith)]

lemma BBx_congr_pos {r r' s s' : ℝ → ℝ} (hr : ∀ ξ, 0 < ξ → r ξ = r' ξ)
    (hs : ∀ ξ, 0 < ξ → s ξ = s' ξ) {ω : ℝ} (hω : 0 ≤ ω) : BBx r s ω = BBx r' s' ω :=
  RRx_congr_pos (fun ξ h => by rw [hr ξ h]) (fun ξ h => by rw [hs ξ h]) hω

lemma BB_congr_pos {r r' : ℝ → ℝ} (hr : ∀ ξ, 0 < ξ → r ξ = r' ξ) {ω : ℝ} (hω : 0 ≤ ω) :
    BB r ω = BB r' ω :=
  show BBx r r ω = BBx r' r' ω from BBx_congr_pos hr hr hω

/-- the pair cost in the class densities -/
def JPC (a c m j : ℕ) (col : ℕ → Bool) : ℝ :=
  ∫ ω in (0:ℝ)..((a:ℝ) / c),
    (BBx (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
      + ccG a c m col ω * (Q (rC a c j (c * m) col) ω + Q (rC a c (c - j) (c * m) col) ω - ω))

/-- the class-0 cost in the class density of the multiples of `c` -/
def JOC (a c m : ℕ) (col : ℕ → Bool) : ℝ :=
  ∫ ω in (0:ℝ)..((a:ℝ) / c),
    (BB (rC a c c (c * m) col) ω
      + ccG a c m col ω * (2 * Q (rC a c c (c * m) col) ω - ω))

lemma JnuP_eq (ha2 : 2 ≤ a) (hc : 1 ≤ c) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (col : ℕ → Bool) :
    JnuP a c m j col = JPC a c m j col := by
  have hM : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hX0 : (0:ℝ) ≤ a / c := by positivity
  unfold JnuP JPC
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ω hω => ?_)
  rw [Set.uIoc_of_le hX0] at hω
  have hω0 : 0 ≤ ω := hω.1.le
  have h1 := fun ξ (h : 0 < ξ) => rO_C (c := c) ha2 hM j col h
  have h2 := fun ξ (h : 0 < ξ) => rE_C (c := c) ha2 hM j col h
  rw [BBx_congr_pos h1 h2 hω0, Q_congr_pos h1 hω0, Q_congr_pos h2 hω0]

lemma JnuX_eq (ha2 : 2 ≤ a) (hc : 1 ≤ c) {m : ℕ} (hm : 1 ≤ m) (col : ℕ → Bool) :
    JnuX a c m col (colT c col) = JOC a c m col := by
  have hM : 1 ≤ c * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hX0 : (0:ℝ) ≤ a / c := by positivity
  unfold JnuX JOC BB2
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ω hω => ?_)
  rw [Set.uIoc_of_le hX0] at hω
  have hω0 : 0 ≤ ω := hω.1.le
  have h1 := fun ξ (h : 0 < ξ) => (rT_C (c := c) ha2 hM col h).2
  have h2 := fun ξ (h : 0 < ξ) => (rT_C (c := c) ha2 hM col h).1
  have e1 : BB (rO a (c * m) (colT c col)) ω = BB (rC a c c (c * m) col) ω :=
    BB_congr_pos h1 hω0
  have e2 : BB (rE a (c * m) (colT c col)) ω = BB (rC a c c (c * m) col) ω :=
    BB_congr_pos h2 hω0
  rw [e1, e2, Q_congr_pos h1 hω0, Q_congr_pos h2 hω0]
  ring

/-- **the discrete reduction in the class densities** (gcd(a, c) = 1, 2 ≤ a, c ≤ a) -/
theorem disc_all_C {m : ℕ} (hc : 1 ≤ c) (ha : c ≤ a) (ha2 : 2 ≤ a) (hm : 1 ≤ m)
    (col : ℕ → Bool) :
    ((c * m : ℕ) : ℝ) ^ 2 * (JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col)
      ≤ (AxayCZ.monoC a c (a ^ 2 * m) col : ℝ) + (8 + 7 * (c:ℝ)) * ((a:ℝ) ^ 2 * m) := by
  have h := disc_all hc ha hm col
  rw [JnuX_eq ha2 hc hm col,
    Finset.sum_congr rfl (fun j _ => JnuP_eq ha2 hc hm j col)] at h
  exact h

end AxayCO
