/-
  AxayCZ.C2Upper — **the upper bound of the exact constant for a x + a y = 2 z** (a odd).

  The discrete colouring `col2 a K₁ K₂ K_B`: the integers `2a(k − 1) < x ≤ 2ak` form block `k`;
  a multiple of `a` in block `k` is red iff `k ≤ K₁` or `k > K₂`, a non-multiple iff `k ≤ K_B`.
  Both parity classes then carry the step colouring of the threshold triple, so (off the block
  ends) the data of `disc_reduction2_rev` are those of `g*` at scale `a/2`, and `J2_star_opt`
  gives `J2 ≤ a/(2D₂)`, `D₂ = a³ + 2a² − a + 2`.  For `m = D₂ t`:
        #mono(a²m) ≤ 4 (a²m)²/(a³D₂) + 10 a²m,
  and rounding `n` up (with `MminC_upper_opt` for small `n`), for every odd `a ≥ 3` and every `n`:
        M_{a,2}(n) ≤ 4n²/(a³D₂) + 20n + 4a + 30.
-/
import AxayCZ.C2Rev
import AxayCZ.C2StarJ
import AxayCZ.UpperTOpt
import Asym.DiscStar

open MeasureTheory Set Finset Asym

noncomputable section

namespace AxayC2

variable {a M m K₁ K₂ KB : ℕ}

/-! ## The colouring -/

/-- the block of `x`: `⌈x/(2a)⌉` -/
def bk (a x : ℕ) : ℕ := (x + 2 * a - 1) / (2 * a)

/-- multiples of `a` red in the blocks `k ≤ K₁` and `k > K₂`, non-multiples in `k ≤ K_B` -/
def col2 (a K₁ K₂ KB : ℕ) (x : ℕ) : Bool :=
  if a ∣ x then decide (bk a x ≤ K₁ ∨ K₂ < bk a x) else decide (bk a x ≤ KB)

lemma bk_eq (ha : 1 ≤ a) (k j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * a) :
    bk a (2 * a * k + j) = k + 1 := by
  unfold bk
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * a * k := ⟨_, rfl⟩
  have e : 2 * a * k + j + 2 * a - 1 = 2 * a * (k + 1) + (j - 1) := by
    have : 2 * a * (k + 1) = P + 2 * a := by rw [hP]; ring
    rw [this, ← hP]; omega
  rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

lemma coprime_two_of_odd (hao : Odd a) : Nat.Coprime a 2 := by
  have h2 : ¬ 2 ∣ a := by
    have := Nat.odd_iff.mp hao
    omega
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).symm

/-- the even class of `col2` is the c = 1 threshold colouring -/
lemma colE_col2 (hao : Odd a) (ha : 1 ≤ a) :
    colE (col2 a K₁ K₂ KB) = colThr a K₁ K₂ KB := by
  have hcop := coprime_two_of_odd hao
  funext u
  unfold colE col2 colThr
  simp only [hcop.dvd_mul_left]
  have hdm := Nat.div_add_mod u a
  have hmod := Nat.mod_lt u (show 0 < a by omega)
  set q := u / a with hq
  set r := u % a with hr
  obtain ⟨P, hP⟩ : ∃ P, P = a * q := ⟨_, rfl⟩
  rw [← hP] at hdm
  by_cases hr0 : r = 0
  · have hd : a ∣ u := ⟨q, by rw [← hP]; omega⟩
    rw [if_pos hd, if_pos hd]
    have hb : bk a (2 * u) = q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hq0
      · have hu : u = 0 := by
          have : P = 0 := by rw [hP, hq0, mul_zero]
          omega
        rw [hu, hq0]
        unfold bk
        exact Nat.div_eq_of_lt (by omega)
      · have e : 2 * u = 2 * a * (q - 1) + 2 * a := by
          have : 2 * a * (q - 1) + 2 * a = 2 * P := by
            rw [hP]
            have h1 : q - 1 + 1 = q := by omega
            calc 2 * a * (q - 1) + 2 * a = 2 * a * (q - 1 + 1) := by ring
              _ = 2 * (a * q) := by rw [h1]; ring
          omega
        rw [e, bk_eq ha (q - 1) (2 * a) (by omega) le_rfl]
        omega
    rw [hb]
  · have hnd : ¬ a ∣ u := fun h => hr0 (by rw [hr]; exact Nat.mod_eq_zero_of_dvd h)
    rw [if_neg hnd, if_neg hnd]
    have hb : bk a (2 * u) = q + 1 := by
      have e : 2 * u = 2 * a * q + 2 * r := by
        have : 2 * a * q = 2 * P := by rw [hP]; ring
        omega
      rw [e, bk_eq ha q (2 * r) (by omega) (by omega)]
    rw [hb]
    simp only [decide_eq_decide]
    omega

/-- the class-O multiple colour is the threshold colour of its block -/
lemma muO_col2 (hao : Odd a) (ha : 1 ≤ a) {k : ℕ} {ξ : ℝ} (hb : blk a M ξ = k + 1) :
    muO a M (col2 a K₁ K₂ KB) ξ = muS a M (colThr a K₁ K₂ KB) ξ := by
  rw [muO_blk hao hb]
  unfold muS
  rw [hb, fr_colThr_mul ha]
  unfold fr col2
  rw [if_pos (dvd_mul_right a _)]
  have e : a * (2 * k + 1) = 2 * a * k + a := by ring
  rw [e, bk_eq ha k a (by omega) (by omega)]
  simp only [decide_eq_true_eq]

/-- the class-O non-multiples have the threshold colour of their block -/
lemma qO_col2 (hao : Odd a) (ha : 2 ≤ a) {k : ℕ} {ξ : ℝ} (hb : blk a M ξ = k + 1) :
    qO a M (col2 a K₁ K₂ KB) ξ = qS a M (colThr a K₁ K₂ KB) ξ := by
  have ha1 : 1 ≤ a := by omega
  have hao' := Nat.odd_iff.mp hao
  unfold qO qS
  rw [hb, if_neg (Nat.succ_ne_zero k), nonmul_colThr ha]
  simp only [Nat.add_sub_cancel]
  congr 1
  unfold offB
  simp only [Nat.add_sub_cancel]
  have h : ∀ j ∈ (range a).erase (a / 2), fr (colO (col2 a K₁ K₂ KB)) (a * k + j + 1)
      = if k < KB then 1 else 0 := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_range] at hj
    unfold fr colO col2
    have e : 2 * (a * k + j + 1) - 1 = 2 * a * k + (2 * j + 1) := by
      obtain ⟨P, hP⟩ : ∃ P, P = a * k := ⟨_, rfl⟩
      have : 2 * a * k = 2 * P := by rw [hP]; ring
      rw [this, ← hP]; omega
    rw [e]
    have hnd : ¬ a ∣ 2 * a * k + (2 * j + 1) := by
      rw [Nat.dvd_add_right (Dvd.intro_left _ (by ring : 2 * k * a = 2 * a * k))]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · have : 2 * j + 1 = a := by simpa using hc
        exact hj.1 (by omega)
      · nlinarith
    rw [if_neg hnd, bk_eq ha1 k (2 * j + 1) (by omega) (by omega)]
    by_cases hk : k < KB
    · rw [if_pos hk, if_pos (by simp only [decide_eq_true_eq]; omega)]
    · rw [if_neg hk, if_neg (by simp only [decide_eq_true_eq]; omega)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (by simp; omega),
    Finset.card_range, nsmul_eq_mul]
  have hc : ((a - 1 : ℕ) : ℝ) = (a:ℝ) - 1 := by rw [Nat.cast_sub ha1]; simp
  rw [hc]
  split_ifs <;> ring

/-! ## The data are those of `g*` -/

lemma zero_mem_ends (A m : ℕ) : (0:ℝ) ∈ ends A m := ⟨0, by simp⟩

lemma pos_of_not_ends {ξ : ℝ} (h0 : 0 ≤ ξ) (hE : ξ ∉ ends a M) : 0 < ξ :=
  lt_of_le_of_ne h0 (fun h => hE (h ▸ zero_mem_ends a M))

lemma blk_succ (ha : 1 ≤ a) (hM : 1 ≤ M) {ξ : ℝ} (hξ : 0 < ξ) : ∃ k, blk a M ξ = k + 1 :=
  ⟨blk a M ξ - 1, by have := blk_pos ha hM hξ; omega⟩

lemma rhoS_col2 (ha : 1 ≤ a) (hm : 1 ≤ m) (hK₂ : K₂ ≤ m) {ω : ℝ} (hω : 1 < ω) :
    rhoS a (2 * m) (col2 a K₁ K₂ KB) ω = 1 := by
  unfold rhoS fr col2
  rw [if_pos (dvd_mul_right a _)]
  set j := ⌈((2 * m : ℕ) : ℝ) * ω⌉₊ with hj
  have hM0 : (0:ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    push_cast; linarith
  have h1 : ((2 * m : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) * ω := by nlinarith
  have h2 : ((2 * m : ℕ) : ℝ) * ω ≤ j := Nat.le_ceil _
  have h3 : ((2 * m : ℕ) : ℝ) < j := lt_of_lt_of_le h1 h2
  have h4 : 2 * m < j := by exact_mod_cast h3
  have hbk : K₂ < bk a (a * j) := by
    unfold bk
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
    have hmul : a * (2 * K₂ + 1) ≤ a * j := Nat.mul_le_mul_left a (by omega)
    obtain ⟨P, hP⟩ : ∃ P, P = a * K₂ := ⟨_, rfl⟩
    have e1 : (K₂ + 1) * (2 * a) = 2 * P + 2 * a := by rw [hP]; ring
    have e2 : a * (2 * K₂ + 1) = 2 * P + a := by rw [hP]; ring
    rw [e1]; rw [e2] at hmul; omega
  simp only [decide_eq_true_eq]
  rw [if_pos (Or.inr hbk)]

/-! ## Congruence of `J2` off a countable set of nonnegative points -/

lemma RR_congr_pos {r r' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (h : ∀ x ∉ S, 0 ≤ x → r x = r' x) {ω : ℝ} (hω : 0 ≤ ω) : RR r ω = RR r' ω := by
  unfold RR
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hS.ae_notMem volume, (hS.image (fun s => ω - s)).ae_notMem volume]
    with ξ h1 h2 hξ
  rw [Set.uIoc_of_le hω] at hξ
  have h3 : ω - ξ ∉ S := fun hmem => h2 ⟨ω - ξ, hmem, sub_sub_cancel ω ξ⟩
  rw [h ξ h1 hξ.1.le, h (ω - ξ) h3 (by linarith [hξ.2])]

lemma BB_congr_pos {r r' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (h : ∀ x ∉ S, 0 ≤ x → r x = r' x) {ω : ℝ} (hω : 0 ≤ ω) : BB r ω = BB r' ω := by
  unfold BB
  exact RR_congr_pos hS (fun x hx h0 => by rw [h x hx h0]) hω

theorem J2_congr_pos {μ0 q0 μ1 q1 ρ μ0' q0' μ1' q1' ρ' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    {S : Set ℝ} (hS : S.Countable)
    (hμ0 : ∀ x ∉ S, 0 ≤ x → μ0 x = μ0' x) (hq0 : ∀ x ∉ S, 0 ≤ x → q0 x = q0' x)
    (hμ1 : ∀ x ∉ S, 0 ≤ x → μ1 x = μ1' x) (hq1 : ∀ x ∉ S, 0 ≤ x → q1 x = q1' x)
    (hρ : ∀ ω, 1 < ω → ρ ω = ρ' ω) :
    J2 b μ0 q0 μ1 q1 ρ = J2 b μ0' q0' μ1' q1' ρ' := by
  have hr0 : ∀ x ∉ S, 0 ≤ x → rd b μ0 q0 x = rd b μ0' q0' x := by
    intro x hx h0; unfold rd; rw [hμ0 x hx h0, hq0 x hx h0]
  have hr1 : ∀ x ∉ S, 0 ≤ x → rd b μ1 q1 x = rd b μ1' q1' x := by
    intro x hx h0; unfold rd; rw [hμ1 x hx h0, hq1 x hx h0]
  have hb2 : (0:ℝ) ≤ b / 2 := by positivity
  unfold J2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(hS.image (fun s => s / (b / 2))).ae_notMem volume] with ω hω hωI
  rw [Set.uIoc_of_le hb2] at hωI
  have hω0 : 0 ≤ ω := hωI.1.le
  have hω' : b / 2 * ω ∉ S := fun hmem => hω ⟨b / 2 * ω, hmem, by field_simp⟩
  have hbω : 0 ≤ b / 2 * ω := by positivity
  unfold cost2 RR2 BB2
  rw [RR_congr_pos hS hr0 hω0, RR_congr_pos hS hr1 hω0, BB_congr_pos hS hr0 hω0,
    BB_congr_pos hS hr1 hω0]
  split_ifs with h
  · unfold avg; rw [hμ0 _ hω' hbω, hμ1 _ hω' hbω]
  · rw [hρ ω (not_le.mp h)]

/-- **the step data of `col2` are those of the threshold triple** -/
theorem J2_col2 (hao : Odd a) (ha : 3 ≤ a) (hm : 1 ≤ m) (hKB : 1 ≤ KB) (hK₂ : K₂ ≤ m) :
    J2 a (muO a (2 * m) (col2 a K₁ K₂ KB)) (qO a (2 * m) (col2 a K₁ K₂ KB))
        (muS a (2 * m) (colE (col2 a K₁ K₂ KB))) (qS a (2 * m) (colE (col2 a K₁ K₂ KB)))
        (rhoS a (2 * m) (col2 a K₁ K₂ KB))
      = J2 a (muT ((K₁:ℝ) * a / ((2 * m : ℕ) : ℝ)) ((K₂:ℝ) * a / ((2 * m : ℕ) : ℝ)))
          (lowInd ((KB:ℝ) * a / ((2 * m : ℕ) : ℝ)))
          (muT ((K₁:ℝ) * a / ((2 * m : ℕ) : ℝ)) ((K₂:ℝ) * a / ((2 * m : ℕ) : ℝ)))
          (lowInd ((KB:ℝ) * a / ((2 * m : ℕ) : ℝ))) (fun _ => 1) := by
  have ha1 : 1 ≤ a := by omega
  have ha2 : 2 ≤ a := by omega
  have hM : 1 ≤ 2 * m := by omega
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  rw [colE_col2 hao ha1]
  apply J2_congr_pos ha0 (ends_countable a (2 * m))
  · intro x hx h0
    obtain ⟨k, hk⟩ := blk_succ ha1 hM (pos_of_not_ends h0 hx)
    rw [muO_col2 hao ha1 hk, muS_colThr ha1 hM hx]
  · intro x hx h0
    obtain ⟨k, hk⟩ := blk_succ ha1 hM (pos_of_not_ends h0 hx)
    rw [qO_col2 hao ha2 hk, qS_colThr ha2 hM hKB hx]
  · intro x hx _; exact muS_colThr ha1 hM hx
  · intro x hx _; exact qS_colThr ha2 hM hKB hx
  · intro ω hω; exact rhoS_col2 ha1 hm hK₂ hω

/-! ## The discrete `g*` for c = 2 -/

/-- `D₂ = a³ + 2a² − a + 2` as a natural number -/
def D2n (a : ℕ) : ℕ := a ^ 3 + 2 * a ^ 2 + 2 - a

lemma D2n_cast (a : ℕ) : ((D2n a : ℕ) : ℝ) = D2 a := by
  have h : a ≤ a ^ 3 + 2 * a ^ 2 + 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) a
    omega
  unfold D2n D2
  rw [Nat.cast_sub h]; push_cast; ring

lemma two_le_D2n (a : ℕ) : 2 ≤ D2n a := by
  unfold D2n
  have := Nat.le_self_pow (n := 2) (by norm_num) a
  omega

/-- `m = D₂ t`: multiples red in the blocks `k ≤ a²t` and `k > (D₂ − 2)t`, non-multiples in the
  blocks `k ≤ (a² + 2a)t` -/
def colS2 (a t : ℕ) : ℕ → Bool := col2 a (a ^ 2 * t) ((D2n a - 2) * t) ((a ^ 2 + 2 * a) * t)

theorem J2_colS2 (hao : Odd a) (ha : 5 ≤ a) {t : ℕ} (ht : 1 ≤ t) :
    J2 a (muO a (2 * (D2n a * t)) (colS2 a t)) (qO a (2 * (D2n a * t)) (colS2 a t))
        (muS a (2 * (D2n a * t)) (colE (colS2 a t))) (qS a (2 * (D2n a * t)) (colE (colS2 a t)))
        (rhoS a (2 * (D2n a * t)) (colS2 a t))
      ≤ (a:ℝ) / (2 * D2 a) := by
  have hD := two_le_D2n a
  have hm : 1 ≤ D2n a * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hKB : 1 ≤ (a ^ 2 + 2 * a) * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK₂ : (D2n a - 2) * t ≤ D2n a * t := Nat.mul_le_mul_right t (Nat.sub_le _ _)
  unfold colS2
  rw [J2_col2 hao (by omega) hm hKB hK₂]
  have hAr : (5:ℝ) ≤ a := by exact_mod_cast ha
  have hDr : ((D2n a : ℕ) : ℝ) = D2 a := D2n_cast a
  have hDpos : 0 < D2 (a:ℝ) := by unfold D2; nlinarith
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have hDne : D2 (a:ℝ) ≠ 0 := hDpos.ne'
  have htne : (t:ℝ) ≠ 0 := htr.ne'
  have ha0 : (a:ℝ) ≠ 0 := by positivity
  have e1 : ((a ^ 2 * t : ℕ) : ℝ) * a / ((2 * (D2n a * t) : ℕ) : ℝ) = (a:ℝ) ^ 3 / (2 * D2 a) := by
    push_cast; rw [hDr]; field_simp
  have e2 : (((D2n a - 2) * t : ℕ) : ℝ) * a / ((2 * (D2n a * t) : ℕ) : ℝ)
      = (a:ℝ) / 2 * (1 - 2 / D2 a) := by
    rw [Nat.cast_mul, Nat.cast_sub hD]; push_cast; rw [hDr]; field_simp
  have e3 : (((a ^ 2 + 2 * a) * t : ℕ) : ℝ) * a / ((2 * (D2n a * t) : ℕ) : ℝ)
      = ((a:ℝ) ^ 3 + 2 * (a:ℝ) ^ 2) / (2 * D2 a) := by
    push_cast; rw [hDr]; field_simp
  rw [e1, e2, e3]
  exact J2_star_opt (by linarith)

/-- the count of the discrete `g*` for `n = a²D₂t` -/
theorem mono_colS2 (hao : Odd a) (ha : 5 ≤ a) {t : ℕ} (ht : 1 ≤ t) :
    (AxayCZ.monoC a 2 (a * a * (D2n a * t)) (colS2 a t) : ℝ)
      ≤ 4 * ((a * a * (D2n a * t) : ℕ) : ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a)
        + 10 * ((a * a * (D2n a * t) : ℕ) : ℝ) := by
  have hm : 1 ≤ D2n a * t := Nat.one_le_iff_ne_zero.mpr (by have := two_le_D2n a; positivity)
  have h1 := disc_reduction2_rev hao (by omega) hm (colS2 a t)
  have h2 := J2_colS2 hao ha ht
  have hm2 : (0:ℝ) ≤ 8 * ((D2n a * t : ℕ) : ℝ) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hm2
  have hAr : (5:ℝ) ≤ a := by exact_mod_cast ha
  have hDpos : 0 < D2 (a:ℝ) := by unfold D2; nlinarith
  have hA0 : (a:ℝ) ≠ 0 := by positivity
  have hDne : D2 (a:ℝ) ≠ 0 := hDpos.ne'
  have e : 8 * ((D2n a * t : ℕ) : ℝ) ^ 2 * ((a:ℝ) / (2 * D2 a))
      = 4 * ((a * a * (D2n a * t) : ℕ) : ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) := by
    push_cast; field_simp; ring
  have e' : 10 * ((a:ℝ) ^ 2 * ((D2n a * t : ℕ) : ℝ)) = 10 * ((a * a * (D2n a * t) : ℕ) : ℝ) := by
    push_cast; ring
  linarith

/-! ## The upper bound for every `n` -/

/-- **the exact-constant upper bound for c = 2**: for every odd `a ≥ 5` and every `n`,
  `M_{a,2}(n) ≤ 4n²/(a³D₂) + 20n + 4a + 30`, `D₂ = a³ + 2a² − a + 2` -/
theorem MminC_upper_c2_exact (hao : Odd a) (ha : 5 ≤ a) (n : ℕ) :
    (AxayCZ.MminC a 2 n : ℝ) ≤ 4 * (n:ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) + 20 * n + 4 * a + 30 := by
  have hAr : (5:ℝ) ≤ a := by exact_mod_cast ha
  have hA0 : (0:ℝ) < a := by linarith
  have hDpos : 0 < D2 (a:ℝ) := by unfold D2; nlinarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hX : 0 < (a:ℝ) ^ 3 * D2 a := by positivity
  have hD := two_le_D2n a
  have hNpos : 0 < a * a * D2n a := by
    have : 0 < a := by omega
    have : 0 < D2n a := by omega
    positivity
  have hNr : ((a * a * D2n a : ℕ) : ℝ) = (a:ℝ) ^ 2 * D2 a := by
    push_cast; rw [D2n_cast]; ring
  have hmain0 : 0 ≤ 4 * (n:ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) := by positivity
  by_cases hsmall : n ≤ 4 * (a * a * D2n a)
  · -- small `n`: the θ-pairing bound
    have hcop : Nat.Coprime a 2 := coprime_two_of_odd hao
    have h := AxayCZ.MminC_upper_opt (a := a) (c := 2) (by omega) (by norm_num) (by omega) hcop n
    have hs : AxayCZ.sC 2 = 2 := by unfold AxayCZ.sC; norm_num
    rw [hs] at h
    push_cast at h
    have hk : (2 * ((a:ℝ) * (2 * 2 - 2) + 2 ^ 2) / (2 * 2 * (2 * 2 - 2)))
        / (1 + 2 * ((a:ℝ) * (2 * 2 - 2) + 2 ^ 2) / (2 * 2 * (2 * 2 - 2))) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hnr : (n:ℝ) ≤ 4 * ((a:ℝ) ^ 2 * D2 a) := by
      rw [← hNr]; exact_mod_cast hsmall
    have hD2 : D2 (a:ℝ) ≤ 2 * (a:ℝ) ^ 3 := by unfold D2; nlinarith
    have hbase0 : 0 ≤ (2:ℝ) * (2 * 2 - 2) * 2 ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by positivity
    have hb1 : (2:ℝ) * (2 * 2 - 2) * 2 ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6)
        * ((2 * ((a:ℝ) * (2 * 2 - 2) + 2 ^ 2) / (2 * 2 * (2 * 2 - 2)))
          / (1 + 2 * ((a:ℝ) * (2 * 2 - 2) + 2 ^ 2) / (2 * 2 * (2 * 2 - 2))))
        ≤ (2:ℝ) * (2 * 2 - 2) * 2 ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) := by
      have hk0 : 0 ≤ (2 * ((a:ℝ) * (2 * 2 - 2) + 2 ^ 2) / (2 * 2 * (2 * 2 - 2)))
          / (1 + 2 * ((a:ℝ) * (2 * 2 - 2) + 2 ^ 2) / (2 * 2 * (2 * 2 - 2))) := by positivity
      nlinarith
    have hb2 : (2:ℝ) * (2 * 2 - 2) * 2 ^ 3 * (n:ℝ) ^ 2 / (8 * (a:ℝ) ^ 6) ≤ 8 * n := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (n:ℝ) ^ 2 ≤ (n:ℝ) * (8 * (a:ℝ) ^ 5) := by
        have : 4 * ((a:ℝ) ^ 2 * D2 a) ≤ 8 * (a:ℝ) ^ 5 := by nlinarith
        nlinarith
      have h5 : (8:ℝ) * (a:ℝ) ^ 5 * 4 ≤ 8 * (8 * (a:ℝ) ^ 6) := by nlinarith [pow_pos hA0 5]
      nlinarith
    have hb3 : (2:ℝ) ^ 3 * n / (a:ℝ) ^ 3 ≤ n := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (by norm_num) hAr 3]
    have hb4 : 14 * (2:ℝ) ^ 2 * n / (a:ℝ) ^ 2 ≤ 3 * n := by
      rw [div_le_iff₀ (by positivity)]
      have h25 : (25:ℝ) ≤ (a:ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h25 hn0]
    linarith
  · -- large `n`: round up to a multiple of `a²D₂` and use the discrete `g*`
    rw [not_le] at hsmall
    set N := a * a * D2n a with hN
    obtain ⟨q, hq⟩ : ∃ q, n / N = q := ⟨_, rfl⟩
    have hdm := Nat.div_add_mod n N
    have hmod := Nat.mod_lt n hNpos
    rw [hq] at hdm
    obtain ⟨r, hr⟩ : ∃ r, n % N = r := ⟨_, rfl⟩
    rw [hr] at hdm hmod
    set t := q + 1 with ht
    have ht1 : 1 ≤ t := by omega
    have e : a * a * (D2n a * t) = N * q + N := by rw [ht, hN]; ring
    have hn' : n ≤ a * a * (D2n a * t) := by omega
    have hn'2 : a * a * (D2n a * t) ≤ n + N := by omega
    have h1 : (AxayCZ.MminC a 2 n : ℝ) ≤ AxayCZ.monoC a 2 n (colS2 a t) := by
      exact_mod_cast AxayCZ.MminC_le a 2 n (colS2 a t)
    have h2 : (AxayCZ.monoC a 2 n (colS2 a t) : ℝ)
        ≤ AxayCZ.monoC a 2 (a * a * (D2n a * t)) (colS2 a t) := by
      exact_mod_cast monoC_mono a 2 hn' (colS2 a t)
    have h3 := mono_colS2 hao ha ht1
    set n' := a * a * (D2n a * t) with hn'def
    have hr' : (n':ℝ) ≤ n + N := by exact_mod_cast hn'2
    have hNn : 4 * (N:ℝ) < n := by exact_mod_cast hsmall
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have hn'0 : (0:ℝ) ≤ n' := Nat.cast_nonneg n'
    have h_sq : (n':ℝ) ^ 2 ≤ ((n:ℝ) + N) ^ 2 := pow_le_pow_left₀ hn'0 hr' 2
    have h_div : 4 * (n':ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) ≤ 4 * ((n:ℝ) + N) ^ 2 / ((a:ℝ) ^ 3 * D2 a) :=
      div_le_div_of_nonneg_right (by linarith) hX.le
    have h_exp : 4 * ((n:ℝ) + N) ^ 2 / ((a:ℝ) ^ 3 * D2 a)
        = 4 * (n:ℝ) ^ 2 / ((a:ℝ) ^ 3 * D2 a) + 4 * (2 * n + N) / a := by
      rw [hNr]; field_simp; ring
    have h_small : 4 * (2 * (n:ℝ) + N) / a ≤ 2 * n := by
      rw [div_le_iff₀ hA0]
      nlinarith [mul_le_mul_of_nonneg_left hAr hn0]
    linarith

end AxayC2
