/-
  AxayCZ.EvenNearCoarse — **every near-optimal colouring (even c) has the coarse pair structure.**
  For even `c = 2h` coprime to `a ≥ 2³⁰ c⁷`, if the strengthened even ledger is within a factor
  `1 + ζ` of the sharp constant (`ζ (c − 1) ≤ 1/100`), then the self classes have a threshold
  `B` (red first, or blue first after a global colour swap) with `2B ≤ 1.05`, every pair pays
  `Λ² c LPe ≤ 11/10`, and every residue pair has the coarse structure: one member nearly red on
  `[0, 3/4]`, the other with blue `≥ 1/(96Λ)` near 0 and nearly blue on `[0, 1]`.
-/
import AxayCZ.AllCEvenNear
import AxayCZ.PairCoarseE

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the coarse structure of an even pair -/
def CoarsePE (Λ e B d Pm : ℝ) (rj rk : ℝ → ℝ) : Prop :=
  (1 / (96 * Λ) ≤ 2 * B / Λ - Q rk (2 * B / Λ)
      ∧ 3 / 4 - Q rj (3 / 4) ≤ 2 * (2 * B / Λ) + 2 * e + 24 * Pm / Λ
      ∧ Q rk 1 ≤ 2 * d + 4 * e + 5 * (2 * B / Λ) + (5 / 2 + 24 * Pm) / Λ)
    ∨ (1 / (96 * Λ) ≤ 2 * B / Λ - Q rj (2 * B / Λ)
      ∧ 3 / 4 - Q rk (3 / 4) ≤ 2 * (2 * B / Λ) + 2 * e + 24 * Pm / Λ
      ∧ Q rj 1 ≤ 2 * d + 4 * e + 5 * (2 * B / Λ) + (5 / 2 + 24 * Pm) / Λ)

lemma LPe_comm (Λ c : ℝ) (μj μk ν r0 r1 rj rk : ℝ → ℝ) :
    LPe Λ c μj μk ν r0 r1 rj rk = LPe Λ c μk μj ν r0 r1 rk rj := by
  unfold LPe costPe
  congr 1; funext ω
  rw [RRx_comm rj rk, BBx_comm rj rk, add_comm (μj (Λ * ω)) (μk (Λ * ω))]
  congr 2; ring

/-- the self-class cost bound at near-optimality -/
lemma near_arith_e {c h Λ ζ τ J S : ℝ} (hch : c = 2 * h) (hh : 1 ≤ h) (hΛ0 : 0 < Λ)
    (hζ0 : 0 ≤ ζ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 12)
    (hN : (2 / h) * J + S ≤ (1 + ζ) * (4 * c - 4) / (8 * c * Λ ^ 2))
    (hS : (h - 1) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2)) ≤ S) :
    4 * (Λ ^ 2 * J) ≤ (1 + ζ * (c - 1) + 12 * c * τ) / 2 := by
  have hh0 : 0 < h := by linarith
  have hc0 : 0 < c := by linarith
  have hwt : (2 / h) = 4 / c := by rw [hch]; field_simp; ring
  rw [hwt] at hN
  have k2 : (4 / c) * J + (h - 1) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2))
      ≤ (1 + ζ) * (4 * c - 4) / (8 * c * Λ ^ 2) := by linarith
  have hG : 0 < c * Λ ^ 2 := by positivity
  have k3 := mul_le_mul_of_nonneg_right k2 hG.le
  have e1 : ((4 / c) * J + (h - 1) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2))) * (c * Λ ^ 2)
      = 4 * (Λ ^ 2 * J) + (h - 1) * (1 - 6 * τ) ^ 2 := by field_simp
  have e2 : (1 + ζ) * (4 * c - 4) / (8 * c * Λ ^ 2) * (c * Λ ^ 2) = (1 + ζ) * (c - 1) / 2 := by
    field_simp; ring
  rw [e1, e2] at k3
  have hhτ : (h - 1) * (1 - 12 * τ) ≤ (h - 1) * (1 - 6 * τ) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
  have e3 : (h - 1) * (1 - 12 * τ) = (h - 1) - 6 * (c * τ) + 12 * τ := by rw [hch]; ring
  have e4 : (1 + ζ) * (c - 1) / 2 = (c - 1) / 2 + ζ * (c - 1) / 2 := by ring
  rw [hch] at e4 ⊢
  nlinarith

/-- each pair's cost at near-optimality -/
lemma near_arith_e2 {c h Λ ζ τ J S L : ℝ} (hch : c = 2 * h) (hh2 : 2 ≤ h) (hΛ0 : 0 < Λ)
    (hζ : ζ * (c - 1) ≤ 1 / 100) (hτ0 : 0 ≤ τ) (hτc : 256 * c ^ 2 * τ ≤ 1)
    (hN : (2 / h) * J + S ≤ (1 + ζ) * (4 * c - 4) / (8 * c * Λ ^ 2))
    (hJ0 : (1 - τ) / (8 * Λ ^ 2) ≤ J)
    (hSL : L + (h - 2) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2)) ≤ S) :
    Λ ^ 2 * (c * L) ≤ 11 / 10 := by
  have hh0 : 0 < h := by linarith
  have hc0 : 0 < c := by linarith
  have hwt : (2 / h) = 4 / c := by rw [hch]; field_simp; ring
  rw [hwt] at hN
  have kJ := mul_le_mul_of_nonneg_left hJ0 (show (0:ℝ) ≤ 4 / c by positivity)
  have k2 : (4 / c) * ((1 - τ) / (8 * Λ ^ 2)) + L + (h - 2) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2))
      ≤ (1 + ζ) * (4 * c - 4) / (8 * c * Λ ^ 2) := by linarith
  have hG : 0 < c * Λ ^ 2 := by positivity
  have k3 := mul_le_mul_of_nonneg_right k2 hG.le
  have e1 : ((4 / c) * ((1 - τ) / (8 * Λ ^ 2)) + L + (h - 2) * ((1 - 6 * τ) ^ 2 / (c * Λ ^ 2)))
      * (c * Λ ^ 2) = (1 - τ) / 2 + Λ ^ 2 * (c * L) + (h - 2) * (1 - 6 * τ) ^ 2 := by
    field_simp; ring
  have e2 : (1 + ζ) * (4 * c - 4) / (8 * c * Λ ^ 2) * (c * Λ ^ 2) = (1 + ζ) * (c - 1) / 2 := by
    field_simp; ring
  rw [e1, e2] at k3
  have hcτ : c * τ ≤ 1 / 512 := by
    have : 256 * c * (c * τ) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hc0.le hτ0]
  have hhτ : (h - 2) * (1 - 12 * τ) ≤ (h - 2) * (1 - 6 * τ) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
  have e3 : (h - 2) * (1 - 12 * τ) = (h - 2) - 6 * (c * τ) + 24 * τ := by rw [hch]; ring
  have e4 : (1 + ζ) * (c - 1) / 2 = (c - 1) / 2 + ζ * (c - 1) / 2 := by ring
  rw [hch] at e4
  have hτs : τ ≤ 1 / 1024 := by nlinarith
  nlinarith

/-- the floor of all pairs -/
lemma pair_floor_sum {h : ℕ} (L X : ℕ → ℝ) {P : ℝ} (hP : ∀ j ∈ Finset.Ico 1 h, P ≤ L j)
    (hX : ∀ j ∈ Finset.Ico 1 h, 0 ≤ X j) (hh : 1 ≤ h) :
    ((h:ℝ) - 1) * P ≤ ∑ j ∈ Finset.Ico 1 h, (L j + X j) := by
  have hc := Finset.card_nsmul_le_sum (Finset.Ico 1 h) (fun j => L j + X j) P
    (fun i hi => by linarith [hP i hi, hX i hi])
  rw [nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hh] at hc
  simpa using hc

/-- one pair plus the floor of the others -/
lemma pair_one_sum {h : ℕ} (L X : ℕ → ℝ) {P : ℝ} (hP : ∀ j ∈ Finset.Ico 1 h, P ≤ L j)
    (hX : ∀ j ∈ Finset.Ico 1 h, 0 ≤ X j) {j0 : ℕ} (hj0 : j0 ∈ Finset.Ico 1 h) :
    L j0 + ((h:ℝ) - 2) * P ≤ ∑ j ∈ Finset.Ico 1 h, (L j + X j) := by
  have e := Finset.add_sum_erase (Finset.Ico 1 h) (fun j => L j + X j) hj0
  have hc := Finset.card_nsmul_le_sum ((Finset.Ico 1 h).erase j0) (fun j => L j + X j) P
    (fun i hi => by
      have hi' := Finset.mem_of_mem_erase hi
      linarith [hP i hi', hX i hi'])
  rw [nsmul_eq_mul, Finset.card_erase_of_mem hj0] at hc
  have hj := Finset.mem_Ico.mp hj0
  have hce : (((Finset.Ico 1 h).card - 1 : ℕ) : ℝ) = (h:ℝ) - 2 := by
    rw [Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp; ring
  rw [hce] at hc
  have := hX j0 hj0
  linarith

/-- the orientation splits onto one member, on the wider window `[0, 2B/Λ]` -/
lemma orient_split {Λ B e : ℝ} {rj rk : ℝ → ℝ} (hj : Col rj) (hk : Col rk) (hΛ0 : 0 < Λ)
    (h4e : 4 * e ≤ B) (he0 : 0 ≤ e) (hB1 : B ≤ 1)
    (k : 1 / 10 ≤ Λ ^ 2 * ((((B - 4 * e) / Λ - Q rj ((B - 4 * e) / Λ))
        + ((B - 4 * e) / Λ - Q rk ((B - 4 * e) / Λ))) * ((B - 4 * e) / Λ))) :
    1 / (96 * Λ) ≤ 2 * B / Λ - Q rk (2 * B / Λ) ∨ 1 / (96 * Λ) ≤ 2 * B / Λ - Q rj (2 * B / Λ) := by
  have hσ0 : 0 ≤ (B - 4 * e) / Λ := div_nonneg (by linarith) hΛ0.le
  have hσ2 : (B - 4 * e) / Λ ≤ 2 * B / Λ := div_le_div_of_nonneg_right (by linarith) hΛ0.le
  have bj0 : 0 ≤ (B - 4 * e) / Λ - Q rj ((B - 4 * e) / Λ) := by have := Q_le hj hσ0; linarith
  have bk0 : 0 ≤ (B - 4 * e) / Λ - Q rk ((B - 4 * e) / Λ) := by have := Q_le hk hσ0; linarith
  have hΛσ : Λ * ((B - 4 * e) / Λ) ≤ 1 := by
    rw [mul_div_cancel₀ _ hΛ0.ne']; linarith
  set bs := ((B - 4 * e) / Λ - Q rj ((B - 4 * e) / Λ)) + ((B - 4 * e) / Λ - Q rk ((B - 4 * e) / Λ))
    with hbs
  have hbs0 : 0 ≤ bs := by linarith
  have k2 : Λ ^ 2 * (bs * ((B - 4 * e) / Λ)) ≤ Λ * bs := by
    have e : Λ ^ 2 * (bs * ((B - 4 * e) / Λ)) = (Λ * bs) * (Λ * ((B - 4 * e) / Λ)) := by ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) hΛσ
  have k3 : 1 / (48 * Λ) ≤ bs := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have mj := blue_mono hj hσ2
  have mk := blue_mono hk hσ2
  have hsplit : 1 / (96 * Λ) + 1 / (96 * Λ) = 1 / (48 * Λ) := by field_simp; ring
  by_contra hc
  push Not at hc
  linarith [hc.1, hc.2]

/-- an oriented near-optimal even pair has the coarse structure -/
lemma coarse_of_orient {c : ℝ} {μj μk ν rc rh rj rk : ℝ → ℝ} (hc2 : 2 ≤ c) (hμj : Col μj)
    (hμk : Col μk) (hν : Col ν) (hc : Col rc) (hrh : Col rh) (hj : Col rj) (hk : Col rk)
    {Λ B e : ℝ} (hΛ : 10000 ≤ Λ) (hB : 499 / 1000 ≤ B) (h2B : 2 * B ≤ 1 + 1 / 20) (he0 : 0 ≤ e)
    (he : e ≤ 1 / 1000) (hS1 : B - Q rc B ≤ e) (hS2 : Q rc (2 * B) - Q rc B ≤ e)
    (hLP : Λ ^ 2 * (c * LPe Λ c μj μk ν rc rh rj rk) ≤ 11 / 10)
    (hor : 1 / (96 * Λ) ≤ 2 * B / Λ - Q rk (2 * B / Λ)
      ∨ 1 / (96 * Λ) ≤ 2 * B / Λ - Q rj (2 * B / Λ)) :
    CoarsePE Λ e B (max (2 * B - 1) (1 - 2 * B)) (11 / 10) rj rk := by
  have hΛ0 : 0 < Λ := by linarith
  have hσ0 : 0 ≤ 2 * B / Λ := div_nonneg (by linarith) hΛ0.le
  have hσs : 2 * B / Λ ≤ 1 / 1000 := by
    rw [div_le_iff₀ hΛ0]; linarith
  have hiΛ : 2 / Λ ≤ 1 / 1000 := by
    rw [div_le_iff₀ hΛ0]; linarith
  have hm2 : max (2 * B - 1) (1 - 2 * B) ≤ 1 / 20 := max_le (by linarith) (by linarith)
  have hd1 : 2 * B - 1 ≤ max (2 * B - 1) (1 - 2 * B) := le_max_left _ _
  have hd2 : 1 - 2 * B ≤ max (2 * B - 1) (1 - 2 * B) := le_max_right _ _
  rcases hor with hk' | hj'
  · left
    exact ⟨hk', pair_oriented_e hc2 hμj hμk hν hc hrh hj hk hΛ0 (by linarith) he0 hσ0 hS1 hS2
      hLP (by norm_num) hk' hd1 hd2 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)⟩
  · right
    rw [LPe_comm] at hLP
    exact ⟨hj', pair_oriented_e hc2 hμk hμj hν hc hrh hk hj hΛ0 (by linarith) he0 hσ0 hS1 hS2
      hLP (by norm_num) hj' hd1 hd2 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)⟩


set_option maxHeartbeats 8000000 in
/-- **every near-optimal even colouring has the coarse pair structure** -/
theorem even_near_coarse {a c h m : ℕ} (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh : 1 ≤ h)
    (ha : 2 ^ 30 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ * ((c:ℝ) - 1) ≤ 1 / 100)
    (hN : (2 / (h:ℝ)) * AxayCK.JK (a:ℝ) ((a:ℝ) / c) (muC a c c (c * m) col) (qC a c c (c * m) col)
          (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col)
        + ∑ j ∈ Finset.Ico 1 h, LPe2 ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
          (muC a c c (c * m) col) (muC a c h (c * m) col)
        ≤ (1 + ζ) * (4 * c - 4) / (8 * c * ((a:ℝ) / c) ^ 2)) :
    ∃ B e : ℝ, 49 / 100 ≤ B - 5 * e ∧ 0 ≤ e ∧ 40 * e ≤ B ∧ B ≤ (a:ℝ) / c / 16
      ∧ 2 * B ≤ 1 + 1 / 20
      ∧ (2 * (B - 5 * e)) ^ 2 ≤ (1 + ζ * ((c:ℝ) - 1) + 12 * c * (2 ^ 22 * (c:ℝ) ^ 5 / a))
          * (1 + a / (2 * ((a:ℝ) / c) ^ 2))
      ∧ 1 - 2 * B ≤ 2 ^ 22 * (c:ℝ) ^ 5 / a / 2 ∧ e ≤ 2 ^ 22 * (c:ℝ) ^ 5 / a / 1000
      ∧ (∀ j ∈ Finset.Ico 1 h, ((a:ℝ) / c) ^ 2 * (c * LPe ((a:ℝ) / c) c (muC a c j (c * m) col)
          (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
          (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) ≤ 11 / 10)
      ∧ ((B - Q (rC a c c (c * m) col) B ≤ e
            ∧ Q (rC a c c (c * m) col) (2 * B) - Q (rC a c c (c * m) col) B ≤ e
            ∧ B - Q (rC a c h (c * m) col) B ≤ e
            ∧ Q (rC a c h (c * m) col) (2 * B) - Q (rC a c h (c * m) col) B ≤ e
            ∧ ∀ j ∈ Finset.Ico 1 h, CoarsePE ((a:ℝ) / c) e B (max (2 * B - 1) (1 - 2 * B)) (11 / 10)
              (rC a c j (c * m) col) (rC a c (c - j) (c * m) col))
        ∨ (Q (rC a c c (c * m) col) B ≤ e
            ∧ B - (Q (rC a c c (c * m) col) (2 * B) - Q (rC a c c (c * m) col) B) ≤ e
            ∧ Q (rC a c h (c * m) col) B ≤ e
            ∧ B - (Q (rC a c h (c * m) col) (2 * B) - Q (rC a c h (c * m) col) B) ≤ e
            ∧ ∀ j ∈ Finset.Ico 1 h, CoarsePE ((a:ℝ) / c) e B (max (2 * B - 1) (1 - 2 * B)) (11 / 10)
              (fun x => 1 - rC a c j (c * m) col x) (fun x => 1 - rC a c (c - j) (c * m) col x))) := by
  have hc2n : 2 ≤ c := by omega
  have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc2n
  have hch' : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have har7 : (2:ℝ) ^ 30 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha
  have hc0 : (0:ℝ) < c := by linarith
  have hc75 : (c:ℝ) ^ 5 ≤ (c:ℝ) ^ 7 := by
    have e7 : (c:ℝ) ^ 7 = (c:ℝ) ^ 5 * c ^ 2 := by ring
    have h1 : (1:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
    rw [e7]
    calc (c:ℝ) ^ 5 = (c:ℝ) ^ 5 * 1 := by ring
      _ ≤ (c:ℝ) ^ 5 * c ^ 2 := mul_le_mul_of_nonneg_left h1 (pow_pos hc0 5).le
  have har : (2:ℝ) ^ 26 * (c:ℝ) ^ 5 ≤ a := by nlinarith [pow_pos hc0 5]
  have hca : c ≤ a := by
    have : c ≤ c ^ 7 := Nat.le_self_pow (by norm_num) c
    have : c ^ 7 ≤ 2 ^ 30 * c ^ 7 := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨hτ0, hτ16, hτΛ, hτa, hΛbig, haΛ⟩ := even_sizes hcr har
  set Λ : ℝ := (a:ℝ) / c with hΛ
  set τ : ℝ := 2 ^ 22 * (c:ℝ) ^ 5 / a with hτ
  set K : ℝ := (c:ℝ) - 1 with hK
  have ha0 : (0:ℝ) < a := by rw [haΛ]; positivity
  have hc4 : (16:ℝ) ≤ (c:ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hcr 4; norm_num at this; linarith
  have hc3' : (8:ℝ) ≤ (c:ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hcr 3; norm_num at this; linarith
  have hc54 : (c:ℝ) ^ 4 ≤ (c:ℝ) ^ 5 := by
    have e : (c:ℝ) ^ 5 = c * (c:ℝ) ^ 4 := by ring
    rw [e]; nlinarith
  have hc34 : (c:ℝ) ^ 3 ≤ (c:ℝ) ^ 4 := by
    have e : (c:ℝ) ^ 4 = c * (c:ℝ) ^ 3 := by ring
    rw [e]; nlinarith
  have hc13 : (c:ℝ) ≤ (c:ℝ) ^ 3 := by
    have e : (c:ℝ) ^ 3 = c * (c:ℝ) ^ 2 := by ring
    rw [e]; nlinarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛbig
  have hK1 : 1 ≤ K := by linarith
  have hKc : K ≤ c := by linarith
  have hKc3 : 28 * (2 * K) ≤ 2 ^ 22 * (c:ℝ) ^ 3 := by nlinarith
  have hτc : 256 * (c:ℝ) ^ 2 * τ ≤ 1 := by
    have e : 256 * (c:ℝ) ^ 2 * τ * a = 2 ^ 30 * (c:ℝ) ^ 7 := by
      rw [show 256 * (c:ℝ) ^ 2 * τ * a = 256 * (c:ℝ) ^ 2 * (τ * a) by ring, hτa]; ring
    by_contra hc; push Not at hc
    have : a < 256 * (c:ℝ) ^ 2 * τ * a := by nlinarith
    linarith
  have hc2 : (4:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have hτs : τ ≤ 1 / 1024 := by nlinarith
  set ε : ℝ := τ / (65536 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * K = τ / 65536 := by rw [hε]; field_simp
  have hεle : ε ≤ ε * K := le_mul_of_one_le_right hε0.le hK1
  have hΛε : Λ * ε = 64 * (c:ℝ) ^ 4 / K := by
    have e : Λ * ε = τ * Λ / (65536 * K) := by rw [hε]; ring
    rw [e, hτΛ]; field_simp; ring
  have hΛε4 : 32 * (c:ℝ) ^ 3 ≤ Λ * ε := by
    rw [hΛε, le_div_iff₀ (by linarith)]; nlinarith
  have hτΛ2 : τ * Λ ^ 2 = 2 ^ 22 * (c:ℝ) ^ 3 * a := by
    rw [haΛ]; have : τ * Λ ^ 2 = (τ * Λ) * Λ := by ring
    rw [this, hτΛ]; ring
  have hΛ2 : 2 ^ 52 * (c:ℝ) ^ 8 ≤ Λ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hΛbig 2; nlinarith
  have hΛ4K : 2048 * (2 * K) * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    rw [haΛ]
    have e : 2048 * (2 * K) * ((c:ℝ) * Λ) ^ 2 = (4096 * K * (c:ℝ) ^ 2) * Λ ^ 2 := by ring
    have e2 : Λ ^ 4 = Λ ^ 2 * Λ ^ 2 := by ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 4096 * K * (c:ℝ) ^ 2 ≤ 4096 * (c:ℝ) ^ 3 := by nlinarith
    nlinarith
  have hΛ4 : 2048 * (a:ℝ) ^ 2 ≤ Λ ^ 4 := by
    have : 2048 * (a:ℝ) ^ 2 ≤ 2048 * (2 * K) * (a:ℝ) ^ 2 := by nlinarith
    linarith
  have hKm : 2 * (2 * K) ≤ Λ * min (1 / 2048 : ℝ) (τ / 16) := by
    rcases min_cases (1 / 2048 : ℝ) (τ / 16) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
    · nlinarith
    · have : Λ * (τ / 16) = 2 ^ 18 * (c:ℝ) ^ 4 := by
        have : Λ * (τ / 16) = τ * Λ / 16 := by ring
        rw [this, hτΛ]; ring
      rw [this]; nlinarith
  have hΛτK : 2 * K * (a:ℝ) ≤ τ * Λ ^ 2 := by
    rw [hτΛ2]; exact mul_le_mul_of_nonneg_right (by nlinarith) ha0.le
  have hΛεK : 4 * (2 * K) ≤ (Λ * ε) ^ 2 := by
    have h1 : (32 * (c:ℝ) ^ 3) ^ 2 ≤ (Λ * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hΛε4 2
    nlinarith
  have hΛa : 2 * Λ ≤ a := by rw [haΛ]; nlinarith
  have hΛτ : 4 * (a:ℝ) ≤ τ * Λ ^ 2 := by rw [hτΛ2]; nlinarith
  have ha12 : (12:ℝ) ≤ a := by nlinarith
  have hΛ8 : (8:ℝ) ≤ Λ := by nlinarith
  have haΛ1000 : 1000 * (a:ℝ) ≤ Λ ^ 2 := by
    rw [haΛ]; have : 1000 * (c:ℝ) ≤ Λ := by nlinarith
    nlinarith
  have hκ8 : 4 * (a:ℝ) ≤ Λ ^ 2 := by linarith
  have hετ : ε ≤ τ / 400 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hε2 : ε ≤ 1 / 65536 := by rw [hε, div_le_iff₀ (by positivity)]; nlinarith
  have hμc := col_muC a c c (c * m) col
  have hqc := col_qC hco (by omega) le_rfl hca ha2 (c * m) col
  have hμh := col_muC a c h (c * m) col
  have hqh := col_qC hco hh (by omega) hca ha2 (c * m) col
  have hν := col_ccG a c m col
  have hD := AxayCK.asymptotic_lower_c2K_SεB (K := 2 * K) (by linarith) hτ0 (by linarith) hε0
    hετ hε2 (by nlinarith) hΛa hΛτ hΛ4 hΛ4K hKm hΛτK hΛεK hμc hqc hμh hqh hν
  set JKv := AxayCK.JK (a:ℝ) Λ (muC a c c (c * m) col) (qC a c c (c * m) col)
    (muC a c h (c * m) col) (qC a c h (c * m) col) (ccG a c m col) with hJKv
  have hc1 : (1:ℝ) ≤ c := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hcol : ∀ j ∈ Finset.Ico 1 h, Col (muC a c j (c * m) col) ∧ Col (qC a c j (c * m) col)
      ∧ Col (muC a c (c - j) (c * m) col) ∧ Col (qC a c (c - j) (c * m) col) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨col_muC a c j (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col,
      col_muC a c (c - j) (c * m) col, col_qC hco (by omega) (by omega) hca ha2 (c * m) col⟩
  have hrcc : Col (rC a c c (c * m) col) := col_rC hco (by omega) le_rfl hca ha2 (c * m) col
  have hrch : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 (c * m) col
  -- split the strengthened ledger into the old pair cost and the cross term
  let L : ℕ → ℝ := fun j => LPe Λ c (muC a c j (c * m) col) (muC a c (c - j) (c * m) col)
    (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j (c * m) col)
    (rC a c (c - j) (c * m) col)
  let X : ℕ → ℝ := fun j => ∫ ω in (0:ℝ)..Λ, exE Λ c (muC a c c (c * m) col)
    (muC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col) ω
  have hsplit : ∀ j ∈ Finset.Ico 1 h, LPe2 Λ c (muC a c j (c * m) col)
      (muC a c (c - j) (c * m) col) (ccG a c m col) (rC a c c (c * m) col)
      (rC a c h (c * m) col) (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)
      (muC a c c (c * m) col) (muC a c h (c * m) col) = L j + X j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    unfold LPe2
    exact intervalIntegral.integral_add
      (ii_costPe (Λ := Λ) hc1 h1 h3 hν hrcc hrch (Col.rd ha1 h1 h2) (Col.rd ha1 h3 h4) le_rfl hΛ0.le)
      (ii_exE (Λ := Λ) hc1 hμc hμh (Col.rd ha1 h1 h2) (Col.rd ha1 h3 h4) le_rfl hΛ0.le)
  rw [Finset.sum_congr rfl hsplit] at hN
  have hX0 : ∀ j ∈ Finset.Ico 1 h, 0 ≤ X j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    exact intervalIntegral.integral_nonneg hΛ0.le (fun ω hω =>
      exE_nonneg hc1 hμc hμh (Col.rd ha1 h1 h2) (Col.rd ha1 h3 h4) hω.1)
  have hL0 : ∀ j ∈ Finset.Ico 1 h, 0 ≤ L j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    exact LPe_nonneg hc1 h1 h3 hν hrcc hrch (Col.rd ha1 h1 h2) (Col.rd ha1 h3 h4) hΛ0.le
  have hgoal_pos : 0 < 8 * (c:ℝ) * Λ ^ 2 := by positivity
  have hwt : (2 / (h:ℝ)) = 4 / c := by rw [hch']; field_simp; ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico 1 h, (L j + X j) :=
    Finset.sum_nonneg (fun j hj => add_nonneg (hL0 j hj) (hX0 j hj))
  rcases hD with hbig | ⟨hJ, hS⟩
  · exfalso
    have k1 : (4 / (c:ℝ)) * (2 * K * (1 - τ) / (8 * Λ ^ 2)) ≤ (4 / (c:ℝ)) * JKv :=
      mul_le_mul_of_nonneg_left hbig (by positivity)
    have e : (4 / (c:ℝ)) * (2 * K * (1 - τ) / (8 * Λ ^ 2))
        = 2 * (1 - τ) * (4 * c - 4) / (8 * c * Λ ^ 2) := by
      rw [hK]; field_simp
    rw [e] at k1
    rw [hwt] at hN
    have k2 : 2 * (1 - τ) * (4 * c - 4) / (8 * c * Λ ^ 2) ≤ (1 + ζ) * (4 * c - 4) / (8 * c * Λ ^ 2) := by
      linarith
    rw [div_le_div_iff_of_pos_right hgoal_pos] at k2
    have hζ1 : ζ ≤ 1 / 100 := by nlinarith
    nlinarith
  -- the structured branch: common size facts
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have habig : (100000:ℝ) ≤ a := by
    have h7 : (1:ℝ) ≤ (c:ℝ) ^ 7 := one_le_pow₀ (by linarith)
    calc (100000:ℝ) ≤ 2 ^ 30 * 1 := by norm_num
      _ ≤ 2 ^ 30 * (c:ℝ) ^ 7 := by gcongr
      _ ≤ a := har7
  have hεs : ε ≤ τ / 65536 := by linarith
  have hsm : 10 * ε + 1 / (a:ℝ) ≤ 1 / 2000 := by
    have : 1 / (a:ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) habig
    linarith
  have h2εK : (2 * ε) * (2 * K) ≤ τ / 400 := by
    rw [show (2 * ε) * (2 * K) = 4 * (ε * K) by ring, hεK]; linarith
  have hs1' : 160 * (2 * K) ≤ τ * Λ := by rw [hτΛ]; linarith
  have hs2' : 400 * (2 * K) ≤ τ * a := by rw [hτa]; linarith
  have hs3' : 28 * (2 * K) * (a:ℝ) ≤ τ * Λ ^ 2 := by
    rw [hτΛ2]; have := mul_le_mul_of_nonneg_right hKc3 ha0.le; linarith
  have hs4' : 2 * (2 * K) + 1 ≤ Λ := by linarith
  have hs5' : Λ * (2 * K) ≤ 3 * (a:ℝ) := by
    rw [haΛ]
    have := mul_le_mul_of_nonneg_left (show 2 * K ≤ 3 * (c:ℝ) by linarith) hΛ0.le
    linarith
  have hfin : ∀ {B : ℝ}, (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B →
      499 / 1000 ≤ B ∧ (1 - 12 * (2 * ε)) * (1 / 2 - τ / 8) ≤ B
        ∧ 0 ≤ 2 * (5 * ε * B) + B / a ∧ 40 * (2 * (5 * ε * B) + B / a) ≤ B
        ∧ 49 / 100 ≤ B - 5 * (2 * (5 * ε * B) + B / a) := by
    intro B hB1
    have hε1 : 12 * ε ≤ 1 / 5000 := by linarith
    have hτ1 : τ / 8 ≤ 1 / 8192 := by linarith
    have hm := mul_le_mul (show 1 - 1 / 5000 ≤ 1 - 12 * ε by linarith)
      (show 1 / 2 - 1 / 8192 ≤ 1 / 2 - τ / 8 by linarith) (by norm_num) (by linarith)
    have hB499 : 499 / 1000 ≤ B := by norm_num at hm; linarith
    have hB0 : 0 < B := by linarith
    have hek : 2 * (5 * ε * B) + B / a = B * (10 * ε + 1 / a) := by field_simp; ring
    have hx := mul_le_mul_of_nonneg_left hsm hB0.le
    have hm2 := mul_le_mul_of_nonneg_right (show 1 - 12 * (2 * ε) ≤ 1 - 12 * ε by linarith)
      (show (0:ℝ) ≤ 1 / 2 - τ / 8 by linarith)
    refine ⟨hB499, le_trans hm2 hB1, by positivity, ?_, ?_⟩
    · rw [hek]; linarith
    · rw [hek]; linarith

  have hcτ : (c:ℝ) * τ ≤ 1 / 512 := by
    have e1 : (c:ℝ) * ((c:ℝ) * τ) = 256 * (c:ℝ) ^ 2 * τ / 256 := by ring
    have h2 : 2 * ((c:ℝ) * τ) ≤ (c:ℝ) * ((c:ℝ) * τ) :=
      mul_le_mul_of_nonneg_right hcr (mul_nonneg hc0.le hτ0.le)
    linarith
  have hΛ10 : (10000:ℝ) ≤ Λ := by linarith
  have haΛ2 : (a:ℝ) / (2 * Λ ^ 2) ≤ 1 / 2000 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hbnd : ∀ {B : ℝ}, (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B →
      (B * (1 - 50 * ε - 5 / a)) ^ 2 / (2 * Λ ^ 2 + a) ≤ JKv →
      4 * (Λ ^ 2 * JKv) ≤ (1 + ζ * ((c:ℝ) - 1) + 12 * c * τ) / 2 →
      2 * B ≤ 1 + 1 / 20 ∧ (2 * (B - 5 * (2 * (5 * ε * B) + B / a))) ^ 2
        ≤ (1 + ζ * ((c:ℝ) - 1) + 12 * c * τ) * (1 + a / (2 * Λ ^ 2)) := by
    intro B hB1 hBJ hJu
    obtain ⟨hB499, -, -, -, -⟩ := hfin hB1
    have ek : B - 5 * (2 * (5 * ε * B) + B / a) = B * (1 - 50 * ε - 5 / a) := by ring
    have hpos : 0 < 2 * Λ ^ 2 + a := by positivity
    rw [div_le_iff₀ hpos] at hBJ
    set s := 1 + ζ * ((c:ℝ) - 1) + 12 * c * τ with hs
    have hJ8 : JKv ≤ s / (8 * Λ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have q2 : JKv * (2 * Λ ^ 2 + a) ≤ s / (8 * Λ ^ 2) * (2 * Λ ^ 2 + a) :=
      mul_le_mul_of_nonneg_right hJ8 hpos.le
    have e9 : s / (8 * Λ ^ 2) * (2 * Λ ^ 2 + a) = s * (1 + a / (2 * Λ ^ 2)) / 4 := by
      field_simp; ring
    have hbb : (2 * (B - 5 * (2 * (5 * ε * B) + B / a))) ^ 2 ≤ s * (1 + a / (2 * Λ ^ 2)) := by
      rw [ek]
      have : (2 * (B * (1 - 50 * ε - 5 / a))) ^ 2 = 4 * (B * (1 - 50 * ε - 5 / a)) ^ 2 := by ring
      rw [this]; linarith
    refine ⟨?_, hbb⟩
    have hs1 : s ≤ 1 + 1 / 100 + 12 / 512 := by
      have : ζ * ((c:ℝ) - 1) ≤ 1 / 100 := hζ
      have : 12 * (c:ℝ) * τ ≤ 12 / 512 := by
        have e1 : 12 * (c:ℝ) * τ = 12 * ((c:ℝ) * τ) := by ring
        rw [e1]; linarith
      rw [hs]; linarith
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have hR : s * (1 + a / (2 * Λ ^ 2)) ≤ 1035 / 1000 := by
      have h0 : 0 ≤ (a:ℝ) / (2 * Λ ^ 2) := by positivity
      have := mul_le_mul hs1 (show 1 + (a:ℝ) / (2 * Λ ^ 2) ≤ 1 + 1 / 2000 by linarith)
        (by positivity) (by norm_num)
      norm_num at this ⊢; linarith
    have hk : 399 / 400 ≤ 1 - 50 * ε - 5 / a := by
      have : 5 / (a:ℝ) = 5 * (1 / a) := by ring
      linarith
    by_contra hc
    push Not at hc
    rw [ek] at hbb
    have hx : 105 / 100 * (399 / 400) < 2 * (B * (1 - 50 * ε - 5 / a)) := by
      have h1 := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ B by linarith)
      linarith
    have hx2 : (105 / 100 * (399 / 400) : ℝ) ^ 2 < (2 * (B * (1 - 50 * ε - 5 / a))) ^ 2 :=
      pow_lt_pow_left₀ hx (by norm_num) two_ne_zero
    norm_num at hx2
    linarith
  have hh2 : ∀ j ∈ Finset.Ico 1 h, (2:ℝ) ≤ h := fun j hj => by
    have := Finset.mem_Ico.mp hj
    exact_mod_cast (show 2 ≤ h by omega)
  have hes : ∀ {B : ℝ}, 2 * B ≤ 1 + 1 / 20 → 0 ≤ B → 2 * (5 * ε * B) + B / a ≤ 1 / 1000 := by
    intro B h2B hB0
    have hek : 2 * (5 * ε * B) + B / a = B * (10 * ε + 1 / a) := by field_simp; ring
    rw [hek]
    have := mul_le_mul_of_nonneg_left hsm hB0
    linarith
  have h1B : ∀ {B : ℝ}, (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ B → 1 - 2 * B ≤ τ / 2 := by
    intro B hB1
    have k : (1 - 12 * ε) * (1 / 2 - τ / 8) = 1 / 2 - τ / 8 - 6 * ε + (3 / 2) * (ε * τ) := by ring
    have : 0 ≤ ε * τ := mul_nonneg hε0.le hτ0.le
    have : 12 * ε ≤ τ / 4 := by linarith
    linarith
  have hia : 1 / (a:ℝ) ≤ τ / 2 ^ 21 := by
    rw [div_le_iff₀ ha0]
    have hc51 : (1:ℝ) ≤ (c:ℝ) ^ 5 := one_le_pow₀ hc1
    have : τ / 2 ^ 21 * a = 2 * (c:ℝ) ^ 5 := by
      rw [show τ / 2 ^ 21 * a = (τ * a) / 2 ^ 21 by ring, hτa]; ring
    rw [this]; linarith
  have heτ : ∀ {B : ℝ}, 2 * B ≤ 1 + 1 / 20 → 0 ≤ B → 2 * (5 * ε * B) + B / a ≤ τ / 1000 := by
    intro B h2B hB0
    have hek : 2 * (5 * ε * B) + B / a = B * (10 * ε + 1 / a) := by field_simp; ring
    rw [hek]
    have hx : 10 * ε + 1 / (a:ℝ) ≤ τ / 1000 := by linarith
    have hx0 : 0 ≤ 10 * ε + 1 / (a:ℝ) := by positivity
    have := mul_le_mul (show B ≤ 1 by linarith) hx hx0 (by norm_num)
    linarith
  rcases hS with ⟨B, hB1, hB16, hB2, hBS, hBJ⟩ | ⟨B, hB1, hB16, hB2, hBS, hBJ⟩
  · -- red first
    obtain ⟨hB499, hB1', he0, he40, hBpp⟩ := hfin hB1
    have hB0 : 0 < B := by linarith
    obtain ⟨s0, s1⟩ := struct_halves hqc hqh hB0.le hBS
    obtain ⟨r0a, r0b⟩ := rd_struct_red (a := (a:ℝ)) ha1 hμc hqc hB0 s0
    obtain ⟨r1a, r1b⟩ := rd_struct_red (a := (a:ℝ)) ha1 hμh hqh hB0 s1
    have e5 : 2 * (5 * ε * B) = 5 * (2 * ε) * B := by ring
    have s0' := s0; have s1' := s1
    rw [e5] at s0' s1'
    have hp : ∀ j ∈ Finset.Ico 1 h, (1 - 6 * τ) ^ 2 / (c * Λ ^ 2) ≤ L j := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
      have key : (1 - 6 * τ) ^ 2 ≤ Λ ^ 2 * ((c:ℝ) * L j) :=
        pair_struct_e_red (ν := ccG a c m col) (K := 2 * K) h1 h3 hν h2 h4 hμc hqc hμh hqh
          (by linarith) hcr hτ0 (by linarith) (by positivity) (by linarith) h2εK ha12 hΛ8
          hs1' hs2' hs3' hs4' hs5' hB1' hB2 s0' s1'
      rw [div_le_iff₀ (by positivity)]
      have e : L j * (c * Λ ^ 2) = Λ ^ 2 * ((c:ℝ) * L j) := by ring
      rw [e]; linarith
    have hJu := near_arith_e hch' hhr hΛ0 hζ0 hτ0.le (by linarith) hN (pair_floor_sum L X hp hX0 hh)
    obtain ⟨h2B, hBb⟩ := hbnd hB1 hBJ hJu
    have hLu : ∀ j ∈ Finset.Ico 1 h, Λ ^ 2 * (c * L j) ≤ 11 / 10 := fun j hj =>
      near_arith_e2 hch' (hh2 j hj) hΛ0 hζ hτ0.le hτc hN hJ (pair_one_sum L X hp hX0 hj)
    have he1 := hes h2B hB0.le
    refine ⟨B, 2 * (5 * ε * B) + B / a, hBpp, he0, he40, hB16.le, h2B, hBb, h1B hB1,
      heτ h2B hB0.le, hLu,
      Or.inl ⟨r0a, r0b, r1a, r1b, ?_⟩⟩
    intro j0 hj0
    obtain ⟨h1, h2, h3, h4⟩ := hcol j0 hj0
    set e := 2 * (5 * ε * B) + B / a with he_def
    have hσ1 : (B - 4 * e) / Λ ≤ 1 := by rw [div_le_one hΛ0]; linarith
    have hself := self_ex_red (ρ := ccG a c m col) (c := (c:ℝ)) hμc hqc hμh hqh hν
      (Col.rd ha1 h1 h2) (Col.rd ha1 h3 h4) hc1 ha1 hΛ8 hκ8 hB0 (by linarith) r0a r0b r1a r1b
      he40 le_rfl hσ1
    have hT := pair_pick_sum L X hp hX0 hj0
    have k := orient_arith hch' hhr hΛ0 ha0 haΛ1000 hζ0 hζ hτ0.le hτc hBpp hN hT hself
    have hrj : Col (rC a c j0 (c * m) col) := Col.rd ha1 h1 h2
    have hrk : Col (rC a c (c - j0) (c * m) col) := Col.rd ha1 h3 h4
    have k' : 1 / 10 ≤ Λ ^ 2 * ((((B - 4 * e) / Λ - Q (rC a c j0 (c * m) col) ((B - 4 * e) / Λ))
        + ((B - 4 * e) / Λ - Q (rC a c (c - j0) (c * m) col) ((B - 4 * e) / Λ))) * ((B - 4 * e) / Λ)) := k
    exact coarse_of_orient hcr h1 h3 hν hrcc hrch hrj hrk hΛ10 hB499 h2B he0 he1 r0a r0b
      (hLu j0 hj0) (orient_split hrj hrk hΛ0 (by linarith) he0 (by linarith) k')
  · -- blue first
    obtain ⟨hB499, hB1', he0, he40, hBpp⟩ := hfin hB1
    have hB0 : 0 < B := by linarith
    obtain ⟨s0, s1⟩ := struct_halves hqc.compl hqh.compl hB0.le hBS
    obtain ⟨r0a, r0b⟩ := rd_struct_blue (a := (a:ℝ)) ha1 hμc hqc hB0 s0
    obtain ⟨r1a, r1b⟩ := rd_struct_blue (a := (a:ℝ)) ha1 hμh hqh hB0 s1
    have e5 : 2 * (5 * ε * B) = 5 * (2 * ε) * B := by ring
    have s0' := s0; have s1' := s1
    rw [e5] at s0' s1'
    have hp : ∀ j ∈ Finset.Ico 1 h, (1 - 6 * τ) ^ 2 / (c * Λ ^ 2) ≤ L j := by
      intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
      have key : (1 - 6 * τ) ^ 2 ≤ Λ ^ 2 * ((c:ℝ) * L j) :=
        pair_struct_e_blue (ν := ccG a c m col) (K := 2 * K) h1 h3 hν h2 h4 hμc hqc hμh hqh
          (by linarith) hcr hτ0 (by linarith) (by positivity) (by linarith) h2εK ha12 hΛ8
          hs1' hs2' hs3' hs4' hs5' hB1' hB2 s0' s1'
      rw [div_le_iff₀ (by positivity)]
      have e : L j * (c * Λ ^ 2) = Λ ^ 2 * ((c:ℝ) * L j) := by ring
      rw [e]; linarith
    have hJu := near_arith_e hch' hhr hΛ0 hζ0 hτ0.le (by linarith) hN (pair_floor_sum L X hp hX0 hh)
    obtain ⟨h2B, hBb⟩ := hbnd hB1 hBJ hJu
    have hLu : ∀ j ∈ Finset.Ico 1 h, Λ ^ 2 * (c * L j) ≤ 11 / 10 := fun j hj =>
      near_arith_e2 hch' (hh2 j hj) hΛ0 hζ hτ0.le hτc hN hJ (pair_one_sum L X hp hX0 hj)
    have he1 := hes h2B hB0.le
    refine ⟨B, 2 * (5 * ε * B) + B / a, hBpp, he0, he40, hB16.le, h2B, hBb, h1B hB1,
      heτ h2B hB0.le, hLu,
      Or.inr ⟨r0a, r0b, r1a, r1b, ?_⟩⟩
    intro j0 hj0
    obtain ⟨h1, h2, h3, h4⟩ := hcol j0 hj0
    set e := 2 * (5 * ε * B) + B / a with he_def
    have hσ1 : (B - 4 * e) / Λ ≤ 1 := by rw [div_le_one hΛ0]; linarith
    have hself := self_ex_blue (ρ := ccG a c m col) (c := (c:ℝ)) hμc hqc hμh hqh hν
      (Col.rd ha1 h1 h2) (Col.rd ha1 h3 h4) hc1 ha1 hΛ8 hκ8 hB0 (by linarith) r0a r0b r1a r1b
      he40 le_rfl hσ1
    have hT := pair_pick_sum L X hp hX0 hj0
    have k := orient_arith hch' hhr hΛ0 ha0 haΛ1000 hζ0 hζ hτ0.le hτc hBpp hN hT hself
    have hrj : Col (rC a c j0 (c * m) col) := Col.rd ha1 h1 h2
    have hrk : Col (rC a c (c - j0) (c * m) col) := Col.rd ha1 h3 h4
    have k' : 1 / 10 ≤ Λ ^ 2 * ((((B - 4 * e) / Λ - Q (fun x => 1 - rC a c j0 (c * m) col x) ((B - 4 * e) / Λ))
        + ((B - 4 * e) / Λ - Q (fun x => 1 - rC a c (c - j0) (c * m) col x) ((B - 4 * e) / Λ)))
          * ((B - 4 * e) / Λ)) := by
      rw [Q_one_sub hrj, Q_one_sub hrk]
      have e7 : ((B - 4 * e) / Λ - ((B - 4 * e) / Λ - Q (rC a c j0 (c * m) col) ((B - 4 * e) / Λ)))
          + ((B - 4 * e) / Λ - ((B - 4 * e) / Λ - Q (rC a c (c - j0) (c * m) col) ((B - 4 * e) / Λ)))
          = Q (rC a c j0 (c * m) col) ((B - 4 * e) / Λ)
            + Q (rC a c (c - j0) (c * m) col) ((B - 4 * e) / Λ) := by ring
      rw [e7]; exact k
    have r0a' : Q (rC a c c (c * m) col) B ≤ e := r0a
    have r0b' : B - (Q (rC a c c (c * m) col) (2 * B) - Q (rC a c c (c * m) col) B) ≤ e := r0b
    have hS1' : B - Q (fun x => 1 - rC a c c (c * m) col x) B ≤ e := by
      rw [Q_one_sub hrcc]; linarith
    have hS2' : Q (fun x => 1 - rC a c c (c * m) col x) (2 * B)
        - Q (fun x => 1 - rC a c c (c * m) col x) B ≤ e := by
      rw [Q_one_sub hrcc, Q_one_sub hrcc]; linarith
    have hLP' : Λ ^ 2 * ((c:ℝ) * LPe Λ c (muC a c j0 (c * m) col) (muC a c (c - j0) (c * m) col)
        (ccG a c m col) (rC a c c (c * m) col) (rC a c h (c * m) col) (rC a c j0 (c * m) col)
        (rC a c (c - j0) (c * m) col)) ≤ 11 / 10 := hLu j0 hj0
    rw [← LPe_swap] at hLP'
    exact coarse_of_orient hcr h1.compl h3.compl hν.compl hrcc.compl hrch.compl hrj.compl
      hrk.compl hΛ10 hB499 h2B he0 he1 hS1' hS2' hLP'
      (orient_split hrj.compl hrk.compl hΛ0 (by linarith) he0 (by linarith) k')

end AxayCO
