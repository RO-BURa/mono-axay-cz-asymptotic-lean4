/-
  AxayCZ.SOLemmaRT — Lemma R and Lemma T together, with the low-shell share paid.

  Two ways to pay the window loss `(2/a) ∫ ν G` (`G` = J₋ red not paid by T₃):
  * bathtub: `G ≤ s`, so the excess left is `(2/a) PKb`, `PKb = ∫ ν (s − G) ≥ 0`;
  * shells: the red of the dyadic shells of Lemma T is paid by the T₂ tail, leaving
    `G̃ ≤ min(s, ℓ)` and `PKs = ∫ ν (s − G̃) ≥ n²/(2k) − ℓ n` (packing, `pack_sum`), at the cost
    `SL = (2/a) ∫ ν (G − G̃) ≤ T₂ + J · 4n·TB/a` (`lemmaT_T2`).
  So `(2/a) PKs − SL ≤ (2/a) PKb`. The low-shell bound is `TB ≤ NA/a + Z + 2kδm`
  (`NA ≤ k/4` the J₊ blue multiples on `[¾, 1]`, `Z` the J₊ high blue non-multiples, `δm` the
  extra blue on `(2γ, 1]` when `γ < ½`).

  `lemmaRT_scalar`: the slope term is at most `(2/a) PKb + T₂ + HB/2 + DEF` plus three
  constants. In case (b) (`n ≥ 8kℓ`) with `n ≥ 16Jk²/a` the packing pays the slope, the `NA`
  part, and (by AM–GM) the `Z` part (with `HB/2`) and the `δm` part (with
  `DEF ≥ 128k³J²δm²/a`, a share of the self-class deficit). If `n < 16Jk²/a` the bathtub is used
  and the slope is the constant `32 (16Jk²/a)²/a²` (the hand proof paid the `NA` part with a
  constant `≈ J²k³/a³`, which is of first order after scaling; this split avoids it). In the
  other cases the bathtub is used and `lemmaR_scalar`'s case split applies.
-/
import AxayCZ.SOLemmaT

open MeasureTheory Set Finset

noncomputable section

namespace AxayCO

lemma amgm_div {x y p : ℝ} (hp : 0 < p) : x * y ≤ x ^ 2 / (4 * p) + p * y ^ 2 := by
  have e : x ^ 2 / (4 * p) + p * y ^ 2 - x * y = (x - 2 * p * y) ^ 2 / (4 * p) := by
    field_simp; ring
  have : 0 ≤ (x - 2 * p * y) ^ 2 / (4 * p) := by positivity
  linarith

set_option maxHeartbeats 1600000 in
theorem lemmaRT_scalar {a k n ℓ A β δ Z PKb PKs SL T2 J TB NA δm HB DEF γ b κ : ℝ}
    (hk : 1 ≤ k) (ha : 8192 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 * J ^ 2 ≤ a)
    (hn0 : 0 ≤ n) (hκ0 : 0 ≤ κ) (hδ : δ = b - 1 / 2) (hγb : b - κ ≤ γ)
    (hβ : 4096 * k * β ≤ 1)
    (hℓ : ℓ ≤ A + β * n + 8 * max δ 0 + 2 * Z)
    (hPKb : 0 ≤ PKb) (hPKs : n ^ 2 / (2 * k) - ℓ * n ≤ PKs)
    (hPK : 2 * PKs / a - SL ≤ 2 * PKb / a) (hSL : SL ≤ T2 + J * (4 * n * TB / a))
    (hT2 : 0 ≤ T2) (hJ : 0 ≤ J) (hTB : TB ≤ NA / a + Z + 2 * k * δm)
    (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * J ^ 2 * δm ^ 2 / a ≤ DEF) :
    slopeR a n γ ≤ 2 * PKb / a + T2 + HB / 2 + DEF + 32 * (27 * k * A) ^ 2 / a ^ 2
      + 8 * (1024 * k * κ / a) ^ 2 + 32 * (16 * J * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by nlinarith
  have ha256 : 256 * k ≤ a := by nlinarith
  have hS := slopeR_le (γ := γ) ha0 hn0
  have hS0 := slopeR_nonneg a n γ
  have hHB0 : 0 ≤ HB := le_trans (by positivity) hHB
  have hDEF0 : 0 ≤ DEF := le_trans (by positivity) hDEF
  have hR1 : 0 ≤ 32 * (27 * k * A) ^ 2 / a ^ 2 := by positivity
  have hR2 : 0 ≤ 8 * (1024 * k * κ / a) ^ 2 := by positivity
  have hR3 : 0 ≤ 32 * (16 * J * k ^ 2 / a) ^ 2 / a ^ 2 := by positivity
  have hPKa : 0 ≤ 2 * PKb / a := by positivity
  by_cases hb : 8 * k * ℓ ≤ n
  · -- case (b): shells + packing, unless n is below 16Jk²/a (then the bathtub)
    rcases lt_or_ge n (16 * J * k ^ 2 / a) with hnJ | hnJ
    · have := pow_le_pow_left₀ hn0 hnJ.le 2
      have : 32 * n ^ 2 / a ^ 2 ≤ 32 * (16 * J * k ^ 2 / a) ^ 2 / a ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      linarith
    obtain ⟨w, hw⟩ : ∃ w, w = n ^ 2 / (8 * k * a) := ⟨_, rfl⟩
    have hℓn : ℓ * n ≤ n ^ 2 / (8 * k) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hb hn0
      nlinarith
    have hP : 3 * n ^ 2 / (8 * k) ≤ PKs := by
      have e : n ^ 2 / (2 * k) - n ^ 2 / (8 * k) = 3 * n ^ 2 / (8 * k) := by field_simp; ring
      linarith
    have hP2 : 6 * w ≤ 2 * PKs / a := by
      have : 2 * (3 * n ^ 2 / (8 * k)) / a ≤ 2 * PKs / a :=
        div_le_div_of_nonneg_right (by linarith) ha0.le
      have e : 2 * (3 * n ^ 2 / (8 * k)) / a = 6 * w := by rw [hw]; field_simp; ring
      linarith
    -- the low-shell share
    have hJn : 0 ≤ J * (4 * n / a) := by positivity
    have hlow : J * (4 * n * TB / a) ≤ J * (4 * n / a) * (NA / a + Z + 2 * k * δm) := by
      have := mul_le_mul_of_nonneg_left hTB hJn
      have e : J * (4 * n * TB / a) = J * (4 * n / a) * TB := by ring
      linarith
    have hNAt : J * (4 * n / a) * (NA / a) ≤ n * (J * k / a ^ 2) := by
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNA ha0.le) hJn
      have e : J * (4 * n / a) * (k / 4 / a) = n * (J * k / a ^ 2) := by field_simp
      linarith
    have q1 : n * (J * k / a ^ 2) ≤ w := by
      have h1 : J * k / a ^ 2 ≤ n / (16 * k * a) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right hnJ (by positivity : (0:ℝ) ≤ a ^ 2)
        have e : 16 * J * k ^ 2 / a * a ^ 2 = J * k * (16 * k * a) := by
          field_simp
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hn0
      have e : n * (n / (16 * k * a)) = w / 2 := by rw [hw]; field_simp; ring
      have : 0 ≤ w := by rw [hw]; positivity
      linarith
    have q2 := amgm_div (x := n) (y := 4 * J * Z / a) (p := 2 * k * a) (by positivity)
    have q3 := amgm_div (x := n) (y := 8 * k * J * δm / a) (p := 2 * k * a) (by positivity)
    have ew : n ^ 2 / (4 * (2 * k * a)) = w := by rw [hw]; ring_nf
    rw [ew] at q2 q3
    have e2 : 2 * k * a * (4 * J * Z / a) ^ 2 = 32 * k * J ^ 2 * Z ^ 2 / a := by
      field_simp; ring
    have e3 : 2 * k * a * (8 * k * J * δm / a) ^ 2 = 128 * k ^ 3 * J ^ 2 * δm ^ 2 / a := by
      field_simp; ring
    rw [e2] at q2; rw [e3] at q3
    have eZ : J * (4 * n / a) * Z = n * (4 * J * Z / a) := by ring
    have eδ : J * (4 * n / a) * (2 * k * δm) = n * (8 * k * J * δm / a) := by ring
    have hZt : 32 * k * J ^ 2 * Z ^ 2 / a ≤ HB / 2 := by
      have : 32 * k * J ^ 2 * Z ^ 2 / a ≤ Z ^ 2 / (96 * k ^ 2) / 2 := by
        rw [div_div, div_le_div_iff₀ ha0 (by positivity)]
        have := mul_le_mul_of_nonneg_left haJ (sq_nonneg Z)
        have : 0 ≤ k ^ 3 * J ^ 2 * Z ^ 2 := by positivity
        nlinarith
      linarith
    have hsl : 32 * n ^ 2 / a ^ 2 ≤ w := by
      rw [hw, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ n ^ 2 * a * (a - 256 * k) :=
        mul_nonneg (mul_nonneg (sq_nonneg n) ha0.le) (by linarith)
      have e : n ^ 2 * a * (a - 256 * k) = n ^ 2 * a ^ 2 - 32 * n ^ 2 * (8 * k * a) := by ring
      linarith
    have edist : J * (4 * n / a) * (NA / a + Z + 2 * k * δm) = J * (4 * n / a) * (NA / a)
        + n * (4 * J * Z / a) + n * (8 * k * J * δm / a) := by ring
    have s1 : J * (4 * n * TB / a) ≤ 3 * w + HB / 2 + DEF := by
      linarith only [hlow, edist, hNAt, q1, q2, q3, hZt, hDEF]
    have s2 : 6 * w - T2 - J * (4 * n * TB / a) ≤ 2 * PKb / a := by
      linarith only [hP2, hPK, hSL]
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    linarith only [hS, hsl, s1, s2, hR1, hR2, hR3, hw0]
  · push Not at hb
    have hδ0 : 0 ≤ max δ 0 := le_max_right _ _
    have hkn : 8 * k * (β * n) ≤ n / 512 := by
      have : 8 * k * β ≤ 1 / 512 := by linarith
      have := mul_le_mul_of_nonneg_right this hn0; linarith
    have hsum : 511 * n < 512 * (8 * k * A + 64 * k * max δ 0 + 16 * k * Z) := by
      have h8 := mul_le_mul_of_nonneg_left hℓ (by positivity : (0:ℝ) ≤ 8 * k)
      have e : 8 * k * (A + β * n + 8 * max δ 0 + 2 * Z)
          = 8 * k * A + 8 * k * (β * n) + 64 * k * max δ 0 + 16 * k * Z := by ring
      linarith only [h8, e, hb, hkn]
    rcases le_or_gt n (27 * k * A) with hn1 | hn1
    · have := pow_le_pow_left₀ hn0 hn1 2
      have : 32 * n ^ 2 / a ^ 2 ≤ 32 * (27 * k * A) ^ 2 / a ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      linarith
    rcases le_or_gt n (216 * k * max δ 0) with hn2 | hn2
    · rcases le_or_gt δ 0 with hd | hd
      · have : max δ 0 = 0 := max_eq_right hd
        rw [this] at hn2
        have hn00 : n = 0 := by linarith
        have : 32 * n ^ 2 / a ^ 2 = 0 := by rw [hn00]; ring
        linarith
      · have hm : max δ 0 = δ := max_eq_left hd.le
        rw [hm] at hn2
        have hc := caseC_slope (a := a) (k := 4 * k) (n := n) (γ := γ) (by nlinarith)
          (by linarith) hn0 hδ (by nlinarith) hκ0 hγb
        have e : 256 * (4 * k) * κ / a = 1024 * k * κ / a := by ring
        rw [e] at hc
        unfold slopeR
        linarith [hc.1]
    · have hn3 : n ≤ 54 * k * Z := by nlinarith
      have := pow_le_pow_left₀ hn0 hn3 2
      have h4 : 32 * n ^ 2 / a ^ 2 ≤ 32 * (54 * k * Z) ^ 2 / a ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      have ha2 : 67108864 * k ^ 4 ≤ a ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) ha 2; nlinarith
      have h5 : 32 * (54 * k * Z) ^ 2 / a ^ 2 ≤ Z ^ 2 / (96 * k ^ 2) / 2 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg Z)
        have hk4 : 0 ≤ k ^ 4 * Z ^ 2 := by positivity
        nlinarith
      linarith

/-- **Lemma R + T with the bootstrap.** The red displaced past the self-class threshold
  (mass `E`) lengthens the uncovered part by `8E`; that costs `16En/a` of packing, paid by a
  T₀ share `TE` (Lemma S′, `self_disp_int2`). -/
theorem lemmaRT_boot {a k n ℓ A β δ Z E TE PKb PKs SL T2 J TB NA δm HB DEF γ b κ : ℝ}
    (hk : 1 ≤ k) (ha : 8192 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 * J ^ 2 ≤ a)
    (hn0 : 0 ≤ n) (hκ0 : 0 ≤ κ) (hδ : δ = b - 1 / 2) (hγb : b - κ ≤ γ)
    (hβ : 4096 * k * β ≤ 1)
    (hE0 : 0 ≤ E) (hℓ : ℓ ≤ A + β * n + 8 * max δ 0 + 2 * Z + 8 * E) (hTE : 16 * E * n / a ≤ TE)
    (hPKb : 0 ≤ PKb) (hPKs : n ^ 2 / (2 * k) - ℓ * n ≤ PKs)
    (hPK : 2 * PKs / a - SL ≤ 2 * PKb / a) (hSL : SL ≤ T2 + J * (4 * n * TB / a))
    (hT2 : 0 ≤ T2) (hJ : 0 ≤ J) (hTB : TB ≤ NA / a + Z + 2 * k * δm)
    (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * J ^ 2 * δm ^ 2 / a ≤ DEF) :
    slopeR a n γ ≤ 2 * PKb / a + (T2 + TE) + HB / 2 + DEF + 32 * (27 * k * A) ^ 2 / a ^ 2
      + 8 * (1024 * k * κ / a) ^ 2 + 32 * (16 * J * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have ha0 : 0 < a := by nlinarith
  have hTE0 : 0 ≤ TE := le_trans (by positivity) hTE
  exact lemmaRT_scalar (ℓ := ℓ - 8 * E) (PKs := PKs + 8 * E * n) (SL := SL + 16 * E * n / a)
    (T2 := T2 + TE) hk ha haJ hn0 hκ0 hδ hγb hβ (by linarith) hPKb
    (by nlinarith)
    (by
      have e : 2 * (PKs + 8 * E * n) / a - (SL + 16 * E * n / a) = 2 * PKs / a - SL := by ring
      rw [e]; exact hPK)
    (by linarith) (by linarith) hJ hTB hNA hHB hDEF

/-- **Lemma R + T at the level of windows.** `G i` is the J₋ red that class `i`'s windows see
  after T₃ (bathtub: `G ≤ s`), `Gt i` what is left after the Lemma T shells (`Gt ≤ ℓ`), and the
  shells hold at most `Rsum` red (`G − Gt ≤ Rsum`), whose loss `2n·Rsum/a` Lemma T bounds. -/
theorem lemmaRT_windows {ι : Type*} (s : Finset ι) (ν G Gt : ι → ℝ → ℝ)
    {a k ℓ A β δ Z E TE Rsum T2 J TB NA δm HB DEF γ b κ D : ℝ}
    (hk : 1 ≤ k) (ha : 8192 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 * J ^ 2 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (iGt : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * Gt i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hGtℓ : ∀ i ∈ s, ∀ t ∈ Icc 0 D, Gt i t ≤ ℓ)
    (hGG : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t - Gt i t ≤ Rsum)
    (hκ0 : 0 ≤ κ) (hδ : δ = b - 1 / 2) (hγb : b - κ ≤ γ) (hβ : 4096 * k * β ≤ 1)
    (hE0 : 0 ≤ E) (hℓ : ℓ ≤ A + β * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) + 8 * max δ 0 + 2 * Z + 8 * E)
    (hTE : 16 * E * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) / a ≤ TE)
    (hT : 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * Rsum / a
      ≤ T2 + J * (4 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * TB / a))
    (hT2 : 0 ≤ T2) (hJ : 0 ≤ J) (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * J ^ 2 * δm ^ 2 / a ≤ DEF) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a + (T2 + TE) + HB / 2 + DEF
        + 32 * (27 * k * A) ^ 2 / a ^ 2 + 8 * (1024 * k * κ / a) ^ 2
        + 32 * (16 * J * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by nlinarith
  set n := ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t with hn
  have hn0 : 0 ≤ n :=
    Finset.sum_nonneg (fun i hi => intervalIntegral.integral_nonneg hD (h0 i hi))
  have cid : Continuous fun t : ℝ => t := continuous_id
  have iS : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * t) volume 0 D := fun i hi =>
    (hν i hi).mul_continuousOn cid.continuousOn
  have hPb0 : 0 ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t) := by
    apply Finset.sum_nonneg
    intro i hi
    apply intervalIntegral.integral_nonneg hD
    intro t ht
    exact mul_nonneg (h0 i hi t ht) (by linarith [hGs i hi t ht])
  have hPs := pack_sum s (fun i => ∫ t in (0:ℝ)..D, ν i t)
    (fun i => ∫ t in (0:ℝ)..D, ν i t * (t - Gt i t)) (ℓ := ℓ) hk0 hcard
    (fun i hi => AxaySO.pack_gap hD (hν i hi) (iGt i hi) (h0 i hi) (h1 i hi) (hGtℓ i hi))
  -- the difference of the two packings
  have hdiff : (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - Gt i t))
      - (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) ≤ Rsum * n := by
    rw [← Finset.sum_sub_distrib, hn, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have i1 : IntervalIntegrable (fun t => ν i t * (t - Gt i t)) volume 0 D := by
      have := (iS i hi).sub (iGt i hi)
      exact this.congr (fun t _ => by show ν i t * t - ν i t * _ = _; ring)
    have i2 : IntervalIntegrable (fun t => ν i t * (t - G i t)) volume 0 D := by
      have := (iS i hi).sub (iG i hi)
      exact this.congr (fun t _ => by show ν i t * t - ν i t * _ = _; ring)
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hD (i1.sub i2) ((hν i hi).const_mul Rsum)
    intro t ht
    have := hGG i hi t ht
    have := h0 i hi t ht
    nlinarith
  apply lemmaRT_boot (ℓ := ℓ) (PKs := ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - Gt i t))
    (SL := 2 * n * Rsum / a) hk ha haJ hn0 hκ0 hδ hγb hβ hE0 hℓ hTE hPb0 hPs ?_ hT hT2 hJ hTB hNA
    hHB hDEF
  have : 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - Gt i t)) / a - 2 * n * Rsum / a
      - 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a
      = 2 * ((∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - Gt i t))
        - (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) - Rsum * n) / a := by ring
  have h2 : 2 * ((∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - Gt i t))
        - (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) - Rsum * n) / a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le
  linarith

end AxayCO
