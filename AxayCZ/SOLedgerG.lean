/-
  AxayCZ.SOLedgerG — the combined ledger of Lemma R and Lemma T with the exact `ε₁`.

  `SOSelfG.X_tail` gives the `ε₁` of Lemma T as `(2γ − 1)₊ + 2F` with `F` the self red in
  `[2γ, U]`, and `F_le` gives `F ≤ (U − 2γ)/a + g`. The uncovered length is then at most
  `t₀ + 16nk/a + 4ε₁` (the low part below the first shell `ξ = max(16nk/a, 4ε₁)` and the
  stretch of length `t₀` past the last shell), i.e.
    `ℓ ≤ A + βn + 8(γ − ½)₊ + 8g`,  `A = t₀ + 8(U − 2γ)/a`,  `β = 16k/a`.
  The far red `g` costs the packing `16gn/a`, and that is paid by the far-red term `(γ/2)·g`
  kept on the self side (`self_G_*_link_g`), when `a ≥ 80n`.
  So the bootstrap needs no blob decomposition, no T₀ share and no threshold `b`:
  `lemmaRT_selfg` is `lemmaRT_nolog` with `b = γ`, `κ = 0`, `E = g`, `TE = (γ/2)·g`.
-/
import AxayCZ.SOLemmaTC
import AxayCZ.SOSelfG

open MeasureTheory Set Finset

noncomputable section

namespace AxayCO

/-- the far red pays its packing loss -/
lemma boot_g {g n a γ : ℝ} (hg : 0 ≤ g) (ha : 80 * n ≤ a) (ha0 : 0 < a) (hγ : 2 / 5 ≤ γ) :
    16 * g * n / a ≤ γ / 2 * g := by
  have h1 : 16 * n / a ≤ 1 / 5 := by
    rw [div_le_iff₀ ha0]; linarith
  have h2 : 16 * g * n / a = g * (16 * n / a) := by ring
  rw [h2]
  have := mul_le_mul_of_nonneg_left h1 hg
  nlinarith

/-- the uncovered length in the form Lemma R takes -/
lemma ell_split {ℓ t₀ n k a γ F U g Z : ℝ} (hZ : 0 ≤ Z)
    (hℓ : ℓ ≤ t₀ + 16 * n * k / a + 4 * (max (2 * γ - 1) 0 + 2 * F))
    (hF : F ≤ (U - 2 * γ) / a + g) :
    ℓ ≤ (t₀ + 8 * (U - 2 * γ) / a) + 16 * k / a * n + 8 * max (γ - 1 / 2) 0 + 2 * Z + 8 * g := by
  have e1 : max (2 * γ - 1) 0 = 2 * max (γ - 1 / 2) 0 := by
    rw [show 2 * γ - 1 = 2 * (γ - 1 / 2) by ring]
    rcases le_total (γ - 1 / 2) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have e2 : 16 * n * k / a = 16 * k / a * n := by ring
  have e3 : 8 * ((U - 2 * γ) / a) = 8 * (U - 2 * γ) / a := by ring
  rw [e1, e2] at hℓ
  linarith

/-- **The ledger with the exact `ε₁`** (`lemmaRT_nolog` with `b = γ`, `κ = 0`, far red `g`). -/
theorem lemmaRT_selfg {ι : Type*} (s : Finset ι) (ν G Gt : ι → ℝ → ℝ)
    {a k ℓ t₀ U F g Z Rsum T2 TB NA δm HB DEF γ D : ℝ}
    (hk : 1 ≤ k) (ha : 65536 * k ^ 2 ≤ a) (haJ : 6144 * k ^ 3 ≤ a)
    (hcard : (s.card : ℝ) ≤ k) (hD : 0 ≤ D)
    (hν : ∀ i ∈ s, IntervalIntegrable (ν i) volume 0 D)
    (iG : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * G i t) volume 0 D)
    (iGt : ∀ i ∈ s, IntervalIntegrable (fun t => ν i t * Gt i t) volume 0 D)
    (h0 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, 0 ≤ ν i t) (h1 : ∀ i ∈ s, ∀ t ∈ Icc 0 D, ν i t ≤ 1)
    (hGs : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t ≤ t)
    (hGtℓ : ∀ i ∈ s, ∀ t ∈ Icc 0 D, Gt i t ≤ ℓ)
    (hGG : ∀ i ∈ s, ∀ t ∈ Icc 0 D, G i t - Gt i t ≤ Rsum)
    (hγ : 2 / 5 ≤ γ) (hg0 : 0 ≤ g) (hZ : 0 ≤ Z)
    (hn : 80 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) ≤ a)
    (hℓ : ℓ ≤ t₀ + 16 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * k / a
      + 4 * (max (2 * γ - 1) 0 + 2 * F))
    (hF : F ≤ (U - 2 * γ) / a + g)
    (hT : 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * Rsum / a
      ≤ T2 + 4 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) * TB / a)
    (hT2 : 0 ≤ T2) (hTB : TB ≤ NA / a + Z + 2 * k * δm) (hNA : NA ≤ k / 4)
    (hHB : Z ^ 2 / (96 * k ^ 2) ≤ HB) (hDEF : 128 * k ^ 3 * δm ^ 2 / a ≤ DEF) :
    slopeR a (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t) γ
      ≤ 2 * (∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t * (t - G i t)) / a + (T2 + γ / 2 * g) + HB / 2 + DEF
        + 32 * (27 * k * (t₀ + 8 * (U - 2 * γ) / a)) ^ 2 / a ^ 2
        + 32 * (16 * k ^ 2 / a) ^ 2 / a ^ 2 := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by nlinarith
  set n := ∑ i ∈ s, ∫ t in (0:ℝ)..D, ν i t with hndef
  have hβ : 4096 * k * (16 * k / a) ≤ 1 := by
    rw [show 4096 * k * (16 * k / a) = 65536 * k ^ 2 / a by ring, div_le_one ha0]; exact ha
  have h := lemmaRT_nolog s ν G Gt (A := t₀ + 8 * (U - 2 * γ) / a) (β := 16 * k / a)
    (γ := γ) (δ := γ - 1 / 2) (b := γ) (κ := 0) (Z := Z) (E := g) (TE := γ / 2 * g)
    hk (by nlinarith) haJ hcard hD hν iG iGt h0 h1 hGs hGtℓ hGG le_rfl rfl (by linarith) hβ hg0
    (ell_split hZ hℓ hF) (boot_g hg0 hn ha0 hγ) hT hT2 hTB hNA hHB hDEF
  have e : (8:ℝ) * (1024 * k * 0 / a) ^ 2 = 0 := by simp
  linarith

end AxayCO
