/-
  AxayCZ.SOEvenMin — minimising the two even lower bounds over the balance point.
  With `P = (c − 1)c/(2a(a + c))`:
    * the bound of `even_total_ge` is `≥ P − 145c⁴/a⁴` for `γ ≥ ½`;
    * the bound of `even_total_lt` is `≥ P − c⁵/(2a⁴) − 145c⁴/a⁴` for `γ ≤ ½` (the self deficit
      `(2/c)δ²`, `δ = ½ − γ`, pays the shrinking of `P·(2γ)²`).
-/
import AxayCZ.SOEvenTotalL
import AxayCZ.SOOddMin

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

/-- the second-order error of the even pair window, for a window `t ≤ c/a` -/
lemma win_err_even {a c h t : ℝ} (hch : c = 2 * h) (hh : 1 ≤ h) (ha : c ≤ a)
    (ht0 : 0 ≤ t) (ht1 : t ≤ c / a) :
    (h - 1) * (2 * c / a ^ 2 * ((t + 32 * (h - 1) * t / c) ^ 2 / 2)) ≤ 145 * c ^ 4 / a ^ 4 := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hh0 : 0 ≤ h - 1 := by linarith
  have t2 : 32 * (h - 1) * t / c ≤ 16 * t := by
    rw [div_le_iff₀ hc0]; nlinarith
  have t20 : 0 ≤ 32 * (h - 1) * t / c := by positivity
  set s := t + 32 * (h - 1) * t / c with hs
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 17 * (c / a) := by linarith
  have hs2 : s ^ 2 ≤ (17 * (c / a)) ^ 2 := by nlinarith
  have k1 : 0 ≤ 2 * c / a ^ 2 := by positivity
  have k2 : 2 * c / a ^ 2 * (s ^ 2 / 2) ≤ 2 * c / a ^ 2 * ((17 * (c / a)) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) k1
  have k3 : 0 ≤ 2 * c / a ^ 2 * (s ^ 2 / 2) := by positivity
  have hh2 : h - 1 ≤ c / 2 := by linarith
  have e3 : (h - 1) * (2 * c / a ^ 2 * (s ^ 2 / 2))
      ≤ (c / 2) * (2 * c / a ^ 2 * ((17 * (c / a)) ^ 2 / 2)) :=
    calc (h - 1) * (2 * c / a ^ 2 * (s ^ 2 / 2)) ≤ (c / 2) * (2 * c / a ^ 2 * (s ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hh2 k3
      _ ≤ (c / 2) * (2 * c / a ^ 2 * ((17 * (c / a)) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left k2 (by linarith)
  have e4 : (c / 2) * (2 * c / a ^ 2 * ((17 * (c / a)) ^ 2 / 2)) = (289 / 2) * c ^ 4 / a ^ 4 := by
    field_simp; ring
  have e5 : (289 / 2) * c ^ 4 / a ^ 4 ≤ 145 * c ^ 4 / a ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [pow_pos hc0 4]
  linarith

lemma win_t_le {a c x : ℝ} (hc0 : 0 < c) (ha0 : 0 < a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    c * x / (a + c) ≤ c / a := by
  rw [div_le_div_iff₀ (by linarith) ha0]
  have : c * x * a ≤ c * a := by
    have := mul_le_mul_of_nonneg_left hx1 (le_of_lt (mul_pos hc0 ha0)); nlinarith
  nlinarith [mul_pos hc0 hc0]

variable {a c h : ℕ}

/-- **even c, γ ≥ ½: the bound of `even_total_ge` is at least `P − 145c⁴/a⁴`.** -/
theorem evenGE_ge (hch : c = 2 * h) (hh : 1 ≤ h) (hca : c ≤ a) {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    ((c:ℝ) - 1) * c / (2 * a * (a + c)) - 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4
      ≤ 2 * γ ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c))
        + ((c:ℝ) - 2) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (a + c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) / (a + c)) / c) ^ 2 / 2)) := by
  have hcr : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hcar : (c:ℝ) ≤ a := by exact_mod_cast hca
  have hc0 : (0:ℝ) < c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have ht := win_t_le (x := 1) hc0 ha0 zero_le_one le_rfl
  rw [mul_one] at ht
  have hW := win_err_even hcr hh1 hcar (by positivity) ht
  have hmono : 2 * (1 / 2 : ℝ) ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c))
      ≤ 2 * γ ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (1 / 2 : ℝ) ^ 2 ≤ γ ^ 2 := by nlinarith
    nlinarith
  have e : 2 * (1 / 2 : ℝ) ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c))
      + ((c:ℝ) - 2) / 2 * ((c:ℝ) * 1 ^ 2 / ((a:ℝ) * (a + c)))
      = ((c:ℝ) - 1) * c / (2 * a * (a + c)) := by
    field_simp; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **even c, γ ≤ ½: the bound of `even_total_lt` is at least `P − c⁵/(2a⁴) − 145c⁴/a⁴`.** -/
theorem evenLT_ge (hch : c = 2 * h) (hh : 1 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) :
    ((c:ℝ) - 1) * c / (2 * a * (a + c)) - (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4)
        - 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4
      ≤ 2 * γ ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c))
        + 2 * (((a:ℝ) / c / a) * ((1 - 2 / (a:ℝ)) * (2 * (1 / 2 - γ) - (1 / 2 - γ) / ((a:ℝ) / c)) ^ 2 / 2))
        + ((c:ℝ) - 2) / 2 * ((c:ℝ) * (2 * γ) ^ 2 / ((a:ℝ) * (a + c)))
        - ((h:ℝ) - 1) * (2 * (c:ℝ) / (a:ℝ) ^ 2 * (((c:ℝ) * (2 * γ) / (a + c)
            + 32 * ((h:ℝ) - 1) * ((c:ℝ) * (2 * γ) / (a + c)) / c) ^ 2 / 2)) := by
  have hcr : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hc0 : (0:ℝ) < c := by linarith
  have hc2 : (2:ℝ) ≤ c := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hcar : (c:ℝ) ≤ a := by linarith
  have ht := win_t_le (x := 2 * γ) hc0 ha0 (by linarith) (by linarith)
  have hW := win_err_even hcr hh1 hcar (by positivity) ht
  set P : ℝ := ((c:ℝ) - 1) * c / (2 * a * (a + c)) with hP
  have hP0 : 0 ≤ P := by rw [hP]; apply div_nonneg _ (by positivity); nlinarith
  have hPle : P ≤ (c:ℝ) ^ 2 / (2 * (a:ℝ) ^ 2) := by
    rw [hP, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 2 * (a:ℝ) * (c:ℝ) ^ 3 + 2 * (a:ℝ) ^ 2 * c := by positivity
    nlinarith [this]
  set K : ℝ := 1 / (2 * (c:ℝ)) with hK
  have hK0 : 0 < K := by positivity
  have hq := quad_min (x := 2 * γ) hP0 hK0
  have hF : 2 * γ ^ 2 * (c:ℝ) / ((a:ℝ) * (a + c))
      + ((c:ℝ) - 2) / 2 * ((c:ℝ) * (2 * γ) ^ 2 / ((a:ℝ) * (a + c))) = P * (2 * γ) ^ 2 := by
    rw [hP]; field_simp; ring
  -- the deficit
  set δ : ℝ := 1 / 2 - γ with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hΛ : (a:ℝ) / c / a = 1 / c := by field_simp
  have hΛ200 : 200 ≤ (a:ℝ) / c := by rw [le_div_iff₀ hc0]; linarith
  have h1Λ : δ / ((a:ℝ) / c) ≤ δ / 200 := div_le_div_of_nonneg_left hδ0 (by norm_num) hΛ200
  have h1Λ0 : 0 ≤ δ / ((a:ℝ) / c) := by positivity
  have hd : (199 / 100) * δ ≤ 2 * δ - δ / ((a:ℝ) / c) := by linarith
  have hd2 : ((199 / 100) * δ) ^ 2 ≤ (2 * δ - δ / ((a:ℝ) / c)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hd
  have ha2 : 2 / (a:ℝ) ≤ 1 / 100 := by rw [div_le_iff₀ ha0]; linarith
  have hdef : K * (1 - 2 * γ) ^ 2
      ≤ 2 * (((a:ℝ) / c / a) * ((1 - 2 / (a:ℝ)) * (2 * δ - δ / ((a:ℝ) / c)) ^ 2 / 2)) := by
    rw [hΛ, hK]
    have e1 : (1 - 2 * γ) ^ 2 = 4 * δ ^ 2 := by rw [hδ]; ring
    rw [e1]
    have k : 2 * δ ^ 2 ≤ (1 - 2 / (a:ℝ)) * (2 * δ - δ / ((a:ℝ) / c)) ^ 2 := by
      have : (1 - 2 / (a:ℝ)) * ((199 / 100) * δ) ^ 2 ≤ (1 - 2 / (a:ℝ)) * (2 * δ - δ / ((a:ℝ) / c)) ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (by linarith)
      nlinarith [sq_nonneg δ]
    have e2 : 1 / (2 * (c:ℝ)) * (4 * δ ^ 2) = 1 / (c:ℝ) * (2 * δ ^ 2) := by field_simp; ring
    rw [e2]
    have e3 : 2 * (1 / (c:ℝ) * ((1 - 2 / (a:ℝ)) * (2 * δ - δ / ((a:ℝ) / c)) ^ 2 / 2))
        = 1 / (c:ℝ) * ((1 - 2 / (a:ℝ)) * (2 * δ - δ / ((a:ℝ) / c)) ^ 2) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left k (by positivity)
  have hPK : P ^ 2 / K ≤ (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) := by
    have e : P ^ 2 / K = 2 * (c:ℝ) * P ^ 2 := by rw [hK]; field_simp
    rw [e]
    have h1 : P ^ 2 ≤ ((c:ℝ) ^ 2 / (2 * (a:ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ hP0 hPle 2
    have e2 : 2 * (c:ℝ) * ((c:ℝ) ^ 2 / (2 * (a:ℝ) ^ 2)) ^ 2 = (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) := by
      field_simp
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * (c:ℝ))
    linarith
  linarith

variable {m : ℕ}

/-- **even c = 2h (h ≥ 2), γ ≥ ½: `JOC + ΣJPC ≥ (c − 1)c/(2a(a + c)) − 145c⁴/a⁴`.** -/
theorem even_final_ge (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh2 : 2 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
    (hγ : 1 / 2 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hbal : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2),
        avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) ≤ γ / 8)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) 1 ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6),
        2 * (t - ε₁) ≤ -(Pf (rC a c c (c * m) col) (1 + t) + Pf (rC a c h (c * m) col) (1 + t))) :
    ((c:ℝ) - 1) * c / (2 * a * (a + c)) - 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have h1 := even_total_ge hco hch hca ha2 hm hh2 ha200 col σ hγ hγ1 hbal hY hβs hg hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr
  have h2 := evenGE_ge (a := a) hch (by omega) hca hγ
  linarith

/-- **even c = 2h (h ≥ 3), γ < ½: `JOC + ΣJPC ≥ (c − 1)c/(2a(a + c)) − c⁵/(2a⁴) − 145c⁴/a⁴`.** -/
theorem even_final_lt (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh2 : 3 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
    (hγ0 : 2 / 5 ≤ γ) (hγ : γ < 1 / 2) (hδ : 1 / 2 - γ ≤ γ / 12)
    (hbal : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ)
    (hY : 4 * γ + 2 * (Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) - γ) ≤ (a:ℝ) / c / 2)
    (hβs : γ - Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) γ ≤ γ / 8)
    (hg : (1 - 1 / (a:ℝ)) * (∫ s in (2 * γ)..((a:ℝ) / c / 2),
        avg (qC a c c (c * m) col) (qC a c h (c * m) col) s) ≤ γ / 8)
    (hG : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
        (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) ((a:ℝ) / c / 2) ≤ γ + 1)
    (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ 27 / 100) (hx₁γ : x₁ ≤ γ)
    (hlow : ∀ ω ∈ Icc x₁ γ, YloC (Finset.Ico 1 h) a (μpC a c m col σ) (qpC a c m col σ) ω
        + YhiC (Finset.Ico 1 h) a (μpC a c m col σ) (2 * γ) ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2)
    (hε : 2 * ∑ j ∈ Finset.Ico 1 h, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
        + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64)
    (hQf : ∀ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1 ≤ 1 / 48)
    (hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ Finset.Ico 1 h, Q (fmC a c m col σ j) 1
        ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω))
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1 / 8)
    (hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - ε₁)
        ≤ -(Pf (rC a c c (c * m) col) (2 * γ + t) + Pf (rC a c h (c * m) col) (2 * γ + t)))
    (hneg : ∀ ω ∈ Icc (2 * γ) 1, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0) :
    ((c:ℝ) - 1) * c / (2 * a * (a + c)) - (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) - 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4
      ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  have h1 := even_total_lt hco hch hca ha2 hm hh2 ha200 col σ hγ0 hγ hδ hbal hY hβs hg hG hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr hneg
  have h2 := evenLT_ge (a := a) hch (by omega) ha200 (by linarith) hγ.le
  linarith

end AxayCO
