/-
  AxayCZ.SOEvenMin4 — the γ-minimization for `c = 4` (`h = 2`), threshold side `γ < 1/2`, and the
  combined statement for every even `c ≥ 4`.
-/
import AxayCZ.SOEvenMin
import AxayCZ.SOEvenTotalL4

open MeasureTheory Set Finset Asym AxayC2 AxayCG

noncomputable section

namespace AxayCO

variable {a c h m : ℕ}

/-- **c = 4 (h = 2), γ < ½: `JOC + ΣJPC ≥ (c − 1)c/(2a(a + c)) − c⁵/(2a⁴) − 145c⁴/a⁴`.** -/
theorem even_final_lt4 (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh2 : h = 2) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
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
  have h1 := even_total_lt4 hco hch hca ha2 hm hh2 ha200 col σ hγ0 hγ hδ hbal hY hβs hg hG hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr hneg
  have h2 := evenLT_ge (a := a) hch (by omega) ha200 (by linarith) hγ.le
  linarith

/-- **every even c = 2h ≥ 4, γ < ½: `JOC + ΣJPC ≥ (c − 1)c/(2a(a + c)) − c⁵/(2a⁴) − 145c⁴/a⁴`.** -/
theorem even_final_lt_all (hco : Nat.Coprime a c) (hch : c = 2 * h) (hca : c ≤ a) (ha2 : 2 ≤ a)
    (hm : 1 ≤ m) (hh2 : 2 ≤ h) (ha200 : 200 * (c:ℝ) ≤ a) (col σ : ℕ → Bool) {γ x₁ ε₁ : ℝ}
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
  rcases Nat.lt_or_ge h 3 with hh | hh
  · exact even_final_lt4 hco hch hca ha2 hm (by omega) ha200 col σ hγ0 hγ hδ hbal hY hβs hg hG hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr hneg
  · exact even_final_lt hco hch hca ha2 hm hh ha200 col σ hγ0 hγ hδ hbal hY hβs hg hG hx₁0 hx₁ hx₁γ hlow hε hQf hX2 hε₁0 hε₁ hXr hneg

end AxayCO
