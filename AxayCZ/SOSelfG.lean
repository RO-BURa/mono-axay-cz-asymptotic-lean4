/-
  AxayCZ.SOSelfG — the self side with the far-red term kept, and the exact linear part of T₂
  near ω = 1.

  * The self chain `self_core_gen` already has `c·g` on its left side, `g` the self red (the `q`
    part) beyond the balance point `2γ`. `self_G_ge_gen` drops it, and `self_G_lt_gen` uses only
    a third of it (`2gw ≤ (c/3)g`). `self_G_ge_gen_g` keeps all of `c·g`, `self_G_lt_gen_g` keeps
    `(c/2)·g`; the link forms for odd c (`self_G_ge_link_g`, `self_G_lt_link_g`) and even c
    (`self_G_ge_link_even_g`, `self_G_lt_link_even_g`) follow.
  * `X_tail`: on `ω = 1 + t` the linear part of T₂ is `−Pf r (1 + t) = 1 + t − 2Q r(1 + t)`, and
    with the balance `Q r (2γ) = γ` it is at least `t − ((2γ − 1)₊ + 2F)`, `F` the red in
    `[2γ, U]`. `F_le`: for `r = rd a μ q`, `F ≤ (U − 2γ)/a + g`.
  So the `ε₁` of Lemma T is `(2γ − 1)₊ + 2F` exactly, and the red that enlarges it beyond the
  `(2γ − 1)₊` part is paid by the kept `c·g` term, not by T₀ (T₀ is used whole by the self chain).
-/
import AxayCZ.SOEvenL

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q : ℝ → ℝ} {a : ℝ}

/-- `self_G_ge_gen` keeping the far-red term `c·g` -/
theorem self_G_ge_gen_g (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L)
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) {X Out : ℝ} (hOut : 0 ≤ Out)
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X) :
    c ^ 2 / (a * (2 * L + 1)) + RedLin a μ q c + BlueOne a L μ q
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ X + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hcore := self_core_gen hμ hq ha hL hc hbal hY hβ hg hX
  rw [self_const ha0 hL0] at hcore
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  unfold RedLin BlueOne
  linarith only [hcore, hOut, hb1]

/-- `self_G_lt_gen` keeping half of the far-red term, `(c/2)·g` -/
theorem self_G_lt_gen_g (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    {X Out : ℝ}
    (hX : Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0) + Out ≤ X)
    (hH : (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2
      - 2 * ((1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s))
        * (2 * (1 / 2 - c) - (1 / 2 - c) / L)
      ≤ (∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0) + (a / L) * Out) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a μ q c + BlueOne a L μ q
        + (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ X + (1 / (a * L)) * (∫ x in (0:ℝ)..c, μ x * x)
        - 2 * (c / L) * (c / L - Q (rd a μ q) (c / L))
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := self_core_gen hμ hq ha hL hc hbal hY hβ hg hX
  rw [self_const ha0 hL0] at hcore
  have hLa0 : 0 ≤ L / a := by positivity
  have hLa1 : L / a ≤ 1 := by rw [div_le_one ha0]; exact hLa
  have hH' := mul_le_mul_of_nonneg_left hH hLa0
  set δ := 1 / 2 - c with hδdef
  set W1 := ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 with hW1
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s with hgdef
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  set w := 2 * δ - δ / L with hw
  set D := (1 - 2 / a) * w ^ 2 / 2 with hD
  have hδ0 : 0 < δ := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hg0 : 0 ≤ g := by
    have h2c : 2 * c ≤ L / 2 := by
      have := Q_nonneg hr (show (0:ℝ) ≤ L / 2 by positivity); linarith
    exact mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  have hBdc : Bd ≤ Bc := mul_le_mul_of_nonneg_left
    (int_sub_le (μ := fun s => 1 - q s) hq.compl le_rfl hδ0.le (by linarith)) hk1
  have hw0 : 0 ≤ w := by
    have : δ / L ≤ δ := by rw [div_le_iff₀ hL0]; nlinarith
    linarith
  have hw2 : w ≤ 2 * δ := by have : 0 ≤ δ / L := by positivity
                             linarith
  have hBc0 : 0 ≤ Bc := le_trans hBd0 hBdc
  have k1 : 2 * g * w ≤ (c / 2) * g := by
    have h := mul_le_mul_of_nonneg_right (show 2 * w ≤ c / 2 by linarith) hg0
    linarith only [h]
  have k2 : 2 * Bd * w ≤ (c / 3) * Bc := by
    have h1 := mul_le_mul hBdc hw2 hw0 hBc0
    have h2 := mul_le_mul_of_nonneg_right (show 4 * δ ≤ c / 3 by linarith) hBc0
    linarith only [h1, h2]
  have hErr0 : 0 ≤ 2 * (g + Bd) * w := mul_nonneg (by linarith) hw0
  have hErr : (L / a) * (2 * (g + Bd) * w) ≤ 2 * (g + Bd) * w := by
    have := mul_le_mul_of_nonneg_right hLa1 hErr0; linarith only [this]
  have e1 : L / a * (D - 2 * (g + Bd) * w) = L / a * D - L / a * (2 * (g + Bd) * w) := by ring
  have e2 : L / a * (W1 + a / L * Out) = L / a * W1 + Out := by field_simp
  rw [e1, e2] at hH'
  have e3 : 2 * (g + Bd) * w = 2 * g * w + 2 * Bd * w := by ring
  unfold RedLin BlueOne
  linarith only [hH', hcore, hErr, e3, k1, k2]

/-- the odd-c self functional satisfies the half-square bound of the chain -/
lemma hX_odd (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {L : ℝ} (hL : 0 ≤ L) :
    Q (rd a μ q) (L / 2) ^ 2 - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) t) 0)
      - (∫ t in (0:ℝ)..(L / 2), max (Pf (rd a μ q) (L / 2) - Pf (rd a μ q) t) 0)
      + (∫ ω in (L / 2)..(2 * (L / 2)), min (RRe (rd a μ q) (L / 2) ω) (BBe (rd a μ q) (L / 2) ω))
      ≤ E L (rd a μ q) := by
  have h := E_ge_half_ext (Col.rd ha hμ hq) (Y := L / 2) (by positivity)
  rw [show 2 * (L / 2) = L by ring] at h ⊢; exact h

lemma ext_nonneg_odd (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ ∫ ω in (L / 2)..(2 * (L / 2)), min (RRe (rd a μ q) (L / 2) ω) (BBe (rd a μ q) (L / 2) ω) := by
  have hr := Col.rd ha hμ hq
  have hY0 : 0 ≤ L / 2 := by positivity
  exact intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
    le_min (RRe_nonneg hr hY0 hω.1 hω.2) (RRe_nonneg hr.compl hY0 hω.1 hω.2))

/-- **odd c, γ ≥ ½, link form, far red kept.** -/
theorem self_G_ge_link_g (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8) :
    c ^ 2 / (a * (2 * L + 1)) + RedLin a μ q c + BlueOne a L μ q
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ E L (rd a μ q) + (L / a) * ∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 ≤ L := by linarith
  have h1 := self_G_ge_gen_g hμ hq ha hL hc hbal hY hβ hg (ext_nonneg_odd hμ hq ha1 hL0)
    (hX_odd hμ hq ha1 hL0)
  have h2 := self_W0 hμ hq (by linarith) (by linarith) hLa (by linarith : (0:ℝ) ≤ c)
  linarith

/-- **odd c, γ < ½, link form, half the far red kept.** -/
theorem self_G_lt_link_g (hμ : Col μ) (hq : Col q) (ha : 12 ≤ a) {L c : ℝ} (hL : 200 ≤ L)
    (hLa : L ≤ a) (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), q s) ≤ c / 8)
    (hG : Q (rd a μ q) (L / 2) ≤ c + 1) (hE : E L (rd a μ q) ≤ 1) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a μ q c + BlueOne a L μ q
        + (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), q s)
      ≤ E L (rd a μ q)
        + (L / a) * (∫ ω in (0:ℝ)..(c / L), μ (L * ω) * max (Pf (rd a μ q) ω) 0)
        + (L / a) * ∫ ω in (2 * c)..1, (1 - μ (L * ω)) * max (-Pf (rd a μ q) ω) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hfar := far_red_small (a := L) hr hL hc hc2.le hβ hG hE
  have hext := hext_of_far (a := L) hr (by linarith) hc hc2.le hG hfar
  have hH := H_bound_gen hμ hq (by linarith) (by linarith) (by linarith) hc2 hbal hext
  have h1 := self_G_lt_gen_g hμ hq ha (by linarith) hLa hc hc2 hδ hbal hY hβ hg
    (hX_odd hμ hq ha1 hL0) hH
  have h2 := self_W0 hμ hq (by linarith) (by linarith) hLa (by linarith : (0:ℝ) ≤ c)
  linarith

/-- **The linear part of T₂ near `ω = 1`.** With the balance `Q r (2γ) = γ`,
  `−Pf r (1 + t) ≥ t − ((2γ − 1)₊ + 2·(red in [2γ, U]))` for `1 + t ≤ U`, `2γ ≤ U`. -/
theorem X_tail {r : ℝ → ℝ} (hr : Col r) {γ t U : ℝ} (hbal : Q r (2 * γ) = γ)
    (hU : 1 + t ≤ U) :
    t - (max (2 * γ - 1) 0 + 2 * (Q r U - Q r (2 * γ))) ≤ -Pf r (1 + t) := by
  have hm := Q_mono hr hU
  unfold Pf
  have : 2 * γ - 1 ≤ max (2 * γ - 1) 0 := le_max_left _ _
  rw [hbal]
  linarith

/-- the red of `rd a μ q` in `[u, U]` is at most `(U − u)/a` plus its `q` part on `[u, V]`, `U ≤ V` -/
theorem F_le (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {u U V : ℝ} (huU : u ≤ U) (hUV : U ≤ V) :
    Q (rd a μ q) U - Q (rd a μ q) u ≤ (U - u) / a + (1 - 1 / a) * ∫ s in u..V, q s := by
  have ha0 : 0 < a := by linarith
  rw [Q_sub (Col.rd ha hμ hq)]
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
  have e : ∫ ξ in u..U, rd a μ q ξ = (1 / a) * (∫ ξ in u..U, μ ξ) + (1 - 1 / a) * ∫ ξ in u..U, q ξ := by
    unfold rd
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((ii_col hμ u U).const_mul _) ((ii_col hq u U).const_mul _)]
    apply intervalIntegral.integral_congr; intro x _; simp only; ring
  rw [e]
  have hμ1 : ∫ ξ in u..U, μ ξ ≤ U - u := by
    have := intervalIntegral.integral_mono_on huU (ii_col hμ u U) intervalIntegrable_const
      (fun x _ => hμ.le_one x)
    simpa using this
  have hqV : ∫ ξ in u..U, q ξ ≤ ∫ ξ in u..V, q ξ := int_sub_le hq le_rfl huU hUV
  have h1 : (1 / a) * (∫ ξ in u..U, μ ξ) ≤ (1 / a) * (U - u) :=
    mul_le_mul_of_nonneg_left hμ1 (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hqV hk1
  have e2 : (1 / a) * (U - u) = (U - u) / a := by ring
  linarith

end Asym

namespace AxayC2

open Asym

variable {μ0 q0 μ1 q1 : ℝ → ℝ} {a : ℝ}

/-- **even c, γ ≥ ½, link form, far red kept** (mean colouring of the two self classes) -/
theorem self_G_ge_link_even_g (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c : ℝ} (hL : 48 ≤ L) (hLa : L ≤ a) (hc : 2 / 5 ≤ c)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8) :
    c ^ 2 / (a * (2 * L + 1)) + RedLin a (avg μ0 μ1) (avg q0 q1) c
        + BlueOne a L (avg μ0 μ1) (avg q0 q1)
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1)
        + (L / a) * ∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
            * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hX := half_even hμ0 hq0 hμ1 hq1 ha1 hL0
  have hOut := int_min_RRe2_nonneg (Col.rd ha1 hμ0 hq0) (Col.rd ha1 hμ1 hq1)
    (Y := L / 2) (by positivity)
  have h1 := self_G_ge_gen_g (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha hL hc hbal hY hβ hg hOut hX
  have h2 := self_W0 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) (by linarith) (by linarith) hLa
    (by linarith : (0:ℝ) ≤ c)
  linarith

/-- **even c, γ < ½, link form, half the far red kept** -/
theorem self_G_lt_link_even_g (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1)
    (ha : 12 ≤ a) {L c : ℝ} (hL : 200 ≤ L) (hLa : L ≤ a)
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a (avg μ0 μ1) (avg q0 q1)) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) - c) ≤ L / 2)
    (hβ : c - Q (rd a (avg μ0 μ1) (avg q0 q1)) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(L / 2), avg q0 q1 s) ≤ c / 8)
    (hG : Q (rd a (avg μ0 μ1) (avg q0 q1)) (L / 2) ≤ c + 1)
    (hE : E2 L (rd a μ0 q0) (rd a μ1 q1) ≤ 1) :
    c ^ 2 / (a * (2 * L + 1)) + (L / a) * ((1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / L) ^ 2 / 2)
        + RedLin a (avg μ0 μ1) (avg q0 q1) c + BlueOne a L (avg μ0 μ1) (avg q0 q1)
        + (c / 2) * ((1 - 1 / a) * ∫ s in (2 * c)..(L / 2), avg q0 q1 s)
      ≤ E2 L (rd a μ0 q0) (rd a μ1 q1)
        + (L / a) * (∫ ω in (0:ℝ)..(c / L), avg μ0 μ1 (L * ω)
            * max (Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0)
        + (L / a) * ∫ ω in (2 * c)..1, (1 - avg μ0 μ1 (L * ω))
            * max (-Pf (rd a (avg μ0 μ1) (avg q0 q1)) ω) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have hr0 := Col.rd ha1 hμ0 hq0
  have hr1 := Col.rd ha1 hμ1 hq1
  have hβ' := hβ
  have hG' := hG
  rw [rd_avg] at hβ' hG'
  have hfar := far_red_small_even (a := L) hr0 hr1 hL hc hc2.le hβ' hG' hE
  have hext := hext_of_far_even (a := L) hr0 hr1 (by linarith) hc hc2.le hG' hfar
  have hX := half_even hμ0 hq0 hμ1 hq1 ha1 (L := L) (by linarith)
  have hH := H_bound_even hμ0 hq0 hμ1 hq1 (by linarith) (L := L) (by linarith) (by linarith)
    hc2 hbal hext
  have h1 := self_G_lt_gen_g (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) ha (by linarith) hLa hc hc2 hδ
    hbal hY hβ hg hX hH
  have h2 := self_W0 (Col.avg hμ0 hμ1) (Col.avg hq0 hq1) (by linarith) (by linarith) hLa
    (by linarith : (0:ℝ) ≤ c)
  linarith

end AxayC2
