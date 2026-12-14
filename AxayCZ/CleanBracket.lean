/-
  AxayCZ.CleanBracket — the window lower bound for RR of a red-first class, and the
  weighted-integral bound that turns a small ledger into a small coupled mass.

  * `def_sub`     : if `q` is red-first on `[0, Y]` with threshold `b` and error `e`, then on any
                    `[x, y] ⊆ [0, b]` the blue mass `(y − x) − ∫ₓʸ q` is at most `e`.
  * `rd_def_sub`  : the same for `r = rd a μ q` with error `b/a + e`.
  * `RR_ge_tent`  : if every `[x, y] ⊆ [0, b]` has blue mass `≤ e`, then for `0 ≤ ω ≤ 2b`
                    `RR r ω ≥ min ω (2b − ω) − 2e`.
  * `int_le_of_weighted` : `0 ≤ f ≤ 1`, `g ≥ m > 0` on `[u, p]`, `∫ᵤᵖ f g ≤ L` give
                    `∫ᵤᵛ f ≤ (v − p) + L/m`.
  Prepared with an AI Assistant.
-/
import Asym.Thr1
import Asym.Swap

open MeasureTheory Set Asym

noncomputable section

namespace AxayBath

variable {q r μ : ℝ → ℝ}

/-- blue mass of a red-first class on a sub-window of `[0, b]` -/
lemma def_sub (hq : Col q) {Y b e : ℝ} (h : RedFirst q Y b e) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    (y - x) - (Q q y - Q q x) ≤ e := by
  obtain ⟨hb0, hbY, herr⟩ := h
  have hred : 0 ≤ Q q Y - Q q b := sub_nonneg.mpr (Q_mono hq hbY)
  have h1 : 0 ≤ x - Q q x := by linarith [Q_le hq hx]
  have h2 : 0 ≤ (b - y) - (Q q b - Q q y) := by
    rw [Q_sub hq]
    have hii := ii_col hq y b
    have : ∫ ξ in y..b, q ξ ≤ ∫ ξ in y..b, (1:ℝ) :=
      intervalIntegral.integral_mono_on hy hii intervalIntegrable_const (fun ξ _ => hq.le_one ξ)
    simp at this; linarith
  linarith

/-- the same for the red density `rd a μ q` -/
lemma rd_def_sub {a : ℝ} (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {Y b e : ℝ}
    (h : RedFirst q Y b e) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    (y - x) - (Q (rd a μ q) y - Q (rd a μ q) x) ≤ b / a + e := by
  have hr : Col (rd a μ q) := Col.rd ha hμ hq
  have ha0 : 0 < a := by linarith
  have hw := one_sub_inv_nonneg ha
  have hd := def_sub hq h hx hxy hy
  have he0 : 0 ≤ e := by
    have := def_sub hq h hx le_rfl (le_trans hxy hy); simpa using this
  rw [Q_sub hr, Q_sub hq] at *
  have hlow : ∫ ξ in x..y, (1 - 1 / a) * q ξ ≤ ∫ ξ in x..y, rd a μ q ξ :=
    intervalIntegral.integral_mono_on hxy ((ii_col hq x y).const_mul _) (ii_col hr x y)
      (fun ξ _ => by unfold rd; have := hμ.nonneg ξ; have : 0 ≤ μ ξ / a := by positivity
                     linarith)
  rw [intervalIntegral.integral_const_mul] at hlow
  have hqle : ∫ ξ in x..y, q ξ ≤ y - x := by
    have : ∫ ξ in x..y, q ξ ≤ ∫ ξ in x..y, (1:ℝ) :=
      intervalIntegral.integral_mono_on hxy (ii_col hq x y) intervalIntegrable_const
        (fun ξ _ => hq.le_one ξ)
    simpa using this
  have hyx : y - x ≤ b := by linarith
  have k1 : (y - x) / a ≤ b / a := by gcongr
  have k2 : (1 / a) * (∫ ξ in x..y, q ξ) ≤ (y - x) / a := by
    rw [one_div_mul_eq_div]; gcongr
  have k3 : (1 - 1 / a) * ((y - x) - ∫ ξ in x..y, q ξ) ≤ e := by
    have h0 : 0 ≤ (y - x) - ∫ ξ in x..y, q ξ := by linarith
    have : (1 - 1 / a) ≤ 1 := by have : 0 < 1 / a := by positivity
                                 linarith
    nlinarith
  nlinarith

/-- **tent bound**: `RR r ω ≥ min ω (2b − ω) − 2e` on `[0, 2b]` -/
lemma RR_ge_tent (hr : Col r) {b e ω : ℝ}
    (hdef : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b → (y - x) - (Q r y - Q r x) ≤ e)
    (hω0 : 0 ≤ ω) (hω2 : ω ≤ 2 * b) :
    min ω (2 * b - ω) - 2 * e ≤ RR r ω := by
  by_cases hωb : ω ≤ b
  · have h1 := RR_ge hr hω0
    have h2 := hdef 0 ω le_rfl hω0 hωb
    have hQ0 : Q r 0 = 0 := by unfold Q; simp
    rw [hQ0] at h2
    have : min ω (2 * b - ω) ≤ ω := min_le_left _ _
    linarith
  · push_neg at hωb
    have h1 := RR_ge_window hr hωb.le hω2
    have h2 := hdef (ω - b) b (by linarith) (by linarith) le_rfl
    have : min ω (2 * b - ω) ≤ 2 * b - ω := min_le_right _ _
    linarith

/-- a weight bounded below turns a weighted bound into a mass bound -/
lemma int_le_of_weighted {f g : ℝ → ℝ} {u p v m L : ℝ} (hup : u ≤ p) (hpv : p ≤ v) (hm : 0 < m)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfi : IntervalIntegrable f volume u v) (hfgi : IntervalIntegrable (fun x => f x * g x) volume u p)
    (hg : ∀ x ∈ Icc u p, m ≤ g x) (hL : ∫ x in u..p, f x * g x ≤ L) :
    ∫ x in u..v, f x ≤ (v - p) + L / m := by
  have hfi1 : IntervalIntegrable f volume u p :=
    hfi.mono_set (by rw [uIcc_of_le hup, uIcc_of_le (le_trans hup hpv)]; exact Icc_subset_Icc le_rfl hpv)
  have hfi2 : IntervalIntegrable f volume p v :=
    hfi.mono_set (by rw [uIcc_of_le hpv, uIcc_of_le (le_trans hup hpv)]; exact Icc_subset_Icc hup le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hfi1 hfi2]
  have a1 : ∫ x in u..p, m * f x ≤ ∫ x in u..p, f x * g x :=
    intervalIntegral.integral_mono_on hup (hfi1.const_mul m) hfgi (fun x hx => by
      have := hg x hx; have := hf0 x; nlinarith)
  rw [intervalIntegral.integral_const_mul] at a1
  have a2 : ∫ x in u..p, f x ≤ L / m := by
    rw [le_div_iff₀ hm]; linarith
  have a3 : ∫ x in p..v, f x ≤ ∫ x in p..v, (1:ℝ) :=
    intervalIntegral.integral_mono_on hpv hfi2 intervalIntegrable_const (fun x _ => hf1 x)
  simp at a3
  linarith

end AxayBath
