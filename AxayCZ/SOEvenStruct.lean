/-
  AxayCZ.SOEvenStruct — even c: the near-optimal structure (`even_near_full`) supplies every
  structure hypothesis of `even_final_ge` (γ ≥ ½) and `even_final_lt_all` (γ < ½).

  The sign hypothesis `hneg` (the averaged self density stays blue-heavy on `[2γ, 1]`) is not
  a property of every balance point. It holds for the *largest* balance point below `5/4`
  (`last_zero`): there the profile `P = Pf r̄` is `0` and is negative on `(2γ, 5/4]`.
-/
import AxayCZ.SOEvenMin4
import AxayCZ.EvenNearFinal2
import AxayCZ.SOOddStruct
import AxayCZ.SOEps2Even

open MeasureTheory Set Finset Asym AxayC2 AxayCG
open AxayCO

noncomputable section

namespace AxayCO

/-- the last zero of a continuous function on `[x₀, x₁]` that starts at `0` and ends negative -/
lemma last_zero {P : ℝ → ℝ} (hP : Continuous P) {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (h0 : P x₀ = 0)
    (h1 : P x₁ < 0) : ∃ z, x₀ ≤ z ∧ z < x₁ ∧ P z = 0 ∧ ∀ y, z < y → y ≤ x₁ → P y < 0 := by
  set S : Set ℝ := Icc x₀ x₁ ∩ {y | 0 ≤ P y} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hP)
  have hSne : S.Nonempty := ⟨x₀, ⟨le_rfl, hx⟩, by simp [h0]⟩
  have hSb : BddAbove S := ⟨x₁, fun y hy => hy.1.2⟩
  set z := sSup S with hz
  have hzS : z ∈ S := hSc.csSup_mem hSne hSb
  have hlt : ∀ y, z < y → y ≤ x₁ → P y < 0 := by
    intro y hzy hy1
    by_contra hneg
    push Not at hneg
    have hyS : y ∈ S := ⟨⟨(hzS.1.1).trans hzy.le, hy1⟩, hneg⟩
    have := le_csSup hSb hyS
    linarith
  have hz1 : z < x₁ := by
    rcases lt_or_eq_of_le hzS.1.2 with h | h
    · exact h
    · have := hzS.2; rw [h] at this; simp at this; linarith
  refine ⟨z, hzS.1.1, hz1, ?_, hlt⟩
  rcases lt_or_eq_of_le (show (0:ℝ) ≤ P z from hzS.2) with hpos | heq
  · exfalso
    obtain ⟨y, hy, hPy⟩ := intermediate_value_Icc' hz1.le hP.continuousOn
      (show (0:ℝ) ∈ Icc (P x₁) (P z) from ⟨h1.le, hpos.le⟩)
    rcases lt_or_eq_of_le hy.1 with h | h
    · have := hlt y h hy.2; linarith
    · rw [← h] at hPy; linarith
  · exact heq.symm

lemma Qrd_bounds {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) {a : ℝ} (ha : 1 ≤ a) {x : ℝ}
    (hx : 0 ≤ x) :
    (1 - 1 / a) * Q q x ≤ Q (rd a μ q) x ∧ Q (rd a μ q) x ≤ x / a + (1 - 1 / a) * Q q x := by
  have e := int_rd_split (a := a) hμ hq 0 x
  have hm0 : 0 ≤ ∫ s in (0:ℝ)..x, μ s := intervalIntegral.integral_nonneg hx (fun s _ => hμ.nonneg s)
  have hm1 : ∫ s in (0:ℝ)..x, μ s ≤ x := by
    have := Q_le hμ hx; unfold Q at this; exact this
  have hQ : Q (rd a μ q) x = (1 / a) * (∫ s in (0:ℝ)..x, μ s) + (1 - 1 / a) * Q q x := by
    unfold Q; exact e
  have ha0 : 0 < a := by linarith
  have ht0 : 0 ≤ 1 / a := by positivity
  rw [hQ]
  constructor
  · have := mul_nonneg ht0 hm0; linarith
  · have := mul_le_mul_of_nonneg_left hm1 ht0
    have e2 : 1 / a * x = x / a := by ring
    linarith

/-- red first up to `b`: the profile is at most `2x/a + 2(b + e) − x` past `b` -/
lemma pf_up_rf {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) {a Y b e x : ℝ} (ha : 1 ≤ a)
    (hRF : RedFirst q Y b e) (hbx : b ≤ x) (hxY : x ≤ Y) :
    Pf (rd a μ q) x ≤ 2 * x / a + 2 * (b + e) - x := by
  obtain ⟨hb0, hbY, hAB⟩ := hRF
  have hx0 : 0 ≤ x := hb0.trans hbx
  have h1 := (Qrd_bounds hμ hq ha hx0).2
  have hqx : Q q x ≤ Q q Y := Q_mono hq hxY
  have hqb : Q q b ≤ b := Q_le hq hb0
  have hq0 : 0 ≤ Q q x := Q_nonneg hq hx0
  have ha0 : 0 < a := by linarith
  have hk : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hk0 : 0 ≤ 1 / a := by positivity
  have : (1 - 1 / a) * Q q x ≤ Q q x := by nlinarith
  unfold Pf
  have e2 : 2 * x / a = 2 * (x / a) := by ring
  linarith

/-- red first up to `b`: past `b` the profile grows at most `2(y − x)/a + 2e − (y − x)` -/
lemma pf_inc_rf {μ q : ℝ → ℝ} (hμ : Col μ) (hq : Col q) {a Y b e x y : ℝ} (ha : 1 ≤ a)
    (hRF : RedFirst q Y b e) (hbx : b ≤ x) (hxy : x ≤ y) (hyY : y ≤ Y) :
    Pf (rd a μ q) y - Pf (rd a μ q) x ≤ 2 * (y - x) / a + 2 * e - (y - x) := by
  obtain ⟨hb0, hbY, hAB⟩ := hRF
  have ha0 : 0 < a := by linarith
  have e1 := Q_sub (Col.rd ha hμ hq) x y
  have e2 := int_rd_split (a := a) hμ hq x y
  have e3 := Q_sub hμ x y
  have e4 := Q_sub hq x y
  have hμl := Q_lip hμ hxy
  have hμm := Q_mono hμ hxy
  have hqm := Q_mono hq hxy
  have hqY : Q q y ≤ Q q Y := Q_mono hq hyY
  have hqbx : Q q b ≤ Q q x := Q_mono hq hbx
  have hqb : Q q b ≤ b := Q_le hq hb0
  have hk : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hk0 : 0 ≤ 1 / a := by positivity
  have hD : Q (rd a μ q) y - Q (rd a μ q) x
      = (1 / a) * (Q μ y - Q μ x) + (1 - 1 / a) * (Q q y - Q q x) := by
    rw [e1, e2, e3, e4]
  have t1 : (1 / a) * (Q μ y - Q μ x) ≤ (1 / a) * (y - x) := mul_le_mul_of_nonneg_left hμl hk0
  have t2 : (1 - 1 / a) * (Q q y - Q q x) ≤ Q q y - Q q x := by nlinarith
  unfold Pf
  have e5 : 2 * (y - x) / a = 2 * ((1 / a) * (y - x)) := by ring
  linarith

/-- the even lower bound -/
def evenLow (a c : ℕ) : ℝ :=
  ((c:ℝ) - 1) * c / (2 * a * (a + c)) - (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) - 145 * (c:ℝ) ^ 4 / (a:ℝ) ^ 4

variable {a c h m : ℕ}

set_option maxHeartbeats 8000000 in
/-- **even c, red-first branch.** -/
theorem even_near_core (hco : Nat.Coprime a c) (hch : c = 2 * h) (hh2 : 2 ≤ h)
    (ha34 : 2 ^ 34 * c ^ 7 ≤ a) (hm : 1 ≤ m) (col : ℕ → Bool) {B X₁ X₂ b γ₀ : ℝ}
    (hX₁ : X₁ ≤ 1 / (128 * h)) (hX₂48 : X₂ ≤ 1 / 48) (hX₂ : (h:ℝ) * X₂ ≤ 1 / 12)
    (hRF : RedFirst (AxayC2.avg (qC a c c (c * m) col) (qC a c h (c * m) col))
      ((a:ℝ) / c / 2) b (2 * c / ((a:ℝ) / c)))
    (hbal0 : Q (AxayC2.avg (rd a (muC a c c (c * m) col) (qC a c c (c * m) col))
      (rd a (muC a c h (c * m) col) (qC a c h (c * m) col))) (2 * γ₀) = γ₀)
    (hγ01 : 2 / 5 ≤ γ₀) (hγ02 : γ₀ ≤ 3 / 5) (hb53 : b ≤ 53 / 100) (hb48 : 48 / 100 ≤ b)
    (hCQ : ∀ j ∈ Finset.Ico 1 h,
      CoarseQ ((a:ℝ) / c) B X₁ X₂ (rC a c j (c * m) col) (rC a c (c - j) (c * m) col)) :
    evenLow a c ≤ JOC a c m col + ∑ j ∈ Finset.Ico 1 c, JPC a c m j col := by
  -- arithmetic
  have hh : 1 ≤ h := by omega
  have hc1N : 1 ≤ c := by omega
  have hchr : (c:ℝ) = 2 * h := by exact_mod_cast hch
  have hh2r : (2:ℝ) ≤ h := by exact_mod_cast hh2
  have hcr : (4:ℝ) ≤ c := by linarith
  have har : (2:ℝ) ^ 34 * (c:ℝ) ^ 7 ≤ a := by exact_mod_cast ha34
  have hc0 : (0:ℝ) < c := by linarith
  have hc2 : (16:ℝ) ≤ (c:ℝ) ^ 2 := by nlinarith
  have hc5 : (1024:ℝ) ≤ (c:ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hcr 5
    norm_num at this; linarith
  have hc7 : (c:ℝ) ^ 7 = (c:ℝ) ^ 2 * (c:ℝ) ^ 5 := by ring
  have hc2a : 2 ^ 34 * (c:ℝ) ^ 2 ≤ a := by nlinarith
  have ha0 : (0:ℝ) < a := by nlinarith
  have hca : c ≤ a := by
    have : (c:ℝ) ≤ a := by nlinarith
    exact_mod_cast this
  have ha2 : 2 ≤ a := by omega
  have ha1 : (1:ℝ) ≤ a := by nlinarith
  have ha1000 : (1000:ℝ) ≤ a := by nlinarith
  have ha200 : 200 * (c:ℝ) ≤ a := by nlinarith
  set Λ : ℝ := (a:ℝ) / c with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hΛ200 : 200 ≤ Λ := by rw [hΛ, le_div_iff₀ hc0]; linarith
  have hΛa : Λ ≤ a := by rw [hΛ, div_le_iff₀ hc0]; nlinarith
  set e : ℝ := 2 * c / Λ with he_def
  have he0 : 0 ≤ e := by positivity
  have he : e ≤ 1 / 100000 := by
    have e1 : e = 2 * (c:ℝ) ^ 2 / a := by rw [he_def, hΛ]; field_simp
    rw [e1, div_le_iff₀ ha0]; nlinarith
  have hia : 1 / (a:ℝ) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
  have hia0 : 0 ≤ 1 / (a:ℝ) := by positivity
  -- columns
  have hμc : Col (muC a c c (c * m) col) := col_muC a c _ _ col
  have hqc : Col (qC a c c (c * m) col) := col_qC hco hc1N le_rfl hca ha2 _ col
  have hμh : Col (muC a c h (c * m) col) := col_muC a c _ _ col
  have hqh : Col (qC a c h (c * m) col) := col_qC hco hh (by omega) hca ha2 _ col
  have hrc : Col (rC a c c (c * m) col) := col_rC hco hc1N le_rfl hca ha2 _ col
  have hrh : Col (rC a c h (c * m) col) := col_rC hco hh (by omega) hca ha2 _ col
  set μb := AxayC2.avg (muC a c c (c * m) col) (muC a c h (c * m) col) with hμb
  set qb := AxayC2.avg (qC a c c (c * m) col) (qC a c h (c * m) col) with hqb
  have hμbC : Col μb := Col.avg hμc hμh
  have hqbC : Col qb := Col.avg hqc hqh
  set rb := rd (a:ℝ) μb qb with hrb
  have hrbC : Col rb := Col.rd ha1 hμbC hqbC
  have hrb' : rb = AxayC2.avg (rC a c c (c * m) col) (rC a c h (c * m) col) := by
    rw [hrb, hμb, hqb, AxayC2.rd_avg]; rfl
  have hQb : ∀ ω, Q rb ω = (Q (rC a c c (c * m) col) ω + Q (rC a c h (c * m) col) ω) / 2 :=
    fun ω => by rw [hrb']; exact Q_avg hrc hrh ω
  have hPb : ∀ ω, Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω = 2 * Pf rb ω := by
    intro ω; unfold Pf; rw [hQb ω]; ring
  have hbal0' : Q rb (2 * γ₀) = γ₀ := by
    rw [hrb, hμb, hqb, ← avg_rd]; exact hbal0
  -- the last balance point below 5/4
  have hRF' := hRF
  obtain ⟨hb0, hbY, hAB⟩ := hRF'
  have hY : (5 / 4 : ℝ) ≤ Λ / 2 := by linarith
  have hP54 : Pf rb (5 / 4) < 0 := by
    have := pf_up_rf hμbC hqbC ha1 hRF (by linarith : b ≤ 5 / 4) hY
    have : 2 * (5 / 4 : ℝ) / a ≤ 1 / 1000 := by
      rw [div_le_iff₀ ha0]; nlinarith
    linarith
  have hP0 : Pf rb (2 * γ₀) = 0 := by unfold Pf; rw [hbal0']; ring
  have hγ0u : 2 * γ₀ ≤ 5 / 4 := by linarith
  obtain ⟨z, hz0, hz1, hPz, hneg0⟩ := last_zero (continuous_Pf hrbC) hγ0u hP0 hP54
  set γ : ℝ := z / 2 with hγdef
  have hz : z = 2 * γ := by rw [hγdef]; ring
  rw [hz] at hz0 hz1 hPz hneg0
  have hbal : Q rb (2 * γ) = γ := by unfold Pf at hPz; linarith
  have hb2γ : b ≤ 2 * γ := by linarith
  -- where γ sits
  have hγlo : (1 - 1 / (a:ℝ)) * (b - e) ≤ γ := by
    have h1 := (Qrd_bounds hμbC hqbC ha1 (show (0:ℝ) ≤ 2 * γ by linarith)).1
    have h2 := Q_mono hqbC hb2γ
    have h3 : b - e ≤ Q qb b := by
      have := Q_mono hqbC hbY; linarith
    have hk : 0 ≤ 1 - 1 / (a:ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left (h3.trans h2) hk
    linarith
  have hγhi : γ ≤ b + e + 4 / (a:ℝ) := by
    have := pf_up_rf hμbC hqbC ha1 hRF hb2γ (by linarith)
    rw [hPz] at this
    have : 2 * (2 * γ) / (a:ℝ) ≤ 4 / a := by
      rw [div_le_div_iff₀ ha0 ha0]; nlinarith
    have : (0:ℝ) ≤ 4 / a := by positivity
    linarith
  have h613 : 6 / 13 ≤ γ := by
    have k1 : 1 - 1 / 100000 ≤ 1 - 1 / (a:ℝ) := by linarith
    have k2 : 48 / 100 - 1 / 100000 ≤ b - e := by linarith
    have := mul_le_mul k1 k2 (by norm_num) (by linarith)
    linarith
  have h4a : 4 / (a:ℝ) = 4 * (1 / a) := by ring
  have h3a : 3 / (a:ℝ) = 3 * (1 / a) := by ring
  have hγ54 : γ ≤ 54 / 100 := by linarith
  have hγ25 : 2 / 5 ≤ γ := by linarith
  have hδ : 1 / 2 - γ ≤ γ / 12 := by linarith
  set κ : ℝ := e + 4 / (a:ℝ) with hκ_def
  have hκ0 : 0 ≤ κ := by positivity
  have hκ : κ ≤ 1 / 1000 := by
    have : 4 / (a:ℝ) = 4 * (1 / a) := by ring
    linarith
  have hγb : γ - b ≤ κ := by linarith
  -- self structure
  obtain ⟨hY', hβs, hg, hG⟩ := Asym.self_struct (a := (a:ℝ)) hμbC hqbC hΛ200 hΛa hRF
    (by linarith) hbal hγ25 (by linarith)
  -- orientation
  let σ : ℕ → Bool := fun j => decide (3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
      ∧ Q (rC a c (c - j) (c * m) col) 1 ≤ X₂)
  have horient : ∀ j ∈ Finset.Ico 1 h,
      3 / 4 - Q (rC a c (plC c σ j) (c * m) col) (3 / 4) ≤ X₁
        ∧ Q (rC a c (mnC c σ j) (c * m) col) 1 ≤ X₂ := by
    intro j hj
    unfold plC mnC
    by_cases hs : 3 / 4 - Q (rC a c j (c * m) col) (3 / 4) ≤ X₁
        ∧ Q (rC a c (c - j) (c * m) col) 1 ≤ X₂
    · have : σ j = true := by simp only [σ]; exact decide_eq_true hs
      rw [if_pos this, if_pos this]; exact hs
    · have : σ j = false := by simp only [σ]; exact decide_eq_false hs
      have hn : ¬ σ j = true := by simp [this]
      rw [if_neg hn, if_neg hn]
      rcases hCQ j hj with ⟨-, p2, p3⟩ | ⟨-, p2, p3⟩
      · exact (hs ⟨p2, p3⟩).elim
      · exact ⟨p2, p3⟩
  set S := Finset.Ico 1 h with hS
  have hcard : (S.card : ℝ) = h - 1 := by
    rw [hS, Nat.card_Ico]; push_cast [Nat.cast_sub (by omega : 1 ≤ h)]; ring
  have hcolp : ∀ j ∈ S, Col (μpC a c m col σ j) ∧ Col (qpC a c m col σ j) := by
    intro j hj
    obtain ⟨p1, p2⟩ := plC_memE hch σ hj
    exact ⟨col_muC a c _ _ col, col_qC hco p1 p2 hca ha2 _ col⟩
  have hεj : ∀ j ∈ S, 1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4) ≤ X₁ := by
    intro j hj
    obtain ⟨h1, h2⟩ := hcolp j hj
    rw [← Q_one_sub_rd h1 h2, Asym.Q_compl _ (Col.rd ha1 h1 h2)]
    exact (horient j hj).1
  have hhX₁ : ((h:ℝ) - 1) * X₁ ≤ 1 / 128 := by
    rcases le_total X₁ 0 with h0 | h0
    · nlinarith
    · have : (h:ℝ) * X₁ ≤ (h:ℝ) * (1 / (128 * h)) := mul_le_mul_of_nonneg_left hX₁ (by linarith)
      have e : (h:ℝ) * (1 / (128 * h)) = 1 / 128 := by field_simp
      nlinarith
  have hεS : ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 128 := by
    have := Finset.sum_le_sum hεj
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    linarith
  have hε : 2 * ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
      + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) ≤ 1 / 64 := by
    linarith
  have hQf : ∀ j ∈ S, Q (fmC a c m col σ j) 1 ≤ 1 / 48 := fun j hj =>
    ((horient j hj).2).trans hX₂48
  have hhX₂ : ((h:ℝ) - 1) * X₂ ≤ 1 / 12 := by
    rcases le_total X₂ 0 with h0 | h0
    · nlinarith
    · nlinarith
  have hPsum : ∑ j ∈ S, Q (fmC a c m col σ j) 1 ≤ 1 / 12 := by
    have := Finset.sum_le_sum (fun j hj => (horient j hj).2)
    have e : ∑ j ∈ S, Q (fmC a c m col σ j) 1 = ∑ j ∈ S, Q (rC a c (mnC c σ j) (c * m) col) 1 := rfl
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    linarith
  have hX2' := AxayCO.hX_mid_near_even S (fmC a c m col σ) hμc hqc hμh hqh ha1000
    (by linarith : (4:ℝ) ≤ Λ) hRF (by rw [avg_rd, ← hμb, ← hqb, ← hrb]; exact hbal)
    (by linarith) hb2γ hγb hb53 hκ (by linarith) hPsum
  have hX2 : ∀ ω ∈ Icc (5 / 4 : ℝ) 2, 2 * ∑ j ∈ S, Q (fmC a c m col σ j) 1
      ≤ -(Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) := by
    intro ω hω
    have := hX2' ω ⟨by linarith [hω.1], hω.2⟩
    rw [avg_rd, ← hμb, ← hqb, ← hrb] at this
    rw [hPb ω]; linarith
  -- the low range
  have hYlo : ∀ ω, 0 ≤ ω → YloC S a (μpC a c m col σ) (qpC a c m col σ) ω ≤ 1 / 64 := by
    intro ω hω
    unfold YloC
    have : ∑ j ∈ S, Q (klF (rd a (μpC a c m col σ j) (qpC a c m col σ j))) ω
        ≤ ∑ j ∈ S, (1 / (a:ℝ) * Q (fun x => 1 - μpC a c m col σ j x) (3 / 4)
          + (1 - 1 / (a:ℝ)) * Q (fun x => 1 - qpC a c m col σ j x) (3 / 4)) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, h2⟩ := hcolp j hj
      rw [Q_klF_eq ha1 h1 h2 hω]
      have m1 := Q_mono h1.compl (min_le_right ω (3 / 4 : ℝ))
      have m2 := Q_mono h2.compl (min_le_right ω (3 / 4 : ℝ))
      have k1 : 0 ≤ 1 - 1 / (a:ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left m1 hia0
      have := mul_le_mul_of_nonneg_left m2 k1
      linarith
    linarith
  have hYhi : ∀ mm ω, 0 ≤ ω → ω ≤ 3 / 4 → YhiC S a (μpC a c m col σ) mm ω = 0 := by
    intro mm ω h0 h1
    unfold YhiC
    rw [Finset.sum_eq_zero (fun j _ => Q_khF_low h0 h1)]; ring
  have hPf : ∀ ω ∈ Icc (1 / 16 : ℝ) γ, 1 / 64 ≤ Pf rb ω := by
    intro ω hω
    have := pf_low (a := (a:ℝ)) hμbC hqbC ha1 hRF hγb hκ0 (by linarith [hω.1]) hω.2
    have h2a : ω / (a:ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ ha0]; nlinarith [hω.2]
    linarith [hω.1]
  have hlow : ∀ mm, ∀ ω ∈ Icc (1 / 16 : ℝ) γ,
      YloC S a (μpC a c m col σ) (qpC a c m col σ) ω + YhiC S a (μpC a c m col σ) mm ω
        ≤ (Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω) / 2 := by
    intro mm ω hω
    have h0 : (0:ℝ) ≤ ω := by linarith [hω.1]
    rw [hYhi mm ω h0 (by linarith [hω.2]), hPb ω]
    linarith [hYlo ω h0, hPf ω hω]
  have hbal' : Q (rd (a:ℝ) (avg (muC a c c (c * m) col) (muC a c h (c * m) col))
      (avg (qC a c c (c * m) col) (qC a c h (c * m) col))) (2 * γ) = γ := hbal
  have hlowE : 0 ≤ (c:ℝ) ^ 5 / (2 * (a:ℝ) ^ 4) := by positivity
  unfold evenLow
  rcases lt_or_ge γ (1 / 2) with hlt | hge
  · -- γ < ½: mm = 2γ
    have hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - (2 * e + 1 / (a:ℝ)))
        ≤ -(Pf (rC a c c (c * m) col) (2 * γ + t) + Pf (rC a c h (c * m) col) (2 * γ + t)) := by
      intro t ht
      have := pf_inc_rf hμbC hqbC ha1 hRF hb2γ (by linarith [ht.1] : 2 * γ ≤ 2 * γ + t)
        (by linarith [ht.2])
      have hP0' : Pf rb (2 * γ) = 0 := hPz
      have : 2 * (2 * γ + t - 2 * γ) / (a:ℝ) ≤ 1 / (a:ℝ) := by
        rw [div_le_div_iff₀ ha0 ha0]; nlinarith [ht.2]
      rw [hPb]; linarith
    have hnegE : ∀ ω ∈ Icc (2 * γ) 1,
        Pf (rC a c c (c * m) col) ω + Pf (rC a c h (c * m) col) ω ≤ 0 := by
      intro ω hω
      rw [hPb]
      rcases lt_or_eq_of_le hω.1 with h | h
      · have := hneg0 ω h (by linarith [hω.2]); linarith
      · rw [← h, hPz]; norm_num
    exact even_final_lt_all hco hch hca ha2 hm hh2 ha200 col σ hγ25 hlt hδ hbal' hY' hβs hg hG
      (by norm_num : (0:ℝ) ≤ 1 / 16) (by norm_num) (by linarith) (hlow (2 * γ)) hε hQf hX2
      (by positivity) (by linarith) hXr hnegE
  · -- γ ≥ ½: mm = 1
    have hXr : ∀ t ∈ Icc (0:ℝ) (1 / 6), 2 * (t - (2 * e + 3 / (a:ℝ) + 6 / 100))
        ≤ -(Pf (rC a c c (c * m) col) (1 + t) + Pf (rC a c h (c * m) col) (1 + t)) := by
      intro t ht
      have := pf_up_rf hμbC hqbC ha1 hRF (by linarith [ht.1] : b ≤ 1 + t) (by linarith [ht.2])
      have : 2 * (1 + t) / (a:ℝ) ≤ 3 / (a:ℝ) := by
        rw [div_le_div_iff₀ ha0 ha0]; nlinarith [ht.2]
      rw [hPb]; linarith
    have := even_final_ge hco hch hca ha2 hm hh2 ha200 col σ hge (by linarith) hbal' hY' hβs hg
      (by norm_num : (0:ℝ) ≤ 1 / 16) (by norm_num) (by linarith) (hlow 1) hε hQf hX2
      (by positivity) (by linarith) hXr
    linarith

end AxayCO
