/-
  AxayCZ.C2X9 — localisation for c = 2 (the two-class analogue of `Asym.G_core5`) and the
  exact continuum lower bound

      J2_exact : J2 ≥ a / (2 D₂),   D₂ = a³ + 2a² − a + 2   (real a ≥ 262144, every datum).

  Lemma S′ at the scale X = a/2 puts the mean q̄ within 4/a of a threshold b; Lemma R′
  excludes b ≥ a/32 and b < 1/2048, Lemma H′ (e = 9/a) excludes b ≤ 1/2 − 45/a; in the main
  range the intermediate value theorem gives the balanced point c of the mean, the far-red
  lemma is applied to each class, and `J2_ge_of_bal` finishes.
-/
import AxayCZ.C2X8
import AxayCZ.C2Main
import Asym.Bal6

open MeasureTheory Set Asym

noncomputable section

namespace AxayC2

variable {μ0 q0 μ1 q1 ρ μ q : ℝ → ℝ} {a : ℝ}

/-- the two per-class excess integrals are paid by `2 J2` -/
lemma E_cls_le (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 1 ≤ a) :
    E (a / 2) (rd a μ0 q0) + E (a / 2) (rd a μ1 q1) ≤ 2 * J2 a μ0 q0 μ1 q1 ρ := by
  have h0 := Col.rd ha hμ0 hq0
  have h1 := Col.rd ha hμ1 hq1
  have hχ := Col.avg hμ0 hμ1
  have ha2 : (0:ℝ) ≤ a / 2 := by linarith
  have i0 := ii_min_RR_BB h0 le_rfl ha2
  have i1 := ii_min_RR_BB h1 le_rfl ha2
  have hJ := J2_ge hμ0 hq0 hμ1 hq1 hρ ha le_rfl ha2 le_rfl
    (g := fun ω => (min (RR (rd a μ0 q0) ω) (BB (rd a μ0 q0) ω)
      + min (RR (rd a μ1 q1) ω) (BB (rd a μ1 q1) ω)) / 2)
    (by exact (i0.add i1).div_const 2) (fun ω _ => by
      refine le_trans ?_ (cost2_ge_min hχ hρ ω)
      unfold RR2 BB2
      have := min_le_left (RR (rd a μ0 q0) ω) (BB (rd a μ0 q0) ω)
      have := min_le_left (RR (rd a μ1 q1) ω) (BB (rd a μ1 q1) ω)
      have := min_le_right (RR (rd a μ0 q0) ω) (BB (rd a μ0 q0) ω)
      have := min_le_right (RR (rd a μ1 q1) ω) (BB (rd a μ1 q1) ω)
      exact le_min (by linarith) (by linarith))
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i0 i1] at hJ
  unfold E; linarith

lemma E_nonneg' (hr : Col r) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ E X r := by
  unfold E
  apply intervalIntegral.integral_nonneg hX
  intro ω hω
  exact le_min (RR_nonneg hr hω.1) (BB_nonneg hr hω.1)

/-- the outer-pair condition for one class at scale `a/2` -/
lemma hext_cls (hμ : Col μ) (hq : Col q) (ha : 400 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c)
    (hc2 : c ≤ 1 / 2) (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hG : Q (rd a μ q) (a / 2 / 2) ≤ c + 1) (hE : E (a / 2) (rd a μ q) ≤ 1) :
    ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe (rd a μ q) (a / 2 / 2) ω ≤ BBe (rd a μ q) (a / 2 / 2) ω := by
  have hr : Col (rd a μ q) := Col.rd (by linarith) hμ hq
  have hfar := far_red_small hr (a := a / 2) (by linarith) hc1 hc2 hβ hG hE
  have h := hext_of_far hr (a := a / 2) (by linarith) hc1 hc2 hG hfar
  intro ω hω
  exact h ω ⟨hω.1, by linarith [hω.2]⟩

/-- per-class blue deficit at `c` from the mean threshold at `b` -/
lemma blue_cls_at (hq : Col q) {b c κ e : ℝ} (hκ : 0 ≤ κ) (hcb : c ≤ b + κ)
    (he : b - Q q b ≤ e) : c - Q q c ≤ e + κ := by
  rcases le_total c b with h | h
  · have := blue_mono hq h; linarith
  · have := Q_mono hq h; linarith

set_option maxHeartbeats 4000000 in
/-- the core of the exact bound for c = 2, for a red-first threshold of the mean -/
theorem G2_core (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 262144 ≤ a) {b : ℝ}
    (hb : RedFirst (avg q0 q1) (a / 2 / 2) b (4 / a))
    (hJ : J2 a μ0 q0 μ1 q1 ρ < 1 / (2 * a ^ 2)) :
    a / (2 * D2 a) ≤ J2 a μ0 q0 μ1 q1 ρ := by
  obtain ⟨hb0, hbY, hbl⟩ := hb
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hqb : Col (avg q0 q1) := Col.avg hq0 hq1
  have hχ : Col (avg μ0 μ1) := Col.avg hμ0 hμ1
  have h2a2 : 0 < 2 * a ^ 2 := by positivity
  have hbQ : 0 ≤ b - Q (avg q0 q1) b := by linarith [Q_le hqb hb0]
  have hQY : 0 ≤ Q (avg q0 q1) (a / 2 / 2) - Q (avg q0 q1) b := by linarith [Q_mono hqb hbY]
  have h1b : b - Q (avg q0 q1) b ≤ 4 / a := by linarith
  have h2b : Q (avg q0 q1) (a / 2 / 2) - Q (avg q0 q1) b ≤ 4 / a := by linarith
  have h4a : 4 / a ≤ 1 / 65536 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have e84 : 8 / a = 2 * (4 / a) := by ring
  have hcl0 : b - Q q0 b ≤ 8 / a := by have := blue_cls0 hq0 hq1 hb0; linarith
  have hcl1 : b - Q q1 b ≤ 8 / a := by have := blue_cls1 hq0 hq1 hb0; linarith
  have hcr0 : Q q0 (a / 2 / 2) - Q q0 b ≤ 8 / a := by have := red_cls0 hq0 hq1 hbY; linarith
  have hcr1 : Q q1 (a / 2 / 2) - Q q1 b ≤ 8 / a := by have := red_cls1 hq0 hq1 hbY; linarith
  have hcontra : ∀ x : ℝ, 1 / (2 * a ^ 2) ≤ x → x ≤ J2 a μ0 q0 μ1 q1 ρ → False := by
    intro x hx hxJ; linarith
  have haa : (262144:ℝ) * 262144 ≤ a * a := mul_le_mul ha ha (by norm_num) ha0.le
  have hsq : a * a = a ^ 2 := by ring
  have hsmall : 1 / (2 * a ^ 2) ≤ 1 / 65536 := by
    rw [div_le_div_iff₀ h2a2 (by norm_num)]; linarith
  have hL : (a / 32) ^ 2 / (64 * a ^ 2) = 1 / 65536 := by field_simp; ring
  rcases le_or_gt (a / 32) b with hbig | hb1
  · -- wide red: Lemma R′
    exfalso
    have hblL : a / 32 - Q (avg q0 q1) (a / 32) ≤ a / 32 / 32 := by
      have := blue_mono hqb hbig
      have : 4 / a ≤ a / 32 / 32 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      linarith
    have hbl16 : 1 / 16 - Q (avg q0 q1) (1 / 16) ≤ 1 / 1024 := by
      have := blue_mono hqb (show (1:ℝ) / 16 ≤ b by linarith)
      linarith
    have hR := AxayC2.lemmaR2 hμ0 hq0 hμ1 hq1 hρ (a := a) (L := a / 32) (by linarith) le_rfl
      (by linarith) hblL hbl16
    rw [hL] at hR
    exact hcontra _ hsmall hR
  rcases lt_or_ge b (1 / 2048) with hsm | hb2
  · -- wide red after swapping the colours
    exfalso
    have hq0' := hq0.swap; have hq1' := hq1.swap
    have hμ0' := hμ0.swap; have hμ1' := hμ1.swap; have hρ' := hρ.swap
    rw [← J2_swap ha0.ne' μ0 q0 μ1 q1 ρ] at hcontra
    have hQL : Q (avg q0 q1) (a / 32) ≤ b + 4 / a := by
      have := Q_mono hqb (show a / 32 ≤ a / 2 / 2 by linarith)
      have := Q_le hqb hb0
      linarith
    have hblL : a / 32 - Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (a / 32)
        ≤ a / 32 / 32 := by
      rw [avg_compl, Q_compl _ hqb]
      have : (1:ℝ) / 2048 + 1 / 65536 ≤ a / 32 / 32 := by
        rw [div_div, le_div_iff₀ (by norm_num)]; linarith
      linarith
    have hbl16 : 1 / 16 - Q (avg (fun y => 1 - q0 y) (fun y => 1 - q1 y)) (1 / 16)
        ≤ 1 / 1024 := by
      rw [avg_compl, Q_compl _ hqb]
      have := Q_mono hqb (show (1:ℝ) / 16 ≤ a / 2 / 2 by linarith)
      have := Q_le hqb hb0
      linarith
    have hR := AxayC2.lemmaR2 hμ0' hq0' hμ1' hq1' hρ' (a := a) (L := a / 32) (by linarith)
      le_rfl (by linarith) hblL hbl16
    rw [hL] at hR
    exact hcontra _ hsmall hR
  rcases le_or_gt b (1 / 2 - 45 / a) with hII | hmain
  · -- intermediate threshold: Lemma H′ with e = 9/a
    exfalso
    set e := 9 / a with he
    have he0 : 0 < e := by positivity
    have h45 : 45 / a ≤ 1 / 4096 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    have h45p : 0 ≤ 45 / a := by positivity
    have hb12 : b ≤ 1 / 2 := by linarith
    have hb1' : b ≤ 1 := by linarith
    have hba1 : b / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
    have hba2 : (1 - b) / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
    have e9 : e = 1 / a + 8 / a := by rw [he]; ring
    have h8 : 2 * (4 / a) = 8 / a := by ring
    have hQ1 := Q_mono hqb (show (1:ℝ) ≤ a / 2 / 2 by linarith)
    have hred : Q (avg q0 q1) 1 - Q (avg q0 q1) b ≤ 4 / a := by linarith
    have hH := AxayC2.lemmaH2 hμ0 hq0 hμ1 hq1 hρ (a := a) (b := b) (e := e) (by linarith)
      (by linarith) he0
      (by have := blue_rd_le ha1 hμ0 hq0 hb0; have := blue_cls0 hq0 hq1 hb0; linarith)
      (by have := red_rd_le ha1 hμ0 hq0 hb1'; have := red_cls0 hq0 hq1 hb1'; linarith)
      (by have := blue_rd_le ha1 hμ1 hq1 hb0; have := blue_cls1 hq0 hq1 hb0; linarith)
      (by have := red_rd_le ha1 hμ1 hq1 hb1'; have := red_cls1 hq0 hq1 hb1'; linarith)
      (by
        have e4 : 4 * e = 36 / a := by rw [he]; ring
        have : 36 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
        have e5 : 4 * e + e = 45 / a := by rw [he]; ring
        exact le_min (by linarith) (by linarith))
      (by
        have hbb : b / (a / 2) ≤ 1 / a := by
          rw [div_le_iff₀ (by linarith)]
          have : 1 / a * (a / 2) = 1 / 2 := by field_simp
          linarith
        have e4 : 4 * e = 36 / a := by rw [he]; ring
        have : 2 * (45 / a) = 90 / a := by ring
        have : 0 < 53 / a := by positivity
        have : 90 / a - 36 / a - 1 / a = 53 / a := by ring
        linarith)
    have hmin1 : 36 / a ≤ min b (1 / 2 - b - e) := by
      have e4 : 36 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      have e5 : 4 * e + e = 45 / a := by rw [he]; ring
      have e6 : 4 * e = 36 / a := by rw [he]; ring
      exact le_min (by linarith) (by linarith)
    have hx1 : 1 / (2 * a ^ 2) ≤ (min b (1 / 2 - b - e)) ^ 2 / 4 := by
      have h0 : (0:ℝ) ≤ 36 / a := by positivity
      have := pow_le_pow_left₀ h0 hmin1 2
      have e1 : (36 / a) ^ 2 / 4 = 324 / a ^ 2 := by field_simp; ring
      have : 1 / (2 * a ^ 2) ≤ 324 / a ^ 2 := by
        rw [div_le_div_iff₀ h2a2 (by positivity)]; nlinarith [sq_nonneg a]
      linarith
    have hx2 : 1 / (2 * a ^ 2) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / (a / 2)) := by
      have hYlo : 1 / a ≤ 1 - (2 * b + 4 * e) - b / (a / 2) := by
        have hbb : b / (a / 2) ≤ 1 / a := by
          rw [div_le_iff₀ (by linarith)]
          have : 1 / a * (a / 2) = 1 / 2 := by field_simp
          linarith
        have e4 : 4 * e = 36 / a := by rw [he]; ring
        have : 2 * (45 / a) = 90 / a := by ring
        have : 0 ≤ 52 / a := by positivity
        have : 90 / a - 36 / a - 1 / a - 1 / a = 52 / a := by ring
        linarith
      have : 2 * e * (1 / a) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / (a / 2)) :=
        mul_le_mul_of_nonneg_left hYlo (by positivity)
      have e2 : 2 * e * (1 / a) = 18 / a ^ 2 := by rw [he]; field_simp; ring
      have : 1 / (2 * a ^ 2) ≤ 18 / a ^ 2 := by
        rw [div_le_div_iff₀ h2a2 (by positivity)]; nlinarith [sq_nonneg a]
      linarith
    exact hcontra _ (le_min hx1 hx2) hH
  -- the main case: 1/2 − 45/a < b < a/32
  set qb := avg q0 q1 with hqbd
  set rb := rd a (avg μ0 μ1) qb with hrbd
  have hr : Col rb := Col.rd ha1 hχ hqb
  set κ := (b + 4) / (a - 2) with hκ
  have ha2 : 0 < a - 2 := by linarith
  have hκ0 : 0 ≤ κ := by positivity
  have hκa : κ * (a - 2) = b + 4 := by rw [hκ]; field_simp
  have h45 : 45 / a ≤ 1 / 4096 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hb49 : 49 / 100 ≤ b := by linarith
  have hκb : 2 * κ ≤ b := by
    have : (b + 4) / (a - 2) ≤ b / 2 := by
      rw [div_le_div_iff₀ ha2 (by norm_num)]
      have hba' : b * 262144 ≤ b * a := mul_le_mul_of_nonneg_left ha hb0
      have e : b * (a - 2) = b * a - 2 * b := by ring
      linarith
    linarith
  have hκ1 : κ ≤ (b + 4) / 262142 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hκle1 : κ ≤ 1 := by rw [hκ, div_le_one ha2]; linarith
  have hκ16 : κ ≤ 1 / 16 := by rw [hκ, div_le_div_iff₀ ha2 (by norm_num)]; linarith
  have hφc : Continuous (fun t => Q rb (2 * t) - t) :=
    ((continuous_Q hr).comp (continuous_const.mul continuous_id)).sub continuous_id
  have hφlo : 0 ≤ Q rb (2 * (b - κ)) - (b - κ) := by
    have h1 := Q_mono hr (show b ≤ 2 * (b - κ) by linarith)
    have h2 := blue_rd_le ha1 hχ hqb hb0
    have h3 : b / a + 4 / a ≤ κ := by
      have : (b + 4) / a ≤ (b + 4) / (a - 2) :=
        div_le_div_of_nonneg_left (by linarith) ha2 (by linarith)
      have e : b / a + 4 / a = (b + 4) / a := by ring
      linarith
    linarith
  have hφhi : Q rb (2 * (b + κ)) - (b + κ) ≤ 0 := by
    have h1 := red_rd_le ha1 hχ hqb (show b ≤ 2 * (b + κ) by linarith)
    have h2 : Q qb (2 * (b + κ)) - Q qb b ≤ 4 / a := by
      have := Q_mono hqb (show 2 * (b + κ) ≤ a / 2 / 2 by linarith)
      linarith
    have h3 := Q_le hr hb0
    have h4 : (2 * (b + κ) - b) / a + 4 / a ≤ κ := by
      have e : (2 * (b + κ) - b) / a + 4 / a = (b + 4 + 2 * κ) / a := by ring
      rw [e, div_le_iff₀ ha0]
      have e2 : κ * (a - 2) = κ * a - 2 * κ := by ring
      linarith
    linarith
  obtain ⟨c, hcI, hφ0⟩ := intermediate_value_Icc' (f := fun t => Q rb (2 * t) - t)
    (show b - κ ≤ b + κ by linarith) hφc.continuousOn ⟨hφhi, hφlo⟩
  have hbal : Q rb (2 * c) = c := by simp only at hφ0; linarith
  have hc1 : b - κ ≤ c := hcI.1
  have hc2 : c ≤ b + κ := hcI.2
  have hc0 : 0 < c := by linarith
  have hc25 : 2 / 5 ≤ c := by linarith
  have hca4 : c / a ≤ c / 262144 := div_le_div_of_nonneg_left hc0.le (by norm_num) ha
  have h4a' : 4 / a ≤ 4 / 262144 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have h8a' : 8 / a ≤ 8 / 262144 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hβ : c - Q rb c ≤ c / 8 := by
    have h1 := blue_rd_le ha1 hχ hqb hc0.le
    have h2 := blue_cls_at hqb hκ0 hc2 h1b
    linarith
  have h2cb : b ≤ 2 * c := by linarith
  have h2cY : 2 * c ≤ a / 2 / 2 := by linarith
  have hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s) ≤ c / 8 := by
    have hk1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                   linarith
    have hk0 : 0 ≤ 1 - 1 / a := by
      have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      linarith
    have h1 : ∫ s in (2 * c)..(a / 2 / 2), avg q0 q1 s = Q qb (a / 2 / 2) - Q qb (2 * c) :=
      (Q_sub hqb _ _).symm
    have h2 := Q_mono hqb h2cb
    have h3 : 0 ≤ Q qb (a / 2 / 2) - Q qb (2 * c) := by
      have := Q_mono hqb h2cY; linarith
    rw [h1]
    have : (1 - 1 / a) * (Q qb (a / 2 / 2) - Q qb (2 * c)) ≤ 1 * (Q qb (a / 2 / 2) - Q qb (2 * c)) :=
      mul_le_mul_of_nonneg_right hk1 h3
    linarith
  have hQY : Q rb (a / 2 / 2) - c ≤ 1 / 4 + 4 / a := by
    have h1 := red_rd_le ha1 hχ hqb h2cY
    rw [hbal] at h1
    have h2 := Q_mono hqb h2cb
    have h3 : (a / 2 / 2 - 2 * c) / a ≤ 1 / 4 := by
      rw [div_le_iff₀ ha0]; linarith
    linarith
  have hY : 4 * c + 2 * (Q rb (a / 2 / 2) - c) ≤ a / 2 / 2 := by linarith
  have hca : c ≤ a / 2 := by linarith
  have hδ : c < 1 / 2 → 1 / 2 - c ≤ c / 12 := by
    intro hlt
    have : κ ≤ 5 / 262142 := by
      have : (b + 4) / 262142 ≤ 5 / 262142 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith
    linarith
  have hE01 := E_cls_le hμ0 hq0 hμ1 hq1 hρ ha1
  have hEle : 2 * J2 a μ0 q0 μ1 q1 ρ ≤ 1 := by
    have : 1 / (2 * a ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2a2 (by norm_num)]; linarith
    linarith
  have hE0 : E (a / 2) (rd a μ0 q0) ≤ 1 := by
    have := E_nonneg' (Col.rd ha1 hμ1 hq1) (X := a / 2) (by linarith); linarith
  have hE1 : E (a / 2) (rd a μ1 q1) ≤ 1 := by
    have := E_nonneg' (Col.rd ha1 hμ0 hq0) (X := a / 2) (by linarith); linarith
  have hb1' : b ≤ a / 2 / 2 := hbY
  have hab4 : (a / 2 / 2 - b) / a ≤ 1 / 4 := by rw [div_le_iff₀ ha0]; linarith
  -- per-class data
  have hβ0 : c - Q (rd a μ0 q0) c ≤ c / 8 := by
    have h1 := blue_rd_le ha1 hμ0 hq0 hc0.le
    have h2 := blue_cls_at hq0 hκ0 hc2 hcl0
    linarith
  have hβ1 : c - Q (rd a μ1 q1) c ≤ c / 8 := by
    have h1 := blue_rd_le ha1 hμ1 hq1 hc0.le
    have h2 := blue_cls_at hq1 hκ0 hc2 hcl1
    linarith
  have hG0 : Q (rd a μ0 q0) (a / 2 / 2) ≤ c + 1 := by
    have h1 := red_rd_le ha1 hμ0 hq0 hb1'
    have h3 := Q_le (Col.rd ha1 hμ0 hq0) hb0
    linarith
  have hG1 : Q (rd a μ1 q1) (a / 2 / 2) ≤ c + 1 := by
    have h1 := red_rd_le ha1 hμ1 hq1 hb1'
    have h3 := Q_le (Col.rd ha1 hμ1 hq1) hb0
    linarith
  have hext : c < 1 / 2 → ∀ ω ∈ Icc (2 * (a / 2) * c) (2 * (a / 2 / 2)),
      RRe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω ≤ BBe2 (rd a μ0 q0) (rd a μ1 q1) (a / 2 / 2) ω := by
    intro hlt ω hω
    have e0 := hext_cls hμ0 hq0 (by linarith) hc25 hlt.le hβ0 hG0 hE0 ω hω
    have e1 := hext_cls hμ1 hq1 (by linarith) hc25 hlt.le hβ1 hG1 hE1 ω hω
    unfold RRe2 BBe2; linarith
  exact J2_ge_of_bal hμ0 hq0 hμ1 hq1 hρ (by linarith) hc25 hca hbal hY hβ hg hδ hext

set_option maxHeartbeats 1000000 in
/-- **exact continuum lower bound for c = 2**: for every real `a ≥ 262144` and every datum,
  `J2 ≥ a / (2 D₂)`, `D₂ = a³ + 2a² − a + 2` -/
theorem J2_exact (hμ0 : Col μ0) (hq0 : Col q0) (hμ1 : Col μ1) (hq1 : Col q1) (hρ : Col ρ)
    (ha : 262144 ≤ a) : a / (2 * D2 a) ≤ J2 a μ0 q0 μ1 q1 ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  by_contra hlt
  have hlt' := not_le.mp hlt
  have hD : a / (2 * D2 a) ≤ 1 / (2 * a ^ 2) := by
    have h1 := D2_le_P (a := a) (by linarith)
    have h2 := P_ge (a := a) (by linarith)
    have h3 : 1 / (4 * (2 * (a / 2) ^ 2 + a - 1)) ≤ 1 / (2 * a ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  have hJ : J2 a μ0 q0 μ1 q1 ρ < 1 / (2 * a ^ 2) := lt_of_lt_of_le hlt' hD
  have hE := E2_le_two_J2 hμ0 hq0 hμ1 hq1 hρ (by linarith) (X := a / 2) (by linarith) le_rfl
  have hE' : E2 (a / 2) q0 q1 ≤ (8 / a ^ 2) ^ 2 / 16 * (a / 2) ^ 2 := by
    have e : (8 / a ^ 2) ^ 2 / 16 * (a / 2) ^ 2 = 2 * (1 / (2 * a ^ 2)) := by field_simp; ring
    rw [e]; linarith
  obtain ⟨b, hb⟩ := lemmaS2_explicit (ε := 8 / a ^ 2) (X := a / 2) (by positivity) (by positivity)
    hq0 hq1 hE'
  have herr : 8 / a ^ 2 * (a / 2) = 4 / a := by field_simp; ring
  rw [herr] at hb
  rcases hb with hb | hb
  · exact hlt (G2_core hμ0 hq0 hμ1 hq1 hρ ha hb hJ)
  · have hqb := Col.avg hq0 hq1
    have hRF' := BlueFirst.swap hqb hb
    rw [← avg_compl] at hRF'
    have hJ' : J2 a (fun y => 1 - μ0 y) (fun y => 1 - q0 y) (fun y => 1 - μ1 y) (fun y => 1 - q1 y)
        (fun y => 1 - ρ y) < 1 / (2 * a ^ 2) := by
      rw [J2_swap ha0.ne']; exact hJ
    have := G2_core hμ0.swap hq0.swap hμ1.swap hq1.swap hρ.swap ha hRF' hJ'
    rw [J2_swap ha0.ne'] at this
    exact hlt this

end AxayC2
