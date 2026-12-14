/-
  AxayCZ.PairStabS — Lemma S for a pair of residue classes (j, −j).

  With m = (q + p)/2 the pair mean and d = (Q_q(Y) − Q_p(Y))/2 the pair asymmetry,
    Q_q(Y) Q_p(Y) = Q_m(Y)² − d²,   Q_q + Q_p − t = Pf m t,
  so the cross half-square bound (`AxayPair.Ex_ge_half`) is the c = 1 half-square expression of the
  mean, lowered by d².  Hence (`pair_lemmaS`): if E_{2Y}(q,p) + d² ≤ r², the pair mean is within 4r
  of a red-first or a blue-first threshold on [0,Y].  Together with `AxayPair.Ex_orient` this gives the
  dichotomy for a cheap pair: either it is one-sided (d large, the (1,0) orientation) or both classes
  follow one threshold (d small).
  Prepared with an AI Assistant.
-/
import AxayCZ.PairStab
import AxayCZ.C2Stab

open MeasureTheory Set Asym AxayC2

noncomputable section

namespace AxayPair

variable {q p : ℝ → ℝ}

lemma Px_eq_Pf_avg (hq : Col q) (hp : Col p) (t : ℝ) : Px q p t = Pf (avg q p) t := by
  unfold Px Pf; rw [Q_avg hq hp]; ring

lemma prod_eq_sq_sub (hq : Col q) (hp : Col p) (Y : ℝ) :
    Q q Y * Q p Y = Q (avg q p) Y ^ 2 - ((Q q Y - Q p Y) / 2) ^ 2 := by
  rw [Q_avg hq hp]; ring

/-- **Lemma S for a pair**: `E_{2Y}(q,p) + ((Q_q(Y) − Q_p(Y))/2)² ≤ r²` puts the pair mean within `4r`
    of a red-first or blue-first threshold on `[0,Y]`. -/
theorem pair_lemmaS (hq : Col q) (hp : Col p) {Y r : ℝ} (hY : 0 < Y) (hr : 0 ≤ r)
    (hE : Ex (2 * Y) q p + ((Q q Y - Q p Y) / 2) ^ 2 ≤ r ^ 2) :
    ∃ c, RedFirst (avg q p) Y c (4 * r) ∨ BlueFirst (avg q p) Y c (4 * r) := by
  have hb := Col.avg hq hp
  have hhalf := Ex_ge_half hq hp hY.le
  rcases le_total 0 (Pf (avg q p) Y) with hK | hK
  · refine lemmaS_core hb hY hK hr ?_
    have e1 : ∀ t, Px q p t = Pf (avg q p) t := Px_eq_Pf_avg hq hp
    simp only [e1] at hhalf
    rw [prod_eq_sq_sub hq hp] at hhalf
    linarith
  · have hq' := hq.compl
    have hp' := hp.compl
    have hb' : Col (avg (fun y => 1 - q y) (fun y => 1 - p y)) := Col.avg hq' hp'
    have hcomp := avg_compl q p
    have hK' : 0 ≤ Pf (avg (fun y => 1 - q y) (fun y => 1 - p y)) Y := by
      rw [hcomp]; unfold Pf at hK ⊢; rw [Q_compl _ hb]; linarith
    have hhalf' := Ex_ge_half hq' hp' hY.le
    rw [Ex_compl] at hhalf'
    have e1 : ∀ t, Px (fun y => 1 - q y) (fun y => 1 - p y) t
        = Pf (avg (fun y => 1 - q y) (fun y => 1 - p y)) t := Px_eq_Pf_avg hq' hp'
    simp only [e1] at hhalf'
    rw [prod_eq_sq_sub hq' hp'] at hhalf'
    have hd : ((Q (fun y => 1 - q y) Y - Q (fun y => 1 - p y) Y) / 2) ^ 2
        = ((Q q Y - Q p Y) / 2) ^ 2 := by
      rw [Q_compl q hq, Q_compl p hp]; ring
    rw [hd] at hhalf'
    obtain ⟨c, hc⟩ := lemmaS_core hb' hY hK' hr (by linarith)
    rw [hcomp] at hc
    rcases hc with hc | hc
    · exact ⟨c, Or.inr (RedFirst.unswap hb hc)⟩
    · exact ⟨c, Or.inl (BlueFirst.unswap hb hc)⟩

end AxayPair
