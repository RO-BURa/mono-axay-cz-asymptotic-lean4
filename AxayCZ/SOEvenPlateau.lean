/-
  AxayCZ.SOEvenPlateau — the plateau bound for even c.
  If the red mass of `f` on `[T, t₀]` is large and `g` is mostly red on `[1 - t₀, 1]`,
  then `RRx f g` stays large on `[1, 1 + T]`.
-/
import AxayCZ.SODecompE3

open MeasureTheory Set Asym

noncomputable section

namespace AxayCO

variable {f g : ℝ → ℝ}

lemma int_sub_window_le (hg : Col g) {T t₀ t : ℝ} (hTt : T ≤ t₀) (ht0 : t₀ ≤ 1)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ ξ in T..t₀, (1 - g (1 + t - ξ)) ≤ ∫ x in (1 - t₀)..1, (1 - g x) := by
  have e : ∫ ξ in T..t₀, (1 - g (1 + t - ξ)) = ∫ x in (1 + t - t₀)..(1 + t - T), (1 - g x) :=
    intervalIntegral.integral_comp_sub_left (fun x => 1 - g x) (1 + t)
  rw [e]
  apply intervalIntegral.integral_mono_interval (c := 1 - t₀) (d := 1) (by linarith) (by linarith)
    (by linarith)
  · exact Filter.Eventually.of_forall (fun x => by simp only [Pi.zero_apply]; linarith [hg.le_one x])
  · exact ii_col hg.compl (1 - t₀) 1

/-- plateau: `RRx f g (1 + t) ≥ (Q f t₀ - Q f T) - ∫_{1-t₀}^1 (1 - g)` for `t ∈ [0, T]`. -/
theorem RRx_plateau (hf : Col f) (hg : Col g) {T t₀ t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t₀)
    (ht0 : t₀ ≤ 1) (ht : 0 ≤ t) (htT : t ≤ T) :
    (Q f t₀ - Q f T) - ∫ x in (1 - t₀)..1, (1 - g x) ≤ RRx f g (1 + t) := by
  have hii : IntervalIntegrable (fun ξ => f ξ * g (1 + t - ξ)) volume 0 (1 + t) :=
    ii_prod hf hg (1 + t) 0 (1 + t)
  have h1 : ∫ ξ in T..t₀, f ξ * g (1 + t - ξ) ≤ RRx f g (1 + t) := by
    unfold RRx
    apply intervalIntegral.integral_mono_interval hT hTt (by linarith)
    · exact Filter.Eventually.of_forall (fun ξ => by
        simp only [Pi.zero_apply]; exact mul_nonneg (hf.nonneg _) (hg.nonneg _))
    · exact hii
  have hiF : IntervalIntegrable f volume T t₀ := ii_col hf T t₀
  have hiG : IntervalIntegrable (fun ξ => 1 - g (1 + t - ξ)) volume T t₀ :=
    intervalIntegrable_const.sub (ii_rev hg (1 + t) T t₀)
  have h2 : ∫ ξ in T..t₀, (f ξ - (1 - g (1 + t - ξ))) ≤ ∫ ξ in T..t₀, f ξ * g (1 + t - ξ) := by
    apply intervalIntegral.integral_mono_on hTt (hiF.sub hiG) (ii_prod hf hg (1 + t) T t₀)
    intro ξ _
    nlinarith [hf.nonneg ξ, hf.le_one ξ, hg.nonneg (1 + t - ξ), hg.le_one (1 + t - ξ)]
  rw [intervalIntegral.integral_sub hiF hiG] at h2
  have hQ : ∫ ξ in T..t₀, f ξ = Q f t₀ - Q f T := by
    unfold Q
    rw [intervalIntegral.integral_interval_sub_left (ii_col hf 0 t₀) (ii_col hf 0 T)]
  have h3 := int_sub_window_le hg hTt ht0 ht htT
  linarith

/-- the summed plateau over pairs -/
theorem RP_plateau {ι : Type*} (S : Finset ι) (f g : ι → ℝ → ℝ) (hf : ∀ i, Col (f i))
    (hg : ∀ i, Col (g i)) {T t₀ t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t₀) (ht0 : t₀ ≤ 1) (ht : 0 ≤ t)
    (htT : t ≤ T) :
    2 * ((∑ i ∈ S, (Q (f i) t₀ - Q (f i) T)) - ∑ i ∈ S, ∫ x in (1 - t₀)..1, (1 - g i x))
      ≤ ∑ i ∈ S, 2 * RRx (f i) (g i) (1 + t) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    have := RRx_plateau (hf i) (hg i) hT hTt ht0 ht htT
    linarith)

/-- **loss₀ split at depth `T`**: the part deeper than `T` costs at most `(2/a)ψ(m − ¾)`. -/
theorem loss0_split {ν f : ℝ → ℝ} (hν : Col ν) (hf : Col f) {a m t₀ T : ℝ} (ha : 0 < a)
    (hm : 3 / 4 ≤ m) (hT : 0 ≤ T) (hTt : T ≤ t₀) :
    2 / a * ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)
      ≤ 2 / a * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s T))
        + 2 / a * (Q f t₀ - Q f T) * (m - 3 / 4) := by
  have hνw : Col (fun s => ν (m - s)) :=
    ⟨hν.meas.comp (measurable_const.sub measurable_id), fun s => hν.nonneg _, fun s => hν.le_one _⟩
  have hD : (0:ℝ) ≤ m - 3 / 4 := by linarith
  have hψ : 0 ≤ Q f t₀ - Q f T := by linarith [Q_mono hf hTt]
  have iA : ∀ τ : ℝ, IntervalIntegrable (fun s => ν (m - s) * Q f (min s τ)) volume 0 (m - 3 / 4) :=
    fun τ => (ii_col hνw _ _).mul_continuousOn
      ((continuous_Q hf).comp (continuous_id.min continuous_const)).continuousOn
  have hle : ∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s t₀)
      ≤ ∫ s in (0:ℝ)..(m - 3 / 4), (ν (m - s) * Q f (min s T) + (Q f t₀ - Q f T)) := by
    apply intervalIntegral.integral_mono_on hD (iA t₀) ((iA T).add intervalIntegrable_const)
    intro s hs
    have hpt : Q f (min s t₀) ≤ Q f (min s T) + (Q f t₀ - Q f T) := by
      rcases le_total s T with h | h
      · rw [min_eq_left h, min_eq_left (h.trans hTt)]; linarith
      · rw [min_eq_right h]; linarith [Q_mono hf (min_le_right s t₀)]
    have hν0 := hν.nonneg (m - s); have hν1 := hν.le_one (m - s)
    have hQ0 : 0 ≤ Q f (min s T) + (Q f t₀ - Q f T) :=
      add_nonneg (Q_nonneg hf (le_min hs.1 hT)) hψ
    calc ν (m - s) * Q f (min s t₀) ≤ ν (m - s) * (Q f (min s T) + (Q f t₀ - Q f T)) :=
          mul_le_mul_of_nonneg_left hpt hν0
      _ ≤ ν (m - s) * Q f (min s T) + (Q f t₀ - Q f T) := by nlinarith
  rw [intervalIntegral.integral_add (iA T) intervalIntegrable_const] at hle
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2 / a)
  have e : 2 / a * ((∫ x in (0:ℝ)..(m - 3 / 4), ν (m - x) * Q f (min x T))
      + (m - 3 / 4) * (Q f t₀ - Q f T)) = 2 / a * (∫ s in (0:ℝ)..(m - 3 / 4), ν (m - s) * Q f (min s T))
        + 2 / a * (Q f t₀ - Q f T) * (m - 3 / 4) := by ring
  linarith

/-- pointwise: the T₂ integrand dominates the ramp `2p(t − ε)/L`. -/
lemma T2_pt_ramp {X R P t ε T : ℝ} (hX : 2 * (t - ε) ≤ X) (hR : 2 * P ≤ R) (hR0 : 0 ≤ R)
    (hεt : ε ≤ t) (htT : t ≤ T) (hL : ε < T) :
    2 * min (max P 0) (T - ε) * (t - ε) / (T - ε) ≤ min (max X 0) R := by
  have hL0 : 0 < T - ε := by linarith
  set p := min (max P 0) (T - ε) with hp
  have hp0 : 0 ≤ p := le_min (le_max_right _ _) hL0.le
  have hpL : p ≤ T - ε := min_le_right _ _
  have hpP : p ≤ max P 0 := min_le_left _ _
  have hu : 0 ≤ t - ε := by linarith
  have hu1 : t - ε ≤ T - ε := by linarith
  have k1 : 2 * p * (t - ε) / (T - ε) ≤ 2 * (t - ε) := by
    rw [div_le_iff₀ hL0]; nlinarith
  have k2 : 2 * p * (t - ε) / (T - ε) ≤ 2 * p := by
    rw [div_le_iff₀ hL0]; nlinarith
  have hRm : 2 * max P 0 ≤ R := by
    rcases le_total P 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; exact hR
  exact le_min (k1.trans (hX.trans (le_max_left _ _))) (by linarith)

/-- **the ramp integral**: if `F ≥ 0` on `[1, 1+T]` and `F(ω) ≥ 2p(ω − 1 − ε)/L` on `[1+ε, 1+T]`,
  then `∫₁^{1+T} F ≥ p L` (`L = T − ε`). -/
theorem gain_ramp {F : ℝ → ℝ} {T ε p : ℝ} (hε : 0 ≤ ε) (hεT : ε < T)
    (hF : IntervalIntegrable F volume 1 (1 + T)) (hF0 : ∀ ω ∈ Icc 1 (1 + T), 0 ≤ F ω)
    (hFl : ∀ ω ∈ Icc (1 + ε) (1 + T), 2 * p * (ω - 1 - ε) / (T - ε) ≤ F ω) :
    p * (T - ε) ≤ ∫ ω in (1:ℝ)..(1 + T), F ω := by
  have hL0 : 0 < T - ε := by linarith
  have h1 : ∫ ω in (1 + ε)..(1 + T), F ω ≤ ∫ ω in (1:ℝ)..(1 + T), F ω := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall (fun ω hω => hF0 ω ⟨hω.1.le, hω.2⟩))
    · exact hF
  have hlin : IntervalIntegrable (fun ω => 2 * p * (ω - 1 - ε) / (T - ε)) volume (1 + ε) (1 + T) :=
    (by fun_prop : Continuous fun ω : ℝ => 2 * p * (ω - 1 - ε) / (T - ε)).intervalIntegrable _ _
  have h2 : ∫ ω in (1 + ε)..(1 + T), 2 * p * (ω - 1 - ε) / (T - ε)
      ≤ ∫ ω in (1 + ε)..(1 + T), F ω :=
    intervalIntegral.integral_mono_on (by linarith) hlin (hF.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)) hFl
  have e : ∫ ω in (1 + ε)..(1 + T), 2 * p * (ω - 1 - ε) / (T - ε) = p * (T - ε) := by
    have : (fun ω : ℝ => 2 * p * (ω - 1 - ε) / (T - ε))
        = fun ω => (2 * p / (T - ε)) * ω - (2 * p / (T - ε)) * (1 + ε) := by
      funext ω; field_simp; ring
    have j1 : IntervalIntegrable (fun ω : ℝ => 2 * p / (T - ε) * ω) volume (1 + ε) (1 + T) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun _ : ℝ => 2 * p / (T - ε) * (1 + ε)) volume (1 + ε) (1 + T) :=
      intervalIntegrable_const
    rw [this, intervalIntegral.integral_sub j1 j2,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp; ring
  linarith

/-- **accounting**: the deep loss `kΨ` is paid by the ramp gain plus `kE`. -/
lemma deep_account {k L Ψ E : ℝ} (hk : 0 ≤ k) (hkL : k ≤ L) (hE : 0 ≤ E) (hΨ : 0 ≤ Ψ)
    (hΨL : k * Ψ ≤ L * L) :
    k * Ψ ≤ min (max (Ψ - E) 0) L * L + k * E := by
  have hL0 : 0 ≤ L := hk.trans hkL
  rcases le_total (max (Ψ - E) 0) L with h | h
  · rw [min_eq_left h]
    rcases le_total (Ψ - E) 0 with h2 | h2
    · rw [max_eq_right h2]; nlinarith
    · rw [max_eq_left h2]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **the deep loss is paid by T₂ on `[1, 1 + T]`, up to `k·E`** (`E` = J₊ blue on `[1 − t₀, 1]`).
  `X ≥ 2(t − ε)` on `[1, 1 + T]`, the pair red `R = Σ 2 RRx(f_j, g_j)`, `k ≤ L = T − ε`,
  `k Ψ ≤ L²` with `Ψ = Σ (Q f_j(t₀) − Q f_j(T))`. -/
theorem deep_pay {ι : Type*} (S : Finset ι) (f g : ι → ℝ → ℝ) (hf : ∀ i, Col (f i))
    (hg : ∀ i, Col (g i)) {X : ℝ → ℝ} {T t₀ ε k : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t₀) (ht0 : t₀ ≤ 1)
    (hε : 0 ≤ ε) (hεT : ε < T) (hk : 0 ≤ k) (hkL : k ≤ T - ε)
    (hΨL : k * (∑ i ∈ S, (Q (f i) t₀ - Q (f i) T)) ≤ (T - ε) * (T - ε))
    (hX : ∀ t ∈ Icc ε T, 2 * (t - ε) ≤ X (1 + t))
    (hF : IntervalIntegrable (fun ω => min (max (X ω) 0) (∑ i ∈ S, 2 * RRx (f i) (g i) ω))
      volume 1 (1 + T)) :
    k * (∑ i ∈ S, (Q (f i) t₀ - Q (f i) T))
      ≤ (∫ ω in (1:ℝ)..(1 + T), min (max (X ω) 0) (∑ i ∈ S, 2 * RRx (f i) (g i) ω))
        + k * ∑ i ∈ S, ∫ x in (1 - t₀)..1, (1 - g i x) := by
  set Ψ := ∑ i ∈ S, (Q (f i) t₀ - Q (f i) T) with hΨ
  set E := ∑ i ∈ S, ∫ x in (1 - t₀)..1, (1 - g i x) with hE
  have hΨ0 : 0 ≤ Ψ := Finset.sum_nonneg (fun i _ => by linarith [Q_mono (hf i) hTt])
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun i _ =>
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by linarith [(hg i).le_one x]))
  have hR0 : ∀ ω, 1 ≤ ω → 0 ≤ ∑ i ∈ S, 2 * RRx (f i) (g i) ω := fun ω hω =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (by norm_num) (RRx_nonneg (hf i) (hg i) (by linarith)))
  have hacc := deep_account hk hkL hE0 hΨ0 hΨL
  have hg' := gain_ramp (F := fun ω => min (max (X ω) 0) (∑ i ∈ S, 2 * RRx (f i) (g i) ω))
    (p := min (max (Ψ - E) 0) (T - ε)) hε hεT hF
    (fun ω hω => le_min (le_max_right _ _) (hR0 ω hω.1))
    (fun ω hω => by
      have ht : ω - 1 ∈ Icc ε T := ⟨by linarith [hω.1], by linarith [hω.2]⟩
      have e1 : 1 + (ω - 1) = ω := by ring
      have hXω := hX (ω - 1) ht
      rw [e1] at hXω
      have hRω := RP_plateau S f g hf hg hT hTt ht0 (by linarith [ht.1]) ht.2
      rw [e1] at hRω
      have := T2_pt_ramp (P := Ψ - E) hXω (by rw [hΨ, hE]; linarith) (hR0 ω (by linarith [hω.1]))
        ht.1 ht.2 hεT
      simpa [show ω - 1 - ε = ω - 1 - ε by ring] using this)
  linarith

end AxayCO
