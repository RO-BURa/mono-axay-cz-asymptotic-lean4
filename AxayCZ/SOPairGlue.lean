/-
  AxayCZ.SOPairGlue — summing the pair pieces.

  Per pair `i` (abstract reals):
  * `pair_win_num3` gives `k·tgt ≤ ΣL3 − rem − ακ·ΣWin − (1/12)Σβ`;
  * `win_link_net` gives `share_i + wl_i ≤ ακ·Win_i + loss0_i` (ledger share plus window loss);
  * `loss0_by_T3` gives `loss0_i ≤ 2·gain_i + bq_i` (T₃ gain from J₋ red, β part `bq_i`);
  * `rest_loss0_pay` gives `2Σrest + Σbq ≤ (1/12)Σβ`.
  Together: `k·tgt + Σ(share_i + wl_i + 2·rest_i) ≤ ΣL3 − rem + 2Σgain_i`, i.e. the pair side
  pays the ledger share, the window loss and twice the low-blue rest out of its own L3 terms and
  the T₃ gain from J₋ red, with the slope term handed to the ledger.
-/
import Mathlib

open Finset

namespace AxaySO

theorem pair_glue {ι : Type*} (S : Finset ι) (L3 Win share wl rest loss0 gain bq β : ι → ℝ)
    {k tgt rem ακ : ℝ}
    (hP : k * tgt ≤ (∑ i ∈ S, L3 i) - rem - ακ * (∑ i ∈ S, Win i) - 1 / 12 * ∑ i ∈ S, β i)
    (hW : ∀ i ∈ S, share i + wl i ≤ ακ * Win i + loss0 i)
    (hZ : ∀ i ∈ S, loss0 i ≤ 2 * gain i + bq i)
    (hR : 2 * (∑ i ∈ S, rest i) + (∑ i ∈ S, bq i) ≤ 1 / 12 * ∑ i ∈ S, β i) :
    k * tgt + ∑ i ∈ S, (share i + wl i + 2 * rest i)
      ≤ (∑ i ∈ S, L3 i) - rem + 2 * ∑ i ∈ S, gain i := by
  have h1 : ∀ i ∈ S, share i + wl i ≤ ακ * Win i + 2 * gain i + bq i := fun i hi => by
    have := hW i hi; have := hZ i hi; linarith
  have h2 := Finset.sum_le_sum h1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end AxaySO
