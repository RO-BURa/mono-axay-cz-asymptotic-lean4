from fractions import Fraction as Fr
exec(open('/tmp/c4/flow_exact.py').read().split("# exact check")[0].replace("print(res.status)",""))
def fr(x):
    return f"({x.numerator}/{x.denominator})" if x.denominator!=1 else f"({x.numerator})"
def dl(s):
    d=Fr(s,20); return f"{d.numerator}/{d.denominator}"
lines=[]
L=lines.append
L("""/-
  AxayCZ.SOFlow4 — a sharper flow inequality for the even-`c` pair side (normalized units), with
  seven shifts `δ = (10, 11, 12, 13, 14, 16, 17)/20` and weights `(1/20, …, 1/20, 1/60)`:
  `∫₀¹ f·dm ≤ Σ cᵢ ∫₀^{1−δᵢ} (1 − f x) f (x + δᵢ)`, `dm v = min (v − 1/2) (1/4)`.
  The cell certificate was found by a linear program and is checked here exactly.
-/
import AxayCZ.SOFlow

open MeasureTheory Set

namespace AxayCO
""")
terms=[]
for s in shifts:
    terms.append(f"{fr(cs[s])} * (∫ x in (0:ℝ)..({20-s}/20), (1 - f x) * f (x + {dl(s)}))")
L("theorem flow_ineq4 (f : ℝ → ℝ) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :")
L("    ∫ x in (0:ℝ)..1, f x * dmF x ≤")
L("      " + "\n      + ".join(terms) + " := by")
L("""  have iQ : ∀ δ a b : ℝ, IntervalIntegrable (fun x => (1 - f x) * f (x + δ)) volume a b :=
    fun δ a b => ii_bdd ((measurable_const.sub hm).mul (hm.comp (measurable_id.add_const δ)))
      (C := 1) (fun x _ => by
        show |(1 - f x) * f (x + δ)| ≤ 1
        have a := h0 x; have b := h1 x; have c' := h0 (x + δ); have d := h1 (x + δ)
        rw [abs_of_nonneg (mul_nonneg (by linarith) c')]
        nlinarith)
  have iL : ∀ a b : ℝ, IntervalIntegrable (fun x => f x * dmF x) volume a b :=
    fun a b => ii_bdd (hm.mul dmF_meas) (C := |a| + |b| + 1) (fun x hx => by
      show |f x * dmF x| ≤ |a| + |b| + 1
      have hx' := hx
      rw [mem_uIoc] at hx'
      have hxab : |x| ≤ |a| + |b| := by
        rcases hx' with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [abs_le] <;> constructor <;>
          linarith [abs_nonneg a, abs_nonneg b, neg_abs_le a, neg_abs_le b,
            le_abs_self a, le_abs_self b]
      have e1 : dmF x ≤ 1/4 := min_le_right _ _
      have e2 : -(|a| + |b| + 1) ≤ dmF x := by
        unfold dmF; apply le_min
        · linarith [neg_abs_le x]
        · linarith [abs_nonneg a, abs_nonneg b]
      rw [abs_mul, abs_of_nonneg (h0 x)]
      calc f x * |dmF x| ≤ 1 * |dmF x| := mul_le_mul_of_nonneg_right (h1 x) (abs_nonneg _)
        _ ≤ |a| + |b| + 1 := by
          rw [one_mul, abs_le]; constructor <;> linarith [abs_nonneg a, abs_nonneg b])
  have hQ0 : ∀ δ : ℝ, ∀ x, 0 ≤ (1 - f x) * f (x + δ) :=
    fun δ x => mul_nonneg (by linarith [h1 x]) (h0 _)""")
rw=["split20 _ iL 20 1 (by norm_num)"]+[f"split20 _ (iQ ({dl(s)})) {20-s} ({20-s}/20) (by norm_num)" for s in shifts]
L("  rw [" + ", ".join(rw) + "]")
L("  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]")
for j in range(20):
    if j<=14:
        L(f"  have d{j} := dmCell hm h0 h1 {j} ({j+1}/20 - 1/2) (by unfold dmF; push_cast; exact min_le_of_left_le (by norm_num))")
    else:
        L(f"  have d{j} := dmCell hm h0 h1 {j} (1/4) (by unfold dmF; push_cast; exact min_le_of_right_le (by norm_num))")
    L(f"  have f{j} := cellI_nonneg f h0 {j}")
for s in shifts:
    for k in range(20-s):
        L(f"  have q{s}_{k} := cellI_nonneg _ (hQ0 ({dl(s)})) {k}")
        if (s,k) in psi:
            L(f"  have x{s}_{k} := crossCell hm h0 h1 {k} {k+s} ({dl(s)}) {fr(psi[(s,k)])} {fr(cs[s])} (by push_cast; norm_num) (by norm_num) (by norm_num)")
L("  linarith\n\nend AxayCO")
open('/tmp/lw/mono-axay-z-asymptotic-lean4/AxayCZ/SOFlow4.lean','w').write("\n".join(lines)+"\n")
