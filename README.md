**English** | [한국어](README.ko.md)

# ax + ay = cz: the second-order term of M_{a,c}(n) for every c — Lean 4 formalisation

`M_{a,c}(n)` is the minimum, over all 2-colourings of `{1, …, n}`, of the number of monochromatic
ordered solutions `(x, y, z) ∈ [1, n]³` of `a x + a y = c z`.
This repository proves in Lean 4 + Mathlib, for **every** `c ≥ 1`, the asymptotics of `M_{a,c}(n)`
up to the second-order term in `1/a`, with matching lower and upper bounds and explicit constants.
`c = 1` is the equation `ax + ay = z` of
[mono-axay-z-asymptotic-lean4](https://github.com/RO-BURa/mono-axay-z-asymptotic-lean4).

Every theorem below depends only on `[propext, Classical.choice, Quot.sound]` (`#print axioms`);
there is no `sorry` and no `native_decide`.

## Main theorem

```lean
/-- every a, c ≥ 1: with d = gcd(a, c), a' = a/d, c' = c/d, a' ≥ 2³⁴c'⁷ -/
theorem AxayAll.MminC_second_order_gcd3 {a c : ℕ} (hc0 : 0 < c)
    (ha34 : 2 ^ 34 * (c / Nat.gcd a c) ^ 7 ≤ a / Nat.gcd a c) (n : ℕ) :
    let a' := a / Nat.gcd a c; let c' := c / Nat.gcd a c
    (2 * (a':ℝ) / (2 * a' + (sC c' : ℝ) * c') - 150 * (c':ℝ) ^ 4 / (a':ℝ) ^ 2)
        * ((sC c' : ℝ) * (2 * c' - sC c') * (c':ℝ) ^ 3 * (n:ℝ) ^ 2 / (8 * (a':ℝ) ^ 6))
        - (9 + 7 * (c':ℝ)) * n
      ≤ (MminC a c n : ℝ)
    ∧ (MminC a c n : ℝ) ≤
      (sC c' : ℝ) * (2 * c' - sC c') * (c':ℝ) ^ 3 * n ^ 2 / (8 * (a':ℝ) ^ 6)
        * ((2 * ((a' : ℝ) * (2 * c' - sC c') + (sC c' : ℝ) ^ 2) / (sC c' * c' * (2 * c' - sC c')))
          / (1 + 2 * ((a' : ℝ) * (2 * c' - sC c') + (sC c' : ℝ) ^ 2) / (sC c' * c' * (2 * c' - sC c'))))
      + ((c' : ℝ) ^ 3 * n / (a':ℝ) ^ 3 + 14 * (c' : ℝ) ^ 2 * n / (a':ℝ) ^ 2 + (c' : ℝ) ^ 2 + 2 * c'
        + a' * c' + 2 * a' + 22)
```

(file `AxayCZ/SOAllFinal3.lean`). In words: put `s = gcd(2, c')` (`sC c'`) and

    base = s (2c' − s) c'³ n² / (8 a'⁶),   k = 2(a'(2c' − s) + s²) / (s c' (2c' − s)).

Then for every `n`

    (2a'/(2a' + s c') − 150 c'⁴/a'²) · base − (9 + 7c') n  ≤  M_{a,c}(n)
        ≤  base · k/(1 + k) + (c'³n/a'³ + 14c'²n/a'² + c'² + 2c' + a'c' + 2a' + 22),

and `k/(1 + k) = 1 − s c'/(2a') + O(c'²/a'²)`. Hence, for every `c`,

    M_{a,c}(n) = base · (1 − s c'/(2a') + O(c'⁴/a'²)) + O(c'n + a'c').

The second-order term `−s c'/(2a')` is the same in both bounds: it is `−c'/(2a')` for odd `c'` and
`−c'/a'` for even `c'`. The coprime form is `AxayCO.MminC_second_order_two_sided3` (`c ≥ 1`).

## Sharper constants

**Exact constant for c' = 2.** `AxayC2.MminC_c2_exact` (`AxayCZ/C2X10.lean`): for every odd
`a ≥ 2¹⁸` and every `n`,

    4n²/(a³D₂) − 8n  ≤  M_{a,2}(n)  ≤  4n²/(a³D₂) + 20n + 4a + 30,      D₂ = a³ + 2a² − a + 2,

so `4/(a³D₂)` is the exact leading constant. `AxayAll.MminC_exact_c2'` (`AxayCZ/DivExact2.lean`)
gives the same for every `(a, c)` with `c' = 2` and `a' ≥ 2¹⁸`. Files `C2StarJ`, `C2Rev`, `C2Upper`
(upper bound) and `C2X1` … `C2X10` (lower bound, via the continuum bound `J2 ≥ a/(2D₂)`).

**Upper bound with the refined constant, every c.** `AxayU6.MminC_upper_all`
(`AxayCZ/U6Fin.lean`): if `gcd(a, c) = 1`, `c ≥ 1` and `a ≥ 2c + 1`, there is `C` with

    M_{a,c}(n)  ≤  base · ratio*(a, c) + C(n + 1)      for every n,

where `base = s(2c − s)c³n²/(8a⁶)` as above and `ratio*` is an explicit rational function:

    odd c:   ratio* = 4a³(c + 1)(a + c − 1)·Q_o / ((2c − 1)·D_o)
    even c:  ratio* = a³(c + 2)(2a + c − 2)·Q_e / ((c − 1)·D_e)

with `Q_o = 4a²c − 2a² + 2ac² − ac − c² + c`, `Q_e = 2a²c − 2a² + 2ac² − 2ac − c² + 2c` and the
degree-6 polynomials `D_o`, `D_e` written out in `AxayCZ/U6Odd.lean`, `AxayCZ/U6Even.lean`
(`DenO`, `DenE`). In `1/a`,

    odd c:   ratio* = 1 − c/(2a) − c(2c³ − 9c² + 5c − 2) / (4(c + 1)(2c − 1)a²) + O(a⁻³),
    even c:  ratio* = 1 − c/a + c(c³ + 6c² − 8c + 4) / (2(c − 1)(c + 2)a²) + O(a⁻³),

so it agrees with the second-order term of the main theorem and is smaller than the earlier
upper constant `k/(1 + k)` at the third order. For `c = 2` it equals `a³/D₂`, the exact constant.
The proof is an explicit colouring with six thresholds on blocks of length `ac` (`col6`); its
monochromatic count is bounded by an exact quadratic (`U6Cnt`, `U6Blue`, `U6Tri`, `U6Red`,
`U6Gen`), the thresholds are substituted as polynomials with nonnegative coefficients
(`U6Odd`, `U6Even`, generated), and monotonicity extends the bound to every `n` (`U6Fin`).
`AxayU6.MminC_upper_all_gcd` (`AxayCZ/U6Gcd.lean`) drops the coprimality assumption: for any
`a, c ≥ 1` with `a' ≥ 2c' + 1` it gives the same bound with `(a', c')` in place of `(a, c)`.

Whether `base · ratio*` is also the lower bound for `c ≥ 3` is open. A first piece of it is certified:
`Asym.head_tradeoff_c` (`AxayCZ/HeadC.lean`) is the head lemma, the trade-off between the self
classes' red multiples on `[0, γ]` and the forced red mass, with constant `κ_c = s²/(c(2a² + sc(a − 1)))`
for every `c` (`s = gcd(2, c)`).

## Toward the exact constant for c' ≥ 3: the certified lower-bound chain (new in this version)

For `c' ≥ 3` the lower bound matching `base · ratio*` is still open, but most of its proof is now in Lean.
The continuum cost of a near-optimal colouring (Case A: balance point `γ` of the self class with
`2/5 ≤ γ < 1/2` and `1/2 − γ ≤ cγ/(4a)`, plus the explicit conditions listed in the statements) is bounded
below by an explicit functional of the colouring:

    cost ≥ head + extU + blueLin + coupling + Σ (endF_j + endF_{c−j}) + Σ frontQ_j,

`AxayTM.cost_ge_odd_front_endQ` (`AxayCZ/PairEndQ.lean`, odd `c`) and `AxayTM.cost_ge_even_front_endQ`
(`AxayCZ/PairEndEQ.lean`, even `c ≥ 4`). The pieces:

* **head** `scγ²/(2a² + sc(a − 1))`: `HeadC`, `ThetaCore`, `ThetaCoef`.
* **self classes** (Proposition 12.8″ with z-colour weight `θ = s/c`): `ThetaBlue`, `ThetaAsm`, `ThetaSelf`,
  `ThetaEta`, `ThetaModel`, `ThetaModelE`, `ThetaKeep`, `ThetaBlueLin` (`blueLin`), `ThetaBlueU` (`extU`).
* **pair classes**: front `PairFront`, `PairEndQ`, `PairEndEQ` (`frontQ`, no pointwise min and no sup bound on
  the partner), free part `PairEnd`, `PairEndE` (`endF`), outer charge `ExtSplit`.
* **getting to Case A**: pair stability and condition (H1) (`PairStabS`, `PairH1`, `H1Full`), the start and end
  windows (`StartQuad`, `EndMass`, `WindowMass`, `EdgeWindow`, `FarWindow`), and the cleaning of near-optimal
  colourings (`Clean*`: cleaning lowers the true cost, every class at once, discrete and multi-class steps).

Exact rational checks (`scripts/lower_bound/`): on the conjectured optimal families (`c = 3, …, 8`) the
bound equals the true cost exactly; its first variation (one class changed on `[x, x + 10⁻⁶]`) is never
negative (`front_q_check.py`); random local changes never take it below the family value.

**What is still missing** for the exact constant at `c' ≥ 3`: a proof that the functional is at least the
family value for every Case-A colouring whose true cost is below it (the minimisation; far from the family, where the true cost is many times larger, the functional alone can dip slightly below the family value), and the colourings outside Case A.

## Where each case comes from

| c' | lower bound | file |
|---|---|---|
| 1 (`ax + ay = z`) | `Asym.Mmin_lower_second` via `MminC a 1 n = Asym.Mmin a n` (`AxayCO.MminC_one`) | `AxayCZ/SOAllFinal3.lean`, `Asym/Bal7.lean` |
| 2 | `AxayCO.MminC_second_order_even'` (even chain extended to `h = c/2 = 1`) | `AxayCZ/SOEvenH1.lean`, `SOEvenH1b.lean`, `SOEvenAll2.lean` |
| odd ≥ 3 | `AxayCO.MminC_second_order_odd` | `AxayCZ/SOOddFinal.lean` |
| even ≥ 4 | `AxayCO.MminC_second_order_even` | `AxayCZ/SOEvenFinal.lean` |
| all c ≥ 2, one formula | `AxayCO.MminC_second_order_two_sided2`, `AxayAll.MminC_second_order_gcd2` | `AxayCZ/SOAllFinal2.lean` |
| upper bound, every c | `AxayCZ.MminC_upper_opt` (explicit colouring) | `AxayCZ/UpperTOpt.lean` |
| gcd(a, c) > 1 | `AxayCZ.MminC_scale`: `M_{da,dc} = M_{a,c}` | `AxayCZ/AllCGcd.lean` |

The leading constant alone (ratio → 1, error `O(c⁵/a)`) is `AxayCO.MminC_sharp_all`
(`AxayCZ/AllCEvenDisc.lean`, with gcd forms `MminC_sharp_odd_gcd`, `MminC_sharp_even_gcd`).

## How the lower bound is proved

1. **Continuum object and discretisation.** Blocks `n = a²m` reduce the count to a continuum
   functional `J` of the colouring (`disc_all_C`); `a²m ≤ n < a²(m + 1)` extends to every `n`.
2. **Decomposition (A)** (`SODecompC`, `SODecompInt`, `SOT3*`, `SOTotSplit`): total cost ≥
   self-pair energy + T₁ + T₂ + T₃, split by residue class of `x mod c`.
3. **Pair side** (`SOT1*`, `SOT2Conc`, `SOPairSide*`): each pair of residue classes pays its share
   with an explicit second-order loss.
4. **Self side** (`SOSelf*`, `SOKeepPos`, `SOEven*`): the self-paired classes (one for odd `c`, two
   for even `c`) with the balance point `γ`, both for `γ ≥ 1/2` and `γ < 1/2`.
5. **Structure of near-optimal colourings** (`AllCOddNear6`, `SOOddStruct`, `EvenNearStruct3`,
   `SOEvenStruct`, colour swap `SOSwapC`): every structural hypothesis is derived; for even `c` the
   sign condition comes from choosing the largest balance point (`last_zero`).
6. **Colourings far from optimal** are handled by the strong ledger (`tot_ge_ledgerE2`).
7. **Minimisation over γ** (`SOOddMin`, `SOEvenMin`, `SOEvenMin4`) and the final assembly
   (`SOOddFinal`, `SOEvenFinal`, `SOAllFinal`, `SOAllFinal2`, `SOAllFinal3`).

`c = 4` needed a sharper flow inequality (`SOFlow4`, an LP certificate on 20 cells checked in exact
rational arithmetic); the generator and the LP scripts are in `scripts/`
(`gen_flow.py`, `flow_lp.py`, `flow_exact.py`).

## Not covered

* The finite range `a' < 2³⁴ c'⁷`. (For `c' = 1` the companion repository covers every `a ≥ 1`
  with the exact leading term.)
* The constants `150 c'⁴` and `9 + 7c'` are not optimised.
* A lower bound matching `base · ratio*` for `c' ≥ 3`. (Its Case-A part is reduced to a minimisation, see above.)

## Files

* `AxayCZ/` — the `ax + ay = cz` development (364 files); `AxayCZ.lean` imports all of them.
  `Defs.lean` defines `monoC` and `MminC`, `Sums.lean` defines `sC`.
  In this version the second copies of a few lemmas were renamed so that the whole library imports
  together: the `…R` files use `CoarseQR`, `odd_near_fullR`, `even_near_fullR`, … (same statements),
  `CleanNear` uses `near_numbers_cl` and `CleanGRedFirst` uses `sub_Q_mono_g`.
* `Asym/` — the 49 modules of the `c = 1` development that `AxayCZ` uses, copied unchanged from
  [mono-axay-z-asymptotic-lean4](https://github.com/RO-BURa/mono-axay-z-asymptotic-lean4).
* `scripts/` — the generator and LP scripts for the `SOFlow4` certificate (`gen_flow.py`, `flow_lp.py`,
  `flow_exact.py`), and `u6_mklean.py`, which writes `AxayCZ/U6Odd.lean` and `AxayCZ/U6Even.lean`
  (`u6_check_mq.py` checks with sympy that the quadratic equals `base · ratio* · n²`).
* `scripts/lower_bound/` — exact rational checks (Python `fractions`) of the `c' ≥ 3` lower-bound chain on the
  families and under local changes (`front_q_check.py`, `ext_u_check.py`, `blue_lin_check.py`, …).

## Build

Lean toolchain from `lean-toolchain`, Mathlib from `lake-manifest.json`:

    lake exe cache get
    lake build

To check only the main theorems: `lake build AxayCZ.SOAllFinal3 AxayCZ.C2X10 AxayCZ.DivExact2 AxayCZ.U6Gcd AxayCZ.HeadC`; the `c' ≥ 3` lower-bound chain: `lake build AxayCZ.PairEndQ AxayCZ.PairEndEQ`. Building the whole library needs a
lot of memory (the `CKMain` step alone needs well over 8 GB); modules can also be checked one at a
time with `lake env lean AxayCZ/<File>.lean`.

Prepared with an AI Assistant.
