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

## Files

* `AxayCZ/` — the `ax + ay = cz` development (246 files); `AxayCZ.lean` imports all of them.
  `Defs.lean` defines `monoC` and `MminC`, `Sums.lean` defines `sC`.
* `Asym/` — the 30 modules of the `c = 1` development that `AxayCZ` uses, copied unchanged from
  [mono-axay-z-asymptotic-lean4](https://github.com/RO-BURa/mono-axay-z-asymptotic-lean4).
* `scripts/` — the generator and LP scripts for the `SOFlow4` certificate.

## Build

Lean toolchain from `lean-toolchain`, Mathlib from `lake-manifest.json`:

    lake exe cache get
    lake build

To check only the main theorem: `lake build AxayCZ.SOAllFinal3`. Building the whole library needs a
lot of memory (the `CKMain` step alone needs well over 8 GB); modules can also be checked one at a
time with `lake env lean AxayCZ/<File>.lean`.

Prepared with an AI Assistant.
