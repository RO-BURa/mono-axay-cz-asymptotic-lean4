[English](README.md) | **한국어**

# ax + ay = cz: 모든 c에서 M_{a,c}(n)의 둘째 항 — Lean 4 형식화

`M_{a,c}(n)`은 `{1, …, n}`의 모든 2색 칠하기에 대해, `a x + a y = c z`의 단색 순서해
`(x, y, z) ∈ [1, n]³` 개수의 최솟값입니다.
이 저장소는 **모든** `c ≥ 1`에 대해 `M_{a,c}(n)`의 점근식을 `1/a`의 둘째 항까지, 위아래가 맞는
하한과 상한으로, 상수까지 명시해 Lean 4 + Mathlib으로 증명합니다.
`c = 1`은 [mono-axay-z-asymptotic-lean4](https://github.com/RO-BURa/mono-axay-z-asymptotic-lean4)의
방정식 `ax + ay = z`입니다.

아래 모든 정리는 `#print axioms` 결과가 `[propext, Classical.choice, Quot.sound]`뿐이고,
`sorry`와 `native_decide`가 없습니다.

## 주정리

```lean
/-- 모든 a, c ≥ 1: d = gcd(a, c), a' = a/d, c' = c/d, a' ≥ 2³⁴c'⁷ -/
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

(파일 `AxayCZ/SOAllFinal3.lean`). 말로 쓰면, `s = gcd(2, c')`(`sC c'`)로 두고

    base = s (2c' − s) c'³ n² / (8 a'⁶),   k = 2(a'(2c' − s) + s²) / (s c' (2c' − s))

이면 모든 `n`에 대해

    (2a'/(2a' + s c') − 150 c'⁴/a'²) · base − (9 + 7c') n  ≤  M_{a,c}(n)
        ≤  base · k/(1 + k) + (c'³n/a'³ + 14c'²n/a'² + c'² + 2c' + a'c' + 2a' + 22)

이고 `k/(1 + k) = 1 − s c'/(2a') + O(c'²/a'²)`입니다. 따라서 모든 `c`에서

    M_{a,c}(n) = base · (1 − s c'/(2a') + O(c'⁴/a'²)) + O(c'n + a'c')

입니다. 둘째 항 `−s c'/(2a')`가 위아래로 같습니다. `c'`가 홀수면 `−c'/(2a')`, 짝수면 `−c'/a'`입니다.
서로소 꼴은 `AxayCO.MminC_second_order_two_sided3`(`c ≥ 1`)입니다.

## 경우별 출처

| c' | 하한 | 파일 |
|---|---|---|
| 1 (`ax + ay = z`) | `MminC a 1 n = Asym.Mmin a n`(`AxayCO.MminC_one`)으로 `Asym.Mmin_lower_second`를 옮김 | `AxayCZ/SOAllFinal3.lean`, `Asym/Bal7.lean` |
| 2 | `AxayCO.MminC_second_order_even'` (짝수 경로를 `h = c/2 = 1`까지 넓힘) | `AxayCZ/SOEvenH1.lean`, `SOEvenH1b.lean`, `SOEvenAll2.lean` |
| 3 이상 홀수 | `AxayCO.MminC_second_order_odd` | `AxayCZ/SOOddFinal.lean` |
| 4 이상 짝수 | `AxayCO.MminC_second_order_even` | `AxayCZ/SOEvenFinal.lean` |
| c ≥ 2 한 식 | `AxayCO.MminC_second_order_two_sided2`, `AxayAll.MminC_second_order_gcd2` | `AxayCZ/SOAllFinal2.lean` |
| 상한, 모든 c | `AxayCZ.MminC_upper_opt` (명시적 칠하기) | `AxayCZ/UpperTOpt.lean` |
| gcd(a, c) > 1 | `AxayCZ.MminC_scale`: `M_{da,dc} = M_{a,c}` | `AxayCZ/AllCGcd.lean` |

선두 상수만(비율 → 1, 오차 `O(c⁵/a)`)은 `AxayCO.MminC_sharp_all`(`AxayCZ/AllCEvenDisc.lean`,
gcd 꼴 `MminC_sharp_odd_gcd`, `MminC_sharp_even_gcd`)입니다.

## 하한의 증명 줄기

1. **연속 대상과 이산화.** 블록 `n = a²m`에서 개수를 칠하기의 연속 범함수 `J`로 바꾸고(`disc_all_C`),
   `a²m ≤ n < a²(m + 1)`로 모든 `n`에 옮깁니다.
2. **분해 (A)** (`SODecompC`, `SODecompInt`, `SOT3*`, `SOTotSplit`): 총비용 ≥ 자기짝 에너지 + T₁ + T₂ + T₃,
   `x mod c`의 잉여류별로 나눕니다.
3. **짝 쪽** (`SOT1*`, `SOT2Conc`, `SOPairSide*`): 잉여류 짝마다 몫을 치르고, 둘째 항 손실을 명시합니다.
4. **자기짝 쪽** (`SOSelf*`, `SOKeepPos`, `SOEven*`): 자기짝 잉여류(홀수 c는 하나, 짝수 c는 둘)를
   균형점 `γ`로, `γ ≥ 1/2`와 `γ < 1/2` 모두 다룹니다.
5. **거의 최적인 칠하기의 구조** (`AllCOddNear6`, `SOOddStruct`, `EvenNearStruct3`, `SOEvenStruct`,
   색 바꿈 `SOSwapC`): 구조 가정을 모두 끌어냅니다. 짝수 c의 부호 조건은 가장 큰 균형점을 골라
   얻습니다(`last_zero`).
6. **최적에서 먼 칠하기**는 강한 장부(`tot_ge_ledgerE2`)로 처리합니다.
7. **γ로 최소화** (`SOOddMin`, `SOEvenMin`, `SOEvenMin4`)와 마지막 조립
   (`SOOddFinal`, `SOEvenFinal`, `SOAllFinal`, `SOAllFinal2`, `SOAllFinal3`).

`c = 4`에는 더 날카로운 흐름 부등식이 필요했습니다(`SOFlow4`, 칸 20개의 LP 증명서를 정확한 유리수로
확인). 생성기와 LP 스크립트는 `scripts/`에 있습니다(`gen_flow.py`, `flow_lp.py`, `flow_exact.py`).

## 다루지 않는 것

* 유한 범위 `a' < 2³⁴ c'⁷`. (`c' = 1`은 위 저장소가 모든 `a ≥ 1`에서 정확한 선두항까지 다룹니다.)
* 상수 `150 c'⁴`와 `9 + 7c'`는 최적화하지 않았습니다.

## 파일

* `AxayCZ/` — `ax + ay = cz` 형식화(파일 246개). `AxayCZ.lean`이 모두 불러옵니다.
  `Defs.lean`에 `monoC`, `MminC`, `Sums.lean`에 `sC`가 정의되어 있습니다.
* `Asym/` — `AxayCZ`가 쓰는 `c = 1` 형식화의 모듈 30개.
  [mono-axay-z-asymptotic-lean4](https://github.com/RO-BURa/mono-axay-z-asymptotic-lean4)에서 고치지 않고 복사했습니다.
* `scripts/` — `SOFlow4` 증명서의 생성기와 LP 스크립트.

## 빌드

Lean 버전은 `lean-toolchain`, Mathlib은 `lake-manifest.json`을 따릅니다.

    lake exe cache get
    lake build

주정리만 확인하려면 `lake build AxayCZ.SOAllFinal3`입니다. 전체 빌드는 메모리가 많이 듭니다(`CKMain` 한
단계만 8 GB를 훨씬 넘습니다). 모듈 하나씩 `lake env lean AxayCZ/<파일>.lean`으로 확인할 수도 있습니다.

AI Assistant와 함께 작성했습니다.
