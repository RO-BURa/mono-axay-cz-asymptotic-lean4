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

## 더 날카로운 상수

**c' = 2의 정확한 상수.** `AxayC2.MminC_c2_exact`(`AxayCZ/C2X10.lean`): 모든 홀수 `a ≥ 2¹⁸`과
모든 `n`에 대해

    4n²/(a³D₂) − 8n  ≤  M_{a,2}(n)  ≤  4n²/(a³D₂) + 20n + 4a + 30,      D₂ = a³ + 2a² − a + 2.

즉 `4/(a³D₂)`가 정확한 선두 상수입니다. `AxayAll.MminC_exact_c2'`(`AxayCZ/DivExact2.lean`)는
`c' = 2`, `a' ≥ 2¹⁸`인 모든 `(a, c)`에서 같은 결과를 줍니다. 상계는 `C2StarJ`, `C2Rev`,
`C2Upper`, 하계는 연속체 부등식 `J2 ≥ a/(2D₂)`를 거쳐 `C2X1` … `C2X10`에 있습니다.

**다듬은 상수의 상계, 모든 c.** `AxayU6.MminC_upper_all`(`AxayCZ/U6Fin.lean`):
`gcd(a, c) = 1`, `c ≥ 1`, `a ≥ 2c + 1`이면 어떤 `C`가 있어 모든 `n`에서

    M_{a,c}(n)  ≤  base · ratio*(a, c) + C(n + 1)

입니다. `base = s(2c − s)c³n²/(8a⁶)`는 위와 같고 `ratio*`는 명시적 유리함수입니다.

    홀수 c:  ratio* = 4a³(c + 1)(a + c − 1)·Q_o / ((2c − 1)·D_o)
    짝수 c:  ratio* = a³(c + 2)(2a + c − 2)·Q_e / ((c − 1)·D_e)

여기서 `Q_o = 4a²c − 2a² + 2ac² − ac − c² + c`, `Q_e = 2a²c − 2a² + 2ac² − 2ac − c² + 2c`이고
6차 다항식 `D_o`, `D_e`는 `AxayCZ/U6Odd.lean`, `AxayCZ/U6Even.lean`(`DenO`, `DenE`)에 있습니다.
`1/a`로 펼치면

    홀수 c:  ratio* = 1 − c/(2a) − c(2c³ − 9c² + 5c − 2) / (4(c + 1)(2c − 1)a²) + O(a⁻³),
    짝수 c:  ratio* = 1 − c/a + c(c³ + 6c² − 8c + 4) / (2(c − 1)(c + 2)a²) + O(a⁻³)

이라 주정리의 둘째 항과 맞고, 셋째 항에서 예전 상계 상수 `k/(1 + k)`보다 작습니다.
`c = 2`에서는 정확한 상수 `a³/D₂`와 같습니다. 증명은 길이 `ac` 블록 위의 문턱 6개짜리 칠하기
(`col6`)이고, 단색 해의 수를 정확한 2차식으로 누르고(`U6Cnt`, `U6Blue`, `U6Tri`, `U6Red`,
`U6Gen`), 문턱값을 계수가 음이 아닌 다항식으로 대입한 뒤(`U6Odd`, `U6Even`, 생성 파일),
단조성으로 모든 `n`에 넓힙니다(`U6Fin`).
`AxayU6.MminC_upper_all_gcd`(`AxayCZ/U6Gcd.lean`)는 서로소 가정을 없앱니다. `a, c ≥ 1`이고
`a' ≥ 2c' + 1`이면 `(a, c)` 자리에 `(a', c')`를 넣은 같은 상계가 성립합니다.

`c ≥ 3`에서 `base · ratio*`가 하계이기도 한지는 아직 열려 있습니다. 그 첫 조각은 인증했습니다.
`Asym.head_tradeoff_c`(`AxayCZ/HeadC.lean`)는 머리 보조정리로, `[0, γ]`에서 자기 클래스의 빨강 배수와
강제된 빨강 질량 사이의 맞바꿈입니다. 상수는 모든 `c`에서 `κ_c = s²/(c(2a² + sc(a − 1)))`입니다(`s = gcd(2, c)`).

## c' ≥ 3의 정확한 상수를 향해: 인증된 하한 사슬 (이번 버전에서 새로 추가)

`c' ≥ 3`에서 `base · ratio*`와 맞는 하계는 아직 열려 있지만, 그 증명의 대부분이 이제 Lean에 있습니다.
가족에 가까운 색칠(Case A: 자기 짝 류의 균형점 `γ`가 `2/5 ≤ γ < 1/2`, `1/2 − γ ≤ cγ/(4a)`이고 정리에 적힌
명시적 조건을 만족)의 연속 비용은 색칠의 명시적인 범함수로 아래에서 막힙니다.

    비용 ≥ head + extU + blueLin + 결합항 + Σ (endF_j + endF_{c−j}) + Σ frontQ_j,

`AxayTM.cost_ge_odd_front_endQ`(`AxayCZ/PairEndQ.lean`, 홀수 `c`)와 `AxayTM.cost_ge_even_front_endQ`
(`AxayCZ/PairEndEQ.lean`, 짝수 `c ≥ 4`)입니다. 구성 요소는 다음과 같습니다.

* **head** `scγ²/(2a² + sc(a − 1))`: `HeadC`, `ThetaCore`, `ThetaCoef`.
* **자기 짝 류** (z 색 가중치 `θ = s/c`의 명제 12.8″): `ThetaBlue`, `ThetaAsm`, `ThetaSelf`, `ThetaEta`,
  `ThetaModel`, `ThetaModelE`, `ThetaKeep`, `ThetaBlueLin`(`blueLin`), `ThetaBlueU`(`extU`).
* **짝 류**: 앞쪽 `PairFront`, `PairEndQ`, `PairEndEQ`(`frontQ`, 점별 min과 상대 류의 sup 상한 없이),
  자유 부분 `PairEnd`, `PairEndE`(`endF`), 바깥 몫 `ExtSplit`.
* **Case A로 가는 길**: 짝 안정성과 조건 (H1)(`PairStabS`, `PairH1`, `H1Full`), 시작·끝 창
  (`StartQuad`, `EndMass`, `WindowMass`, `EdgeWindow`, `FarWindow`), 가족에 가까운 색칠의 정리
  (`Clean*`: 정리하면 실제 비용이 줄어듦, 모든 류를 한꺼번에, 이산·여러 류 단계).

정확한 유리수 검사(`scripts/lower_bound/`): 최적이라 추정하는 가족(`c = 3, …, 8`)에서 이 하계는 실제 비용과
정확히 같습니다. 1차 변화율(한 류를 `[x, x + 10⁻⁶]`에서 바꿈)은 음수가 된 적이 없고(`front_q_check.py`),
무작위 국소 변경으로도 가족 값 아래로 내려간 적이 없습니다.

`c' ≥ 3`의 정확한 상수까지 **남은 것**: 실제 비용이 가족 값보다 작은 모든 Case-A 색칠에서 이 범함수가 가족 값 이상이라는 증명(최소화. 실제 비용이 가족의 수백 배인 먼 색칠에서는 범함수만으로는 가족 값보다 조금 낮아질 수 있습니다)과
Case A 밖의 색칠입니다.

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
* `c' ≥ 3`에서 `base · ratio*`와 맞는 하계. (Case A 부분은 위의 최소화 문제로 줄었습니다.)

## 파일

* `AxayCZ/` — `ax + ay = cz` 형식화(파일 364개). `AxayCZ.lean`이 모두 불러옵니다.
  `Defs.lean`에 `monoC`, `MminC`, `Sums.lean`에 `sC`가 정의되어 있습니다.
  이번 버전에서는 라이브러리 전체를 한꺼번에 불러올 수 있도록, 두 번 정의된 몇몇 보조정리의 이름을 바꿨습니다.
  `…R` 파일은 `CoarseQR`, `odd_near_fullR`, `even_near_fullR` 등(문장은 같음)을 쓰고,
  `CleanNear`는 `near_numbers_cl`, `CleanGRedFirst`는 `sub_Q_mono_g`를 씁니다.
* `Asym/` — `AxayCZ`가 쓰는 `c = 1` 형식화의 모듈 49개.
  [mono-axay-z-asymptotic-lean4](https://github.com/RO-BURa/mono-axay-z-asymptotic-lean4)에서 고치지 않고 복사했습니다.
* `scripts/` — `SOFlow4` 증명서의 생성기와 LP 스크립트(`gen_flow.py`, `flow_lp.py`, `flow_exact.py`),
  그리고 `AxayCZ/U6Odd.lean`, `AxayCZ/U6Even.lean`을 만드는 `u6_mklean.py`
  (`u6_check_mq.py`는 2차식이 `base · ratio* · n²`과 같음을 sympy로 확인합니다).
* `scripts/lower_bound/` — `c' ≥ 3` 하한 사슬을 가족과 국소 변경에서 정확한 유리수(Python `fractions`)로
  확인하는 스크립트(`front_q_check.py`, `ext_u_check.py`, `blue_lin_check.py` 등).

## 빌드

Lean 버전은 `lean-toolchain`, Mathlib은 `lake-manifest.json`을 따릅니다.

    lake exe cache get
    lake build

주정리만 확인하려면 `lake build AxayCZ.SOAllFinal3 AxayCZ.C2X10 AxayCZ.DivExact2 AxayCZ.U6Gcd AxayCZ.HeadC`이고, `c' ≥ 3` 하한 사슬은 `lake build AxayCZ.PairEndQ AxayCZ.PairEndEQ`입니다. 전체 빌드는 메모리가 많이 듭니다(`CKMain` 한
단계만 8 GB를 훨씬 넘습니다). 모듈 하나씩 `lake env lean AxayCZ/<파일>.lean`으로 확인할 수도 있습니다.

AI Assistant와 함께 작성했습니다.
