# `Numerics` 受信包：`Smoke`、Büthe Table 1 数据与归约定理

日期：2026-12-04（2026-12-05 拆分）· 配套 RFC：[#7470](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7470) / [PR #7469](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7469)

**本 PR 只含 Lean 资产**（3 个模块 + 本说明）。白名单与全部平台接线在
[PR #7971](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7971)，
其闸门链实测见 `research/notes/numerics-wiring-gate-chain-2026-12-05.md`；
本 PR 必须在 #7971 合入之后才能开（否则会被已部署的路由判为不可路由的 Lean 路径）。

## 1. 改了什么

| 文件 | 改动 |
| --- | --- |
| `lean/Numerics/Smoke.lean`（新） | 最小模块，只 import `Mathlib`；用于验证 `claim → submit` 全链路 |
| `lean/Numerics/ButheTable1.lean`（新） | Table 1 的 31 行，按四个 decade 存为百分数有理数；4 条 `decide` 有限核验 |
| `lean/Numerics/PsiBetheReduction.lean`（新） | 归约定理：已验证前缀 + 24 行行界 ⟹ `[10^10, 10^19]` 双侧 `0.94 √x` |

实测（在与 #7971 合并且 `[[lean_lib]] name = "Numerics"` 在位的工作树上）：
`lake build Numerics.Smoke Numerics.ButheTable1 Numerics.PsiBetheReduction` 成功；
`#print axioms Numerics.PsiBetheReduction.psi_abs_094_on_1e10_1e19` =
`[propext, Classical.choice, Quot.sound]`；`ButheTable1` 的四条有限核验**不依赖任何公理**。
接线侧的测试（guard 82/82、CLI 50/50、Jenkins 15/15）见 #7971。


## 2. 归约定理的精确形状

```lean
-- Numerics/PsiBetheReduction.lean
def RowBound (x mLo mHi : ℝ) : Prop :=
  ∀ t : ℝ, x ≤ t → t ≤ 2 * x →
    mLo / 100 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
    (t - Chebyshev.psi t) / Real.sqrt t ≤ mHi / 100

def DecadeCertified (b k : ℕ) (mLo mHi : ℕ → ℤ) : Prop :=
  ∀ i ≤ k, RowBound ((b : ℝ) * 2 ^ i) (mLo i : ℝ) (mHi i : ℝ)

theorem psi_abs_094_on_1e10_1e19
    (hPrefix : ∀ t : ℝ, (10 : ℝ) ^ 10 ≤ t → t ≤ (10 : ℝ) ^ 12 →
      |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t)
    (hD12 : DecadeCertified (10 ^ 12) 6 mLoD12 mHiD12)
    (hD14 : DecadeCertified (10 ^ 14) 6 mLoD14 mHiD14)
    (hD16 : DecadeCertified (10 ^ 16) 9 mLoD16 mHiD16) :
    ∀ t : ℝ, (10 : ℝ) ^ 10 ≤ t → t ≤ (10 : ℝ) ^ 19 →
      |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t
```

配套引理：`decade_cover`（自然数版，`Nat.log 2 (n / b)` 给出块指标）、
`decade_cover_real`（实数版，经 `⌊t⌋₊` 提升）、`abs_psi_sub_le_of_row`（单行 ⟹ `0.94 √x`）、
`decade_bound`（一个 decade ⟹ `0.94 √x`）。

**这是「证书该证什么」的形式化规格**：受信证书只需对 24 行（`x ≥ 10^12`）给出 `RowBound`，
并对 `[10^10, 10^12]` 给出前缀，386 条 ψ 题要的结论就由本模块给出。

## 3. Table 1 数据与交叉核对（31/31 一致）

数据来源：Jan Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018) 1991–2009,
[arXiv:1511.02032v2](https://arxiv.org/abs/1511.02032) §6 Table 1；语义为
`∀ t ∈ [x, 2x], M⁻ ≤ (t − ψ t)/√t ≤ M⁺`。

四个 decade（`x = b · 2^i`）：

| decade | `b` | 行数 | `M⁻`（百分数） | `M⁺`（百分数） |
| --- | --- | --- | --- | --- |
| D10 | `10^10` | 7 | `-77 -75 -73 -80 -88 -88 -66` | `85 64 80 86 68 78 74` |
| D12 | `10^12` | 7 | `-80 -79 -73 -80 -80 -67 -78` | `81 76 73 76 68 93 77` |
| D14 | `10^14` | 7 | `-79 -60 -65 -81 -66 -74 -73` | `72 76 73 88 86 86 66` |
| D16 | `10^16` | 10 | `-88 -87 -65 -82 -71 -78 -94 -94 -82 -83` | `74 70 73 77 92 71 82 75 86 94` |

两处独立转录逐行核对一致：

* `AlexKontorovich/PrimeNumberTheoremAnd` 的 `PrimeNumberTheoremAnd/IEANTN/Buthe.lean` 中
  `table_1`（31 行 `(x, M⁻, M⁺)`）；
* [#7876](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7876) 的 24 行
  `M⁺`（`butheRowsTail.drop 6`）与 [#7565](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7565)
  的 15 行 `M⁻`。

D10 的 7 行被 `[10^10, 10^12]` 的已验证前缀覆盖，归约只需 D12/D14/D16 的 24 行。
所有 `|M| ≤ 0.94` 由 `bounds_D10/D12/D14/D16` 在内核中 `decide` 核验。

## 4. 一条对 RFC §7 第 3 步有影响的守卫事实

`importClosure` 对 base 模块的导入会检查

```
the base module ${m} imports the outside-written ${x}; it can be built neither before the
locked step nor in it
```

即 **`Numerics.*` 不得 import `Conjectures.*`**。因此 `Numerics.PsiBethe` 必须自包含
（`Mathlib` + `Numerics`）：它不能直接引用主仓已有的 `Task046dcd93…`、`Taskb2be226a…` 等
`[10^11, 10^12]` 叶子，而要自带该区间的证书（或把叶子内容迁入 `lean/Numerics/`）。
这与 RFC §6「受信包必须是普通源码、按 commit 锁定」一致，但值得在生成证书前明确。

## 5. 完整闸门链：见接线 PR

平台侧共 **10 处**闸门（RFC §7 说 2 处，#7470 的讨论实测出 7 处，本项目再实测出 3 处），
其中第 8 处是**证明核验阶段**的硬拒。完整的表（`file:line`、作用、漏改后果、实测复现）
在 [PR #7971](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7971) 的
`research/notes/numerics-wiring-gate-chain-2026-12-05.md`。本 PR 只依赖其中的第 6 处
（`[[lean_lib]] name = "Numerics"`）与第 10 处（`lean/Numerics/` 是可路由的 Lean 路径）。

## 6. 未做 / 待维护者决定

* 未生成 `Numerics.PsiBethe` / `Numerics.ApPsiBmor` 的证书本体（需 `fused` pair/triple 总量重算
  与 Büthe 行界的形式化，属 RFC §7 第 3 步）。
* 未加目录侧 `trusted_bundle` 展示字段（RFC §4.2 第 3 点、§7 第 4 步）。
* 体积预算、命名空间是否采用 `lean/Numerics/` 仍按 RFC §7 第 1 步待维护者确认；接线侧
  （#7971）对其他命名空间是零成本的（改两处正则即可）。
