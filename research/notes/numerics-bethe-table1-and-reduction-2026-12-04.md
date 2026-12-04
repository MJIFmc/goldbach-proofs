# `Numerics` 受信包第一步：白名单接线、`Smoke`、Büthe Table 1 数据与归约定理

日期：2026-12-04 · 配套 RFC：[#7470](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7470) / [PR #7469](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7469)

本 PR 落地 RFC §7 的**第 2 步**（白名单 + `Numerics.Smoke` 验证 `claim → submit` 全链路），
并附带两项可直接被后续证书复用的资产：Table 1 的机器可读数据，以及把行界变成
`0.94 √x` 结论的归约定理。

## 1. 改了什么

| 文件 | 改动 |
| --- | --- |
| `tools/goldbach.py` | `base_ok` 接受 `Numerics.*`（与 guard 同一正则 `_NUMERICS_MODULE`），错误提示同步 |
| `.github/scripts/outside-guard.mjs` | 新增 `NUMERICS_MODULE_RE`；`checkImports` 放行 `Numerics.*`；`PROJECT_RE` / `BASE_ROOT_RE` 增加 `Numerics` 分支 |
| `.github/scripts/outside-guard.test.mjs` | +3 用例：免列表放行、小写段拒绝、`lean/Numerics` 解析、闭包中为 base 模块 |
| `tools/test_numerics_import.py`（新） | +4 用例：`local_check_proof` 的 `Numerics.*` 正例 / 小写段拒绝 / 裸根拒绝 / Mathlib+GRH 不受影响 |
| `lean/lakefile.toml` | 新增 `[[lean_lib]] name = "Numerics"`，`globs = ["Numerics.+"]` |
| `lean/Numerics/Smoke.lean`（新） | 最小模块，只 import `Mathlib`；用于验证全链路 |
| `lean/Numerics/ButheTable1.lean`（新） | Table 1 的 31 行，按四个 decade 存为百分数有理数；4 条 `decide` 有限核验 |
| `lean/Numerics/PsiBetheReduction.lean`（新） | 归约定理：已验证前缀 + 24 行行界 ⟹ `[10^10, 10^19]` 双侧 `0.94 √x` |

实测：`node --test .github/scripts/outside-guard.test.mjs` **81/81 通过**；
`python3 -m unittest discover -s tools -p 'test_*.py'` **50/50 通过**；
`lake build Numerics.Smoke Numerics.ButheTable1 Numerics.PsiBetheReduction` 成功；
`#print axioms Numerics.PsiBetheReduction.psi_abs_094_on_1e10_1e19` =
`[propext, Classical.choice, Quot.sound]`；`ButheTable1` 的四条有限核验**不依赖任何公理**。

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

## 5. 完整闸门链（2026-12-05 实测）：10 处，不是 RFC 的 2 处，也不是 7 处

RFC §7 说「最小改动」；#7470 的讨论里 yanshiqwq 实测出 7 处（[评论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7470#discussioncomment-20122788)）。
本 PR 在此基础上再实测出 **3 处**，其中第 8 处是**证明核验阶段**的硬拒，import 层全绿也会被拒。

| # | 位置 | 作用 | 本 PR 状态 | 漏改的后果 |
| --- | --- | --- | --- | --- |
| 1 | `tools/goldbach.py:494` `base_ok` | CLI 侧 import 白名单 | 已改 | 本地 `claim`/`submit` 直接拒 |
| 2 | `outside-guard.mjs:103` `checkImports`（`NUMERICS_MODULE_RE`） | 守卫的 import 规则 | 已改 | CI 拒 |
| 3 | `outside-guard.mjs:176` `PROJECT_RE` | 闭包第一层 | 已改 | CI 拒 |
| 4 | `outside-guard.mjs:177` `BASE_ROOT_RE` | 闭包第二层 | 已改 | CI 拒 |
| 5 | `outside-guard.mjs:30` `MODULE_RE` | `imports` 子命令**过滤**被判文件的 import（写 `build-imports.json`）；`closure` 校验 listed；`checkGap` 校验 `gap.imports` | **本次补上** | import 规则通过，但 `Numerics.*` 进不了 `base-imports.txt`，base 步骤不构建它的 olean |
| 6 | `lean/lakefile.toml` | `[[lean_lib]] name = "Numerics"` | 已改 | `lake build +Numerics.Smoke` unknown target |
| 7 | `lean/CheckLemma.lean:55` `allowedAxioms` | 内核公理白名单（只许三条） | **不需要** | 本 PR 不引入任何公理（`#print axioms` 已核） |
| 8 | `deploy/jenkins/verdict_manifest.py:7` `MODULE` | `verify_proof.py:106 check_cache` 校验 `base-imports.txt` **每一行**；`verdict_manifest.py:35` 校验内核输出的 `MODULES`/`DEFS` 列表；另被 `warm_proof_cache.py:38`、`merge_proofs.py:101`、`migrate_replay_cache.py` 使用 | **本次补上** | 编译通过、import 通过，**验证阶段 `Invalid trusted dependency module` / `Invalid verifier MODULES list`** |
| 9 | `deploy/jenkins/artifact_digests.py:115` | `publish_manifest` 索引受信 base 的 olean（前缀 `Lib`/`New`/`ResearchSupport`） | **本次补上** | 不硬拒，但受信 base 的 manifest 不覆盖 `Numerics` 的 olean |
| 10 | `deploy/jenkins/event_routes.py:32` `unsupported_lean_path` | 决定含 `.lean` 的 PR 是否路由到 advisory 作业 | **本次补上** | 每个碰 `lean/Numerics/*.lean` 的 PR 都被判「不可路由」→ advisory 作业必然 REFUSED（本 PR 首轮的红叉就是这个） |

第 5 处的实测（未修复的 `4cfdca4d`）：

```
$ node .github/scripts/outside-guard.mjs imports proof.lean imports.json build-imports.json
imports allowed: Mathlib Numerics.Smoke
$ cat build-imports.json
[]                      # ← Numerics.Smoke 被 MODULE_RE 滤掉
$ node .github/scripts/outside-guard.mjs closure <base> build-imports.json lean/Conjectures/Cuts/TaskX.lean out
built before the locked step: (none)
```

第 8 处的实测：

```
>>> from verdict_manifest import MODULE
>>> MODULE.fullmatch("Numerics.Smoke")
None                    # ← check_cache 会抛 Invalid trusted dependency module
```

`trusted_source("lean", "Numerics.Smoke")` = `lean/Numerics/Smoke.lean`、
`merge_proofs.module_repo_path("Numerics.Smoke")` = `lean/Numerics/Smoke.lean`，两处**无需改动**。
`prepare_proof.check_grh_imports` 是 GRH 的**黑名单**，`Numerics.*` 不在其中，无需改动。
`warm_proof_cache.py:119`（手动预热 CLI 的参数校验）仍只接受 GRH 或已登记的社区模块，
它不在提交路径上，本 PR 未改。

新增测试（未修复时必须失败，已实测）：

* `outside-guard.test.mjs`：`imports` + `closure` 两个子命令端到端，读 `base-imports.txt`；
  未修复时 81/82（挂 1），修复后 82/82。
* `deploy/jenkins/test_numerics_wiring.py`（新）：`MODULE` / `trusted_source` /
  `unsupported_lean_path` / `publish_manifest`；未修复时 5 项挂 3 项，修复后 5/5。

## 6. 未做 / 待维护者决定

* 未生成 `Numerics.PsiBethe` / `Numerics.ApPsiBmor` 的证书本体（需 `fused` pair/triple 总量重算
  与 Büthe 行界的形式化，属 RFC §7 第 3 步）。
* 未加目录侧 `trusted_bundle` 展示字段（RFC §4.2 第 3 点、§7 第 4 步）。
* 体积预算、命名空间是否采用 `lean/Numerics/` 仍按 RFC §7 第 1 步待维护者确认；本 PR 的接线
  对其他命名空间是零成本的（改两处正则即可）。
