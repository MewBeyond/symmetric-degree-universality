# Joint Universality in the Symmetric-Power Degree

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-blue.svg)](lean/README.md)
[![Paper PDF](https://img.shields.io/badge/Paper-19%20pages%20A4-brightgreen.svg)](paper/main.pdf)
[![Scope](https://img.shields.io/badge/Conditional-P3%20Thm%201.2%20(Even%20Powers%20Only)-orange.svg)](lean/Conventions.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

[Paper (PDF)](paper/main.pdf) · [Paper Overview](paper/README.md) · [LaTeX Source](paper/main.tex) · [Lean 4 Verification](lean/README.md) · [Public Lean Statements](lean/Conventions.lean) · [Verification Log](lean/verify.log) · [Third-Party Notices](THIRD_PARTY_NOTICES.md)

---

## 简介 / Overview

本仓库研究单个固定非 CM 椭圆曲线 $`E/\mathbb{Q}`$ 沿仿射正偶数对称幂次数 $`m_j(n) = 2(a_j n + b_j)`$ 变化时的联合普适性、边界多阶导数（boundary jets）同时逼近、短区间一致极限分布律与边界障碍。在**仅假设**该固定曲线正偶数次对称幂 $`L`$-函数满足零点临界线命题（[P3, Theorem 1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L321)，无需黎曼 $`\zeta`$ 猜想、无需 Artin 扭转或混合幂、无需奇数次或零次假设、无需无平方因子导子限制）及标准经典数据的前提下，证明：去除线性超奇异漂移后的规范对数 $`D_m(s)`$ 与**无需任何中心化**的连续两步规范对数差 $`Q_m(s) = \ell_m(s) - \ell_{m-2}(s)`$ 均在所有容许短区间长度与全部实容差上绝对误差一致收敛到连续、无原子、严格递增的正极限分布律（并给出唯一分位数及双侧一致经验夹逼），同时证明直线 $`\Re s = 1`$ 上任何正长度竖直线段均存在不可普适逼近的统一障碍。

This repository establishes joint interior universality, simultaneous boundary-jet approximation, and full uniform short-interval limiting laws along affine sequences of positive even symmetric-power degrees $`m_j(n) = 2(a_j n + b_j)`$ of **one fixed non-CM elliptic curve** $`E/\mathbb{Q}`$ of arbitrary conductor $`N_E`$. Conditional **solely** on the positive even-degree zero assertion of [P3, Theorem 1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L321) for this single curve (with **no** Riemann hypothesis for $`\zeta`$, **no** Artin twists or mixed powers, **no** odd-degree or degree-zero conjecture, and **no** squarefree-conductor restriction), both the centred canonical logarithms $`D_m`$ and the **uncentred** two-step canonical log-differences $`Q_m`$ admit continuous, atom-free, strictly increasing limiting approximation laws converging uniformly over all admissible window lengths and all real tolerances in absolute error, together with unique quantiles and a sharp vertical-segment obstruction on $`\Re s = 1`$. It contains a 19-page zero-warning A4 preprint and a standalone 16,531-line Lean 4.24.0 formalization verified at trust level zero (`--trust=0 -DwarningAsError=true`) with full kernel replay.

---

## 统一范围与假设边界 / Scope and Hypothesis Boundary

> Fix one non-CM elliptic curve $`E/\mathbb{Q}`$ of arbitrary conductor $`N_E`$ and omit exactly the primes in $`S=\{p:p\mid 6N_E\}`$. Our only conjectural input is the zero assertion of P3, Theorem 1.2, for this curve in every positive even degree $`m\ge 2`$. We require no Riemann hypothesis for zeta, no Artin twists or mixed powers and no conjecture in odd degree or degree zero. Fix $`0<\beta\le 1`$ and either parity of $`n`$ in $`[N,N+H)`$, where $`N,H`$ are positive integers and $`N^\beta\le H\le N`$. Set $`m_j(n)=2(a_j n+b_j)`$ for a nonempty finite list of distinct integer pairs $`(a_j,b_j)`$ with $`a_j\ge 1`$. On a nondegenerate closed axis-parallel rectangle $`K`$ symmetric about the real axis in $`(4+\beta)/(4+2\beta)<\Re s<1`$, prescribe conjugation-symmetric holomorphic germs. Also prescribe jets through any fixed finite order at finitely many distinct points $`1+it`$ with $`t\ge 0`$, with real data at $`t=0`$.

* **Pinned conditional input**: [P3, Theorem 1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L321) (Git blob `12fe1d7513ec9d97d2b1977f44b4a49fa674d521`, lines 275–321), restricted strictly to positive even degrees $`m = 2d \ge 2`$ of this single fixed curve. In the unitary variable $`s`$ (arithmetic argument $`s + d`$), this asserts $`\Lambda_{2d}(s) = 0 \implies \Re s = 1/2`$.
* **Formal verification boundary**: The Lean 4.24.0 development verifies the mathematical implications from explicit classical data (`Curve`, `ClassicalData`, `CM.Points`, and `HasSpike` for real-ray divergence only) together with `P3`. Smooth Mellin inversion (`Degree.Decay.mellin`) is proved directly in Lean, and the classical zero-free line for $`\zeta(s)`$ comes from Mathlib (`riemannZeta_ne_zero_of_one_le_re`). Constructing the elliptic curve, its automorphic lifts, and the Hilbert class polynomials, as well as validating P3 itself, lie outside the kernel check.

---

## 主要结果 / Main Results

Write $`\ell_m = \log L_m^S`$ for the canonical logarithm of the unitary symmetric power $`L(\mathrm{Sym}^m E, s + m/2)`$ with the Euler factors at $`p \in S`$ omitted, continued from its Euler series on $`\Re s > 1`$. Define the supersingular drift per dimension $`B(s)`$, the centred logarithm $`D_m(s)`$, and the uncentred two-step difference $`Q_m(s)`$:

```math
\begin{aligned}
B(s) &= -\frac12 \sum_{p \notin S,\ a_p(E) = 0} \log(1 - p^{-2s}), \\
D_m(s) &= \ell_m(s) - (m + 1) B(s), \\
Q_m(s) &= \ell_m(s) - \ell_{m-2}(s) \qquad (m \ge 4).
\end{aligned}
```

For $`A \in \{D, Q\}`$, let $`F^A_{N,H}(x)`$ count integers $`n \in [N, N+H)`$ of the chosen parity $`e \in \{0, 1\}`$ (with defined degrees $`m_j(n) \ge 2`$ for $`D`$ and $`m_j(n) \ge 4`$ for $`Q`$) whose joint maximum error over all components $`j`$, the supremum norm on $`K`$, and all prescribed boundary derivatives $`0 \le \nu \le R`$ at $`1 + it`$ ($`t \in T`$) is strictly less than $`x`$, divided by the **entire** window length $`H`$.

* **Theorem 1 (Joint approximation with boundary jets & full limiting law)** — Under the stated scope, there exists a continuous function $`F^D \colon \mathbb{R} \to [0, 1/2]`$, vanishing on $`(-\infty, 0]`$, strictly increasing on $`[0, \infty)`$, and tending to $`1/2`$ as $`x \to \infty`$, such that

```math
\lim_{N \to \infty} \sup_{N^\beta \le H \le N} \sup_{x \in \mathbb{R}} \left|F^D_{N,H}(x) - F^D(x)\right| = 0.
```

  In particular, for every $`\varepsilon > 0`$, $`\lim_{N \to \infty} \inf_{N^\beta \le H \le N} F^D_{N,H}(\varepsilon) = F^D(\varepsilon) > 0`$. The limiting law is governed by a single Haar circle phase per ordinary prime shared simultaneously across all components and harmonics, and its distance to every admissible target has no atoms.

* **Corollary 1 (Uncentred canonical two-step log-differences)** — All conclusions of Theorem 1 hold verbatim with $`Q_m`$ in place of $`D_m`$ and its own continuous strictly increasing limiting law $`F^Q \colon \mathbb{R} \to [0, 1/2]`$, with **no** drift subtraction and **no** reduction modulo $`2\pi i`$.

* **Corollary 2 (Unique quantiles and uniform empirical brackets)** — For either $`A \in \{D, Q\}`$ and every level $`0 < b < 1/2`$, there is a unique $`x_b > 0`$ with $`F^A(x_b) = b`$, and for every $`\delta > 0`$, uniformly for all admissible $`H`$ once $`N`$ is sufficiently large,

```math
F^A_{N,H}(x_b - \delta) < b < F^A_{N,H}(x_b + \delta).
```

* **Theorem 2 (Supersingular drift, real-ray divergence, and vertical-segment obstruction)** — As $`m \to \infty`$ through positive even integers, $`\ell_m(s)/(m+1) \to B(s)`$ locally uniformly on $`\Re s > 1/2`$. On the real ray $`\sigma > 1/2`$, $`B(\sigma) > 0`$ and $`\ell_m(\sigma) \to +\infty`$. On every compact subset of $`\Re s > 1`$, the centred family $`D_m`$ is uniformly bounded. On the boundary line $`\Re s = 1`$, replacing finite jets by any positive-length vertical segment $`[u, v]`$ destroys universality: there exists a real constant $`c`$ such that

```math
\max_{u \le t \le v} \left|D_m(1 + it) - c\right| \ge 1 \qquad \text{for every positive even } m.
```

*(For $`\beta = 1`$, the left strip boundary is $`5/6`$; no optimality claim is made there, and uniform convergence is in absolute error rather than relative error for shrinking balls.)*

---

## Lean 4 形式化与核验 / Lean 4 Formalization & Verification

| Metric | Value |
| --- | --- |
| Lean / Mathlib | `Lean 4.24.0` + `Mathlib v4.24.0` (`--trust=0 -DwarningAsError=true`) |
| Lean source files | `202` `.lean` files (`16,531` lines; `200` proof modules incl. `Conventions.lean`, plus `Check.lean` & `Kernel.lean`) |
| Verified named proofs | `849` (`Check.lean`: 849 dependency lists verified, 322 other named declarations printed) |
| Kernel replay | `200` modules, `2,128` distinct declarations, `1,589` theorem entries (`Exact repeats = 10`) |
| Conjectural input | `Degree.P3` only (positive even degrees $`m = 2d \ge 2`$ of one fixed non-CM curve) |
| Global axioms | `[propext, Classical.choice, Quot.sound]` only (`sorry`/`admit`/custom `axiom` = `0`) |
| Integrity manifest | `207` files in [`lean/files.sha256`](lean/files.sha256), byte-identical [`lean/verify.log`](lean/verify.log) (`303,186` bytes) |

Key public declarations in [`lean/Conventions.lean`](lean/Conventions.lean) (`namespace Degree.Article`):

* `zero_statement`, `zero_shift`, `omitted`, `degrees`, `event`, `normalization`, `branch` (exact conventions, zero-line equivalence, and canonical Euler branch)
* `joint`, `joint_frequency` (Theorem 1)
* `differences`, `difference_frequency` (Corollary 1)
* `quantiles` (Corollary 2)
* `drift_law`, `divergence`, `vertical`, `right` (Theorem 2)

### 复现步骤 / Reproduce

**PDF (Tectonic `0.17.0`, offline deterministic rebuild):**

```powershell
# Copy paper/main.tex into an empty directory and run:
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs --color never main.tex
```

**Lean 4.24.0 (clean-directory build + `Check.lean` + `Kernel.lean` replay):**

```powershell
# From lean/, with LEAN_PATH (or -MathlibPath) pointing to compiled Mathlib v4.24.0:
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4 -Threads 2
```

---

## 目录结构 / Repository Layout

```text
.
├── README.md                 # Overview (this file)
├── LICENSE                   # MIT License
├── THIRD_PARTY_NOTICES.md    # Third-party attributions
├── paper/
│   ├── README.md             # Paper summary & build instructions
│   ├── main.tex              # LaTeX source
│   └── main.pdf              # 19-page A4 zero-warning PDF
└── lean/
    ├── README.md             # Lean architecture & verification guide
    ├── .gitattributes        # Pin LF line endings for hash verification
    ├── lean-toolchain        # Pinned Lean 4.24.0 toolchain
    ├── Conventions.lean      # Public theorem statements (namespace Degree.Article)
    ├── Check.lean            # Axiom & signature audit for all 849 named proofs
    ├── Kernel.lean           # Trust-level-0 kernel declaration replayer
    ├── verify.ps1            # Reproducible PowerShell verification script
    ├── verify.log            # Exact reference verification log
    ├── files.sha256          # SHA-256 manifest for all 207 Lean tree files
    └── Degree/               # 199 modular proof chapters
```

---

## 协作说明 / Credits

> 由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成：包括本仓库的 19 页零警告论文与 202 个 Lean 4 文件（16,531 行，200 个证明模块，849 条核验证明，2,128 条独立内核重放声明）。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: this repository contains a 19-page zero-warning preprint and 202 standalone Lean 4.24.0 files (16,531 lines, 200 proof modules, 849 verified proofs, 2,128 distinct kernel-replayed declarations).*
