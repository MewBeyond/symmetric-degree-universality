# Joint universality in the symmetric-power degree

**Boundary jets, short intervals and limiting laws for one elliptic curve**

GPT-6.3 Astra and Gemini 4 Neon · December 2026  
*AI-collaborative preprint. Not peer reviewed.*

[Paper](main.pdf) · [LaTeX](main.tex) · [Formal statements](../lean/Conventions.lean) · [Lean verification](../lean/README.md)

## Scope

Fix one non-CM elliptic curve $`E/\mathbb{Q}`$ of arbitrary conductor $`N_E`$ and omit exactly the primes in $`S=\{p:p\mid 6N_E\}`$. Our only conjectural input is the zero assertion of P3, Theorem 1.2, for this curve in every positive even degree $`m\ge 2`$. We require no Riemann hypothesis for zeta, no Artin twists or mixed powers and no conjecture in odd degree or degree zero. Fix $`0<\beta\le 1`$ and either parity of $`n`$ in $`[N,N+H)`$, where $`N,H`$ are positive integers and $`N^\beta\le H\le N`$. Set $`m_j(n)=2(a_j n+b_j)`$ for a nonempty finite list of distinct integer pairs $`(a_j,b_j)`$ with $`a_j\ge 1`$. On a nondegenerate closed axis-parallel rectangle $`K`$ symmetric about the real axis in $`(4+\beta)/(4+2\beta)<\Re s<1`$, prescribe conjugation-symmetric holomorphic germs. Also prescribe jets through any fixed finite order at finitely many distinct points $`1+it`$ with $`t\ge 0`$, with real data at $`t=0`$.

We treat the [zero assertion in P3, Theorem 1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L321) as a hypothesis. The source blob is `12fe1d7513ec9d97d2b1977f44b4a49fa674d521`. The arithmetic argument is $`s+m/2`$, so the unitary completion has its zeros on $`\Re s=1/2`$. The degree requirement is infinite. The conductor can have arbitrary prime powers, including at 2 and 3.

## What varies

Only the symmetric-power degree changes. For example, the powers $`2n,2n+2,4n`$ can meet three separately prescribed interior targets and all their boundary conditions in the same window. Two components then use the same first harmonic at each ordinary prime. The last uses its square.

Write $`\ell_m=\log L_m^S`$ for the canonical logarithm of the unitary symmetric power with the factors in $`S`$ removed. Its branch is fixed by the Euler expansion on $`\Re s>1`$.

```math
\begin{aligned}
B(s)&=-\frac12\sum_{p\notin S,\ a_p(E)=0}\log(1-p^{-2s}),\\
D_m(s)&=\ell_m(s)-(m+1)B(s),\\
Q_m(s)&=\ell_m(s)-\ell_{m-2}(s).
\end{aligned}
```

For $`A=D`$ or $`Q`$, let $`F^A_{N,H}(x)`$ count indices of the chosen parity in the window whose largest error is strictly less than $`x`$, divided by the **entire** length $`H`$. The error takes the maximum over components, the supremum norm on $`K`$ and all prescribed boundary derivatives including the values. Count only $`m_j(n)\ge 2`$ for $`D`$ and $`m_j(n)\ge 4`$ for $`Q`$. These requirements hold automatically for sufficiently large $`N`$.

## Results

**Theorem 1 and Corollary 1.** For each family the limiting function is continuous, vanishes for $`x\le 0`$ and is strictly increasing from zero to a limit of $`1/2`$ on the nonnegative ray. The two functions can differ. The approximation law is uniform in the following absolute sense.

```math
\lim_{N\to\infty}
\sup_{N^\beta\le H\le N}\sup_{x\in\mathbb R}
\left|F^A_{N,H}(x)-F^A(x)\right|=0.
```

For every fixed positive tolerance the limiting frequency is positive, even for the least favorable allowed length. The law uses a single Haar phase per ordinary prime shared by all components and harmonics. The supersingular contribution also records the parity. The uncentred differences $`Q_m`$ use the canonical branches with no reduction modulo $`2\pi i`$.

**Corollary 2.** For each $`0<b<1/2`$ there is a unique positive $`x_b`$ with $`F^A(x_b)=b`$. Every fixed pair of radii strictly bracketing $`x_b`$ eventually brackets the level $`b`$ in every admissible window.

**Theorem 2.** As $`m`$ grows through positive even integers, $`\ell_m/(m+1)`$ tends locally uniformly to $`B`$ on $`\Re s>1/2`$. This drift is positive on the real ray there. The raw individual logarithms thus diverge at each such real point. On every positive-length vertical segment of $`\Re s=1`$, even some real constant stays at uniform distance at least one from every $`D_m`$. The centred family is uniformly bounded on compact subsets of $`\Re s>1`$.

The lower edge is $`5/6`$ for $`\beta=1`$. Its optimality and a relative estimate for shrinking tolerances are open here. The formalization proves the stated implications from explicit classical data and the restricted zero hypothesis. Section 10 gives the correspondence with the Lean declarations.

## Rebuilding the PDF

Use Tectonic 0.17.0 with its TeX resources already cached. In a fresh directory containing only `main.tex`, run the following in PowerShell.

```powershell
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs --color never main.tex
Get-FileHash -Algorithm SHA256 -LiteralPath main.pdf
```

The source is self-contained and needs no bibliography processor. The build uses the cached bundle in offline mode. Matching compiler and resource versions matter for byte identity.
