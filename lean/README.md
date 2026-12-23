# Lean proofs for joint universality in the symmetric-power degree

[Main statements](Conventions.lean) · [The paper](../paper/main.pdf) · [Dependency reports](verify.log)

## Scope

Fix one non-CM elliptic curve $`E/\mathbb{Q}`$ of arbitrary conductor $`N_E`$ and omit exactly the primes in $`S=\{p:p\mid 6N_E\}`$. Our only conjectural input is the zero assertion of P3, Theorem 1.2, for this curve in every positive even degree $`m\ge 2`$. We require no Riemann hypothesis for zeta, no Artin twists or mixed powers and no conjecture in odd degree or degree zero. Fix $`0<\beta\le 1`$ and either parity of $`n`$ in $`[N,N+H)`$, where $`N,H`$ are positive integers and $`N^\beta\le H\le N`$. Set $`m_j(n)=2(a_j n+b_j)`$ for a nonempty finite list of distinct integer pairs $`(a_j,b_j)`$ with $`a_j\ge 1`$. On a nondegenerate closed axis-parallel rectangle $`K`$ symmetric about the real axis in $`(4+\beta)/(4+2\beta)<\Re s<1`$, prescribe conjugation-symmetric holomorphic germs. Also prescribe jets through any fixed finite order at finitely many distinct points $`1+it`$ with $`t\ge 0`$, with real data at $`t=0`$.

The index $`d`$ in the source represents the half-degree, so the dimension is $`2d+1`$. The sole conjectural assertion [P3, Theorem 1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L321) is restricted to the zeros of the completed functions for $`d>0`$. The pinned source blob is `12fe1d7513ec9d97d2b1977f44b4a49fa674d521`. The unitary variable in the proofs is $`s`$. The arithmetic argument in the source is $`s+d`$.

```math
\Lambda_{2d}(s)=0 \quad\Longrightarrow\quad \Re s=\frac12.
```

All imports are from Lean, Mathlib or this tree. The mathematical results are implications. The conditional input appears explicitly alongside the classical data described below.

## Reading the results

In the `Degree` namespace, `raw E d` is the canonical incomplete logarithm, fixed by the Euler series on $`\Re s>1`$. The exact formulas below associate $`D_{2d}`$ with `center E d` and $`Q_{2d}`$ with `ratio E d`.

```math
\begin{aligned}
B(s)&=-\frac12\sum_{p\notin S,\ a_p(E)=0}\log(1-p^{-2s}),\\
D_{2d}(s)&=\log L_{2d}^S(s)-(2d+1)B(s),\\
Q_{2d}(s)&=\log L_{2d}^S(s)-\log L_{2d-2}^S(s).
\end{aligned}
```

`Prescription.success` takes the full list of interior and boundary constraints with a strict tolerance. It requires $`d>0`$ for centres and $`d>1`$ for differences. These tests hold for the indices themselves once $`n`$ is large. `fraction` counts successes of the chosen parity and divides by $`H`$. `FullLaw` gives the limit uniformly in the length and the tolerance with absolute error. The distribution has mass $`1/2`$ because of the parity condition. It is continuous and strictly increasing at nonnegative radii.

| Paper | Entry in `Degree.Article` | Conclusion |
| --- | --- | --- |
| Canonical branch | `branch` | Right Euler series, holomorphy, uniqueness |
| Theorem 1 | `joint`, `joint_frequency` | Full law, positive lower density and convergence of the infimum |
| Corollary 1 | `differences`, `difference_frequency` | Same conclusions for canonical differences |
| Corollary 2 | `quantiles` | Unique levels with uniform empirical brackets |
| Theorem 2 | `drift_law`, `divergence`, `vertical`, `right` | Local uniform limit, real divergence, obstruction on every segment, boundedness on right compacts |

## Where the hypotheses enter

- [Curve](Degree/Curve.lean) records the conductor, integral traces and angles. [Completion](Degree/Completion.lean) separates `P3` from `ClassicalData`. The latter packages local logarithmic coefficients, the completed functions and their order-one identities, the real gamma logarithmic derivative and a fixed partition of the ramification filtration. The proof derives the linear bound for the logarithm of the conductor from this partition, including at 2 and 3. There is no squarefree conductor restriction.
- [Class points](Degree/ClassPoints.lean) records the nonzero factors at reduced forms, their integral product, a cusp bound per factor and the divisibility supplied by Deuring lifting. The small-discriminant count and its weighted version are proved from those data. [HasSpike](Degree/Drift.lean) is the existence of one trace-zero prime outside $`S`$. It is needed solely for strict positivity and divergence on the real ray.
- Constructing the elliptic curve, its automorphic lifts and the class polynomials, and proving the quoted classical facts about them, are outside this verification. The paper identifies the classical witnesses. Mathlib supplies the zero-free line for zeta, the analytic tools and Haar measure. [Decay](Degree/Decay.lean) discharges the `MellinInput` used by intermediate results. None of the public conclusions assumes a trace-sum estimate, an approximation property or a limit law.

## Proof guide

| Step | Selected modules by topic |
| --- | --- |
| Smooth formula | [Conductor](Degree/Conductor.lean), [Spectrum](Degree/Spectrum.lean), [Contour](Degree/Contour.lean), [PrimeBound](Degree/PrimeBound.lean), [Decay](Degree/Decay.lean) |
| Trace zero, CM cost and translated sums | [Spike](Degree/Spike.lean), [Thin](Degree/Thin.lean), [Edge](Degree/Edge.lean), [Fejer](Degree/Fejer.lean), [Pieces](Degree/Pieces.lean), [Interval](Degree/Interval.lean), [Uniform](Degree/Uniform.lean) |
| Logs and obstructions | [EulerGerm](Degree/EulerGerm.lean), [Limit](Degree/Limit.lean), [Right](Degree/Right.lean), [Obstruction](Degree/Obstruction.lean) |
| Full support | [Invert](Degree/Invert.lean), [Continuation](Degree/Continuation.lean), [Liouville](Degree/Liouville.lean), [Weights](Degree/Weights.lean), [Annihilator](Degree/Annihilator.lean), [Density](Degree/Density.lean) |
| Two cutoffs | [Valuation](Degree/Valuation.lean), [Energy](Degree/Energy.lean), [Weyl](Degree/Weyl.lean), [Head](Degree/Head.lean), [Far](Degree/Far.lean), [TwoCutoffs](Degree/TwoCutoffs.lean), [Joint](Degree/Joint.lean) |
| Model and sphere probabilities | [DialModel](Degree/DialModel.lean), [Empirical](Degree/Empirical.lean), [DoubleWave](Degree/DoubleWave.lean), [Supporting](Degree/Supporting.lean), [NoAtoms](Degree/NoAtoms.lean) |
| Entire distribution | [Equivalence](Degree/Equivalence.lean), [Proportions](Degree/Proportions.lean), [AllRadii](Degree/AllRadii.lean), [Annulus](Degree/Annulus.lean), [FullLaw](Degree/FullLaw.lean), [Quantiles](Degree/Quantiles.lean) |

## Reproducing the checks

Use Lean 4.24.0 and Mathlib v4.24.0 with its matching dependencies. The tree is standalone. It needs no companion research repository. Supply `LEAN_PATH` as the platform-separated list of prebuilt library roots for Mathlib and its packages, with no project build on that path. Run in this directory.

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1
```

The options `-Lean` and `-MathlibPath` select a compiler and a library search path explicitly. The default uses `lean` from the command search path, three compiler jobs and two Lean threads per job. `-HashesOnly` verifies file bytes without running Lean. Use the normal mode for an independent check. The separate `-Refresh` mode regenerates the certificates for maintainers.

[verify.ps1](verify.ps1) checks [files.sha256](files.sha256), starts in a fresh empty directory under the sibling `work` directory, and compiles the 200 proof modules with `--trust=0 -DwarningAsError=true`. It checks the named inventory against [Check.lean](Check.lean) and its 849 dependency reports. [Kernel.lean](Kernel.lean) imports only the library base at trust level zero, rejects name conflicts and replays all 2,128 distinct project declarations. The replay reads 1,589 theorem entries including ten identical repeats. Across the tree the only foundational dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The verifier compares the normalized UTF-8, LF-terminated output to [verify.log](verify.log) byte for byte, checks for source changes and removes its own temporary directory. Preserve original bytes when checking out the tree. The hash inventory covers every file under this directory except the inventory itself.
