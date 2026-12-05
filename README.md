# Poincare Series of Proper Zariski-Closed Normal Subgroups in General Linear Groups

[![CI](https://github.com/shubhamphal/mathoverflow-393324/actions/workflows/ci.yml/badge.svg)](https://github.com/shubhamphal/mathoverflow-393324/actions/workflows/ci.yml)
[![Palomar Preflight](https://github.com/shubhamphal/mathoverflow-393324/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/shubhamphal/mathoverflow-393324/actions/workflows/palomar-preflight.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

This repository contains a complete, self-contained Lean 4 formalization and companion AMS LaTeX
paper ([`paper/mathoverflow_393324.tex`](paper/mathoverflow_393324.tex),
[`paper/mathoverflow_393324.pdf`](paper/mathoverflow_393324.pdf)) resolving in the negative
[MathOverflow question 393324](https://mathoverflow.net/questions/393324) (*"Zariski density for
certain subsemigroups"*, posed by Zestylemonzi on May 20, 2021 and revised on July 9, 2021).

## Mathematical Summary

For an integer $d \ge 0$, a subset $S \subseteq \mathrm{GL}_d(\mathbb{R})$, and the Frobenius norm
$\|g\|_F = (\sum_{i, j} g_{i, j}^2)^{1/2}$, define the Poincare series
$\mathcal{P}_S(s) = \sum_{g \in S} \|g\|_F^{-s} \in [0, \infty]$, its convergence set
$\mathcal{C}(S) = \{s \in \mathbb{R} : \mathcal{P}_S(s) < \infty\}$, and its abscissa of convergence
$\delta(S) = \inf \mathcal{C}(S)$, and call $S$ Zariski dense in $\mathrm{GL}_d(\mathbb{R})$ if
every polynomial in the $d^2$ matrix entries vanishing on $S$ vanishes on all of
$\mathrm{GL}_d(\mathbb{R})$. We prove:

1. **Counterexamples in every dimension $d \ge 3$ and negative resolution (Theorem 1.1):** For every
   $d \ge 3$, twisting an explicit proximal unimodular Schottky group
   $\langle A_0, B_0 \rangle < \mathrm{SL}_d(\mathbb{R})$ with asymmetric trace-zero integer weights
   $a_+ > a_-$ and signed Householder conjugation by $A_t = e^t A_0$, $B_t = e^t B_0$ at the
   critical negative tilt $t_* = u_* / \delta_* < 0$ (located via two-step Birkhoff Hilbert-metric
   contraction of the two-parameter Ruelle transfer operator $\mathcal{L}_{s, u}$ so that
   $\lambda(\delta_*, u_*) = 1 = \min_{u \in \mathbb{R}} \lambda(\delta_*, u)$) produces a discrete
   two-generator free Zariski-dense subgroup $\Gamma < \mathrm{GL}_d(\mathbb{R})$ with
   $\mathcal{C}(\Gamma) \ne \varnothing$, $0 < \delta(\Gamma) = \delta_* < \infty$, and a normal
   subgroup $N = \Gamma \cap \mathrm{SL}_d(\mathbb{R})$ such that
   $\mathcal{P}_\Gamma(\delta(\Gamma)) = \mathcal{P}_N(\delta(\Gamma)) = \infty$ (via a
   first-principles vanishing-drift local central limit theorem with positive cohomological variance
   $\sigma^2 > 0$ yielding order $k^{-1/2}$ even-length slices on $N$), while $\det(n) = 1$ for all
   $n \in N$ so $N$ is not Zariski dense in $\mathrm{GL}_d(\mathbb{R})$. Specializing to $d = 3$
   answers MathOverflow question 393324 in the negative.
2. **General structure and affirmative case $d \le 1$ (Theorem 1.2):** For $d \ge 1$ and
   Zariski-dense $\Gamma < \mathrm{GL}_d(\mathbb{R})$ with $\mathcal{C}(\Gamma) \ne \varnothing$,
   every Frobenius-norm ball in $\Gamma$ is finite, $\delta(\Gamma) \ge 0$, and $\Gamma$ is
   discrete; for $d \le 1$ the implication holds unconditionally; for every nonempty subsemigroup
   $N \subseteq \mathrm{GL}_d(\mathbb{R})$, $N$ is Zariski dense iff $\langle N \rangle$ is; and for
   every normal subgroup $N \trianglelefteq \Gamma$ of a Zariski-dense $\Gamma$, the vanishing ideal
   of $N$ is $\mathrm{GL}_d(\mathbb{R})$-conjugation invariant.
3. **Dimension-two scalar-twist obstruction (Theorem 1.3):** Every $h \in \mathrm{GL}_2(\mathbb{R})$
   satisfies $\|h^{-1}\|_F = |\det(h)|^{-1} \|h\|_F$, and every injective central scalar character
   twist $\Gamma_t$ of a subgroup $\Gamma_0 < \mathrm{GL}_2(\mathbb{R})$ with $|\det| = 1$ satisfies
   $\mathcal{P}_{\Gamma_0}(s) \le \mathcal{P}_{\Gamma_t}(s)$ for all $s > 0$; the case $d = 2$
   remains open.

## Exported Theorems

All proofs live in [`Mathoverflow393324.lean`](Mathoverflow393324.lean) (`8,579` lines, `9` Mathlib
imports, `6` public definitions starting at [`Mathoverflow393324.lean#L43`](Mathoverflow393324.lean#L43)
with `expScaleGL` at [`Mathoverflow393324.lean#L597`](Mathoverflow393324.lean#L597), `10` exported
theorems, zero `sorry`, zero `decide` or `native_decide`, depending strictly on `propext`,
`Classical.choice`, and `Quot.sound`):

| Theorem | Source line | Role |
| :--- | :--- | :--- |
| `Mathoverflow393324.finite_frobNorm_ball` | [`Mathoverflow393324.lean#L238`](Mathoverflow393324.lean#L238) | Theorem 1.2(a): finiteness of Frobenius-norm balls for $d \ge 1$ |
| `Mathoverflow393324.convergenceAbscissa_nonneg` | [`Mathoverflow393324.lean#L273`](Mathoverflow393324.lean#L273) | Theorem 1.2(a): nonnegativity $\delta(\Gamma) \ge 0$ for $d \ge 1$ |
| `Mathoverflow393324.discreteTopology_of_isZariskiDense` | [`Mathoverflow393324.lean#L281`](Mathoverflow393324.lean#L281) | Theorem 1.2(a): discreteness of $\Gamma$ in $\mathrm{GL}_d(\mathbb{R})$ for $d \ge 1$ |
| `Mathoverflow393324.mathoverflow_393324_of_le_one` | [`Mathoverflow393324.lean#L310`](Mathoverflow393324.lean#L310) | Theorem 1.2(b): affirmative answer for $d \le 1$ |
| `Mathoverflow393324.isZariskiDense_iff_subgroup_closure` | [`Mathoverflow393324.lean#L407`](Mathoverflow393324.lean#L407) | Theorem 1.2(c): subsemigroup vs. generated-subgroup Zariski density |
| `Mathoverflow393324.normal_zariskiClosure_conj_invariant` | [`Mathoverflow393324.lean#L497`](Mathoverflow393324.lean#L497) | Theorem 1.2(d): $\mathrm{GL}_d(\mathbb{R})$-conjugation invariance for $N \trianglelefteq \Gamma$ |
| `Mathoverflow393324.frobNorm_inv_dim_two` | [`Mathoverflow393324.lean#L576`](Mathoverflow393324.lean#L576) | Theorem 1.3(a): $\|h^{-1}\|_F = \lvert\det(h)\rvert^{-1} \|h\|_F$ on $\mathrm{GL}_2(\mathbb{R})$ |
| `Mathoverflow393324.dim_two_scalar_twist_poincareSeries_le` | [`Mathoverflow393324.lean#L618`](Mathoverflow393324.lean#L618) | Theorem 1.3(b): $d = 2$ central scalar-twist Poincare-series bound |
| `Mathoverflow393324.exists_counterexample_of_three_le` | [`Mathoverflow393324.lean#L8516`](Mathoverflow393324.lean#L8516) | Theorem 1.1: explicit counterexamples $N \trianglelefteq \Gamma < \mathrm{GL}_d(\mathbb{R})$ for every $d \ge 3$ |
| `Mathoverflow393324.not_mathoverflow_393324` | [`Mathoverflow393324.lean#L8562`](Mathoverflow393324.lean#L8562) | Theorem 1.1 corollary: negative resolution of MathOverflow question 393324 |

## Building and Independent Verification

The toolchain is pinned to `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml)).

```bash
lake exe cache get
lake build
./scripts/check-lean-sources.py
./scripts/verify-comparator.sh
bundle exec ruby scripts/validate-formalization.rb formalization.yaml
bundle exec ruby test/validate_formalization_test.rb
```

Independent statement-and-axiom verification is configured in [`comparator.json`](comparator.json)
comparing [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) with
[`leanprover/comparator`](https://github.com/leanprover/comparator) and Nanoda kernel checking
enabled. Metadata follows [`formalization.yaml`](formalization.yaml) (`v0.4`) for submission via
the [Palomar Registry](https://submit.palomar-registry.org/).

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache License
2.0 ([`LICENSE`](LICENSE)).
