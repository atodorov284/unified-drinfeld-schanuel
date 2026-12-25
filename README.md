# A Unified Schanuel Inequality for Drinfeld Modules

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25572795-blue.svg)](https://doi.org/10.5281/zenodo.25572795)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000297.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000297&version=1)

This repository contains a Lean 4 / Mathlib formalization of the paper
*A Unified Schanuel Inequality for Drinfeld Modules*. Every theorem and corollary of the paper
is formalized: the main theorem, which bounds the transcendence degree of values of
exponentials of Drinfeld modules for numbers and for formal families at once, the transfer
theorem from generating functions to values on which its proof rests, and all consequences,
including Denis's analogue of Schanuel's conjecture for the Carlitz exponential with
derivatives of every order.

The proofs contain no `sorry`, and each theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Theorem 1(a), the equality in Theorem 11.1, Corollaries 4 and 9
and the bounds with several period fields use two published theorems on Galois representations, Pink's open image theorem
and the Tate conjecture for Drinfeld modules. As in the paper, they are not proved here. They
enter the Lean statements as explicit hypotheses (see [Hypotheses](#hypotheses)). All other
results, including Theorem 1(b), Theorem 8 and Denis's conjecture with derivatives, are
unconditional.

The paper is available as a preprint:
A. Todorov, *A Unified Schanuel Inequality for Drinfeld Modules*,
Hexagon preprint [hexagon:2612.05993](https://hexagonmath.org/2612.05993) (2026).
A PDF copy of the current version is included in this repository as
[`manuscript/unified-schanuel-inequality-drinfeld-modules.pdf`](manuscript/unified-schanuel-inequality-drinfeld-modules.pdf).
Theorem numbers below refer to it.

> **Status.** The formalization is registered in Palomar as
> [entry PALOMAR-2026-12-24-000297, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000297&version=1).

## Background

Schanuel's conjecture (Lang, 1966) predicts that for $`\mathbb{Q}`$-linearly independent complex
numbers $`z_1, \ldots, z_n`$,

$$
\mathrm{trdeg}_{\mathbb{Q}} \mathbb{Q}\bigl(z_1, \ldots, z_n, e^{z_1}, \ldots, e^{z_n}\bigr) \geq n.
$$

Ax (1971) proved the analogue for power series. If $`f_1, \ldots, f_n \in t\mathbb{C}[[t]]`$ are
$`\mathbb{Q}`$-linearly independent, then the transcendence degree of
$`\mathbb{C}(f_1, \ldots, f_n, e^{f_1}, \ldots, e^{f_n})`$ over $`\mathbb{C}`$ is at least $`n + 1`$.
The two bounds differ by the dimension of the family of points, which is zero for numbers and
one for power series in one variable.

In positive characteristic, the exponential function is replaced by the exponentials of
Drinfeld modules. For a prime power $`q`$, let $`\mathbb{F}_q`$ be the field with $`q`$ elements,
let $`k = \mathbb{F}_q(\theta)`$, and let $`\mathbb{C}_\infty`$ be the completion of an algebraic
closure of $`\mathbb{F}_q((1/\theta))`$. The **Carlitz exponential** is

$$
e_C(z) = \sum_{h \geq 0} \frac{z^{q^h}}{D_h}, \qquad D_0 = 1, \qquad
D_h = (\theta^{q^h} - \theta) D_{h-1}^q \quad (h \geq 1).
$$

Denis (1995) proposed an analogue of Schanuel's conjecture for the Carlitz exponential, the
**Denis-Schanuel conjecture**. In the form stated by Pellarin (2017, Conjecture 2.1), it
predicts that if $`u_1, \ldots, u_n \in \mathbb{C}_\infty`$ are linearly independent over $`k`$, then

$$
\mathrm{trdeg}_k\thinspace k\bigl(u_1, \ldots, u_n, e_C(u_1), \ldots, e_C(u_n)\bigr) \geq n .
$$

Denis also proposed a strengthening in which the derivatives of $`e_C`$ with respect to $`\theta`$
are adjoined. For an integer $`a \geq 0`$, let $`e_C^{[a]}`$ be the series obtained from $`e_C`$ by
replacing each coefficient $`1/D_h`$ by its hyperderivative of order $`a`$ with respect to
$`\theta`$, that is, by the coefficient of $`w^a`$ in the expansion of $`1/D_h(\theta + w)`$ in
powers of $`w`$. The strengthened conjecture (Pellarin, 2017, Conjecture 2.2) predicts that the
$`u_i`$ and the $`e_C^{[a]}(u_i)`$ with $`0 \leq a < p`$ generate a field of transcendence degree at
least $`p\thinspace n`$ over $`k`$, where $`p`$ is the characteristic. For orders below $`p`$, the
ordinary derivatives with respect to $`\theta`$ differ from the hyperderivatives by invertible
factorials.

For algebraic arguments, the strengthened conjecture holds for every number of derivatives,
even with the Carlitz period adjoined (Todorov, 2026a). For formal families, the analogue of
Ax's theorem for the Carlitz exponentials of several ranks and their hyperderivatives was
proved in Todorov (2026b). For the case without derivatives over $`\mathbb{C}_\infty`$, Baker
(2026a, Theorem 1) proposed a proof that transfers relations among special values to relations
among functions along the backward Frobenius orbit $`\theta, \theta^{1/q}, \theta^{1/q^2}, \ldots`$,
and Baker (2026b) extended this to Drinfeld modules of every rank. The paper formalized here
adapts this method and extends it to formal families, to derivatives of every order and to
every field in the class `CinfField` below.

## Main results

A Drinfeld module $`\phi`$ of rank $`r`$ over $`\mathbb{F}_{Q_0}[T]`$, where $`Q_0`$ is a power of $`q`$,
is given by $`\phi_T(Z) = \theta Z + \kappa_1 Z^{Q_0} + \cdots + \kappa_r Z^{Q_0^r}`$ with
coefficients $`\kappa_j`$ algebraic over $`k`$ and $`\kappa_r \neq 0`$. Its exponential $`e_\phi`$ is the
power series with linear term $`Z`$ that satisfies $`e_\phi(\theta Z) = \phi_T(e_\phi(Z))`$. For
$`l \geq 1`$, the **observation of length $`l`$** at an argument $`u`$ is the tuple formed by $`u`$,
$`e_\phi(u)`$, and the values at $`u`$ of the entire additive series
$`\sum_n c_n^{Q_0^j} Z^{Q_0^{n+j}} / (\theta^{Q_0^{n+j}} - \theta)^{a+1}`$ for $`1 \leq j \leq r`$ and
$`0 \leq a < l`$, where $`c_n`$ are the coefficients of $`e_\phi`$. For $`a = 0`$ these are the
quasi-periodic functions of $`\phi`$. The values are those at $`t = \theta`$ of the
$`t`$-hyperderivatives of order $`a`$ of the Frobenius twists of the Anderson generating function
(see Theorem 8). When the coefficients of $`\phi`$ are separable over $`k`$, the observation
generates over $`\bar k`$ the same field as $`u`$ together with the hyperderivatives with respect to
$`\theta`$, of order less than $`l`$, of the coefficients of $`e_\phi`$ and of the quasi-periodic
functions at $`u`$. For the Carlitz module $`C^{(r)}`$ of $`\mathbb{F}_{q^r}`$, with
$`C^{(r)}_T(Z) = \theta Z + Z^{q^r}`$ and exponential $`e_r`$, it generates over $`\bar k`$ the same
field as $`u`$ and $`e_r^{[a]}(u)`$ for $`0 \leq a < l`$.

The arguments $`\xi_1, \ldots, \xi_n`$ vary in a formal family of dimension $`h`$, in one of two
settings. In setting (N) they are elements of $`\mathbb{C}_\infty`$ plus formal variables, and the
base field is $`k`$. Taking $`h = 0`$, they are arbitrary elements of $`\mathbb{C}_\infty`$. In setting
(F) they are formal power series over an arbitrary algebraically closed field $`C`$ containing
$`k`$, and the base field is $`C`$.

**Theorem 1 (Main Theorem).** Let $`\phi_1, \ldots, \phi_n`$ be Drinfeld modules, let
$`l_1, \ldots, l_n \geq 1`$, and let $`\xi_1, \ldots, \xi_n`$ be arguments in setting (N) or (F),
varying in a formal family of dimension $`h`$ with base field $`B`$. Then the observations of
length $`l_i`$ at $`\xi_i`$ generate a field of transcendence degree at least $`h + \Delta`$ over $`B`$
in the following two cases.

- **(a)** If every $`\phi_i`$ is a Drinfeld module over $`\mathbb{F}_q[T]`$, then
  $`\Delta = g + \sum_\lambda n_\lambda \sum_{j \geq 1} d_{\lambda j}`$. Here $`\lambda`$ runs over
  the isogeny classes of the normalized modules, $`n_\lambda`$ is their rank, $`d_{\lambda j}`$
  counts the arguments of order at least $`j`$ that are independent over the endomorphism field
  modulo periods, and $`g`$ is the transcendence degree contributed by the periods that occur.
- **(b)** If every $`\phi_i`$ is a Carlitz module $`C^{(r_i)}`$, then, with
  $`k_r = \mathbb{F}_{q^r}(\theta)`$,

$$
\Delta = \sum_{r \geq 1} \sum_{j \geq 1} \dim_{k_r} \mathrm{Span}_{k_r}\{\xi_i : r_i = r,\ l_i \geq j\}.
$$

**Theorem 8 (from functions to numbers).** The Anderson generating function of $`\phi`$ at $`u`$ is
the power series $`f_{\phi,u}(t) = \sum_{b \geq 0} e_\phi(u/\theta^{b+1})\thinspace t^b`$ in a new
variable $`t`$. Its Frobenius twists $`\sigma^j f_{\phi,u}`$ for $`1 \leq j \leq r`$, where $`\sigma`$
raises the coefficients to the power $`Q_0`$, and their hyperderivatives with respect to $`t`$ form
the functional columns, whose values at $`t = \theta`$ are the entries of the observations other
than $`u`$ and $`e_\phi(u)`$, the quasi-periodic values for order zero. The transcendence degree of the observations over $`B`$ is at least $`h`$ plus the
transcendence degree of the functional columns over the field of rational functions in $`t`$.
A second assertion gives the same conclusion from a lower bound
for the functional columns that holds at all points outside the zero sets of a collection of
entire functions.

**Theorem 11.1 (the transcendence degree of the generating functions).** In case (a) of
Theorem 1, the functional columns have transcendence degree exactly $`\Delta`$ over the field of
rational functions in $`t`$. In particular $`\Delta`$ does not depend on the choices of
normalizations and isogeny classes.

The consequences of Theorem 1 include the following.

- **Corollary 2 (Denis's conjecture with derivatives).** If $`u_1, \ldots, u_n \in \mathbb{C}_\infty`$
  are linearly independent over $`k`$ and $`l_1, \ldots, l_n \geq 1`$, then
  $`\mathrm{trdeg}_k\thinspace k\bigl(u_i, e_C^{[a]}(u_i) : 1 \leq i \leq n,\ 0 \leq a < l_i\bigr) \geq l_1 + \cdots + l_n`$.
  The cases $`l_i = 1`$ and $`l_i = p`$ are Pellarin's Conjectures 2.1 and 2.2.
- **Corollary 3.** An Ax-Schanuel theorem for the Carlitz exponentials $`e_{r_i}^{[a]}`$ of several
  ranks, for numbers and formal families at once.
- **Corollary 4.** Schanuel inequalities for a single Drinfeld module of any rank over
  $`\mathbb{F}_q[T]`$, for its observations, its exponential, and its hyperderivatives when the
  coefficients are separable.
- **Corollary 5.** If $`\alpha_1, \ldots, \alpha_n \in \bar k`$ are linearly independent over $`k`$,
  then the hyperderivatives of the Carlitz period $`\widetilde\pi`$ and the values
  $`e_C^{[a]}(\alpha_i)`$ are algebraically independent over $`k`$. In particular, $`e_C(1)`$ and
  $`\widetilde\pi`$ are algebraically independent for every $`q`$.
- **Corollary 6.** If $`z_0 = 1`$ and $`z_{i+1} = e_C(z_i)`$, then $`z_1, \ldots, z_n`$ are
  algebraically independent over $`k`$ for every $`n`$.
- **Corollary 7.** A dimension bound for analytic subvarieties of graphs of the functions
  $`e_{r_i}^{[a]}`$.
- **Corollary 9.** A Schanuel inequality for trees of values of the exponential and the
  quasi-periodic functions of a Drinfeld module, with derivatives whose order may change from
  vertex to vertex.
- **Several period fields** (Section 13). The bounds of Theorem 1(a) with the joint field of
  periods of several modules adjoined.

## Lean statements

All statements quantify over arbitrary finite fields $`\mathbb{F}_q`$. In setting (N) they hold
for every complete, algebraically closed, ultrametric field $`K`$ over $`k`$ with $`|\theta| = q`$
and $`|c| = 1`$ for nonzero constants $`c`$ (the class `CinfField`), such as $`\mathbb{C}_\infty`$.
Each statement asserts that a certain number of the generators are algebraically independent,
which is equivalent to the bound on the transcendence degree. Corollary 2 and Pellarin's
conjectures are also stated with transcendence degrees.

| Result | Lean declarations | File |
|---|---|---|
| Theorem 1(a) | `mainA_drinfeld_arith`, `mainA_drinfeld_rel` | [`Results/DrinfeldModules.lean`](UnifiedDrinfeldSchanuel/Results/DrinfeldModules.lean) |
| Theorem 1(b) | `mainB_carlitz_arith`, `mainB_carlitz_rel` | [`Results/Families.lean`](UnifiedDrinfeldSchanuel/Results/Families.lean) |
| Corollary 2 | `denis_schanuel` | [`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) |
| Pellarin's Conjectures 2.1 and 2.2 | `denis_schanuel_conjecture`, `denis_schanuel_derivatives` | [`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) |
| Corollary 3 | `carlitz_schanuel_arith`, `carlitz_schanuel_rel` | [`Results/Families.lean`](UnifiedDrinfeldSchanuel/Results/Families.lean) |
| Corollary 4 | `single_rank_*`, `single_exp_*`, `single_sep_*` (`_arith`, `_rel`) | [`Results/SingleAndTrees.lean`](UnifiedDrinfeldSchanuel/Results/SingleAndTrees.lean) |
| Corollary 5 | `carlitz_periods`, `carlitz_period_hyperderivs`, `carlitz_period_ec_one` | [`Results/DrinfeldModules.lean`](UnifiedDrinfeldSchanuel/Results/DrinfeldModules.lean) |
| Corollary 6 | `iterated_exponentials` | [`Results/Families.lean`](UnifiedDrinfeldSchanuel/Results/Families.lean) |
| Corollary 7 | `analytic_graph_dim` | [`Results/DrinfeldModules.lean`](UnifiedDrinfeldSchanuel/Results/DrinfeldModules.lean) |
| Theorem 8, first assertion | `transfer_arithmetic`, `transfer_relative` | [`Results/Families.lean`](UnifiedDrinfeldSchanuel/Results/Families.lean) |
| Theorem 8, second assertion | `transfer2_arithmetic`, `transfer2_relative` | [`Results/Families.lean`](UnifiedDrinfeldSchanuel/Results/Families.lean) |
| Theorem 11.1 | `joint_exact_arith`, `joint_exact_rel`, `joint_upper_arith`, `joint_upper_rel`, `delta_indep_arith`, `delta_indep_rel` | [`Results/Joint.lean`](UnifiedDrinfeldSchanuel/Results/Joint.lean) |
| Corollary 9 | `tree_values` | [`Results/SingleAndTrees.lean`](UnifiedDrinfeldSchanuel/Results/SingleAndTrees.lean) |
| Several period fields | `periodField_obs_arith`, `periodField_exp_arith` | [`Results/DrinfeldModules.lean`](UnifiedDrinfeldSchanuel/Results/DrinfeldModules.lean) |

All names are in the namespace `UnifiedDrinfeldSchanuel`. The suffixes `_arith` and `_rel` mark
settings (N) and (F).

Supporting statements show that the theorems are not vacuous and that the values in them are
genuine sums. Fields satisfying `CinfField` exist, Drinfeld modules of every rank exist,
normalizations and isogeny class data exist for every family, the period contribution $`g`$ is
finite, every power series that defines an observation converges, and the hypotheses of both
assertions of Theorem 8 can all be satisfied at once. They are in
[`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean),
[`Results/FamiliesSupport.lean`](UnifiedDrinfeldSchanuel/Results/FamiliesSupport.lean) and
[`Results/DrinfeldModules.lean`](UnifiedDrinfeldSchanuel/Results/DrinfeldModules.lean).

[`Challenge.lean`](Challenge.lean) restates, importing only Mathlib, the principal results and
every definition they use: Theorem 1(a) and (b), both assertions of Theorem 8, Theorem 11.1,
Corollary 2 with Pellarin's conjectures, Corollary 6 and the supporting statements. The remaining corollaries are
formalized in the same development and checked by the same axiom audit.

### Hypotheses

Theorem 1(a), the equality in Theorem 11.1, the results on several period fields, Corollary 4 and
Corollary 9 take two propositions as hypotheses, `H_Pink` and `H_Tate`, defined in
[`Defs.lean`](UnifiedDrinfeldSchanuel/Defs.lean).

- `H_Pink` is Pink's open image theorem (Pink, 1997, Theorem 0.2) for Drinfeld modules over
  $`\mathbb{F}_q[T]`$ defined over finitely generated extensions of $`k`$.
- `H_Tate` is the Tate conjecture for Drinfeld modules, proved by Taguchi and by Tamagawa, in
  the form of Pink and Rütsche (2009, Theorem 1.1).

The paper uses both as published theorems in Section 10. Their proofs are not formalized. The
Kummer theory at the prime $`T`$ that the paper also uses is proved in the development. Nothing
else is assumed: the results on the Carlitz exponentials (Theorem 1(b), Corollaries 2, 3, 5, 6
and 7) and Theorem 8 are unconditional.

The modules in Theorem 1(a) and Corollaries 4 and 9 are Drinfeld modules over $`\mathbb{F}_q[T]`$,
as in the paper. Modules over $`\mathbb{F}_{q^r}[T]`$ appear in Theorem 1(b).

## Outline of the proof

1. **From functions to numbers** (Theorem 8). The Anderson generating functions satisfy a
   Frobenius difference equation, so their values at $`\theta`$ determine their values at the
   points $`\theta^{1/q^N}`$ of the backward Frobenius orbit. Over a discretely valued field, a
   polynomial of small degree cannot vanish at these points without vanishing identically.
   Approximate algebraic relations, organized by an ultrafilter on the degrees, lift relations
   among values to relations among functions. A specialization argument reduces an arbitrary
   formal family to an isolated point over a discretely valued field without losing its
   dimension.
2. **Functional independence for Drinfeld modules** (Theorem 1(a)). The transcendence degree
   of the generating functions is computed from the Galois action on division towers, using
   Pink's open image theorem, the Tate conjecture and a Kummer argument at the prime $`T`$, after
   normalizing modules with inseparable endomorphism fields.
3. **Functional independence for Carlitz modules** (Theorem 1(b)). For the Carlitz exponentials
   of several ranks, a difference equation argument separates the ranks and handles Taylor
   coefficients of every order, without the Galois theoretic input.

## Repository layout

| Path | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json) | Self-contained statements of the principal results and the configuration for Comparator |
| [`UnifiedDrinfeldSchanuel/Defs.lean`](UnifiedDrinfeldSchanuel/Defs.lean) | All definitions used in the statements |
| [`UnifiedDrinfeldSchanuel/Main.lean`](UnifiedDrinfeldSchanuel/Main.lean), [`Results/`](UnifiedDrinfeldSchanuel/Results) | The statements of all results, derived from the development |
| [`Bridge/`](UnifiedDrinfeldSchanuel/Bridge) | Identification of the definitions in `Defs.lean` with those of the development |
| [`Foundations/`](UnifiedDrinfeldSchanuel/Foundations), [`Exponential/`](UnifiedDrinfeldSchanuel/Exponential) | Valued fields, Gauss norms, the construction of $`\mathbb{C}_\infty`$, Drinfeld modules and their exponentials |
| [`Varieties/`](UnifiedDrinfeldSchanuel/Varieties), [`Approx/`](UnifiedDrinfeldSchanuel/Approx), [`Tate/`](UnifiedDrinfeldSchanuel/Tate) | Degrees of algebraic sets, approximate algebraic relations, Tate algebras |
| [`Lifting/`](UnifiedDrinfeldSchanuel/Lifting), [`Specialization/`](UnifiedDrinfeldSchanuel/Specialization), [`Transfer/`](UnifiedDrinfeldSchanuel/Transfer) | Frobenius lifting, specialization and Theorem 8 |
| [`Drinfeld/`](UnifiedDrinfeldSchanuel/Drinfeld) | Morphisms, normalization, Galois action on division towers, Kummer theory and Theorem 1(a) |
| [`Denis/`](UnifiedDrinfeldSchanuel/Denis), [`MixedRank/`](UnifiedDrinfeldSchanuel/MixedRank), [`Carlitz/`](UnifiedDrinfeldSchanuel/Carlitz) | Functional independence for the Carlitz exponentials, Theorem 1(b) and Corollary 2 |
| [`Consequences/`](UnifiedDrinfeldSchanuel/Consequences) | Corollaries 4, 5, 7 and 9 and the several period fields |
| [`Vendor/`](UnifiedDrinfeldSchanuel/Vendor) | Two lemmas on Newton polygons copied from a later version of Tau Ceti (Apache-2.0) |
| [`manuscript/`](manuscript) | The accompanying preprint |
| [`scripts/`](scripts) | Axiom printout and a local Challenge/Solution check |

## Verification

The toolchain (Lean v4.36.0) and dependencies (Mathlib and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti)) are pinned in
[`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).
Run from the repository root:

```bash
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

The last command prints, for each theorem,

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

To check that the development proves exactly the statements in `Challenge.lean`:

```bash
lake build Challenge Solution
scripts/check-challenge.sh
```

This script is a quick local stand-in for Comparator. The authoritative sandboxed
Comparator run is in the [Palomar workflow](.github/workflows/palomar.yml).

## References

- Ax, J. (1971). On Schanuel's conjectures. *Annals of Mathematics, 93*(2), 252-268. [doi:10.2307/1970774](https://doi.org/10.2307/1970774)
- Baker, D. C. (2026a). *Frobenius genericity and transcendence without heights in positive characteristic* [Preprint]. Zenodo. [doi:10.5281/zenodo.25430016](https://doi.org/10.5281/zenodo.25430016)
- Baker, D. C. (2026b). *A sharp Schanuel inequality for Drinfeld modules of every rank* [Preprint]. Zenodo. [doi:10.5281/zenodo.25510430](https://doi.org/10.5281/zenodo.25510430)
- Denis, L. (1995). Indépendance algébrique et exponentielle de Carlitz. *Acta Arithmetica, 69*(1), 75-89. [doi:10.4064/aa-69-1-75-89](https://doi.org/10.4064/aa-69-1-75-89)
- Lang, S. (1966). *Introduction to Transcendental Numbers*. Addison-Wesley.
- Pellarin, F. (2017). On a variant of Schanuel conjecture for the Carlitz exponential. *Journal de Théorie des Nombres de Bordeaux, 29*(3), 845-873. [doi:10.5802/jtnb.1004](https://doi.org/10.5802/jtnb.1004)
- Pink, R. (1997). The Mumford-Tate conjecture for Drinfeld-modules. *Publications of the Research Institute for Mathematical Sciences, 33*, 393-425.
- Pink, R., & Rütsche, E. (2009). Image of the group ring of the Galois representation associated to Drinfeld modules. *Journal of Number Theory, 129*, 866-881.
- Todorov, A. (2026a). *Algebraic independence of Carlitz factorial series and the Carlitz period* [Preprint]. [Hexagon 2612.00927](https://hexagonmath.org/2612.00927v4)
- Todorov, A. (2026b). *Ax-Schanuel for Carlitz exponentials of several ranks* [Preprint]. [Hexagon 2612.05930](https://hexagonmath.org/2612.05930v1)

## Citation and license

Citation metadata are in [`CITATION.cff`](CITATION.cff).

```bibtex
@software{todorov2026unifieddrinfeldschanuel,
  author = {Todorov, Aleksandar},
  title  = {A Unified Schanuel Inequality for {Drinfeld} Modules},
  year   = {2026},
  doi    = {10.5281/zenodo.25572795},
  url    = {https://github.com/atodorov284/unified-drinfeld-schanuel}
}
```

The project is licensed under [Apache-2.0](LICENSE).
AI agents wrote the Lean code under human direction. The author reviewed the
development and takes responsibility for it. The review history and provenance are
recorded in [`formalization.yaml`](formalization.yaml).
