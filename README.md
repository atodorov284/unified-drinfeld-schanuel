# A Unified Schanuel Inequality for Drinfeld Modules

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25572795-blue.svg)](https://doi.org/10.5281/zenodo.25572795)

This repository contains a Lean 4 / Mathlib formalization of Denis's analogue of Schanuel's
conjecture for the Carlitz exponential, together with its strengthening by derivatives of
every order. The proof goes through a transfer theorem for Drinfeld modules, which passes
algebraic independence of generating functions to algebraic independence of their values.
The transfer theorem for numbers is formalized here as part of the proof.

The proofs are unconditional and contain no `sorry`. Each main theorem depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The paper describing these results is available as a preprint:
A. Todorov, *A Unified Schanuel Inequality for Drinfeld Modules*,
Hexagon preprint [hexagon:2612.05993](https://hexagonmath.org/2612.05993) (2026).
A PDF copy of the current version is included in this repository as
[`manuscript/unified-schanuel-inequality-drinfeld-modules.pdf`](manuscript/unified-schanuel-inequality-drinfeld-modules.pdf).

## Background

Schanuel's conjecture (Lang, 1966) predicts that for $\mathbb{Q}$-linearly independent complex
numbers $z_1, \ldots, z_n$,

$$
\mathrm{trdeg}_{\mathbb{Q}} \mathbb{Q}\bigl(z_1, \ldots, z_n, e^{z_1}, \ldots, e^{z_n}\bigr) \geq n.
$$

Ax (1971) proved the analogue for power series. If $f_1, \ldots, f_n \in t\mathbb{C}[[t]]$ are
$\mathbb{Q}$-linearly independent, then the transcendence degree of
$\mathbb{C}(f_1, \ldots, f_n, e^{f_1}, \ldots, e^{f_n})$ over $\mathbb{C}$ is at least $n + 1$.

In positive characteristic, the exponential function is replaced by the exponentials of
Drinfeld modules. For a prime power $q$, let $\mathbb{F}_q$ be the field with $q$ elements,
let $k = \mathbb{F}_q(\theta)$, and let $\mathbb{C}_\infty$ be the completion of an algebraic
closure of $\mathbb{F}_q((1/\theta))$. The **Carlitz exponential** is

$$
e_C(z) = \sum_{h \geq 0} \frac{z^{q^h}}{D_h}, \qquad D_0 = 1, \qquad
D_h = (\theta^{q^h} - \theta) D_{h-1}^q \quad (h \geq 1).
$$

Denis (1995) proposed an analogue of Schanuel's conjecture for the Carlitz exponential, the
**Denis-Schanuel conjecture**. In the form stated by Pellarin (2017, Conjecture 2.1), it
predicts that if $u_1, \ldots, u_n \in \mathbb{C}_\infty$ are linearly independent over $k$, then

$$
\mathrm{trdeg}_k\thinspace k\bigl(u_1, \ldots, u_n, e_C(u_1), \ldots, e_C(u_n)\bigr) \geq n .
$$

Denis also proposed a strengthening in which the derivatives of $e_C$ with respect to $\theta$
are adjoined. For an integer $a \geq 0$, let $e_C^{[a]}$ be the series obtained from $e_C$ by
replacing each coefficient $1/D_h$ by its hyperderivative of order $a$ with respect to
$\theta$, that is, by the coefficient of $w^a$ in the expansion of $1/D_h(\theta + w)$ in
powers of $w$. The strengthened conjecture (Pellarin, 2017, Conjecture 2.2) predicts that for
$u_1, \ldots, u_n$ as above,

$$
\mathrm{trdeg}_k\thinspace k\bigl(u_i,\ e_C^{[a]}(u_i) : 1 \leq i \leq n,\ 0 \leq a \leq N\bigr) \geq (N + 1)\thinspace n
$$

for $N = p - 1$. For orders below $p$, the ordinary derivatives with respect to $\theta$ differ
from the hyperderivatives by invertible factorials. For algebraic arguments, the strengthened
conjecture holds for every $N$, even with the Carlitz period adjoined (Todorov, 2026a). For
formal families, the analogue of Ax's theorem for the Carlitz exponentials of several ranks and
their hyperderivatives was proved in Todorov (2026b). For the case without derivatives over
$\mathbb{C}_\infty$, Baker (2026, Theorem 1) proposed a proof that transfers relations among
special values to relations among functions along the backward Frobenius orbit
$\theta, \theta^{1/q}, \theta^{1/q^2}, \ldots$. The proof formalized here adapts this method and
extends it to derivatives of every order and to every field in the class `CinfField`.

## Main results

**Theorem (Denis's conjecture with derivatives).** Let $u_1, \ldots, u_n \in \mathbb{C}_\infty$
be linearly independent over $k$ and let $l_1, \ldots, l_n \geq 1$. Then

$$
\mathrm{trdeg}_k\thinspace k\bigl(u_i,\ e_C^{[a]}(u_i) : 1 \leq i \leq n,\ 0 \leq a < l_i\bigr)
\geq l_1 + \cdots + l_n .
$$

In particular, the Denis-Schanuel conjecture holds, and its strengthening holds for every
$N \geq 0$.

**Corollary (Pellarin's Conjectures 2.1 and 2.2).** Let $u_1, \ldots, u_n \in \mathbb{C}_\infty$
be linearly independent over $k$ and let $p$ be the characteristic of $\mathbb{F}_q$. Then

$$
\mathrm{trdeg}_k\thinspace k\bigl(u_1, \ldots, u_n, e_C(u_1), \ldots, e_C(u_n)\bigr) \geq n
\quad\text{and}\quad
\mathrm{trdeg}_k\thinspace k\bigl(u_i,\ e_C^{[a]}(u_i) : 1 \leq i \leq n,\ 0 \leq a < p\bigr) \geq p\thinspace n .
$$

These are the cases $l_i = 1$ and $l_i = p$ of the theorem.

### Lean statements

The theorem is stated in a finite-subset form: among the $u_i$ and $e_C^{[a]}(u_i)$ there is a
subfamily of $l_1 + \cdots + l_n$ elements that is algebraically independent over $k$. The two
corollaries are stated with the transcendence degree of the generated field, as in Pellarin,
with $e_C = e_C^{[0]}$. All three statements quantify over all complete, algebraically closed,
ultrametric fields $K$ over $k$ with $|\theta| = q$ and $|c| = 1$ for nonzero constants $c$
(the class `CinfField`), such as $\mathbb{C}_\infty$.

| Result | Lean declaration | File |
|---|---|---|
| Denis's conjecture with derivatives | `UnifiedDrinfeldSchanuel.denis_schanuel` | [`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) |
| Pellarin's Conjecture 2.1 | `UnifiedDrinfeldSchanuel.denis_schanuel_conjecture` | [`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) |
| Pellarin's Conjecture 2.2 | `UnifiedDrinfeldSchanuel.denis_schanuel_derivatives` | [`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) |

Two supporting statements show that these theorems are meaningful. Fields satisfying `CinfField`
exist, so the hypotheses can be met, and the series defining $e_C^{[a]}(u)$ converges for every
$u$, so the values in the statements are genuine sums.

| Supporting statement | Lean declaration | File |
|---|---|---|
| A field of type $\mathbb{C}_\infty$ exists | `UnifiedDrinfeldSchanuel.exists_cinfField` | [`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) |
| The series $e_C^{[a]}(u)$ converges | `UnifiedDrinfeldSchanuel.carlitzHyperExp_summable` | [`Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) |

[`Challenge.lean`](Challenge.lean) restates these five statements and every definition they use,
importing only Mathlib.

## Outline of the proof

1. **Frobenius lifting.** The Anderson generating functions satisfy a Frobenius difference
   equation, so the values at $\theta$ determine the values at the points
   $\theta^{1/q^N}$ of the backward Frobenius orbit. Over a discretely valued field, a
   polynomial of small degree cannot vanish at these points without vanishing identically.
   Approximate algebraic relations, organized by an ultrafilter on the degrees, then lift
   relations among values to relations among functions.
2. **Specialization.** A formal family is replaced by an isolated point over a discretely
   valued field, without losing the dimension of the family.
3. **Functional independence.** For the Carlitz exponential, the Taylor coefficients of the
   generating functions are shown to be algebraically independent by a difference equation
   argument, which gives Denis's conjecture with derivatives.

## Repository layout

| Path | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json) | Self-contained statements and the configuration for Comparator |
| [`UnifiedDrinfeldSchanuel/Defs.lean`](UnifiedDrinfeldSchanuel/Defs.lean) | The Carlitz exponential, its coefficient hyperderivatives and the fields `CinfField` |
| [`UnifiedDrinfeldSchanuel/Main.lean`](UnifiedDrinfeldSchanuel/Main.lean) | Main and supporting statements, derived from the development |
| [`Foundations/`](UnifiedDrinfeldSchanuel/Foundations), [`Exponential/`](UnifiedDrinfeldSchanuel/Exponential) | Valued fields, Gauss norms, the construction of $\mathbb{C}_\infty$, Drinfeld modules and their exponentials |
| [`Varieties/`](UnifiedDrinfeldSchanuel/Varieties), [`Approx/`](UnifiedDrinfeldSchanuel/Approx), [`Tate/`](UnifiedDrinfeldSchanuel/Tate) | Degrees of algebraic sets, approximate algebraic relations, Tate algebras |
| [`Lifting/`](UnifiedDrinfeldSchanuel/Lifting), [`Specialization/`](UnifiedDrinfeldSchanuel/Specialization), [`Transfer/`](UnifiedDrinfeldSchanuel/Transfer) | Frobenius lifting, specialization and the transfer theorem for numbers |
| [`Denis/`](UnifiedDrinfeldSchanuel/Denis), [`MixedRank/`](UnifiedDrinfeldSchanuel/MixedRank), [`Carlitz/`](UnifiedDrinfeldSchanuel/Carlitz) | Functional independence for the Carlitz exponential and the assembly of Denis's conjecture |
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

The last command prints, for each main theorem,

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
- Baker, D. C. (2026). *Frobenius genericity and transcendence without heights in positive characteristic* [Preprint]. Zenodo. [doi:10.5281/zenodo.25430016](https://doi.org/10.5281/zenodo.25430016)
- Denis, L. (1995). Indépendance algébrique et exponentielle de Carlitz. *Acta Arithmetica, 69*(1), 75-89. [doi:10.4064/aa-69-1-75-89](https://doi.org/10.4064/aa-69-1-75-89)
- Lang, S. (1966). *Introduction to Transcendental Numbers*. Addison-Wesley.
- Pellarin, F. (2017). On a variant of Schanuel conjecture for the Carlitz exponential. *Journal de Théorie des Nombres de Bordeaux, 29*(3), 845-873. [doi:10.5802/jtnb.1004](https://doi.org/10.5802/jtnb.1004)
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
