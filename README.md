# The rational Hodge conjecture and arithmetic tensor geometry

[![CI](https://github.com/kimihiro64/hodge-tensor/actions/workflows/ci.yml/badge.svg)](https://github.com/kimihiro64/hodge-tensor/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-3267a8)](lean-toolchain)

**The rational Hodge conjecture remains open in this project.** This repository
develops Lean 4 proofs of equivalent criteria for algebraicity and investigates
whether arithmetic tensor geometry (ATG) can supply the missing geometric
constructions.

For a smooth projective integral complex variety $X$, the goal in every codimension
$p$ is to prove

```math
H^{2p}(X,\mathbb{Q}) \cap H^{p,p}(X) = \operatorname{im}\left(
\operatorname{cl}\colon \mathrm{CH}^p(X)_{\mathbb{Q}} \longrightarrow H^{2p}(X,\mathbb{Q})
\right).
```

The intersection uses the comparison with complex cohomology. The
[upstream Lean statement](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Statement.lean)
expresses the algebraic side as the rational span of the classes of
subvarieties of codimension $p$.

## What would prove algebraicity?

Fix a rational Hodge class $h$. If it lies outside the cycle span, some
rational linear functional takes the value $1$ on $h$ and vanishes on every
cycle class. We call such a functional an observer. To prove algebraicity,
it suffices to find, for each functional normalized on $h$, a cycle class
on which it is nonzero. The cycle may depend on the functional.

| Lean proof | What it establishes |
| --- | --- |
| [CycleObserver](HodgeBridge/CycleObserver.lean) | `hodge_iff_no_observer` proves the equivalence with the functional test. |
| [PeriodRecovery](HodgeBridge/PeriodRecovery.lean) | `hodge_iff_period_comparisons` proves an equivalence with finite comparisons of periods, without a finite Betti number assumption. |
| [AdelicSpecialization](HodgeBridge/AdelicSpecialization.lean) | `algebraic_of_nearby_placeSavings` gives a sufficient condition using families of cycles, marked periods and simultaneous estimates over number fields. |
| [GeometricReduction](HodgeBridge/GeometricReduction.lean) | `full_reduction` uses [Goel’s absolute Hodge formalization](https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/6d2ac3a014ac447c137fde849d8ad34a2911102e/lean) with explicit comparison and recovery hypotheses. |

**The missing step** is to produce the comparisons or detecting cycles for
all varieties, classes and codimensions. Compatibility under conjugation
alone does not give a cycle. The [HodgeBridge guide](HodgeBridge/README.md)
describes the hypotheses of each route and the remaining work.

## Arithmetic tensor geometry

ATG studies the cost of sharing information between tensor factors. Here the
central question is whether failure to find a detecting cycle would force a
tensor comparison that violates a proved lower bound. Both the comparison
and its cost have to be justified for the same geometric data.

- [Tensor geometry](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry) develops spectral evaluations, shared labels, restriction and approximation bounds.
- [Joint lifts](LegendreTensor/Mathlib/LinearAlgebra/JointLift.lean) and [extension products](LegendreTensor/Mathlib/Algebra/Homology/LiftRelation.lean) test agreement before applying a common observation.
- [Graded actions](LegendreTensor/Mathlib/Algebra/GradedCrossing.lean) and [Weierstrass products](LegendreTensor/Mathlib/Algebra/WeierstrassProducts.lean) prove algebraic lemmas motivated by the search for a family of cycles on [a power of a K3 surface](https://rstation.ai/problems/hodge_conjecture/papers/186). Applying those lemmas to the full geometric construction remains research in progress.

Sources include OpenAI’s
[Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex)
and [Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex).
The [candidate inventory](MATHLIB_PORTING.md) lists reusable Lean modules.
The repository began with work on Legendre’s conjecture. The Lake package
and Lean namespace remain `LegendreTensor` so existing imports still work.

## Contributing and working with agents

Start with the [guide for contributors and agents](CONTRIBUTING.md#working-on-a-proof).
Choose one open implication, identify the Lean declaration that would use it,
and give a proof, a precise obstruction, or a reproducible counterexample.
The [source register](SOURCES.md) connects the main arguments to the
literature and upstream Lean code. Record every source you consult in your
contribution, including sources you ruled out and why.

## Build and verify

Install Git and [elan](https://github.com/leanprover/elan). The toolchain is
pinned to Lean 4.35.0. From a fresh clone, build the main library first.

```sh
lake exe cache get
lake build
```

The proofs about the upstream Hodge statement are a **separate Lake build**.
Fetch the pinned statement once from the repository root.

```sh
git clone --no-checkout https://github.com/Paul-Lez/HodgeConjecture.git .lake/HodgeConjecture
git -C .lake/HodgeConjecture checkout --detach 2ead713179628a3c738197d5996f51c8a9c886ac
lake -d HodgeBridge build
```

For the root project’s source checks, Python tests, Lean build and lint,
use Python 3.11 or later in a virtual environment. Install Ruby for metadata
validation.

```sh
python -m pip install -e ".[dev]"
python scripts/check.py --profile research
```

## Verification and release scope

The root CI build and the separate HodgeBridge build cover different targets.
`Challenge.lean` and `Solution.lean` still exercise the Comparator with
a placeholder of type `True`. That check says nothing about the Hodge
conjecture. The project has no completed Hodge manuscript or submission.
The [Palomar submission form](https://submit.palomar-registry.org/) is for
use after the theorem, metadata and independent review are complete.

See [Contributing](CONTRIBUTING.md) for review standards. The repository
uses [Apache 2.0](LICENSE) by default. See [Licensing](LICENSING.md) for
the paper and third-party materials.
