# Mathematical sources and Lean dependencies

This register links the main arguments to their sources. It is a starting
bibliography for this research checkpoint. Add durable references here or in
the relevant module, and include the full reading log for each contribution
in its [review notes](CONTRIBUTING.md#recording-sources).

## The target and the reduction

- Paul-Lez, [HodgeConjecture.Statement, lines 43–46](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Statement.lean#L43-L46).
  The [bridge](HodgeBridge/README.md) compiles this pinned statement. It
  quantifies over integral smooth projective complex varieties and every
  natural codimension. The conclusion is inclusion in the rational span of
  component classes. [CycleObserver](HodgeBridge/CycleObserver.lean) and
  [PeriodRecovery](HodgeBridge/PeriodRecovery.lean) use this proposition.
- François Charles and Christian Schnell, [*Notes on absolute Hodge classes*,
  §2.5, Conjectures 25 and 26](https://www.imo.universite-paris-saclay.fr/~francois.charles/AH.pdf#page=17).
  The distinction between absoluteness and algebraicity determines what
  remains after a comparison across conjugates.
- Dave Goel, [*Deligne’s Absolute Hodge Conjecture Holds for All Smooth
  Projective Complex Varieties*, v2, Theorem 1.1](https://hexagonmath.org/2612.01812v2)
  and the [pinned Lean implementation](https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/6d2ac3a014ac447c137fde849d8ad34a2911102e/lean).
  [GoelReduction](LegendreTensor/Proof/Hodge/GoelReduction.lean) applies
  `thm_1_1_absolute_hodge_and_2adic` to an explicit `AbsoluteHodgeInput`.
  [GeometricReduction](HodgeBridge/GeometricReduction.lean) states the
  realization and recovery conditions that still need geometric proofs.

## Arithmetic tensor geometry

- OpenAI, [*Euclidean geometry in the asymptotic spectrum of tensors*,
  introduction, lines 39–77](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L77).
  The distinction between one shared index and independent pairwise indices
  motivates the [tensor geometry library](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry).
- OpenAI, [*Arithmetic tensor geometry*, Theorems 1.1 and 8.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L217-L300).
  Compare the format, error, denominator and precision terms with the
  [two-error estimates](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean).
  The library formalizes selected ingredients. A complete transfer to
  algebraic cycle recovery remains open.

## Geometric examples and limits

- cm_symmetry_scout, [*An exact infinitesimal deformation locus for a
  determinant on a K3 power*, v1, §1 and Theorems 1–2](https://rstation.ai/problems/hodge_conjecture/papers/186).
  A bundle for each finite order can vary with the order. The search for a
  single geometric family motivates the [graded action](LegendreTensor/Mathlib/Algebra/GradedCrossing.lean)
  and [Weierstrass product](LegendreTensor/Mathlib/Algebra/WeierstrassProducts.lean)
  lemmas. Their algebraic hypotheses still need to be verified in the geometric application.
- P. Pragacz, V. Srinivas and V. Pati, [*Diagonal Subschemes and Vector
  Bundles*, Proposition 6](https://arxiv.org/pdf/math/0609381).
  This gives a starting diagonal construction for K3 surfaces with two
  disjoint rational curves. The extra prescribed deformation classes
  required by the present approach are a separate condition.
- D. Huybrechts and R. P. Thomas, [*Deformation-obstruction theory for
  complexes via Atiyah and Kodaira–Spencer classes*, Theorem 2.10 and
  Corollary 3.4](https://arxiv.org/pdf/0805.3527#page=14).
  The obstruction calculation motivates the use of extension products
  in the [homological lemmas](LegendreTensor/Mathlib/Algebra/Homology).
  These Lean results concern abstract exact sequences.

The [root manifest](lake-manifest.json) and [bridge manifest](HodgeBridge/lake-manifest.json)
record package revisions. See [Licensing](LICENSING.md) for terms governing
code and third-party material.
