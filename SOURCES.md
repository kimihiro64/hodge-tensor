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

### Tests for a family on a K3 power

[The quadratic relations module](LegendreTensor/Mathlib/Algebra/DoubleCover.lean)
models a sum of ordered products in a quadratic algebra.
`DoubleCover.row_lift` computes the full change when the equation for
the generator varies. The terms in the original sum can cancel.
`observed_row_zero_of_support` uses the Laurent cutoffs in
[WeierstrassProducts](LegendreTensor/Mathlib/Algebra/WeierstrassProducts.lean).
To apply it to the elliptic surface in §2 of the K3 example above, one
must justify the sheaf decomposition, the grading and the support condition.
The geometric argument uses the [projection formula](https://stacks.math.columbia.edu/tag/08EU),
[vanishing](https://stacks.math.columbia.edu/tag/0B5U) and
[generation](https://stacks.math.columbia.edu/tag/01Q3) after ample twists,
and Huybrechts, [*Lectures on K3 Surfaces*, Chapter 2, Proposition 3.1](https://ncatlab.org/nlab/files/HuybrechtsLecturesOnK3.pdf#page=29)
for big and nef line bundles.

[Quotient lifting](LegendreTensor/Mathlib/Algebra/Homology/QuotientLifting.lean)
uses Mathlib’s [exact short complexes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/ShortComplex/Exact.lean).
Given a map of two exact rows, `extend_iff_lift_quotient` relates extension
on the left to lifting on the right. The intended application modifies a
bundle along the product of a curve and the surface. The diagonal bundle
comes from Theorem 4 and Proposition 6 of Pragacz, Srinivas and Pati above.
[Relative Serre vanishing](https://stacks.math.columbia.edu/tag/02O1)
limits the use of large twists in this construction.

[Quadratic jets](LegendreTensor/Mathlib/LinearAlgebra/QuadraticJet.lean)
separates the scalar and trace-free contributions of an endomorphism.
`contract_symbol` and `contract_correction` give the local identities.
`finrank_observed` subtracts the overlap with an existing image, and
`contains_iff` tests whether the combined image contains a specified
subspace. The proposed application uses Claudon, Graf, Guenancia and
Naumann, [*Kähler spaces with zero first Chern class*, v2, Theorem 3.4](https://arxiv.org/pdf/2008.13008v2#page=10).
On a smooth K3 surface the Bochner principle reduces the relevant
holomorphic tensors to holonomy invariants. The passage from local
quadratic terms to global cohomology still needs independent review.

[Parabolic orbits](LegendreTensor/Mathlib/LinearAlgebra/ParabolicOrbit.lean)
gives two tests for divisor classes. `simultaneous` chooses one iterate
of an integral isometry for a finite collection of positive-degree
pairings. `separation` gives a uniform bound for the remaining curves
under the stated intersection inequality. These proofs are independent
of the following geometric proposal.

In the elliptic model of the K3 example, try twisting by the sum of
the three disjoint outer components of the fibre of type IV*. The
proposed construction uses translations in auxiliary elliptic pencils
to increase intersections away from their shared components.
Artebani, Sarti and Taki, [Example 8.1 and Theorem 8.4](https://sarti.pages.math.cnrs.fr/home/auto11jan.pdf#page=20),
give a second elliptic model of the same surface. For the section
translations and their heights see Schütt and Shioda, [*Elliptic
Surfaces*, §§6–7 and 11, Table 4](https://arxiv.org/pdf/0907.0298).
The [length-two test in Reider’s theorem](https://people.math.harvard.edu/~bullery/math252notes/Section%208_%20Reider%27s%20Theorem.pdf#page=1)
is the proposed step from intersection numbers to separation of points
and tangent vectors. The divisor construction and its application to
generation on each surface fibre still require geometric review.
Even fibrewise generation would leave the problem of choosing maps
that vary algebraically along the curve.

**Open question for contributors.** At which twists does the quotient
extend off the curve’s graph and still detect all ten marked directions?
The Lean results cover the algebraic tests. The geometric applications
and existence of a detecting family remain open.

The [root manifest](lake-manifest.json) and [bridge manifest](HodgeBridge/lake-manifest.json)
record package revisions. See [Licensing](LICENSING.md) for terms governing
code and third-party material.
