# Mathlib candidate layer

Reusable mathematics intended for possible upstreaming lives under
`LegendreTensor/Mathlib/` and is exported by `LegendreTensor/Mathlib.lean`.
The child generator replaces `LegendreTensor` with the configured project
namespace.

## Hard boundary

A Mathlib candidate module may import only:

- narrow `Mathlib.*`, `Batteries.*`, `Init.*`, `Lean.*`, or `Std.*` modules;
- another module inside the same `<Project>.Mathlib` candidate layer.

It may not import project definitions, helpers, proof branches, assembly,
`Challenge`, `Solution`, or a third-party project library. Its declarations
must use the namespace they would have after upstreaming, never the project's
namespace. The architecture audit enforces these dependency and namespace
rules.

## File and declaration standards

Each real candidate file should:

1. mirror its proposed Mathlib destination after the `<Project>/Mathlib/`
   prefix is removed;
2. use Mathlib's copyright, Apache-2.0 licence, author, module-documentation,
   declaration-documentation, naming, and formatting conventions;
3. state results at reusable generality without headline-theorem terminology;
4. use narrow, sorted, nonredundant imports and avoid project-only dependencies;
5. build independently before the project modules that consume it;
6. include focused regression examples or tests when behavior is not captured
   by a theorem statement alone;
7. contain no `sorry`, local axioms, discovery commands, or generated proof
   shortcuts.

## Candidate inventory

These candidates use Lean core. They remain subject to review for generality,
style and the proposed upstream destination.

| Project module | Proposed Mathlib path | Readiness | Upstream reference |
| --- | --- | --- | --- |
| `LegendreTensor.Mathlib.Algebra.Order.FrequencyRounding` | `Mathlib/Algebra/Order/FrequencyRounding.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.PrefixWeights` | `Mathlib/Algebra/Order/PrefixWeights.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.PriceComparison` | `Mathlib/Algebra/Order/PriceComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.RealComparison` | `Mathlib/Algebra/Order/RealComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.RealPreordering` | `Mathlib/Algebra/Order/RealPreordering.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.TotalComparison` | `Mathlib/Algebra/Order/TotalComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.WordPrices` | `Mathlib/Algebra/Order/WordPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.InnerProductSpace.ProjectionAverage` | `Mathlib/Analysis/InnerProductSpace/ProjectionAverage.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.InnerProductSpace.ProjectionOverlap` | `Mathlib/Analysis/InnerProductSpace/ProjectionOverlap.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.RootSpan` | `Mathlib/Analysis/RootSpan.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.FiberCode` | `Mathlib/Combinatorics/InformationTheory/FiberCode.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.TwoReaders` | `Mathlib/Combinatorics/InformationTheory/TwoReaders.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankDivisor` | `Mathlib/LinearAlgebra/Matrix/RankDivisor.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankProduct` | `Mathlib/LinearAlgebra/Matrix/RankProduct.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.AffineChart` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/AffineChart.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.AxisStretch` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/AxisStretch.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.BaseChange` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/BaseChange.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CopyPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyRestriction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CopyRestriction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyWeight` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CopyWeight.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutInterpolation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CutInterpolation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutRank` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CutRank.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Diagonal` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Diagonal.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Dilation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Dilation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.DyadicPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/DyadicPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.EndpointCoupling` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/EndpointCoupling.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.EndpointSplit` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/EndpointSplit.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExtensionTest` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExtensionTest.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorCharge` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExteriorCharge.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorDegree` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExteriorDegree.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorSplit` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExteriorSplit.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.FiniteConstructions` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/FiniteConstructions.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.FinitePrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/FinitePrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianChart` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/GaussianChart.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GeodesicExtension` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/GeodesicExtension.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Homogenization` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Homogenization.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.IndexConvexity` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/IndexConvexity.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.IndexTransport` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/IndexTransport.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Interpolation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Interpolation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.JointCaps` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/JointCaps.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelGeometry` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/LabelGeometry.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelHull` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/LabelHull.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelNetwork` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/LabelNetwork.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarkedContraction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MarkedContraction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MetricDescent` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MetricDescent.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MinkowskiPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MinkowskiPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MixedPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedSlices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MixedSlices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacedComparison` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PlacedComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacementFeasibility` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PlacementFeasibility.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PointExistence.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointLifting` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PointLifting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointTargets` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PointTargets.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ProgressionGrid` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ProgressionGrid.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderPacking` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ReaderPacking.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ReaderPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderVariation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ReaderVariation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RegroupBaseChange` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/RegroupBaseChange.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Regrouping` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Regrouping.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RestrictedSpectrum` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/RestrictedSpectrum.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Restriction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Restriction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SegmentPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SegmentPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Semiring` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Semiring.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedProduct` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SharedProduct.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SiteContraction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SiteContraction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SitePrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SitePrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectralComparison` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SpectralComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectralSpace` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SpectralSpace.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SpectrumCompact` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SpectrumCompact.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Spectrum` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Spectrum.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SplitDimension` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SplitDimension.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarBudgets` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/StarBudgets.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarGrid` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/StarGrid.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarGridEndpoints` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/StarGridEndpoints.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarTensor` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/StarTensor.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TangentSystem` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TangentSystem.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TangentWidth` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TangentWidth.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ThreeSite` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ThreeSite.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleDensity` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TriangleDensity.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TrianglePrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TrianglePrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleSupport` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TriangleSupport.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleWire` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TriangleWire.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Triangular` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Triangular.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightFace` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WeightFace.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedLabels` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WeightedLabels.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireCoupling` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireCoupling.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireCover` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireCover.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireDiagonal` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireDiagonal.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireFeasibility` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireFeasibility.lean` | project-verified | None |

Readiness should be one of: `extracting`, `project-verified`, `mathlib-ready`,
`submitted`, or `upstreamed`. A module is `mathlib-ready` only after it has an
identified destination, no project dependency, focused tests, and a clean
standalone build against the project's pinned Mathlib revision.
