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
| `LegendreTensor.Mathlib.Algebra` | `Mathlib/Algebra.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.DoubleCover` | `Mathlib/Algebra/DoubleCover.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.GradedCrossing` | `Mathlib/Algebra/GradedCrossing.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Group.PeriodicDifference` | `Mathlib/Algebra/Group/PeriodicDifference.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.ChainDetection` | `Mathlib/Algebra/Homology/ChainDetection.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.ConormalLift` | `Mathlib/Algebra/Homology/ConormalLift.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.ExtRetraction` | `Mathlib/Algebra/Homology/ExtRetraction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.ExtensionLifting` | `Mathlib/Algebra/Homology/ExtensionLifting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.FirstOrderLift` | `Mathlib/Algebra/Homology/FirstOrderLift.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.FrameLifting` | `Mathlib/Algebra/Homology/FrameLifting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.LiftObstruction` | `Mathlib/Algebra/Homology/LiftObstruction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.LiftRelation` | `Mathlib/Algebra/Homology/LiftRelation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.PointExt` | `Mathlib/Algebra/Homology/PointExt.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.PresentationExt` | `Mathlib/Algebra/Homology/PresentationExt.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.QuotientLifting` | `Mathlib/Algebra/Homology/QuotientLifting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.RegularPairExt` | `Mathlib/Algebra/Homology/RegularPairExt.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Homology.TwoTerm` | `Mathlib/Algebra/Homology/TwoTerm.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.MvPolynomial.JetLifting` | `Mathlib/Algebra/MvPolynomial/JetLifting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.MvPolynomial.Node` | `Mathlib/Algebra/MvPolynomial/Node.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.MvPolynomial.Plucker` | `Mathlib/Algebra/MvPolynomial/Plucker.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.FrequencyRounding` | `Mathlib/Algebra/Order/FrequencyRounding.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.PrefixWeights` | `Mathlib/Algebra/Order/PrefixWeights.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.PriceComparison` | `Mathlib/Algebra/Order/PriceComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.RealComparison` | `Mathlib/Algebra/Order/RealComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.RealPreordering` | `Mathlib/Algebra/Order/RealPreordering.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.TotalComparison` | `Mathlib/Algebra/Order/TotalComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Order.WordPrices` | `Mathlib/Algebra/Order/WordPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Polynomial` | `Mathlib/Algebra/Polynomial.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Polynomial.CubicDifferential` | `Mathlib/Algebra/Polynomial/CubicDifferential.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Polynomial.LeadingGap` | `Mathlib/Algebra/Polynomial/LeadingGap.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Polynomial.PowerSumRigidity` | `Mathlib/Algebra/Polynomial/PowerSumRigidity.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.Polynomial.PrimitivePower` | `Mathlib/Algebra/Polynomial/PrimitivePower.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Algebra.WeierstrassProducts` | `Mathlib/Algebra/WeierstrassProducts.lean` | project-verified | None |
| `LegendreTensor.Mathlib.AlgebraicGeometry.IdealSheaf.IdealSheafLift` | `Mathlib/AlgebraicGeometry/IdealSheaf/IdealSheafLift.lean` | project-verified | None |
| `LegendreTensor.Mathlib.AlgebraicGeometry.IdealSheaf.LiftTrace` | `Mathlib/AlgebraicGeometry/IdealSheaf/LiftTrace.lean` | project-verified | None |
| `LegendreTensor.Mathlib.AlgebraicGeometry.IdealSheaf.ModuleSupport` | `Mathlib/AlgebraicGeometry/IdealSheaf/ModuleSupport.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.Complex.PhaseAverage` | `Mathlib/Analysis/Complex/PhaseAverage.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.InnerProductSpace.ProjectionAverage` | `Mathlib/Analysis/InnerProductSpace/ProjectionAverage.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.InnerProductSpace.ProjectionOverlap` | `Mathlib/Analysis/InnerProductSpace/ProjectionOverlap.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.Matrix.ContactOrder` | `Mathlib/Analysis/Matrix/ContactOrder.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.Matrix.FiniteReadout` | `Mathlib/Analysis/Matrix/FiniteReadout.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.Matrix.Hankel` | `Mathlib/Analysis/Matrix/Hankel.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.Matrix.HankelRecurrence` | `Mathlib/Analysis/Matrix/HankelRecurrence.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.Matrix.MahlerEnergy` | `Mathlib/Analysis/Matrix/MahlerEnergy.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.MatrixEstimates` | `Mathlib/Analysis/MatrixEstimates.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Analysis.RootSpan` | `Mathlib/Analysis/RootSpan.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory` | `Mathlib/Combinatorics/InformationTheory.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.FiberCode` | `Mathlib/Combinatorics/InformationTheory/FiberCode.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.FiniteEntropy` | `Mathlib/Combinatorics/InformationTheory/FiniteEntropy.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.PlaneReadout` | `Mathlib/Combinatorics/InformationTheory/PlaneReadout.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.SharedSum` | `Mathlib/Combinatorics/InformationTheory/SharedSum.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.SumChannels` | `Mathlib/Combinatorics/InformationTheory/SumChannels.lean` | project-verified | None |
| `LegendreTensor.Mathlib.Combinatorics.InformationTheory.TwoReaders` | `Mathlib/Combinatorics/InformationTheory/TwoReaders.lean` | project-verified | None |
| `LegendreTensor.Mathlib.GroupTheory.GroupAction.TranslationIndex` | `Mathlib/GroupTheory/GroupAction/TranslationIndex.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra` | `Mathlib/LinearAlgebra.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.AlternatingInterpolation` | `Mathlib/LinearAlgebra/AlternatingInterpolation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.AlternatingPivot` | `Mathlib/LinearAlgebra/AlternatingPivot.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.DyadicClosure` | `Mathlib/LinearAlgebra/DyadicClosure.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.BaseLocusObstruction` | `Mathlib/LinearAlgebra/BaseLocusObstruction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.ContactMinors` | `Mathlib/LinearAlgebra/ContactMinors.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.ContactRelations` | `Mathlib/LinearAlgebra/ContactRelations.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.CyclotomicSeparation` | `Mathlib/LinearAlgebra/CyclotomicSeparation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.CliffordRecovery` | `Mathlib/LinearAlgebra/CliffordRecovery.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.DeterminantDescent` | `Mathlib/LinearAlgebra/DeterminantDescent.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.DistinctSamples` | `Mathlib/LinearAlgebra/DistinctSamples.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.DyadicLabels` | `Mathlib/LinearAlgebra/DyadicLabels.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.EvaluationCapacity` | `Mathlib/LinearAlgebra/EvaluationCapacity.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.JointLift` | `Mathlib/LinearAlgebra/JointLift.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.LatticeRetraction` | `Mathlib/LinearAlgebra/LatticeRetraction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix` | `Mathlib/LinearAlgebra/Matrix.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.Agreement` | `Mathlib/LinearAlgebra/Matrix/Agreement.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.BlockClosure` | `Mathlib/LinearAlgebra/Matrix/BlockClosure.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.BoundarySlots` | `Mathlib/LinearAlgebra/Matrix/BoundarySlots.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.CellSplitting` | `Mathlib/LinearAlgebra/Matrix/CellSplitting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.CompatibleBlocks` | `Mathlib/LinearAlgebra/Matrix/CompatibleBlocks.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.ChainTrace` | `Mathlib/LinearAlgebra/Matrix/ChainTrace.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.ClearedReadout` | `Mathlib/LinearAlgebra/Matrix/ClearedReadout.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.DisjointClosure` | `Mathlib/LinearAlgebra/Matrix/DisjointClosure.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.DisjointLayers` | `Mathlib/LinearAlgebra/Matrix/DisjointLayers.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.ExchangeAction` | `Mathlib/LinearAlgebra/Matrix/ExchangeAction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.ExchangeBlocks` | `Mathlib/LinearAlgebra/Matrix/ExchangeBlocks.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.FixedSupport` | `Mathlib/LinearAlgebra/Matrix/FixedSupport.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.FormalArc` | `Mathlib/LinearAlgebra/Matrix/FormalArc.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.FourierExchange` | `Mathlib/LinearAlgebra/Matrix/FourierExchange.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.FrobeniusRank` | `Mathlib/LinearAlgebra/Matrix/FrobeniusRank.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.JointTemplates` | `Mathlib/LinearAlgebra/Matrix/JointTemplates.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.LayerBlocks` | `Mathlib/LinearAlgebra/Matrix/LayerBlocks.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.MixedRecovery` | `Mathlib/LinearAlgebra/Matrix/MixedRecovery.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.MovingGrid` | `Mathlib/LinearAlgebra/Matrix/MovingGrid.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.OrbitColumns` | `Mathlib/LinearAlgebra/Matrix/OrbitColumns.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.PackedBlocks` | `Mathlib/LinearAlgebra/Matrix/PackedBlocks.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.ParameterPrecision` | `Mathlib/LinearAlgebra/Matrix/ParameterPrecision.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.PlaneAction` | `Mathlib/LinearAlgebra/Matrix/PlaneAction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.QuotientPairing` | `Mathlib/LinearAlgebra/Matrix/QuotientPairing.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankDivisor` | `Mathlib/LinearAlgebra/Matrix/RankDivisor.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankProduct` | `Mathlib/LinearAlgebra/Matrix/RankProduct.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.RankSelector` | `Mathlib/LinearAlgebra/Matrix/RankSelector.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.ResponseSlots` | `Mathlib/LinearAlgebra/Matrix/ResponseSlots.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.RowLabels` | `Mathlib/LinearAlgebra/Matrix/RowLabels.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.SignedTrace` | `Mathlib/LinearAlgebra/Matrix/SignedTrace.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.TemplateDimension` | `Mathlib/LinearAlgebra/Matrix/TemplateDimension.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.TemplatePacking` | `Mathlib/LinearAlgebra/Matrix/TemplatePacking.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.ThickReadings` | `Mathlib/LinearAlgebra/Matrix/ThickReadings.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.TraceQuotient` | `Mathlib/LinearAlgebra/Matrix/TraceQuotient.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.TraceWords` | `Mathlib/LinearAlgebra/Matrix/TraceWords.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.TwoErrorRank` | `Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.VandermondeRank` | `Mathlib/LinearAlgebra/Matrix/VandermondeRank.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.WireExchange` | `Mathlib/LinearAlgebra/Matrix/WireExchange.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.Matrix.WirePass` | `Mathlib/LinearAlgebra/Matrix/WirePass.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.PairedRecovery` | `Mathlib/LinearAlgebra/PairedRecovery.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.ParabolicOrbit` | `Mathlib/LinearAlgebra/ParabolicOrbit.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.PencilBounds` | `Mathlib/LinearAlgebra/PencilBounds.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.ProductGrowth` | `Mathlib/LinearAlgebra/ProductGrowth.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.QuadraticJet` | `Mathlib/LinearAlgebra/QuadraticJet.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.ResiduePresentation` | `Mathlib/LinearAlgebra/ResiduePresentation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.SkewObservation` | `Mathlib/LinearAlgebra/SkewObservation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TraceDescent` | `Mathlib/LinearAlgebra/TraceDescent.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.PolynomialTest.Characters` | `Mathlib/LinearAlgebra/PolynomialTest/Characters.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.PolynomialTest.Exchange` | `Mathlib/LinearAlgebra/PolynomialTest/Exchange.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.PolynomialTest.Rank` | `Mathlib/LinearAlgebra/PolynomialTest/Rank.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.SignedRelations` | `Mathlib/LinearAlgebra/SignedRelations.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorInsertion` | `Mathlib/LinearAlgebra/TensorInsertion.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorPlacements` | `Mathlib/LinearAlgebra/TensorPlacements.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.SignedTensor` | `Mathlib/LinearAlgebra/SignedTensor.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ActiveCut` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ActiveCut.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ChargeDuality` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ChargeDuality.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ChargeSaddle` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ChargeSaddle.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.AffineChart` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/AffineChart.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry` | `Mathlib/LinearAlgebra/TensorProduct/Geometry.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ArithmeticMargin` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ArithmeticMargin.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.AxisStretch` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/AxisStretch.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.BaseChange` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/BaseChange.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.BoundaryPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/BoundaryPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CopyPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyRestriction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CopyRestriction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CopyWeight` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CopyWeight.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CorrectionCost` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CorrectionCost.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CostFrontier` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CostFrontier.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CurvePrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CurvePrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutCorrection` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CutCorrection.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutInterpolation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CutInterpolation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutMaximum` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CutMaximum.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.CutRank` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/CutRank.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Diagonal` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Diagonal.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Dilation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Dilation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.DyadicPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/DyadicPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.EndpointCoupling` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/EndpointCoupling.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.EndpointSplit` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/EndpointSplit.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ErrorBudget` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ErrorBudget.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ErrorOrder` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ErrorOrder.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExchangePrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExchangePrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExchangeRectangle` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExchangeRectangle.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExchangeTradeoff` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExchangeTradeoff.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExtensionTest` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExtensionTest.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorCharge` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExteriorCharge.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorDegree` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExteriorDegree.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ExteriorSplit` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ExteriorSplit.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.FiniteConstructions` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/FiniteConstructions.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.FinitePrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/FinitePrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ForcedProduct` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ForcedProduct.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianChart` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/GaussianChart.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianCuts` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/GaussianCuts.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianSpectrum` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/GaussianSpectrum.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GaussianUpper` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/GaussianUpper.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.GeodesicExtension` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/GeodesicExtension.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Homogenization` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Homogenization.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.IndexConvexity` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/IndexConvexity.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.IndexTransport` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/IndexTransport.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Interpolation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Interpolation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.JointCaps` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/JointCaps.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.JointPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/JointPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelGeometry` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/LabelGeometry.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelHull` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/LabelHull.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelNetwork` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/LabelNetwork.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LinePrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/LinePrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarkedContraction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MarkedContraction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarginTransfer` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MarginTransfer.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MatrixRoute` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MatrixRoute.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MetricDescent` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MetricDescent.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MinkowskiPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MinkowskiPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MarkedPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MarkedPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MixedPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.MixedSlices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/MixedSlices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularComparison` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ModularComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularDyadic` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ModularDyadic.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularOrder` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ModularOrder.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularProduct` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ModularProduct.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ModularRestriction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ModularRestriction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/NetworkPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkRate` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/NetworkRate.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkSimplex` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/NetworkSimplex.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.NetworkSubrank` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/NetworkSubrank.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.OrderGaps` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/OrderGaps.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.OrderOptimum` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/OrderOptimum.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.OrderPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/OrderPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PackedPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PackedPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionDiagonal` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PartitionDiagonal.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PartitionPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PartitionPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PassPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PassPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PassRouting` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PassRouting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PriceDuality` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PriceDuality.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PriceEnvelope` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PriceEnvelope.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacedComparison` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PlacedComparison.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PlacementFeasibility` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PlacementFeasibility.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointExistence` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PointExistence.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointLifting` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PointLifting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PointTargets` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PointTargets.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.PowerPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/PowerPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ProgressionGrid` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ProgressionGrid.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderPacking` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ReaderPacking.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderPrices` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ReaderPrices.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderSlice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ReaderSlice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ReaderVariation` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ReaderVariation.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RectanglePoint` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/RectanglePoint.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RegroupBaseChange` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/RegroupBaseChange.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Regrouping` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Regrouping.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RestrictedSpectrum` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/RestrictedSpectrum.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Restriction` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Restriction.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.RetainedPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/RetainedPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SegmentPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SegmentPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SelectedPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SelectedPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Semiring` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Semiring.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedCut` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SharedCut.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharedProduct` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SharedProduct.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SharpRectangle` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SharpRectangle.lean` | project-verified | None |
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
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SupportPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SupportPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepAssembly` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepAssembly.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepCenters` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepCenters.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepCircuit` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepCircuit.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepEnergy` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepEnergy.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepGrid` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepGrid.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepPartition` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepPartition.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepSelectors` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepSelectors.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepSigns` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepSigns.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepStep` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepStep.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepTail` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepTail.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepTerms` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepTerms.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.SweepWords` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/SweepWords.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TangentSystem` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TangentSystem.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TangentWidth` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TangentWidth.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ThreeSite` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ThreeSite.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.ThresholdCuts` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/ThresholdCuts.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleDensity` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TriangleDensity.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TrianglePrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TrianglePrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleSupport` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TriangleSupport.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TriangleWire` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TriangleWire.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.TwoErrorPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/TwoErrorPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Triangular` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/Triangular.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WalkScale` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WalkScale.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightFace` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WeightFace.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedLabels` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WeightedLabels.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightedCut` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WeightedCut.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WidthPrice` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WidthPrice.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireCoupling` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireCoupling.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireCover` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireCover.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireDiagonal` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireDiagonal.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireFeasibility` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireFeasibility.lean` | project-verified | None |
| `LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WireRouting` | `Mathlib/LinearAlgebra/TensorProduct/Geometry/WireRouting.lean` | project-verified | None |
| `LegendreTensor.Mathlib.MeasureTheory.Integral.PrefixCount` | `Mathlib/MeasureTheory/Integral/PrefixCount.lean` | project-verified | None |
| `LegendreTensor.Mathlib.NumberTheory.NumberField.RankHeight` | `Mathlib/NumberTheory/NumberField/RankHeight.lean` | project-verified | None |
| `LegendreTensor.Mathlib.NumberTheory.NumberField.RankTransfer` | `Mathlib/NumberTheory/NumberField/RankTransfer.lean` | project-verified | None |

Readiness should be one of: `extracting`, `project-verified`, `mathlib-ready`,
`submitted`, or `upstreamed`. A module is `mathlib-ready` only after it has an
identified destination, no project dependency, focused tests, and a clean
standalone build against the project's pinned Mathlib revision.
