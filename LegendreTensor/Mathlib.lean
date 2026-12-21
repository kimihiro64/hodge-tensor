import LegendreTensor.Mathlib.Algebra
import LegendreTensor.Mathlib.Analysis.MatrixEstimates
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.FiberCode
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.TwoReaders
import LegendreTensor.Mathlib.LinearAlgebra
import LegendreTensor.Mathlib.LinearAlgebra.AlternatingInterpolation
import LegendreTensor.Mathlib.LinearAlgebra.BaseLocusObstruction
import LegendreTensor.Mathlib.LinearAlgebra.DistinctSamples
import LegendreTensor.Mathlib.LinearAlgebra.ResiduePresentation
import LegendreTensor.Mathlib.LinearAlgebra.SkewObservation
import LegendreTensor.Mathlib.MeasureTheory.Integral.PrefixCount
import LegendreTensor.Mathlib.NumberTheory.NumberField.RankHeight

/-!
# Reusable mathematics

The geometry modules develop tensor restriction, rank and spectral points.
The real polynomial criterion tests joint feasibility of prescribed values.
There are also independent results on integer costs, prefix weights, coding
and simultaneous decoding.

See `MATHLIB_PORTING.md` for the proposed destinations of these candidates.
-/
