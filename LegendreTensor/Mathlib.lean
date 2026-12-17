import LegendreTensor.Mathlib.Algebra.Order.PrefixWeights
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.FiberCode
import LegendreTensor.Mathlib.Combinatorics.InformationTheory.TwoReaders
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.FiniteConstructions
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.Homogenization
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.LabelHull
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.StarGridEndpoints
import LegendreTensor.Mathlib.LinearAlgebra.TensorProduct.Geometry.WeightFace

/-!
# Reusable mathematics

The geometry modules develop tensor restriction, rank and spectral points.
The real polynomial criterion tests joint feasibility of prescribed values.
There are also independent results on integer costs, prefix weights, coding
and simultaneous decoding.

See `MATHLIB_PORTING.md` for the proposed destinations of these candidates.
-/
