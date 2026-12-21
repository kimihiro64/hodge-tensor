/-
Copyright (c) 2026 LegendreTensor contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LegendreTensor contributors
-/
import LegendreTensor.Mathlib.Analysis.Complex.PhaseAverage
import LegendreTensor.Mathlib.Analysis.Matrix.ContactOrder
import LegendreTensor.Mathlib.Analysis.Matrix.FiniteReadout
import LegendreTensor.Mathlib.Analysis.Matrix.Hankel
import LegendreTensor.Mathlib.Analysis.Matrix.HankelRecurrence
import LegendreTensor.Mathlib.Analysis.Matrix.MahlerEnergy

/-!
# Matrix estimates

Shared phases test diagonal contractions. Two-sided convolution bounds the
determinants of Hankel matrices by the coefficients of a divided difference.
Finite measurements bound the cost of recovering labels from observations.
Along tangent arcs, pole order bounds the rank of the limiting measurements.
The coefficient norm of a cleared Hankel kernel tests rationality of the series.
-/
