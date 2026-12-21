import HodgeConjecture.Statement

/-!
# Rational Hodge conjecture

For every smooth integral projective variety X over the complex numbers
and every natural number p, each rational Hodge class in degree 2p is
a rational linear combination of classes of codimension-p subvarieties.

The challenge uses the upstream proposition directly. Its definitions
and the revision of Paul-Lez/HodgeConjecture are pinned in lakefile.toml.
-/

set_option autoImplicit false

/-- The open problem. A proof must discharge the full upstream statement. -/
theorem LegendreTensor.rationalHodge : HodgeConjecture := by
  sorry

/-- Separate Comparator smoke test. This certifies no Hodge result. -/
theorem LegendreTensor.research_placeholder : True := by
  sorry
