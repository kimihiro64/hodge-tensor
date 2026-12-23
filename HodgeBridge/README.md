# Rational Hodge comparison proofs

The target is the unrestricted rational cycle-span proposition from
[HodgeConjecture.Statement](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Statement.lean).
The root [Challenge.lean](../Challenge.lean) and these proofs both import
the pinned upstream statement through Lake. They use Lean 4.35.0 and the
main project's Mathlib and Goel pins. The proofs never import the open
challenge.

From a fresh checkout, run these commands at the repository root.

```shell
lake exe cache get
lake -d HodgeBridge build
```

- [CycleObserver](CycleObserver.lean) proves that it suffices to test
  rational linear functionals vanishing on the individual classes of
  codimension-p subvarieties. The equivalence is unconditional.
- [SignedSlot](SignedSlot.lean) proves `hodge_iff_no_signedSlot`.
  Fix any test subspace of the rational Hodge classes in one degree.
  A failed cycle inclusion produces a functional on those Hodge classes
  killing their intersection with the cycle span and taking value one
  on a Hodge class. Lean
  constructs insertion, evaluation and a sign on the direct sum of a
  scalar line with the dual Hodge space. Either insertion lands in the
  annihilator of the test subspace or evaluation kills that annihilator.
  The two operations square to zero and anticommute with the sign.
  This is a single slot. Identifying the dual with geometric classes
  and proving the cycle and pairing identities on powers remain open.
- [SignedPowers](SignedPowers.lean) applies the one-slot result to
  the tensor maps in [SignedTensor](../LegendreTensor/Mathlib/LinearAlgebra/SignedTensor.lean).
  If the conjecture fails, a single variety and degree work for every
  test subspace. For each test subspace the same normalized pair gives
  the signed identities for every tensor length and every complementary
  space. On a finite-dimensional space of dimension $h$ embedded in
  this tensor power, assume the operations restrict to the space,
  the ambient pairing separates points and the algebraic subspace
  satisfies the pairing and stability alternatives in `powerTest`.
  The restricted pairing rank $r$ then satisfies $2r \le h+w$, where
  $w$ is the rank of the embedding followed by the projection away
  from both marked directions in every factor. The proof constructs
  the coordinate tests. It leaves open the geometric embedding,
  compatibility with cycles and the lower bound on $r$.
- [PowerPeriods](PowerPeriods.lean) uses the same normalized
  functional for the tensor powers and the singular period tests.
  Under failure of the conjecture, every finite selection of Hodge
  classes and cycle classes admits a rational homology class that
  matches the functional on the selected Hodge classes, kills the
  selected cycle classes and evaluates the distinguished class to one.
  One homology class works for all tests exactly when a fixed
  finite-dimensional homology subspace contains an answer to every
  finite selection. Finite-dimensional homology suffices. In the absence
  of a common answer, the pairing contains unit triangular matrices
  of every size.
- [CompactImage](CompactImage.lean) uses compactness and contractible
  neighborhoods of the complex points to reduce finite dimensionality
  to a gluing statement about the images of maps between open sets.
- [OpenChains](OpenChains.lean) proves that gluing statement in every
  degree. Subdivision gives the comparison for two open sets. The
  connecting map on the intersection controls the part of the image
  missed by the two larger pieces. Consequently the rational singular
  homology of every smooth projective variety in the statement is
  finite dimensional in each degree. Under failure of the conjecture,
  one homology class now works for all period tests for each normalized
  pair from `not_hodge_forces_global_periods`. It vanishes on every
  algebraic cycle class in the given degree and takes value one on
  the distinguished Hodge class. Ruling out this separation is open.
- [BettiSlot](BettiSlot.lean) proves `hodge_iff_component_periods`.
  The equivalent condition asks whether every rational homology
  class that pairs to zero with all codimension-p components also
  pairs to zero with every rational Hodge class of degree 2p.
  Under failure, `not_hodge_forces_betti` uses the same homology
  class and Hodge class for insertion and evaluation on the direct
  sum of a scalar line, singular homology and cohomology. The
  period pairing separates points. Consider the subspace formed by
  the scalar line, the annihilator of a chosen Hodge subspace and
  the cycle span. Insertion pairs to zero with that subspace.
  Either insertion lands there or evaluation vanishes there.
  The one-factor rank bound follows. Applying the bound on powers
  still requires compatible embeddings, cycle identities and a
  sufficiently large restricted pairing rank.
- [BettiContraction](BettiContraction.lean) proves the exact class-by-class
  criterion `algebraic_iff_contractionRecovery` and its global form
  `hodge_iff_contractionRecovery`. Choose a homology subspace
  for the given class before choosing a normalized observer.
  The test allows subtraction of a cycle class so that the
  remaining evaluation can vanish on that subspace. A comparison
  uses a single tensor embedding and pairing. Contracting a pair
  at one factor must give a cycle period for insertion and a
  period from the chosen homology subspace for removal.
  The required inequality is $2r > d + w$, with $r$ the restricted
  pairing rank, $d$ the ambient dimension and $w$ the rank after
  dropping the scalar line in every factor.
  A known cycle gives a one-factor comparison with $r=d=2$ and
  $w$ at most one. Constructing comparisons without already
  knowing the cycle is the open problem.
- [UniformContraction](UniformContraction.lean) uses one comparison
  per variety and codimension. It fixes the embedding, pairing,
  subspace and operators before any class or observer is chosen.
  A space of homology directions must separate the sum of the
  Hodge and cycle spaces. A smaller space controls which insertions
  must preserve the tested subspace. The comparison has a single
  rank and cost as in `BettiContraction`.
  The theorem `hodge_iff_uniformRecovery` proves both directions.
  The construction from known algebraicity uses the scalar line,
  the cycle span and a space of homology classes pairing perfectly
  with that span. Producing a comparison without assuming the
  inclusion of all Hodge classes in the cycle span remains open.
- [ContractionSpecialization](ContractionSpecialization.lean) proves that a single
  neighborhood suffices for all marked period tests on a fixed
  cycle family with closed parameter map. Every homology class
  invisible on the central fiber must stay invisible locally at
  each point of that fiber. The neighborhood then has exactly
  the period span of the central fiber. This holds simultaneously
  for the adelic comparisons over all number fields and moduli.
  The compact case requires a continuous projection to a Hausdorff
  base and continuous real evaluations of the rational periods
  on a locally connected parameter space. The full Hodge implication
  requires families whose tensor comparisons achieve the savings
  in every neighborhood. Constructing those families remains open.
- [BaireSpecialization](BaireSpecialization.lean) allows a countable
  sequence of cycle families with closed images on a preirreducible base.
  The parameter spaces must be preconnected and the rational periods
  must have continuous real evaluations. Fix one coordinate and one
  tensor comparison. Each detected homology class needs strict savings
  on a nonmeagre set of fibers or one of the two single-fiber tests below.

  The first test applies when the image of a family on a dense subset
  is described by a fixed ideal in finitely many variables. Only the
  embedding of the coefficient field into the complex numbers changes.
  One successful fiber there makes the ideal proper. The Nullstellensatz
  supplies a solution for every such embedding, and closedness extends
  the image to the whole base.

  The second test applies when the image is given by the condition that
  $A + r(t) B$ has rank at most $q$. The matrices can be rectangular.
  The coordinate $r(t)$ must be transcendental over the coefficient
  field or have degree strictly greater than the rank of $B$.
  A minor at any point outside the image would give a nonzero
  polynomial of degree at most that rank vanishing on the image.

  In all cases a single list of periods spans the tested space and
  has representatives in every fiber. Its length is bounded by the
  Betti number. With the identity marking at the center these give
  the Hodge inclusion. Producing families and
  comparisons that meet these conditions in every degree remains open.
- [FiniteRecovery](FiniteRecovery.lean) proves an unconditional equivalence
  with finite matrix comparisons. For each rational Hodge class choose a
  fixed finite family of error directions. For every tolerance and dyadic
  overhead, a comparison can use a different finite set of codimension-p
  components. The open task is to construct the comparisons. This is an
  existence criterion. An algorithm would also need an effective encoding
  and a verifier for the geometric data.
- [ConjugateCycles](ConjugateCycles.lean) transports projectivity and
  finite cycle presentations to a conjugate variety. The support points,
  their codimensions and all rational weights stay fixed. A rational
  linear splitting of extension to the 2-adic numbers gives a homology
  map that respects each pair of rational classes whose 2-adic images
  correspond. This splitting need not be continuous.

  Suppose the same 2-adic comparison respects the actual component
  classes. Then an algebraic representative of a matching class on
  one conjugate suffices for algebraicity on the original variety.
  The finite test uses the same set of support points on both sides.
  The global implication still needs the geometric input for Goel’s
  theorem and a suitable conjugate with these properties for each
  absolute class.
- [ComparisonRelations](ComparisonRelations.lean) characterizes when a
  single linear equivalence over the 2-adic numbers can match all
  component classes and any additional rational classes on a conjugate.
  The rational Betti dimensions must agree. Every finite rational linear
  combination of the combined list must vanish on one side exactly
  when it vanishes on the other. This includes relations mixing the
  two kinds of labels.

  These conditions suffice for a linear equivalence. They do not identify
  it with a specified geometric action. For a nonalgebraic Hodge class
  and a proposed matching to an algebraic class at equal Betti dimension,
  the proof gives a finite relation distinguishing the two lists. It
  does not give a bound on the number of terms or their coefficients.
- [GeometricReduction](GeometricReduction.lean) applies Goel's Theorem 1.1
  through a presentation of generators modulo the cycle span. A common
  rational class has to account for both comparisons on a conjugate variety.
  The hypothesis supplies the comparison actions and their realizations.
  It remains to construct these geometrically and prove cycle recovery.
- [SupportPairing](SupportPairing.lean) compares rational sheaf cohomology
  with support to relative singular cohomology and evaluates the actual
  supported component class on homology. On an open patch of complex
  points, vanishing off one proper algebraic subset is equivalent to
  membership in the span of supported singular classes. With finite
  dimensional rational homology, failure supplies a single detecting class
  that has a representative in each complement. It can select a summand
  with Zariski dense support from a finite supported decomposition of a
  nonzero multiple. Constructing the required geometric decomposition
  remains open.
- [SupportRestriction](SupportRestriction.lean) proves that forgetting
  support and then restricting to any disjoint patch gives zero. It
  maps the rational algebraic cycle span into the singular support span
  indexed by components of the same codimension. In positive codimension
  every such class vanishes off one proper algebraic subset on the patch.
  An observer movable off each component and detecting a class therefore
  certifies that the class is outside the algebraic span. The converse
  would require further geometric input.
- [SupportNaturality](SupportNaturality.lean) proves that the supported
  comparison commutes with enlarging the support. On every open patch,
  forgetting support in sheaf cohomology agrees with taking the absolute
  class of the relative singular class and restricting it to the patch.
- [CapRecovery](CapRecovery.lean) tests a linear system suggested by
  the withdrawn K3 manuscript. Four auxiliary coordinates and a scalar
  coordinate leave a nonzero commutator once the cap kernel has at
  least six dimensions. With a nominal kernel of dimension 19, the
  stated middle-space budget can lose 13 dimensions and still force
  the operator line. The proof uses the joint scalar commutant,
  separation and the commutator equations in the theorem statement.

  This budget concerns the direction alone. Even one extra dimension
  can prevent injectivity of the trace. A trace-zero obstruction in
  the image of evaluation vanishes under the separate rank test in
  `cap_obstruction_zero`. The application to rational algebraicity
  needs actual cycle periods and the specified linear readings. The
  existence of the objects and their deformation remain open.
- [ComponentPurity](ComponentPurity.lean) proves generation in degree
  twice the codimension with support on an integral component. For any
  supported class, some nonzero integer multiple equals an integer
  multiple of the normalized class from the upstream definition. The
  argument passes from a normal slice through the connected smooth
  locus and across the singular boundary.
- [SupportDescent](SupportDescent.lean) proves
  `hodge_iff_complement_lifts`. Fix one rational homology class in
  degree twice the codimension. Suppose it has a representative in
  the complement of each integral component of that codimension.
  Rational Hodge is equivalent to every such class pairing to zero
  with all rational Hodge classes, on every variety and in every
  degree in the statement. Representatives may depend on the component.

  `algebraic_iff_lift_tests` gives the same test for an individual
  cohomology class. A lifted observer with period one rules out a
  strict rank gain under the hypotheses of `no_gain_of_lifts`.
  `periodAtTwo_zero` shows that evaluation at a lifted observer kills
  the kernel of restriction after extending scalars to the 2-adic
  numbers. Constructing the comparison on open complements and
  excluding such observers in general remain open.
- [CommonLifts](CommonLifts.lean) combines two representatives that
  agree in the homology of the union. The same proof controls
  injectivity one degree lower. A Noetherian induction passes the
  resulting homology ranges through unions of closed supports.
- [ClosedSupports](ClosedSupports.lean) proves that a class admitting
  all the separate lifts above has a representative off any chosen
  algebraic closed subset of codimension at least `p`. A different
  representative can be used for a different closed subset.
  `algebraic_iff_closed_support` identifies the rational cycle span
  with the classes in degree `2*p` coming from cohomology with one
  such support. The full equivalence `hodge_iff_closed_support`
  leaves the existence of that support for each Hodge class open.
- [UniformSupport](UniformSupport.lean) finds one open complement for
  each variety and codimension. Its restriction map has kernel exactly
  the rational cycle span $C$. For every subspace $S$ of the ambient
  cohomology, the same open minimizes the restriction rank. Its value
  is $\dim S - \dim(S \cap C)$. The theorem `hodge_iff_zero_rank` asks
  for rank zero on the rational Hodge subspace. This remains open.
  Under failure, `not_hodge_persistent` gives a pair with period one
  on every admissible complement, for each choice of test subspace.
  The same pair rules out a strict gain in the contraction test for
  every allowed reinsertion subspace.
- [OpenRefinement](OpenRefinement.lean) proves that a prescribed
  homology class on the first complement extends off a second support
  precisely when its ambient image lifts off that support. After the
  ambient image reaches its minimum, every further admissible
  restriction is injective on the entire open cohomology in degree
  $2p$.
- [LocalReadings](LocalReadings.lean) recovers a global cycle class
  from a local rational class killed by a further restriction.
  The global class has the prescribed support and agrees with
  the local class on every period of the first open.
- [FlatMaps](FlatMaps.lean) constructs the map on rational
  cohomology from the singular pushforward on complex points. For any
  morphism, a supported class pulls back to one supported on the inverse
  image. For a flat map, this preserves the lower bound on codimension
  and hence the cycle span.
- [FlatPullback](FlatPullback.lean) proves that the minimum restriction
  rank on the image of a subspace under flat pullback is at most the
  original minimum.
  Under failure of Hodge, `not_hodge_flat` gives one open on the source
  for testing all flat maps out of it. When a target class pulls back to
  the distinguished class on that open, the actual pushed homology
  class pairs to one and obstructs a strict contraction gain. It remains
  open to construct a geometric comparison forcing such a gain.
- [FiberSelection](FiberSelection.lean) selects a closed point of the
  base inside any prescribed nonempty Zariski open. With base dimension
  $d$ and an algebraic closed subset of codimension at least $p$ in
  the total space, every point of the subset above the selected base
  point has ambient codimension at least $p+d$. This first step needs
  only a Noetherian total space. The section bound uses its expected
  smooth dimension.
- [FiberSection](FiberSection.lean) considers a morphism from a variety
  of dimension $e+d$ to one of dimension $d$. For each codimension
  $p$, every nonempty Zariski open of the base contains a closed point
  where the following holds simultaneously. Every closed immersion of
  a smooth integral projective variety of dimension $e$ into the total
  space over that point pulls the cycle span back into the cycle span.
  If the immersion has a separated retraction, `common_descent` recovers
  algebraicity of a class from algebraicity of its pullback along the
  retraction. The theorem does not assert the existence of such an
  immersion or retraction.
- [ProductDifference](ProductDifference.lean) proves
  `hodge_iff_difference` on the actual scheme product. For each rational
  Hodge class $v$ on $X$ of degree $2p$, seek an algebraic closed
  subset of $X \times X$ of codimension at least $p$ such that
  $v$ takes equal values on both projections of every rational
  homology class of degree $2p$ on its complement.
  For $p>0$, `product_observer` shows why this suffices. Any observer
  annihilating the cycle span lifts off each proposed product support
  with first projection equal to the observer and second projection
  zero. The support may couple both factors. Degree zero uses cohomology
  with full support. Constructing a suitable subset from Hodge type is
  open.
  The stronger `least_joint_image` identifies the smallest image of
  both projections for $p>0$. It consists of **all pairs** of homology
  classes annihilating the cycle span. A single exclusion realizes it.
- [JointPeriods](JointPeriods.lean) tests two independently varying
  classes on that same complement. For a rational subspace $S$ of
  degree $2p$ classes, let $d$ be its dimension minus the dimension
  of its intersection with the cycle span. As the exclusion varies,
  the minimum rank of the sum of the two projected periods is $2d$.
  One exclusion attains the minimum for every $S$ at once.
  In particular, `hodge_iff_one_scalar` asks for a single rational
  linear functional of the two Hodge inputs times a fixed functional
  of the homology input. Constructing that factorization for some
  admissible exclusion in each positive codimension remains open.
- [PeriodPowers](PeriodPowers.lean) allows separate exclusions at
  each position of each binary word. If a class is nonalgebraic, one
  normalized homology class gives a $2^m$ by $2^m$ identity matrix
  of products of projected periods for every length $m$ and every
  family of exclusions. `periodPower_obstruction` applies the
  [two-error rank estimate](../LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean)
  to that matrix. `hodge_iff_period_saving` gives the full criterion.
- [PeriodLabels](PeriodLabels.lean) also tests approximation by
  grouping rows. For the same input, using $k$ labels costs at least
  $2^m-k$ in squared Frobenius error even after arbitrary entrywise
  corrections divisible by an integer $M\ge 2$. Counting ones in a
  word gives only $m+1$ labels. The two strategies can be combined in
  `hodge_iff_period_or_label_saving`. The open direction is to find
  exclusions for which every homology input permits a strict saving
  by at least one strategy.
- [PeriodFrame](PeriodFrame.lean) chooses at most twice the degree
  $2p$ Betti number of $X$ in homology samples from one complement.
  The same samples work for all Hodge classes. A nonalgebraic class
  gives a nonzero two-column minor on any spanning list.
- [FrameArithmetic](FrameArithmetic.lean) takes tensor powers of the
  two original columns and applies the rational inverse on the right.
  A common denominator $D$ of that inverse costs $D^{mt}$ at length
  $m$ for a surviving minor of size $t$.
- [FrameCosts](FrameCosts.lean) proves `hodge_iff_frame_savings`.
  For each variety and positive codimension, seek one admissible
  support and finite spanning lists for the two projections and the
  rational Hodge space. Test every Hodge generator against every
  ordered pair of samples. A strict saving in the determinant
  comparison is equivalent to a zero minor. The lists are finite
  once the variety, degree and support are fixed. The theorem gives
  no method yet for finding the required support from Hodge type.
- [PeriodLattice](PeriodLattice.lean) fixes the integer span of a rational
  homology basis. A rational projection preserving this lattice gives
  one rational cycle class realizing all period congruences permitted
  by the observers that lift off every component.
- [IntegralSamples](IntegralSamples.lean) uses at most twice the Betti
  dimension in samples. Their projections generate the intersection of
  the rational joint image with the pair lattice over the integers.
  The lifts may be rational. Scaling a rational frame by a prime can
  destroy this generating property.
- [PrimeProjection](PrimeProjection.lean) proves `one_cycle_all_drops`.
  Fix a class with integral periods. A prime divides every two-column
  period minor on some admissible frame exactly when the class agrees
  modulo that prime with a single chosen rational cycle class.
  The exclusions can vary with the prime.
- [PrimeProducts](PrimeProducts.lean) proves `hodge_iff_prime_products`
  and `hodge_iff_dyadic_drop`. For a fixed basis, clear the input once
  and seek unbounded products of distinct successful primes. With
  control over **every** rational basis on which the class has integral
  periods, it suffices to use the prime two. The proof constructs a
  basis with a unit period from a hypothetical nonalgebraic class.
  Neither criterion constructs the required exclusions from Hodge type.
- [FilteredReadings](FilteredReadings.lean) tests direct reduction of
  the cleared period entries. A counterexample would give a Hodge class
  with representatives for both filtration conditions after division by
  any positive integer $D$. The same inputs that rule out a strict real
  and arithmetic saving give the identity after clearing the length-$m$
  readings by $D^m$. Every field matrix respecting these integer equations
  has rank $2^m$. For positive length there is no such matrix in a
  characteristic dividing $D$. This tests the period entries alone.
  Extra geometric constraints on their construction remain open.
- [PeriodCharacters](PeriodCharacters.lean) derives an exact cyclic
  comparison from one integral period of a hypothetical counterexample.
  At depth $t$ the $2^t$ multiples remain distinct modulo rational
  cycle classes and $2^t$ on one fixed lattice. A complex character
  gives a comparison with value one on a match and zero otherwise.
  Computing the full table by a sum of separated products costs exactly
  $2^t$ terms. A less costly geometric construction remains open.
- [PeriodAgreement](PeriodAgreement.lean) compares the same labels at
  every positive depth $t$. Replacing exact equality by a score of one
  on matches and less than one half on mismatches reduces the separated
  scalar width from $2^t$ to at most $16t$. This is a strict improvement
  for $t$ at least seven. The score is also the rank fraction of a
  diagonal matrix of size $t$. Raising the scores to the power $2t$
  leaves total false score at most $2^{-t}$ per row, but the powered
  scalar table has rank $2^t$ again. The code acts on full labels.
  Its existence gives no geometric bound on access to their digits.
- [SplitPeriods](SplitPeriods.lean) gives the first label as a sum of
  at least $t^2$ dyadic residues and the other label in full. Each
  summand sends a message using independent randomness. To reproduce
  the agreement score in expectation with any decoder valued in
  $[0,1]$, the common alphabet must have more than $2^{t-1}$ symbols
  for $t$ at least 65. Even uniform error at most $1/8$ requires this
  many for $t$ at least 257. A shared random choice of comparison
  lies outside this bound.
- [SharedPeriods](SharedPeriods.lean) uses one common index among $8t$
  choices. Each sender rounds a multiple of its input to one of $8s+1$
  symbols for $s$ summands. Correct sums receive all $8t$ votes.
  Every wrong sum receives fewer than $6t$. Expanding the votes uses
  at most $8t(8s+1)$ separated scalar products, including the common
  index. At $s=t^2$ this beats $2^t$ for every $t$ at least 19.
  For $t$ at least 257, independent messages with a gap of one quarter
  require more than $2^{t-1}$ symbols. These bounds concern the same
  test of equality, with different access to the choice of comparison.
  At positive length, the list of answers across all common choices
  determines each input. The geometric cost of supplying the selected
  answers remains open.
- [PeriodTemplates](PeriodTemplates.lean) tests the full tuple of local
  Fourier factors as scalar operators on a common memory. For $t$ at least
  two and $1 \le s \le t^2+1$, allow arbitrary repeated blocks, one basis
  change, common error codimension at most a $t^{-10}$ fraction and
  Zariski closure. A list shorter than $2^t$ must permit a sum in which
  at least $1/16$ of the total first-frequency dimension lies outside
  the ordinary eigenspaces for the alphabet, counted across the $8t$
  choices. The permitted sums may depend on the input. This leaves open
  templates with that deficit and other realizations of the test.
- [PeriodDimension](PeriodDimension.lean) allows completely arbitrary
  complex templates, including operators with other eigenvalues and
  long Jordan blocks. At every positive length, if the list has fewer
  than $2^t$ types, one allowed sum uses each positive-dimensional type
  at most $r$ times. Thus $m$ is at most $r$ times the sum of the listed
  dimensions. With zero error the list must have at least $2^t$ types.
  With positive relative error at most $t^{-10}$, a shorter list must
  have total dimension at least $t^{10}$. This polynomial lower bound
  still allows subexponential lists of subexponential dimensions.
- [PlanePeriods](PlanePeriods.lean) evaluates the exact test using
  stored point values with reversed sign and totals on selected lines.
  For a prime $8t < q \le 16t$, the array has $q^2$ labels and storage
  uses $q^2+8tq$ cells. At each center all reads are disjoint. One
  comparison per slope gives a product of $8t$ sums of width $8q+1$.
  It implements exact addition of the whole array to a second register.
  Per center and proposed label, the sum of the widths is at most
  $1032t^2$, below $2^t$ for $t \ge 19$. Expanding the product gives
  $(8q+1)^{8t}$ choices before simplification. The local count excludes
  the $2^t$ guesses in each shift. Deriving an affordable geometric
  implementation remains open.
- [PlaneOperators](PlaneOperators.lean) uses these same coefficients
  to compare a matrix translation with exact blocks and one output
  correction in Zariski closure. Suppose all local responses at each
  residue can be approximated simultaneously at relative rank error
  at most $t^{-10}$. For the full addition operation the relative
  correction is at most $98304/t^6$, below one for $t \ge 7$. Each
  stored cell contributes once per center, across all guesses and
  frequencies. This controls the error. The cost of the block
  computation and its geometric construction remain open.
- [PeriodExchange](PeriodExchange.lean) puts all message values in a
  single block diagonal operator and uses it three times to exchange
  the two messages. In the one-sided version a pair of local Fourier
  transforms reverses the middle addition. All memory stays with
  the original controller. The relative rank allowance in the closure
  is at most $294912/t^6$, below one for $t \ge 9$. This still requires
  the local approximation of the previous step.
- [PeriodBlocks](PeriodBlocks.lean) builds a common list for the
  one-sided exchange. Write $C=8tq+q^2$ for the cell count, $m$ for
  the memory dimension per cell, and $d_j$ for the listed local
  dimensions. The controlling side has dimension
  $a=m^C(2^t)^{q^2}$. The total listed dimension is
  $S=(\sum_j d_j)^C$, with every copy retained in the action.
  For each positive integer $h$, one row count $r$ works for all
  permitted choices before taking closure. Each implementation uses
  an interacting register of width $w<(h+1)S$. It satisfies
  $a\le rw$ and $hrw<(h+1)a$. The row coordinate passes through
  unchanged. The output rank allowance is still $294912/t^6$.
  Proving a spectral obstruction to this implementation and obtaining
  the relevant operators from geometry remain open.
- [PeriodWires](PeriodWires.lean) gives an exact expansion of each
  tensor power of exchange under the same local approximation.
  Put $b=(2^t)^{q^2}$ and $n=ab$, so the exchange matrix has $n^2$
  entries. For every $k$, at most $(k+1)^{n^2}$ terms suffice.
  Each term is a scalar times the $k$-th tensor power of one actual
  computation with its correction. The same terms and coefficients
  work for all entries. Each computation uses one table three times,
  with local changes of basis. The correction factors through an
  index of dimension $d$ with $t^{10}d\le 294912t^4 n$.
  The term bound is polynomial in $k$ with the entire format fixed.
  The price of these wires and the geometric construction of small
  local templates remain open.
- [PeriodSpectrum](PeriodSpectrum.lean) removes the polynomial
  interpolation factor at fixed format. Choose one monotone spectral
  point and let $\delta$ be its nonnegative scale. Let $\Delta$ be
  the sum of the two crossed message distances minus the sum of
  the two straight message distances at this point. Write $V$ for
  the spectral value of straight transport, including memory.
  Under the local test, whenever $D>0$ and
  $tq^2\Delta>\delta+\delta\log_2 D$, an actual packed computation
  or its rank correction has value strictly above $DV$. In particular,
  $tq^2\Delta\ge 4$ and $\delta\le 3$ force a value above $5V/4$.
  The memory edge cancels in the excess. It remains in $V$ and in
  the rank budget. The required placement, matching upper bounds
  and a geometric source of small templates are still open.
- [PeriodCorrection](PeriodCorrection.lean) bounds the correction
  by $V$ on a placement satisfying the six-site distance conditions
  in `thirdDistances`. This uses $0<\delta\le 3$, $m\le 2^{kt}$ and
  the sufficient cutoff $t\ge 2^{13k+10}$ for a natural number $k$.
  Under the same local approximation, some three-pass product
  alone must then cost strictly more than $5V/4$. The rank
  correction can no longer account for the excess. A matching
  upper bound for the product, a common placement and the geometric
  construction of small local templates remain open.
- [PeriodWidth](PeriodWidth.lean) turns the three-pass comparison
  into a conditional exponential lower bound. For the same period
  comparison, put $D=\sum_j d_j$, the total dimension of the list
  of local operators. If the memory and depth satisfy the bounds
  above, the relative rank error is at most $t^{-10}$ and a common
  placement exists at $M=tq^2$, then $D^{1093}>2^t$. The placement
  must realize both the correction and the packed passes. The proof
  keeps each row on the controller and sends only the two short
  labels of each pass to the external table. The scalar agreement
  test gives no such operator list. Constructing the placement and
  obtaining a small list from geometry remain open.
- [PeriodRectangle](PeriodRectangle.lean) proves the placement
  conditions from a Euclidean spectral system over the complex numbers.
  The rectangle has width one and height $2\sqrt{M+1}/M$.
  Four controller sites and seven external sites share one price.
  The two diagonals have length $1+2/M$. A walk along both sides
  and across one end bounds the scale by three. Thus any such system
  forces $D^{1093}>2^t$ for the local representations above, without
  separate assumptions on the scale or the paths. The construction
  of a system in the local tensor semiring and the geometric source
  of cheap local representations remain open.
- [PeriodTradeoff](PeriodTradeoff.lean) strengthens the conditional
  dimension bound to $D^{56}>2^t$. It prices the product and rank
  correction separately at one point and adds their values before
  taking logs. The two paths meet at all three tables. Restricting
  to the sites on these paths gives $w\le 21/10$ for $M\ge780$.
  The new estimate uses the original placement hypothesis with
  $M\ge21840$. A Euclidean spectral system supplies this placement
  for the chosen prime at every $t\ge7$.

  Let $A=m^C2^M$ be the full controller dimension. The dimension
  bound holds for the same local approximation whenever
  $39\log A\le M\log(t^6/294912)$. The previous depth and memory
  bounds imply this test. The full comparison keeps every positive
  packing parameter and still applies when this sufficient memory
  test fails. A spectral realization and the geometric construction
  of small operator lists remain open.
- [PeriodSupport](PeriodSupport.lean) keeps only tuples of local types
  permitted by one common message. A type must occur in an allowed
  decomposition of dimension $m$ at its cell. Each tuple contributes
  the product of its dimensions once, including when several messages
  permit it. If $s$ is this sum and $e$ the excluded weight, then
  $s+e=D^C$. At the same placement and rank thresholds as above,
  $s^{28}>2^M$ and hence $D^{56}>2^t$. The improvement in the
  charged weight is exactly $e$, which can be zero.
- [PeriodSelection](PeriodSelection.lean) computes the exact minimum
  compatible weight at zero error and minimizes the joint weight
  over valid support choices at fixed memory and error. The minimizer
  keeps all responses simultaneously in Zariski closure.
- [FilteredSlots](FilteredSlots.lean) retains the two actual filtered
  representatives of every divided class in the period comparison.
  A linear map from a permitted sum that recovers the pair and
  respects every response exists precisely when a permitted block
  has a nonzero common left eigenvector for that response.
  Clearing the denominator preserves this condition.
- [CurvePeriods](CurvePeriods.lean) constructs a single polynomial
  template in joint closure for all the responses. It loses every
  exact filtered readout, even after clearing denominators. The
  dimension of that template makes the construction more expensive
  than direct agreement. A finite alphabet bound also rules out a
  saving by mixing univariate charts with the same degree accounting.
- [BoundaryPeriods](BoundaryPeriods.lean) allows mixtures of arbitrary
  finite register spaces in commutative complex integral domains.
  Even the actual common multiplication loss forces the full charge
  when each retained copy evaluates the entire word and discarded
  copies pay their dimension.
- [CoherentPeriods](CoherentPeriods.lean) proves that the observer
  from a hypothetical counterexample lifts compatibly along each
  nested sequence after a fixed initial exclusion. The arithmetic
  comparison permits a different local correction in every entry.
  The theorem `hodge_iff_repair` uses the full Hodge statement.
- [ConiveauStep](ConiveauStep.lean) isolates the last irreducible
  component needed at a failed increase of support codimension.
- [CleanBoundary](CleanBoundary.lean) removes its singular locus and
  produces a relative cohomology class reading the ambient periods.
- [ConiveauPeriods](ConiveauPeriods.lean) proves `hodge_iff_deeper_drop`
  and prices the same observer at every tensor depth.
- [RelativeCut](RelativeCut.lean) recovers a relative homology class
  on one neighborhood and tests an arbitrary boundary correction.
- [LocalPurity](LocalPurity.lean) proves vanishing on arbitrarily
  small neighborhoods of every point on the selected smooth piece.
- [NeighborhoodPeriods](NeighborhoodPeriods.lean) proves
  `hodge_iff_neighborhood_gluing` and tests the same observer against
  all covering neighborhoods after every deeper deletion.
- [FiniteCarrier](FiniteCarrier.lean) lifts a homology class to a
  finite part of an arbitrary cover.
- [OverlapBoundary](OverlapBoundary.lean) identifies the exact
  kernel on the overlap with a contractible patch.
- [FiniteOverlapPeriods](FiniteOverlapPeriods.lean) proves
  `hodge_iff_finite_overlap` with one shared class across all choices
  of the last patch of a minimum family.
- [ConstrainedOverlap](ConstrainedOverlap.lean) transfers a reading
  on all compatible lifts to the next overlap.
- [PointChains](PointChains.lean) represents a degree-zero class by
  finitely many point classes with one common denominator.
- [PointPeriods](PointPeriods.lean) proves `hodge_iff_point_descent`
  for the same observer and every choice of last patch.
- [RationalFiltration](RationalFiltration.lean) identifies the images
  of the two filtered representatives over the rationals.
- [PeriodDetector](PeriodDetector.lean) finds one complex functional
  for the full rational domain in a fixed degree.
- [DetectorPeriods](DetectorPeriods.lean) proves the signed rank formula
  and `hodge_iff_joint_rank` through the point descent criterion.
- [AnalyticSequence](AnalyticSequence.lean) proves exactness for the
  hypercohomology maps used by the pinned comparison.
- [LowerForms](LowerForms.lean) identifies the terms of the quotient
  below the filtration and the kernel of its projection on cohomology.
- [DelignePeriods](DelignePeriods.lean) lifts every rational Hodge class
  to the mapping fiber of the comparison with that quotient.
- [DeligneFrame](DeligneFrame.lean) computes the maximum size of an
  identity matrix of periods of these lifts modulo algebraic cycles.
- [ReducedPeriods](ReducedPeriods.lean) recovers the same Betti class
  from a class in degree $2p-1$ after quotienting by rational constants.
- [TransitionFibers](TransitionFibers.lean) builds a closed support
  from exceptional values and selects a component detected on it.
- [TransitionSelection](TransitionSelection.lean) bounds the number of
  fibers needed by the codimension of a rational homology image.
- [TransitionSaving](TransitionSaving.lean) uses the selected component
  for a rank-one saving and bounds the remaining Hodge rank.
- [ChartSupport](ChartSupport.lean) moves a cycle in normal coordinates
  to detect one fiber even for connected exceptional regions.
- [TopChart](TopChart.lean) proves the vanishing and injectivity
  needed to glue lifts across the charts of a compact manifold.
- [TopCycles](TopCycles.lean) detects nonzero top-degree observers
  by points and leaves only strictly intermediate codimension.
- [TopPush](TopPush.lean) constructs a detected fiber and restricts
  the remaining Hodge periods to the common kernel of top pushforwards.
- [OpenFiber](OpenFiber.lean) controls the closure of a fiber without
  adding components from the base locus.
- [OpenPush](OpenPush.lean) detects a component using a map on a
  Zariski open and proves independence of the chosen lift.
- [OpenKernel](OpenKernel.lean) bounds the rank remaining after all
  available lifts have been tested.
- [MovingLevels](MovingLevels.lean) chooses independent level shifts to
  obtain codimension at least $p$ on the original variety.
- [LinkBoundary](LinkBoundary.lean) preserves a measurement on the
  overlap under a pointwise approximation and proves it vanishes
  when the measuring map extends over the smaller second patch.
- [LinkSupport](LinkSupport.lean) builds a support for the entire class
  and saves one rank even for a retained observer, under the explicit
  approximation and overlap conditions.
- [ExteriorTests](ExteriorTests.lean) detects homology outside a
  compact set by finitely many point tests chosen from a dense set.
- [LevelTests](LevelTests.lean) selects algebraic levels before any
  observer and carries one boundary through all the tests.
- [MeasuredSupport](MeasuredSupport.lean) computes a component
  correction from a measured lift and bounds the remaining rank.
- [CoordinateProbe](CoordinateProbe.lean) verifies the levels of
  regular sections and the coordinates in the upstream analytic atlas.
- [ProbeTransition](ProbeTransition.lean) uses a finite family of
  tuples jointly and counts the independent recovered directions.
- [DenseOverlap](DenseOverlap.lean) tests the original finite
  witnesses in positive stratum codimension. It also determines
  when the earlier open can be shrunk to separate an obstacle
  without losing the unit period.
- [AnalyticMovement](AnalyticMovement.lean) moves homology classes
  inside an analytic open using local relative vanishing.
- [AnalyticRefinement](AnalyticRefinement.lean) preserves a specified
  lift when an algebraic cut meets the omitted set in sufficient codimension.
- [ProperLevels](ProperLevels.lean) chooses a tuple level satisfying both
  codimension bounds on the projective variety.
- [LocalMeasurements](LocalMeasurements.lean) proves that the lift
  determines its overlap boundary uniquely by excision.
- [WitnessSupport](WitnessSupport.lean) extracts an algebraic component
  from a nonzero exterior reading. A finite selection of levels covers
  every observer with such a reading in a given homology subspace.
- [LocalCrossing](LocalCrossing.lean) proves that a smooth stratum
  of positive complex codimension cannot disconnect a connected
  analytic open in the current domain.
- [ChartEscape](ChartEscape.lean) varies a coordinate omitted by a
  projection to reach outside a smaller chart ball.
- [BarrierTest](BarrierTest.lean) proves vanishing for these projections
  after shrinking the earlier patch, including on the matched unit lift.
- [CutRetraction](CutRetraction.lean) splits the difference between
  a cycle and its image across two opens.
- [LocalRetraction](LocalRetraction.lean) glues the comparison in each
  degree using a finite carrier for the given cycle.
- [FiberSlices](FiberSlices.lean) reduces a product test to its slices
  when the normal factor has no lower positive homology.
- [RoundLink](RoundLink.lean) proves joint detection by both projections
  in the first possible positive normal degree.
- [TubeBoundary](TubeBoundary.lean) proves that the normal coordinate
  detects every nonzero matched boundary on a tube.
- [TubeTransition](TubeTransition.lean) uses a uniform approximation on
  the overlap to choose one level before any observer.
- [TubeCost](TubeCost.lean) constructs the support, prices the component
  and compares the resulting class with the remaining Hodge rank.
- [TubeSlice](TubeSlice.lean) and [SphereTest](SphereTest.lean)
  move a matched boundary to one normal sphere and test shifts there.
- [SphereCut](SphereCut.lean) rules out Zariski lifts of a surviving
  unit. [SphereCost](SphereCost.lean) builds the support and applies
  the rank bound under the weaker approximation condition.
- [ScalarCollar](ScalarCollar.lean) and [CircleClamp](CircleClamp.lean)
  move the overlap while retaining its other coordinates.
- [StratumCut](StratumCut.lean) cuts a stratum by one scalar level.
  [PhaseSection](PhaseSection.lean) and [PhaseMargin](PhaseMargin.lean)
  construct the equation by convex separation.
- [CircleDescent](CircleDescent.lean) proves the strict rank drop and
  identifies the convex obstruction for a surviving unit.
- [BoundaryRatios](BoundaryRatios.lean) forms the algebra of bounded
  regular quotients on the marked circles.
- [CompactReadings](CompactReadings.lean) recovers the phase from
  pairwise separation on the compactification.
- [ProductCut](ProductCut.lean) extends a quotient across the patch
  with the zero set of a single regular product.
- [RatioCollision](RatioCollision.lean) converts the quotient into a
  deeper support or finds a pair invisible to all the readings.
- [BoundaryPair](BoundaryPair.lean) realizes the pair on compact
  boundaries and proves a positive conjugate approximation gap on
  an affine chart.
- [PhaseQuotient](PhaseQuotient.lean) combines these tests with the
  original circle construction through the Hodge descent.
- [MovingPatch](MovingPatch.lean) deduces vanishing on the moving
  patch from vanishing on the other patch.
- [SliceRank](SliceRank.lean) prices simultaneous evaluations on a
  set and produces one regular equation from a dimension loss.
- [SliceSupport](SliceSupport.lean) constructs the deeper support
  from a cheaper decoder on just one interior level.
- [SliceDescent](SliceDescent.lean) proves the exact cost of every
  level on a surviving unit and applies it in the Hodge descent.
- [QuietCarrier](QuietCarrier.lean) constructs a maximal analytic open
  on which the period vanishes.
- [ThinCarrier](ThinCarrier.lean) proves that the remaining set has
  empty relative interior in the stratum.
- [CarrierCut](CarrierCut.lean) combines local algebraic cuts into
  a global support and removes the original unit.
- [CarrierPrice](CarrierPrice.lean) computes exact local evaluation
  costs for arbitrary regular sections at a common point.
- [CarrierProducts](CarrierProducts.lean) constructs interpolation
  products in an affine chart at that point.
- [CarrierPowers](CarrierPowers.lean) proves the rank and inverse
  coefficient bounds for their powers.
- [CarrierObserver](CarrierObserver.lean) chooses one normalized
  rational observer represented at every scale.
- [CarrierDescent](CarrierDescent.lean) derives all these obstructions
  from a hypothetical failure of the pinned Hodge conjecture.
- [JointLocalization](JointLocalization.lean) fixes an observer
  across simultaneous shrinkings and algebraic deletions.
- [LocalExcision](LocalExcision.lean) retains a smaller overlap
  cycle with a prescribed ambient lift.
- [PoleReadings](PoleReadings.lean) finds opposite cycles that
  defeat every decoder of a finite family of local measurements.
- [SectionLinks](SectionLinks.lean) checks this hypothesis for
  regular tuples avoiding finitely many values on the overlap.
- [TransitionClass](TransitionClass.lean) constructs a rational
  cohomology class on the overlap and tests its restrictions.
- [TransitionCut](TransitionCut.lean) turns local transition data
  into an algebraic cut and a strict drop on the open.
- [JointObstruction](JointObstruction.lean) derives the joint
  obstruction on one observer from failure of the full conjecture.
- [LinkRecovery](LinkRecovery.lean) prices recovery on arbitrary
  collections under finite control of the output at zero.
- [CoordinateAction](CoordinateAction.lean) bounds the number of
  exceptional levels from approximate coordinate multiplication.
- [LinkSpectrum](LinkSpectrum.lean) uses those levels to construct
  the support and prove the rank drop under the local estimate.
- [GermPeriods](GermPeriods.lean) and [ConstantDescent](ConstantDescent.lean)
  identify the rational ambiguity and test coordinate multiplication.
- [GermRank](GermRank.lean) and [CoupledLinks](CoupledLinks.lean)
  bound the rank of centered readings and apply the two-error comparison.
- [ActionCosts](ActionCosts.lean) and [GermSupport](GermSupport.lean)
  construct a scalar action and a support under that comparison.
- [ConstantAxis](ConstantAxis.lean) and [RationalProbes](RationalProbes.lean)
  compare complex constants with the actual rational germ map.
- [FreeReaders](FreeReaders.lean) and [GermCalibration](GermCalibration.lean)
  determine how much an unrestricted calibrated reader can encode.
- [SharpSamples](SharpSamples.lean) and [SharpRecovery](SharpRecovery.lean)
  center the unit lifts and test recovery of one level at a time.
- [LiftRelations](LiftRelations.lean) and [OddPivot](OddPivot.lean)
  extract an odd coefficient in a relation among normalized lifts.
- [MarkedCharge](MarkedCharge.lean) and [FoldCharges](FoldCharges.lean)
  price a signed measurement and recover all columns from one repeated level.
- [MarkedSupport](MarkedSupport.lean) and [LevelTransport](LevelTransport.lean)
  give the support criterion and a geometric consequence of failure.
- [OpenIntersection](OpenIntersection.lean) and [PatchLift](PatchLift.lean)
  realize the fixed transition lifts on smaller open sets.
- [LocalDifference](LocalDifference.lean) and [WindowCut](WindowCut.lean)
  give relative cohomology readings on separated patches.
- [LocalTransfer](LocalTransfer.lean) and [TransferBoundary](TransferBoundary.lean)
  measure the relative boundaries forced by a failed support step.
- [AnnularLift](AnnularLift.lean) and [SeparatedBands](SeparatedBands.lean)
  keep one ambient observer on arbitrarily many disjoint annuli.
- [BandBoundary](BandBoundary.lean) and [FilteredBands](FilteredBands.lean)
  read arbitrary selections on the same union.
- [BandCost](BandCost.lean) and [AnnularSupport](AnnularSupport.lean)
  bound the reconstruction cost and give a support test on that union.
- [OpenPeriodExt](OpenPeriodExt.lean) and [DerivedOpen](DerivedOpen.lean)
  compare singular periods with restriction of the analytic input.
- [OpenPrimitive](OpenPrimitive.lean) and [PrimitiveSupport](PrimitiveSupport.lean)
  construct lower-form lifts and compare them on the overlap.
- [PrimitiveBand](PrimitiveBand.lean) and [AnalyticCarrier](AnalyticCarrier.lean)
  test the rational remainder on each band and give a support criterion.
- [FilteredTransition](FilteredTransition.lean) and
  [FilteredCorrection](FilteredCorrection.lean) recover the rational
  obstruction after arbitrary complex corrections.
- [FilteredAnnulus](FilteredAnnulus.lean) and [FilteredCarrier](FilteredCarrier.lean)
  test the same observer for all sufficiently small inner radii.
- [PrimitiveGerm](PrimitiveGerm.lean) and [LowerTransition](LowerTransition.lean)
  remove the chart primitive by shrinking once and compute the signed
  reading on every smaller overlap.
- [FilteredBoundary](FilteredBoundary.lean), [PrimitiveBoundary](PrimitiveBoundary.lean)
  and [SideObstruction](SideObstruction.lean) test a complex match
  against one connecting class on the union.
- [GermCarrier](GermCarrier.lean) applies this test on the actual
  annuli of the Hodge obstruction.
- [RelativeLower](RelativeLower.lean) realizes a lower lift that vanishes on an overlap.
- [RelativeCorrection](RelativeCorrection.lean) constructs a common de Rham correction after shrinking.
- [FilteredLocus](FilteredLocus.lean) keeps one filtered lift under further restrictions.
- [TransitionLoci](TransitionLoci.lean) computes the exceptional set by two analytic tests.
- [LocusSupport](LocusSupport.lean) builds the least deletion for the chosen open and proves a rank drop.
- [LocusRank](LocusRank.lean) prices the deletion and a single locus on the Hodge obstruction.
- [QuietFamily](QuietFamily.lean) permits a different proper cut for each finite collection of opens.
- [CutImage](CutImage.lean) attains the common ambient image after all admissible cuts.
- [FixedCharge](FixedCharge.lean) chooses one period-one observer before the neighborhoods.
- [TwoSidedCharge](TwoSidedCharge.lean) allows cuts on both opens and turns exclusion into deeper support.
- [CutTransition](CutTransition.lean) restricts the same transition and filtered lift through later cuts.
- [CutObstruction](CutObstruction.lean) tracks one observer through the analytic and arithmetic tests.
- [OpenReading](OpenReading.lean) identifies equal periods after different cuts.
- [CutReading](CutReading.lean) extends the prescribed evaluations additively.
- [OverlapReading](OverlapReading.lean) computes the boundary of the actual transition with its sign.
- [ReturnedReading](ReturnedReading.lean) evaluates the rational return and kills later splittings.
- [LowerSeparation](LowerSeparation.lean) separates the lower and filtered contributions at one reading.
- [ReadingObstruction](ReadingObstruction.lean) applies the exact unit sum to the Hodge failure input.
- [PatchSingular](PatchSingular.lean) compares the empty pair on each analytic open with relative singular cohomology.
- [PatchEvaluation](PatchEvaluation.lean) computes how integration changes under restriction.
- [ArrowEvaluation](ArrowEvaluation.lean) integrates a degree $2p$ arrow on an actual rational homology class.
- [JointRepresentative](JointRepresentative.lean) realizes a finite space of readings on one lift of the observer.
- [CutRepresentative](CutRepresentative.lean) bounds the dimension of changes at fixed ambient image.
- [GeometricReading](GeometricReading.lean) uses one lift for both terms of the Hodge transition.
- [BoundaryRestriction](BoundaryRestriction.lean) proves vanishing of the integrated boundary on both opens.
- [MatchedEvaluation](MatchedEvaluation.lean) recovers both values from matched overlap cycles after deletion.
- [CompactBoundary](CompactBoundary.lean) places a matched cycle inside a relatively compact open.
- [CompactLink](CompactLink.lean) proves maximal pointwise separation from a detecting map.
- [LevelBoundary](LevelBoundary.lean) selects algebraic levels and retains the signed readings on one cycle.
- [LevelObstruction](LevelObstruction.lean) applies the compact test to the Hodge failure statement.
- [ChartWindows](ChartWindows.lean) covers the compact coordinate image by finitely many balls with room to perturb.
- [RegularEmbedding](RegularEmbedding.lean) constructs a regular tuple and a continuous return on the union of balls.
- [PerturbedChart](PerturbedChart.lean) preserves the homology map throughout the positive error radius.
- [CompactDetector](CompactDetector.lean) recovers every degree and every linear reading through one map.
- [RegularTransition](RegularTransition.lean) recovers both terms on the same nonzero coordinate image.
- [ChartDetection](ChartDetection.lean) chooses the chart before the old quiet open and constructs the detector.
- [DyadicChartNet](DyadicChartNet.lean) rounds all chart coordinates at a common binary scale and minimizes the cover size.
- [NerveWeights](NerveWeights.lean) encodes the carrier continuously in the resulting finite nerve.
- [NerveReturn](NerveReturn.lean) maps every face back inside the original chart window.
- [NerveRecovery](NerveRecovery.lean) recovers the inclusion in every degree for every subordinate encoder.
- [NerveTransition](NerveTransition.lean) preserves both signed readings on a nonzero class in the nerve.
- [NerveDetection](NerveDetection.lean) constructs the finite detector from Hodge failure.
- [PersistentDirections](PersistentDirections.lean) takes the image of all surviving classes modulo classes from either open.
- [OverlapProjection](OverlapProjection.lean) chooses one linear measurement before deleting any further sets.
- [CommonCarrier](CommonCarrier.lean) carries a finite-dimensional family and an earlier witness in one compact closure.
- [PersistentCarrier](PersistentCarrier.lean) lifts the fixed quotient through genuine matched boundaries after deletion.
- [SharedNerve](SharedNerve.lean) puts the signed witness inside a split injection of the whole quotient.
- [SharedDetection](SharedDetection.lean) applies the shared construction at depth $k+1$ under Hodge failure.
- [AmbientReadout](AmbientReadout.lean) descends the period to a fixed finite-dimensional relative image.
- [NaturalReadout](NaturalReadout.lean) measures overlap cycles compatibly on all contractible charts.
- [LocalDirections](LocalDirections.lean) stabilizes the measured subspace under shrinking neighborhoods.
- [StableCharges](StableCharges.lean) lifts the same ambient class on both sides of a nearby pair of centers.
- [ScalarMultiplication](ScalarMultiplication.lean) cancels shared data and applies the two-error bound to paired readers.
- [ScalarAtlas](ScalarAtlas.lean) constructs the scalar action or separated level tests with exact cost.
- [SupportTransfer](SupportTransfer.lean) transports such an observer
  between varieties that can have different dimensions and codimensions.
  A rational linear map on the 2-adic cohomology spaces must take
  each kernel of restriction on the second variety into some kernel
  of restriction on the first. One rational observer on the second
  variety then recovers the original evaluation on every matching
  pair of rational classes.

  For conjugates, `algebraic_of_conjugate_squares` needs commuting
  restrictions on the open complements for the inverse comparison.
  No equality of normalized fundamental classes is required.
  `not_hodge_forces_transport` propagates the tensor obstruction to
  every such comparison. Constructing the geometric maps and forcing
  a strict rank gain remain open.
- [PeriodRecovery](PeriodRecovery.lean) identifies rational sheaf
  cohomology with the rational dual of singular homology and computes
  each component functional using relative homology. A class is
  algebraic exactly when a fixed finite selection of component
  functionals detects every homology class on which its period is
  nonzero. It also proves the equivalent finite ATG comparison criterion
  and a uniform cost obstruction under failure of recovery. Neither
  criterion assumes a finite Betti number.
- [PeriodSpecialization](PeriodSpecialization.lean) specializes the
  span of periods from nearby fibers under a closed parameter map and
  a locally constant marking of cycle periods. If a rational class at
  the center is nonalgebraic, one rational observation separates all
  residual labels above fixed real and dyadic thresholds. A stronger
  dyadic threshold forces a linear lower bound on each observed
  remainder. The converse test allows the parameter space to depend
  on the observer and both precisions. Constructing the required
  families with a saving remains open.
- [AdelicSpecialization](AdelicSpecialization.lean) tests marked
  periods over arbitrary number fields. With one shared algebraic
  integer and independent complex rescalings at infinity, a strict
  scalar saving is equivalent to one nonzero observed cycle period.
  Closedness of the parameter map and openness of that observer's
  zero set suffice to specialize from a designated subset of fibers.
  Realizing a saving for every normalized observer remains open.

These equivalences leave the rational Hodge conjecture open.

## Distance to the Hodge implication

Compared with [e9699aa](https://github.com/kimihiro64/hodge-tensor/commit/e9699aa4d82928e4afd857fb12e54453992ec1a6),
one vector measurement now works across all contractible charts for
a fixed maximal quiet open. Near any center, each exceptional point
can share an **actual ambient class of period one** with the center.
This lets us cancel even nonlinear functions of that class before
estimating rank. Each row may use its own reference reader.

For $n$ separated levels forced by Hodge failure, the minimum number
of reduced analytic germ generators in this exact test is **$n$**.
The earlier construction had no matching price for these paired tests.
Closing the exact comparison by this route would require at most $n-1$
for some positive $n$, a shortfall of one generator. The separate
two-error comparison below includes the denominator and precision.

At depth $k+1$ the guaranteed **ambient** rank saving stays **0 of 1**.
The cut still requires a cheaper construction on the actual Hodge data.
The full rank gap is unmeasured for $0<p<d=\dim X$ with the upper
bound by the rank of the silent periods. It remains zero for positive
$p\ge d$. The separate chart excess stays $d-p$ in the interior
and the plane excess stays $27M$ bits.

### One complex value and the rational rank still needed

Fix a smooth projective integral complex variety and $p>0$. Let
$V$ be its rational Betti cohomology in degree $2p$, $H$ the Hodge
subspace and $A$ the span of algebraic cycle classes in $V$.

[RationalFiltration](RationalFiltration.lean) proves that conjugation
fixes the comparison image of every rational class. Thus the two
filtered lifts have equal images. [PeriodDetector](PeriodDetector.lean)
constructs a single complex linear form on de Rham cohomology that
vanishes on the entire filtration step $F^p$. Its restriction $P$
along the rational comparison satisfies

$$
P:V\to\mathbb C,\qquad \ker P=H.
$$

### A finite choice for each merge

Write $d=\dim_{\mathbb Q} V$. For any two rational-linear readings
$f,g:V\to\mathbb C$, the
[coefficient theorem](../LegendreTensor/Mathlib/LinearAlgebra/CyclotomicSeparation.lean)
gives an index $0\le j<\max(1,2d)$ such that, simultaneously for all
$v\in V$,

$$
f(v)+\zeta_j g(v)=0\quad\Longleftrightarrow\quad f(v)=g(v)=0,
\qquad \zeta_j=\exp(2\pi i/2^{j+2}).
$$

The theorem gives the forward implication. The reverse follows by
substitution. A failed coefficient adds an independent
condition on pairs of readings. A linear map over the preceding
field preserves all earlier cancellations and breaks the new one.
The original nonzero pair still satisfies every condition. This
bounds the number of failures in a space of complex dimension $2d$.

The detector proof uses this finite list when shrinking the rational
kernel. The field degree of $\zeta_j$ is $2^{j+1}$. The proof gives
no height bound on the starting forms or effective test for exact
cancellation. It still uses linear separation and a minimum kernel.

### What remains after the merge

Define $J(v)=(P(v),v+A)$. [DetectorPeriods](DetectorPeriods.lean)
proves the signed identity `detector_gap`

$$
\dim_{\mathbb Q} J(V)-\dim_{\mathbb Q} P(V)
=\dim_{\mathbb Q} H-\dim_{\mathbb Q}(H\cap A).
$$

`hodge_iff_joint_rank` requires the left side to be at most
zero for one such form in every positive codimension on every
variety. A rational-linear section on the image of $P$ exists
unconditionally. The residual lies in $H$. Showing that one section
recovers every period with no strict local saving remains open.
This is where the proof needs algebraicity of the residual. The
reverse implication uses the same unit observer from point descent.

| Test on the same inputs | Parent | This revision | Required |
| --- | --- | --- | --- |
| Uniform proof of a nonpositive signed rank difference | Open | Open | Required for all inputs |
| Strict rank units saved in the identity construction | 0 | 0 | At least 1 |
| Excess for the exhibited plane weight | $27M$ bits | $27M$ bits | At most 0 |

One complex value can carry many rationally independent coordinates.
Neither the number of complex outputs nor a choice of section
supplies a rank saving. The local and plane comparisons below are
separate sufficient tests, with their own hypotheses.

### Unconditional support in top degree

Let $D=\dim X$. For every $p>0$ with $D\le p$ the exact signed rank
difference above is **zero**. This part of the reduction requires no
chosen projection, chart cover, overlap functional or support.
For the full statement, [TopCycles](TopCycles.lean) proves
**hodge_iff_interior**. Its remaining task is to prove the same
strict local saving for every normalized reduced pair with

$$
0<p<D.
$$

At $p=D>0$, take any nonzero rational homology class $x$ in degree
$2D$. The proof finds an actual complex point and a component of
the identity fiber over it whose period $a$ on $x$ is nonzero.
The correction with coefficient $1/a$ has paid rank zero, no
approximation error and margin $\log 2$. Applying the lift test to
every observer proves that **all** rational Betti classes in this
degree are in the cycle span. For $p>D$ the observer itself must
be zero, so there are no normalized pairs.

| Fixed input with $p>0$ | At 01ee270 | This revision |
| --- | --- | --- |
| $p=D$, given only a normalized pair | Point construction required a chart condition | One point suffices |
| Paid rank for this pair at size one | 1 for the identity | 0 |
| $p>D$, existence of a unit observer | No exclusion from the chart test alone | Impossible |
| Signed gap for $p\ge D$ | Chart test conditional | Exactly 0 |
| Uniform bound of 0 for $0<p<D$ | Open | Open |

[TopChart](TopChart.lean) proves that the complement of any compact
subset of real $n$-space has zero rational homology in every positive
degree at least $n$. The proof first expands radially about a point of
a compact convex set. The motion stays in the complement and ends
in a map factoring through punctured space. Mayer–Vietoris then handles
finite unions of compact convex sets. Finite carriers of singular
homology classes pass the result to arbitrary compact sets.

On a compact manifold this vanishing makes inclusion of an open set
injective on top homology if the omitted set fits in a chart. Choose
a finite cover by interiors of closed chart neighborhoods. If $x$
could avoid every one of the closed neighborhoods, the lifts would
glue to a lift on the empty open. Thus at least one neighborhood
blocks $x$. The radial motion of [ChartSupport](ChartSupport.lean)
now detects a point in this chart. In higher degrees the connecting
class on the overlap vanishes too, contradicting the obstruction.

For $p<D$ the chart argument would need vanishing in degree $2p$,
while the Euclidean estimate starts at $2D$. The difference is
$2(D-p)$ degrees. This is a limitation of this argument. The general
algebraicity question remains open.

### Top-degree detection in intermediate codimension

[TopPush](TopPush.lean) applies the point construction to the same
observer in any strictly intermediate codimension. For $0<p<D$, let

$$
W=\bigcap_{f:X\to Y}\ker\left(f_*:H_{2p}(X,\mathbb Q)\to H_{2p}(Y,\mathbb Q)\right),
$$

where $f$ ranges over flat algebraic maps to smooth projective
integral complex varieties of dimension $p$. No choice of analytic
patch enters the test.

If $x$ is outside $W$, choose a map with $f_*x\ne0$. The top-degree
theorem supplies a point $y$ whose class detects $f_*x$. Pulling its
supported class back gives a nonzero reading on $x$ supported on the
actual fiber over $y$. Flatness gives codimension at least $p$.
The proof finds a codimension-$p$ component in this fiber with period
$a\ne0$ on $x$. Its coefficient $1/a$ realizes the unit correction,
independently of how many other maps could detect the same observer.

| Normalized observer in intermediate codimension | At 9e1d767 | This revision |
| --- | --- | --- |
| Nonzero top pushforward, no chart supplied | Identity costs rank 1 | One fiber, one component, rank 0 |
| Margin at size one in this case | 0 for the identity | $\log 2$ |
| Uniform strict saving in the common kernel | Open | Open |

For the full signed comparison, restrict the periods of $H$ to $W$
and call the resulting linear map $R:H\to W^*$. For $h=\dim H$ and
$g=\dim J(V)-\dim P(V)$, the theorem **push_gap** gives

$$
g\le\mathrm{rank}(R),\qquad
\mathrm{rank}(R)+\dim\ker R=h.
$$

Every observer in a Deligne frame belongs to $W$. The restricted
periods still pair as the identity with those observers, so the size
of the frame is bounded by this single rank. The proof requires no
independence among the maps $f$. We have no uniform positive lower
bound on $\dim\ker R$. In particular this estimate can still give
$g\le h$.

The parent criterion **hodge_iff_push_kernel** asks for a
strict saving on every normalized reduced pair with $0<p<D$ and
$x\in W$. The fiber construction makes no assertion that such an
observer is absent.

### Detection on a Zariski open

Take an observer $x\in W$, so every global flat map in the previous
test sends it to zero. We can now use any morphism on a Zariski open.
The target $Y$ is again smooth, projective and integral of dimension $p$.

Write $O=X\setminus A$ for a Zariski open, $j:O\to X$ for the inclusion
and $f:O\to Y$ for the map. Suppose there is a class $u$ in rational
homology of degree $2p$ on $O$ satisfying

$$
j_*u=x,\qquad f_*u\ne0.
$$

[OpenPush](OpenPush.lean) selects one point $t$ **before choosing
any observer**. The fiber over $t$ has codimension at least $p$ on
$O$. For every lift satisfying the test, the proof finds a detecting
component of codimension $p$ in the algebraic closure of $f^{-1}(t)$.
The component may depend on the lift.
[OpenFiber](OpenFiber.lean) proves that every point of that exact
codimension in the closure comes from the original fiber, so the
component meets $O$. The proof imposes no codimension bound on
$A$ when the lift is available. It works even when the map is
undefined on a divisor.

The reason one fiber suffices is that the set of points an observer
can avoid in the target is both open and closed. A radial motion
inside a chart transports avoidance in both directions. The target
is connected, and a nonzero top-degree observer must detect at least
one point. It therefore detects every point. We can use the point
selected by the dimension argument even if other fibers have excess
dimension.

If $x$ could avoid the closure of this fiber, the refinement theorem
would move the specified $u$ off the fiber while preserving its class
on $O$. Then $f_*u$ could avoid $t$, contradicting the point test.
In particular two lifts of $x$ on $O$ give the same pushforward.
The construction takes one component with coefficient $1/a$, where
$a$ is its period on $x$. There is no height or degree bound.

| Same input in $W$ | At 251f891 | With a nonzero open push |
| --- | --- | --- |
| Paid rank at size one | 1 for the identity | 0 |
| Approximation error | 0 | 0 |
| Margin at size one | 0 | $\log 2$ |
| Additional support taken from the base locus | No such test | None |

[OpenKernel](OpenKernel.lean) retains those $x\in W$ for which every
available lift has zero pushforward on every such open. An open with
no lift gives no information about $x$. Since the domains vary, take
the rational span $S$ of the retained observers. Write $R_S$ for the
Hodge periods restricted to $S$. The theorem **open_gap** proves

$$
g\le\mathrm{rank}(R_S)\le\mathrm{rank}(R).
$$

Here $R$ is the previous restriction to $W$. The first inequality
uses the same observers in the maximal Deligne frame. The second
uses $S\subseteq W$.

The theorem **transition_cut** gives a sufficient condition for a
strict improvement. Take an overlap reading as below for $v=\partial e$,
and an $x\in W$ reading one on $v$. Suppose that all of $W$ lifts to
$O$, and that for each lift with $j_*u\in W$,

$$
f_*u=0\quad\Longrightarrow\quad j_*u\in I(U),
$$

where $U$ is the first analytic patch. The lifting condition holds
automatically for $\mathrm{codim}(A)\ge p+1$. Under these conditions
the full class $v$ is algebraic, one component corrects $x$, and

$$
\mathrm{rank}(R_S)+1\le\mathrm{rank}(R).
$$

The improvement is conditional. No proof supplies such a map and
motion for all normalized transitions. The reverse direction of
**hodge_iff_unobserved** still requires a saving for every retained
unit observer in strictly intermediate codimension. The new bound can
still equal the old one.

### Constructing support from a map on the overlap

Take a normalized pair $v=\partial e$, $x$ with $\langle v,x\rangle=1$.
This construction applies even if $x$ passes every open pushforward
test above. It uses the following additional analytic data.

* Two analytic opens $U,V$ cover the complement of an algebraic set
  of codimension at least $p+1$.
* A continuous map $g$ from the overlap into punctured complex
  $p$-space gives the transition reading. More precisely, a single
  rational functional $L$ on the degree $2p-1$ homology of that
  punctured space satisfies $L(g_*z)=\langle v,d\rangle$ for every
  matched overlap cycle $z$ and union class $d$ mapped into $X$.
* A continuous tuple $r$ on $V$ has algebraic scalar levels. For
  each coordinate and value, its level set on $V$ is the trace of
  some closed algebraic set of $X$. The inputs include no
  codimension estimate on those sets.

For each coordinate choose an infinite set of allowed complex
shifts. The precision required by **linkApprox** is

$$
\lVert r(y)-a-g(y)\rVert < \lVert g(y)\rVert
$$

for every overlap point $y$ and every tuple $a$ from those sets.
The norm is the maximum of the coordinate norms. A straight line
between $g$ and $r-a$ misses zero, preserving the homology reading.

[MovingLevels](MovingLevels.lean) selects one tuple $a$ and a closed
algebraic set $Z$ of codimension at least $p$ containing the level
$r=a$ on $V$. At each step an irreducible piece meeting $V$ can
be contained in a scalar level for at most one value. The proof
excludes finitely many values at that step. It imposes no bound
on the number of components or the degree of $Z$.

On the part of $V$ outside $Z$, the shifted tuple gives a map
to punctured space. [LinkBoundary](LinkBoundary.lean) cuts a class
carried off $Z$ down to a relative cycle on this smaller patch.
Its boundary dies on that patch, so the extended map reads zero.
The codimension $p+1$ exception can be avoided at the same time
as $Z$. Thus **link_support** produces a rational class supported
on $Z$ mapping to the original $v$.

[LinkSupport](LinkSupport.lean) takes a component with period
$b\ne0$ on $x$ and uses coefficient $1/b$. If $x$ was retained,
its unit period also witnesses a strict increase from the kernel
of $R_S$ to the kernel of the map from $H$ to $V_{\mathrm{Betti}}/A$,
where $A$ denotes the cycle span. For $g_{\mathrm{rank}}$ the signed
rank difference above, the new inequality is

$$
g_{\mathrm{rank}}+1\le\mathrm{rank}(R_S).
$$

| Same retained pair with these data | At 9b4d0fc | Link construction |
| --- | --- | --- |
| Upper bound on the signed gap from the residual test | $\mathrm{rank}(R_S)$ | $\mathrm{rank}(R_S)-1$ |
| Paid rank for this observer at size one | 1 for the identity | 0 |
| Arithmetic errors | Both zero | Both zero |
| Margin at size one | 0 | $\log 2$ |

The one-component correction recovers the scalar reading. The
full support can have several components. The construction gives
no height bound on $1/b$. The open input to **hodge_of_links** is
to produce these data for every retained unit pair in strictly
intermediate codimension. No uniform supply is proved.

### Several measurements of one transition

Let $S$ be the span of the observers retained by the open
pushforward test and let $R_S$ restrict Hodge periods to $S$.
Consider two analytic opens $U,V$ and a tuple
$q:V\to\mathbb C^p$ of regular functions on a Zariski neighborhood
of $V$. Take a compact set $K$ in the coordinate space with

$$
K\cap\overline{q(U\cap V)}=\varnothing.
$$

The bar here means closure in the usual complex topology.
For a matched overlap cycle $z$ and union class $d$, measure

$$
q_*z\in H_{2p-1}(\mathbb C^p\setminus K,\mathbb Q).
$$

**Constructing the algebraic levels.**
[CoordinateProbe](CoordinateProbe.lean) builds these tuples by
evaluating regular sections. For a section $s$ and scalar $a$, the
level on $V$ is the trace of the complement of the principal open
of $s-a$. In particular any selection of coordinates in the pinned
analytic atlas has this property. The statement applies to every
analytic open contained in the chart source.

[LevelTests](LevelTests.lean) proves that levels whose Zariski
closures in $X$ have codimension at least $p$ are dense in the
coordinate target, using **select_levels** on products of small
balls. [ExteriorTests](ExteriorTests.lean) covers $K$ by finitely
many balls centered at such values, with the closed balls missing
the overlap image. They work for all cycles simultaneously.
Radial expansion turns vanishing at a center into vanishing outside
the corresponding ball. Mayer–Vietoris combines the tests because
the top homology of the complement of a compact subset of real
$2p$-space vanishes. This uses the dimension of the coordinate
space even when $p$ is strictly smaller than the dimension of $X$.

**Joint condition.** Suppose $U\cup V$ contains the complement of
a closed algebraic subset of codimension at least $p+1$. Choose
finitely many tuples $q_i$ and obstacles $K_i$ as above. On every
matched pair require

$$
\bigl((q_i)_* z=0\text{ for all }i\bigr)
\quad\Longrightarrow\quad
\langle v,d\rangle=0.
$$

Here the pairing uses the image of $d$ in $X$. No functional on a
punctured space or pointwise approximation is required by this
condition. For each tuple take the finitely many selected levels,
and let $Z$ be the union of their Zariski closures. The theorem
**joint_measure** cuts any lift carried off $Z$ down to one
relative cycle whose boundary vanishes in every target exterior.
The same boundary works for every tuple. Thus **joint_support**
constructs a class on $Z$ mapping to $v$.

One way to prove the condition is a sum of overlap readings through
punctured spaces. In **probes_of_sum** each term can use an arbitrary
continuous map $H_i$ from the target exterior to punctured complex
$p$-space. For a link $g_i$ the sufficient tolerance on the overlap is

$$
\lVert H_i(q_i(y))-g_i(y)\rVert < \lVert g_i(y)\rVert.
$$

There is no approximation requirement on the raw coordinates or
on shifted versions of them. The sum must give the period on every
matched pair. A single term can miss some directions.

**Cost and gap.** For the signed gap $g$ above let $P$ be the
rational span of the $R_S(v)$ for reduced classes having the joint
data. The theorem **probe_gap** gives

$$
g+\dim_{\mathbb Q}P\le\mathrm{rank}(R_S).
$$

The quotient class modulo algebraic cycles is determined by the
residual measurement. The recovered directions lie in the kernel
of this map. Only their independent dimension is subtracted.
For a unit reading on an observer retained in $S$, **probe_repair**
extracts a component with nonzero period $b$ from the support and
uses coefficient $1/b$.

| Same retained unit pair with joint data | At d0d0b0e, using the residual bound | Joint construction |
| --- | --- | --- |
| Upper bound on the signed gap | $\mathrm{rank}(R_S)$ | $\mathrm{rank}(R_S)-\dim_{\mathbb Q}P$ |
| Guaranteed independent recovered directions from this pair | No joint test | At least 1 |
| Paid rank at size one | 1 for the identity | 0 |
| Real and divisible errors | Both zero | Both zero |
| Margin at size one | 0 | $\log 2$ |

The earlier one-link bound still applies under its own hypotheses.
The two savings cannot simply be added. No uniform positive lower
bound on $\dim_{\mathbb Q}P$ is established. The number of balls,
algebraic degrees and coefficient heights are unbounded by this proof.

**A test on one lift.** [MeasuredSupport](MeasuredSupport.lean)
also handles a single observer $x$ with a lift $u$ on a Zariski
open inside $U\cup V$. The complement of that open can have any
codimension. It suffices that one tuple with algebraic scalar levels
give a nonzero exterior reading on every boundary matched to that
lift. The resulting component corrects $x$. The theorem
**measured_gap** bounds the gap by the rank on the span of the
observers still missed by these tests. For a retained unit pair,
**measured_cut** reduces this bound by at least one if each retained
unit observer for the same class admits such a test. The tuple and
lift may vary with the observer.

The reverse of **hodge_iff_silent** still needs a saving for every
remaining normalized pair in $0<p<\dim X$. The sufficient caller
**hodge_of_probes** needs a family meeting the joint condition
for each such class. The chart construction supplies coordinates.
Whether they or other regular sections detect the required homology
classes remains open.

### A collision on the original finite witnesses

[DenseOverlap](DenseOverlap.lean) tests the preceding construction
on the minimum families from **finiteWitness** below. Let the
smooth piece have codimension $0<k<p$. For every choice of the
last patch $T$, the earlier open $W$ contains the complement of
this piece in the current domain. There is a matched pair $(z,d)$
on this overlap with the following simultaneous values.

| Measurement on the original boundary | Required for joint detection | Proved on this pair |
| --- | --- | --- |
| Period of the given class on the union cycle | 1 | 1 |
| Number of nonzero exterior readings in any proposed finite family | At least 1 | 0 |

The statement holds for every continuous tuple
$q:T\to\mathbb C^p$ and every set $K$ disjoint from
$\overline{q(T\cap W)}$. It does not require regularity or
compactness of $K$. The overlap is dense in $T$. Indeed, the
degree-zero local relative group vanishes on arbitrarily small
neighborhoods of the smooth piece, since $0<2k$. A nonempty
neighborhood entirely inside the piece would give a point
of total mass one in that group. Hence the whole image $q(T)$
lies in the closure of the overlap image. The map to the exterior
therefore extends over $T$ and kills the matched boundary.

**When can the obstacle be separated?** Fix $q$ and $K$. The
theorem **shrink_iff** determines exactly when some smaller open
$W'\subseteq W$ satisfies

$$
T\cup W'=T\cup W,\qquad
K\cap\overline{q(T\cap W')}=\varnothing.
$$

There must be an open neighborhood $D$ of $K$ such that

$$
(T\cup W)\cap\overline{q^{-1}(D)}\subseteq T.
$$

Here the preimage is a subset of $T$ and the closure is in
the ambient complex variety. Removing this closure from $W$
gives the required open. The theorem **finite_witness_collision**
then supplies a new matched boundary with a unit reading and
the same original lift. It does not prove a nonzero exterior
measurement on that new boundary.

The zero-measurement result uses $k>0$. It does not apply to
the generic stratum $k=0$, arbitrary other covers, or obstacles
meeting the closure of the overlap image. A minimum family does
not supply a proof that its analytic union contains a Zariski open
carrying the lift required by **joint_measure**. Neither a uniform rank saving nor
a failure of the Hodge conjecture follows.

### What one reading buys

Let $T$ and $R$ be analytic opens. Suppose $T\cup R$ contains
$X\setminus D$ for a closed algebraic set $D$ of codimension at
least one. The specified lift $d$ lives on $T\cup R$. Write $x$
for its image on $X$. By **matched_unique**, the lift determines
its boundary $b$ on $T\cap R$.

Take a continuous tuple $q:T\to\mathbb C^p$ from regular sections
and a compact $K$ disjoint from $\overline{q(T\cap R)}$.
The test is whether the image of $b$ in
$H_{2p-1}(\mathbb C^p\setminus K,\mathbb Q)$ is nonzero.
If the restriction of $q$ to the overlap extends to a continuous
map on $R$ avoiding $K$, **earlier_zero** proves that the test
vanishes.

For a nonzero test, **pay_reading** selects a single level with
Zariski closure $Z$ satisfying

$$
\mathrm{codim}_X Z\ge p,\qquad
\mathrm{codim}_X(D\cap Z)\ge p+1,\qquad
x\notin\mathrm{im}\big(H_{2p}(X\setminus Z)\to H_{2p}(X)\big).
$$

The shifts avoid exceptional values on two closed sets at each
step. Before adjoining the separate cover of the trace in $D$,
the construction drops components contained in $D$. This controls
the *closed* level at the boundary of $T$. The second inequality
lets **analytic_refine** preserve $d$ if $x$ can avoid the level.
Excision then forces vanishing on the original $b$ at that
puncture. The finite puncture test gives the contradiction.

There is a codimension-$p$ component inside $Z$ with generic point
outside $D$ and nonzero rational period on $x$. Its reciprocal
normalizes the period to $1$. On this observer the scalar identity
has residual rank $1$ before correction and $0$ afterwards, both
error matrices vanish, and the signed margin rises from $0$ to
$\log 2$. This prices the scalar correction. The proof gives
no degree bound for the component or height bound for its coefficient.

For a rational subspace $W$ of degree-$2p$ homology, **finite_levels**
chooses a finite set $S$ of these levels. Write $Z_S$ for their
union and $I_S$ for the image from its complement. Then

$$
|S|+\dim_{\mathbb Q}(W\cap I_S)\le\dim_{\mathbb Q}W.
$$

Every observer in $W$ with a nonzero test lies outside $I_S$.
The patch pair and tuple may vary with the observer. Each selected
level removes a survivor, so repeated readings cost no extra levels.
The empty selection is possible. If the tests cover every nonzero
period of a class, **support_by_levels** places that class on $Z_S$.

For $k>0$, **witness_levels** supplies the required open containment
on the replacement overlap above, with $D$ the union of the old
exclusion and the stratum closure. The lift need only exist on
the analytic union. For $k=0$ this containment needs a separate
construction. The conditional implication **hodge_of_one_reading**
requires a visible observer among the finite witnesses whenever
that family is nonempty, in every stratum. Existence of such a
reading remains open. The dimension in the selection bound counts
homology directions. Its decrease alone gives no numerical decrease
in the missing Hodge rank.

### Why shrinking can still give zero

Suppose $0<k<p<d$, where $k$ is the stratum codimension and $d$
is the complex dimension. Let the last patch $T$ be contained
in a chart ball of radius $r$. Require a concentric ball of
radius $R>r$ inside the chart target whose inverse image lies
in the current analytic domain. Let $q$ read any $p$ of the
$d$ coordinates. Repetitions are allowed.

Even after replacing the earlier patch by any open $U$ such that
$T\cup U$ still contains the complement of the stratum in the
domain, **exit_adherent** and **chart_projection_zero** give

$$
q(T)\subseteq\overline{q(T\cap U)},\qquad
q_*b=0\quad\text{in }H_{2p-1}(\mathbb C^p\setminus K,\mathbb Q)
$$

for every matched boundary $b$ and every obstacle $K$ disjoint
from that closure. The first inclusion holds for any tuple
satisfying **canExit**.

To see the obstruction, take a point of $T$ and a neighborhood of
its projected value. Inside the larger ball, keep the projection
in a small ball in that neighborhood. An unused coordinate can
move far enough to leave the closed smaller ball. The resulting
open region is connected. By **away_connected**, removing the
smooth stratum preserves connectedness. Both the part in $T$ and
the part beyond the closed smaller ball still contain points.
The region must meet $T\cap U$, proving the inclusion. Separation
then makes the whole tuple on $T$ avoid $K$, so the boundary
maps to zero.

**witness_chart_zero** applies this to the same lift as
**witness_levels**. For any compact confined obstacle there is a
replacement with period $1$ and exterior reading $0$. The required
number of nonzero readings is at least one. The available number
from any family of these projections on such a patch is zero.
This leaves open other tuples, larger domains, and $k=0$.

### A tube can force a nonzero reading

[TubeCost](TubeCost.lean) treats a patch $V$ with a normal
coordinate $t:V\to\mathbb C^p$. A concrete sufficient geometry
for **product_tube** is a homeomorphism

$$
V\simeq B\times\mathbb C^p,\qquad
U\cap V=\{y\in V:\|t(y)\|>r\},\quad r>0,
$$

where $t$ is the second coordinate. The base $B$ must be path
connected with a basis of contractible opens. It may have
nontrivial homology. The more general **normalTube** only needs
a base coordinate extending over $V$ and a continuous left inverse
of the two coordinates on the overlap, defined on the full exterior
product.

**Why the normal coordinate detects the boundary.**
For $p>0$ let $N=\mathbb C^p\setminus\{0\}$ and $n=2p-1$.
[RoundLink](RoundLink.lean) proves injectivity of the two
projections together on rational homology,

$$
H_n(B\times N)\longrightarrow H_n(B)\oplus H_n(N).
$$

The proof uses vanishing in degrees $0<j<n$ on $N$ and the
augmentation in degree zero. It contracts the base on small
patches and glues the differences from a fixed slice across a
finite cover of each cycle. Paths in $B$ identify the vertical
slice maps. This also covers $p=1$.

On a matched boundary the base projection is zero since it
extends over $V$. Radial expansion gives a homotopy back to the
overlap. Hence **tube_boundary** forces a nonzero normal reading
for every nonzero matched boundary. If a rational functional on
$H_{2p}(V\cup U)$ vanishes on the images of both individual
patches, any class on which it reads nonzero must have a nonzero
boundary. There is no assumed nonzero exterior measurement here.

**The cost of the algebraic approximation.** Suppose $V\cup U$
contains $X\setminus D$ for an algebraic closed set $D$ of
codimension at least one. Let $q$ be a tuple on $V$ obtained
from regular sections on a Zariski neighborhood. The exact
approximation required for **tube_level** is

$$
\|q(y)-t(y)\|+\epsilon\le\|t(y)\|
\quad(y\in U\cap V),\qquad \epsilon>0.
$$

Choose a single shift $\|a\|<\epsilon$. The proof selects it so
the Zariski closure $Z$ of the level $q=a$ on $V$ has codimension
at least $p$ and $D\cap Z$ has codimension at least $p+1$.
The strict error bound preserves the normal reading. The same
$Z$ works for every functional and lift above. **tube_charges**
selects a component inside $Z$ outside $D$ at its generic point,
with a nonzero rational period on the specified observer. Its
reciprocal gives the exact scalar correction. The residual rank
drops from $1$ to $0$, both errors vanish, and the margin is
$\log 2$. No height bound for the coefficient or degree bound for
$Z$ is asserted.

**When the Hodge rank drops.** In the product case, if $D$ also
has codimension at least $p$, **product_support** supports the
whole ambient class on $D\cup Z$ whenever its period vanishes on
both individual patches. If this class is Hodge and reads $1$ on
an observer surviving both earlier tests, **product_rank_drop**
gives the strict bound

$$
g+1\le\mathrm{rank}(\mathrm{silentPeriods}).
$$

Here $g$ is the missing Hodge rank. The right side measures the
rank on the span of those survivors. The proof uses strict
inclusion of the two kernels on the Hodge space.

**Open input.** For each normalized surviving pair in
$0<p<\dim X$, **hodge_of_tubes** needs a tube containing a lift
on its analytic union, the two vanishing restrictions, an open
$X\setminus D$ inside the union with $D$ of codimension at least
one, and the approximation above. The tube and sections may depend
on the pair. Their existence for arbitrary pairs remains open.
This criterion uses all strata, including the generic one.

### Testing one normal sphere

[TubeSlice](TubeSlice.lean) moves a matched boundary in degree
$2p-1$ onto the image of **one** prescribed sphere over **one**
base point. In the notation above, write $j$ for the continuous
left inverse on the exterior product. Choose $c\in B$ and $R>r$.
The map sending an overlap point $y$ to

$$
j\big(c,Rt(y)/\|t(y)\|\big)
$$

fixes the matched boundary in homology. The proof first keeps
the base coordinate and moves radially to radius $R$. Changing
the base point preserves the normal projection. Both base
readings vanish, so joint injectivity proves equality. The proof
needs no contraction of $B$.

[SphereTest](SphereTest.lean) compares $q$ with $t$ only on that
image. The two requirements on the analytic approximation are

$$
\begin{aligned}
\|q(y)\|&\ge\epsilon>0 &&(y\in U\cap V),\\
\|q(y)-t(y)\|+\epsilon&\le\|t(y)\|
   &&(y=j(c,z),\;\|z\|=R).
\end{aligned}
$$

Thus only separation from zero is required elsewhere on the
overlap. In **sphereFit.of_slack** the old estimate implies both
inequalities by the triangle inequality. For each coordinate of
$q$, its level sets on $V$ must be restrictions of Zariski closed
sets. Regular sections still suffice. A single shift of norm less
than $\epsilon$ gives a proper level $Z$ for all nonzero
transition readings in **sphere_charges**.

**Which lifts can still exist?** Let $x$ survive both earlier
tests and have period $1$ on an ambient class $v$ vanishing on
the two patches separately. [SphereCut](SphereCut.lean) proves
that **no** Zariski open inside $U\cup V$ can carry $x$. Such a
lift would give an exterior measurement at zero, contradicting
survival. This includes the previous whole-overlap criterion.

Take any algebraic closed $D$ with $X\setminus D\subseteq U\cup V$.
If its codimension is at least $p$, **excluded_component** finds
a codimension-$p$ component inside $D$ that reads nonzero on $x$.
In particular codimension at least $p+1$ is impossible for such a
unit. In [SphereCost](SphereCost.lean) the support $D\cup Z$
carries the entire class. When $v$ is Hodge, **sphere_rank_drop**
gives $g+1\le\mathrm{rank}(\mathrm{silentPeriods})$. This needs
neither a product trivialization of $V$ nor a lift of $x$ on the
union. The reciprocal period costs one scalar and leaves rank
zero with margin $\log 2$. There is no degree or height estimate.

**Remaining construction.** For $0<p<\dim X$, **hodge_of_spheres**
requires such analytic patches, vanishing restrictions, normal
coordinates and a tuple for each surviving unit. If $D$ has
codimension between $1$ and $p-1$, a lift to the analytic union
is still required and the scalar comes from $Z$ outside $D$.
The old supply implies this one by **tubeFor.sphere**. Neither
supply is known for arbitrary surviving pairs.

### One equation on the current stratum

[CircleDescent](CircleDescent.lean) targets the first codimension
where the support has stopped improving. Let $0\le k<p$ and
let $Z$ be the closure of a point of codimension $k$. On the
complement of a closed set $A$ the class $v$ is supported on $Z$.
Write $I(A)$ for the image of $H_{2p}(X\setminus A,\mathbb Q)$ in
ambient homology. Suppose $v$ reads $1$ on some element of $I(A)$.

**Geometric input.** Take two analytic opens $U,V$ whose union
contains $X\setminus A$, such that $v$ vanishes on the images of
both patches. On $V$ take continuous functions $t$ complex valued
and $w$ real valued. Mark the points with $w=0$, all of which must
lie on $Z$. For $r>0$, the marked points in $U$ must have $|t|>r$.
The motion $m(y,b)$, defined on $V\times\mathbb C$ with values in
$V$, must satisfy

- $m(y,t(y))=y$.
- At a marked point $y$, the point $m(y,b)$ remains marked and
  has coordinate $b$.
- The point $m(y,b)$ lies in $U$ whenever $w(y)\ne 0$ or $|b|>r$.

This formulation retains the other coordinates in the motion.
It does not project the degree $2p-1$ homology onto a circle.

**Choosing a regular equation.** On a Zariski open containing $V$,
take finitely many regular sections $s_i$. Form the following set of
vectors, using every marked circle at once.

$$
S=\left\{\overline{t(y)}\,(s_i(y))_i
  \;\middle|\; y\in V,\ w(y)=0,\ |t(y)|=r\right\}.
$$

If zero lies outside the closed real convex hull of $S$,
[PhaseSection](PhaseSection.lean) separates it and realizes the
separator as a single regular section $f=\sum_i c_i s_i$.
There is a common $d>0$ with $\Re(f\overline t)>d$ on the marked
circles. [PhaseMargin](PhaseMargin.lean) constructs

$$
q(y)=\frac{d}{1+|f(y)|^2}f(y).
$$

This continuous rescaling keeps exactly the zeros of $f$ and
gives $|q-t|<r$ on the marked circles. No bound on the size of
$f$ elsewhere is used. The algebraic equation is $f=0$.

**The actual cut.** Let $D$ be the Zariski closure in $X$ of the
marked zeros in $V$. [StratumCut](StratumCut.lean) proves
$D\subseteq Z$ and $\mathrm{codim}(D)\ge k+1$. If the generic point
of $Z$ belonged to $D$, the equation would vanish on the boundary
of every marked disk, contradicting the strict comparison.

[CircleClamp](CircleClamp.lean) clamps the coordinate to the disk
before evaluating $q$. For marked points of the overlap, the
clamped argument is on the boundary, where the comparison holds.
[ScalarCollar](ScalarCollar.lean) uses the motion to construct an
endomorphism of the overlap homotopic to its identity that extends
across $V\setminus D$. Off the marked set, $|w|$ keeps the
denominator positive even when the complex coordinate vanishes.
Every matched boundary from outside $A\cup D$ therefore dies.
The resulting support and rank comparison are

$$
v\ \text{is supported on }A\cup D,\qquad
\dim I(A\cup D)+1\le\dim I(A).
$$

When $k+1=p$, **circle_drop** also recovers a component of $D$
with nonzero period on the original observer. The scalar correction
has zero residual rank and margin $\log 2$. For $k+1<p$ the strict
drop is on the image of the open. It is not a numerical reduction
of the missing Hodge rank $g$. No coefficient height or bound on
the number of sections has been proved.

**What is missing.** For a unit that survives all exclusions of
codimension at least $k+1$, **stable_collision** proves that zero
belongs to the closed real convex hull for every such choice of
patches, motion and sections. To contradict this, **hodge_of_circles**
still needs the filtered Hodge data to produce patches, a motion and
a family excluding zero. This includes the generic case $k=0$.
The criterion quantifies over all marked points, even for a finite
section family.

### Cutting with a quotient on the marked circles

Keep the same two patches, motion and unit. Put
$K=\{y\in V:w(y)=0,\ |t(y)|=r\}$. On a Zariski open $O$ containing
$V$, use regular sections $f,g$ with $g$ nonzero on $K$. The ratio
$h=f/g$ must be bounded on $K$. Poles elsewhere in $V$ are allowed.

**Cost and gain.** [ProductCut](ProductCut.lean) extends $h$ to
a continuous function on all of $V$ by

$$
q=\frac{f\overline g}{|g|^2+|w|+\bigl||t|-r\bigr|}.
$$

The denominator is positive. A single regular equation $fg=0$
cuts out exactly the zeros of $q$. Take $D$ to be the Zariski
closure of the marked zeros. [RatioCollision](RatioCollision.lean)
proves that the pointwise test $|h(y)-t(y)|<r$ for every $y\in K$
suffices for

$$
D\subseteq Z,\qquad \mathrm{codim}(D)\ge k+1,\qquad
v|_{X\setminus(A\cup D)}=0,\qquad
\dim I(A\cup D)+1\le\dim I(A).
$$

At $k+1=p$ the proof extracts a codimension-$p$ component in $D$
with nonzero period on the original observer. Its scalar repair
takes rank one to zero with margin $\log 2$. The equation count
does not bound its degree, the coefficient heights or the number
of sections required to find it.

**Obtaining the quotient.** Let $P$ be the extension of $t|_K$ to
the Stone–Čech compactification of $K$. Take the uniform closure
$L$ of the extended bounded ratios on this compactification.
For each pair $a,b$ with $P(a)\ne P(b)$, it suffices to find
one $h$ with $h,\overline h\in L$ and $h(a)\ne h(b)$.
[CompactReadings](CompactReadings.lean) descends $P$ to the compact
image of all these readings. Complex Stone–Weierstrass there gives
$P\in L$, hence a single quotient passing the test.
[PhaseQuotient](PhaseQuotient.lean) allows different real-valued
or unit-modulus ratios for different pairs. Their conjugates are
obtained by keeping or reversing the quotient, respectively.

**Obstruction still to overcome.** If $I(A)$ survives every further
exclusion of codimension at least $k+1$, every allowed quotient
incurs error at least $r$ at an actual point of $K$. The zero
quotient attains error $r$ everywhere. One pair with distinct
phases agrees on every reading whose value and conjugate lie in
$L$. For noncompact $K$ this pair may consist of limiting points.
For compact $K$ it is an actual pair, and on affine $O$,
[BoundaryPair](BoundaryPair.lean) gives a regular section whose
conjugate is at positive uniform distance from every allowed
quotient. This distance has no explicit numerical bound.

The caller **hodge_of_ratios** allows either the earlier convex
test or the quotient construction on each surviving unit. It still
needs a cover, motion and successful test from the filtered Hodge
representatives at every depth, including $k=0$. In particular the
drop in $\dim I(A)$ under these hypotheses gives no unconditional
decrease of the missing Hodge rank $g$.

### The cost on one interior level

[MovingPatch](MovingPatch.lean) removes one independent requirement
from the disk construction. Suppose the period vanishes on $U$.
Move $y\in V$ along the segment from $t(y)$ to the constant $r+1$.
The endpoint lies in $U$ and the homotopy stays in $V$. Thus every
homology class from $V$ has the same image in the union as a class
from $U$. Vanishing on $V$ follows.

Take the same cover, disk motion and unit as above. Fix a finite
family of regular sections $s_1,\ldots,s_n$ on a Zariski open
containing $V$. For any $a\in\mathbb C$ with $|a|<r$, put

$$
T=\{y\in V:w(y)=0\},\qquad S_a=\{y\in T:t(y)=a\},\qquad
E(y)=(s_1(y),\ldots,s_n(y)).
$$

For $B\subseteq V$, measure the least number $m$ of complex
coordinates needed to recover all $E(y)$ with $y\in B$ by a
single complex-linear map $\mathbb C^m\to\mathbb C^n$. The input
coordinates may depend arbitrarily on $y$.
[SliceRank](SliceRank.lean) proves this cost is exactly

$$
R(B)=\dim_{\mathbb C}\mathrm{span}\{E(y):y\in B\}.
$$

**One missing coordinate suffices.** If a decoder on one $S_a$
uses $m<R(T)$ coordinates, linear separation gives a regular
combination $f$ of the sections that vanishes on $S_a$ and has
a nonzero value somewhere on $T$. The comparison with $R(T)$
accounts for all existing linear relations among the sections.

[SliceSupport](SliceSupport.lean) intersects the stratum with a
closed algebraic zero locus for $f$. The resulting $D$ contains
the Zariski closure of $S_a$ and misses the generic point of $Z$.
The continuous function $q=t-a$ has the required boundary error
$|a|<r$. Its marked zeros need only lie inside $D$. This proves

$$
\mathrm{codim}(D)\ge k+1,\qquad
v|_{X\setminus(A\cup D)}=0,\qquad
\dim I(A\cup D)+1\le\dim I(A).
$$

At $k+1=p$ this gives a component in $D$ with nonzero period
on the unit observer and a scalar repair with margin $\log 2$.
The argument uses no approximation by ratios on the boundary.

**What remains.** [SliceDescent](SliceDescent.lean) proves that
on a surviving unit the exact cost must satisfy $R(S_a)=R(T)$
for every interior $a$ and every finite section family.
The caller **hodge_of_slices** also accepts the earlier quotient
and convex constructions. To apply the new branch unconditionally
we still need the cover, motion, vanishing on $U$ and one decoder
costing at most $R(T)-1$ from the two filtered representatives.
The complex evaluation cost and the rational rank of the image
from the open are distinct. The construction proves an implication
between their strict drops. It supplies no general height bound.

### A local obstruction forced by a Hodge failure

[CarrierDescent](CarrierDescent.lean) proves **hodge_failure_at_point**
directly from failure of the pinned conjecture. It produces a smooth
projective integral $X$, $0<p<\dim X$, a rational Hodge class $v$ with
its two filtered representatives and a clean stratum $Z$ of codimension
$k<p$ outside a closed omission $A$. This construction requires no disk
motion, chosen cover or approximation hypothesis.

**Constructing the analytic set.** Write $W=X\setminus A$ on complex
points. [QuietCarrier](QuietCarrier.lean) constructs a maximal analytic
open $U$ with $W\setminus Z\subseteq U\subseteq W$ on which the period of
$v$ vanishes. Directed unions work because a singular homology class
needs only finitely many patches. Put $E=W\setminus U$.
[ThinCarrier](ThinCarrier.lean) proves that adjoining any neighborhood
in $W$ of a point of $E$ restores a nonzero period. Local purity forces
$E$ to have empty interior relative to $Z\cap W$.

**When local equations suffice.** Suppose each point of $X$ has an
analytic neighborhood $N$ with $E\cap N$ contained in some closed
algebraic set missing the generic point of $Z$. Different neighborhoods
may use different equations. [CarrierCut](CarrierCut.lean) takes a
finite subcover of $X$, including the limit points in $A$, and intersects
the union of its cuts with $Z$. On the clean unit input this constructs
a closed algebraic $D$ with

$$
D\subseteq Z,\qquad \mathrm{codim}(D)\ge k+1,\qquad
v|_{X\setminus(A\cup D)}=0,\qquad
\dim I(A\cup D)+1\le\dim I(A).
$$

At $k+1=p$ a component of $D$ detects the original observer and gives
the scalar repair. This uses containment of the exception in the cuts.
No bound for the size of the subcover or degrees of the cuts is known.

**One point and one observer.** On a surviving unit there must instead
be a common point $x$ where $E\cap N$ is Zariski dense in $Z$ for
every analytic neighborhood $N$ of $x$. The point may lie in $A$.
[CarrierObserver](CarrierObserver.lean) minimizes the dimension of the
ambient image from $U\cup(N\cap W)$. Intersecting the minimizing
neighborhood with any other one preserves this image. Thus a single
rational observer $b$ with period one has representatives in
$U\cup(N\cap W)$ for all $N$. The same $b$ has the integral period
and deeper lift tests of [ConiveauPeriods](ConiveauPeriods.lean).
Representatives for different neighborhoods or deletions may differ.

**Exact cost versus size.** Let $V$ be an analytic neighborhood of $x$
inside a Zariski open carrying the sections.
[CarrierPrice](CarrierPrice.lean) proves for every finite section
family and every neighborhood $N$ of $x$ that

$$
R(E\cap V\cap N)=R(Z\cap V).
$$

[CarrierProducts](CarrierProducts.lean) constructs an affine chart
and, for every $n$, a fixed family of $n$ regular products $s_i$
vanishing at $x$ and evaluating to the identity matrix at $n$ chosen
points of $E\cap V$. [CarrierPowers](CarrierPowers.lean) proves that
the family $(s_i^d)_i$ still costs exactly $n$ linear coordinates
on $E\cap V\cap N$ for every $d\ge 1$ and every $N$.

For any real $B>1$, one can choose $N$ so that $|s_i(y)|<1/B$
throughout $V\cap N$ simultaneously for all $i$. For any one
coordinate, integer $d\ge 1$, and any finite list of points
$y_j\in E\cap V\cap N$ with complex coefficients $c_j$,

$$
\sum_{j=1}^{m} c_j s_i(y_j)^d=1
\quad\Longrightarrow\quad
\sum_{j=1}^{m}|c_j|\ge B^d .
$$

This is a lower bound on a linear reconstruction. Analytic smallness
by itself supplies no exact rank saving. The proof has no upper bound
on reconstruction weights from the filtered representatives or the
integral periods. In particular, localization of $b$ does not identify
its period with a bounded sum of these point evaluations. Deriving such
a comparison or producing a local algebraic cut at every point remains
open.

### The cost of separating points with the same ambient class

Fix a maximal quiet open $U$. Write $I(U)$ for its image in ambient
degree $2p$ rational homology. [AmbientReadout](AmbientReadout.lean)
uses the image of the map to homology relative to $U$. Its kernel is
exactly $I(U)$. The original period descends to this finite-dimensional
image. [NaturalReadout](NaturalReadout.lean) measures every cycle of
degree $2p-1$ on $V\cap U$ for every contractible open $V$. The
measurements commute with every inclusion of such charts.

At $x$ intersect the measured images from $W\cup U$ over all
neighborhoods $W$ of $x$. [LocalDirections](LocalDirections.lean)
proves that the intersection is attained and unchanged by all
further shrinking around $x$. For nearby $y$, the resulting subspace
at $y$ lies in the one at $x$. [StableCharges](StableCharges.lean)
uses this inclusion to realize the **same** period-one ambient
class at $x$ and at a nearby exceptional $y$, on arbitrarily small
neighborhoods of both. The class may depend on $y$. The center
$x$ may lie in the earlier omission.

For a regular coordinate $f$, [ScalarAtlas](ScalarAtlas.lean)
constructs a local scalar action or gives the following tests.
In the first case the scalar is $f(x)$ and the one-dimensional
action enters the algebraic level construction of
[LinkSpectrum](LinkSpectrum.lean). Under Hodge failure there is a
point where every neighborhood meets the exception outside every
proper algebraic cut of the stratum. At that point the proof chooses
a regular coordinate whose central level misses the generic point.
The scalar action would cover all nearby exceptions by a proper cut.
This forces the second case.

Fix a sample family with $r$ reduced germ generators at $x$.
For every $n$ and every neighborhood of $x$, there are exceptional
points $y_i$ in that neighborhood with pairwise distinct coordinate
values different from $f(x)$. The equality tests at $c_j=f(y_j)$,
centered at $x$, form the identity matrix. For each row choose the
common ambient class $b_i$ before the readers. Each entry may use
its own arbitrary function $H_{ij}$ of that class. Its contribution
to the difference is

$$
H_{ij}(b_i)-H_{ij}(b_i)=0.
$$

The two analytic readers in row $i$ can vary independently, subject
to calibration on rational germs at their own points.
[ScalarMultiplication](ScalarMultiplication.lean) proves that the
whole matrix $Z$ after linear postprocessing has rank at most $r$.
If an integer base $a\ge 2$, integers $h\ge 0$, $q\ge 1$, and
$0\le e<1$ satisfy

$$
a^h Z,\ a^{-q}G\text{ integral},\qquad
\lVert I_n-(Z+G)\rVert_F^2\le n e^2,
$$

the [two-error bound](../LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean)
gives

$$
(h+q)r\log a\ \ge\
n\big((q\log a-\log 2)(1-e^2)+\log 2-\log(1+e)\big).
$$

For exact tables the rank bound alone requires $r\ge n$. Conversely
[GermCalibration](GermCalibration.lean) supplies a family with $n$
generators realizing every such table. The minimum concerns one
sample family fixed before the points, with the readers allowed
to vary afterward. It does not measure the cost of an algebraic cycle.
The missing step is to use the filtered geometric data to beat that
threshold or give a support by another construction.

### Sharing the detector across all persistent directions

Fix the two analytic opens $U,V$ supplied by the primitive chart.
Write $I(W)$ for the image of degree $2p$ rational homology from
$W$ in $X$. Let $K$ be the intersection of the images from
$U\cup V$ after all proper stratum cuts, including the prior omission
$A$. [PersistentDirections](PersistentDirections.lean) uses

$$
Q=\mathrm{im}\bigl(K\longrightarrow
H_{2p}(X;\mathbb Q)/(I(U)+I(V))\bigr).
$$

The period vanishes on each side and takes the value one on the
mobile class $b\in K$. In particular its projection $P b$ is nonzero.
Here $P$ is an extension to ambient homology of the quotient map
on $K$, with both individual images in its kernel.

[OverlapProjection](OverlapProjection.lean) constructs a single map

$$
M:H_{2p-1}(U\cap V;\mathbb Q)\longrightarrow Q.
$$

On a matched boundary it gives $P$ applied to the ambient union class.
The proof factors first through the relative projection and then through
the boundary. The two kernels are handled separately. The same map
works on every smaller pair via inclusion.

The extension is constrained even on classes outside $K$.
[SharedDetection](SharedDetection.lean) proves **preserve_period**.
Write $\lambda$ for the original period and $f$ for the induced
functional on $Q$. For any initial extension $P_0$ annihilating the
two side images, replace it by

$$
P(y)=P_0(y)+\bigl(\lambda(y)-f(P_0(y))\bigr)P_0(b).
$$

The correction vanishes on $K$ and $f(P(y))=\lambda(y)$ for **every**
ambient class $y$. In particular one scalar functional on the fixed
space recovers the period of every matched class on every smaller
pair, whether or not that class survives all subsequent cuts.

Now take any proper cut of the stratum, giving opens $B,C$, and any
algebraic closed set $Z$ of codimension at least $k+1$. On the chart
side put $R=C\setminus Z$. The relevant union is $B\cup R$. It can
still contain points of $Z$ in $B$.
[PersistentCarrier](PersistentCarrier.lean) obtains a section of the
measurement from actual matched boundaries, using
[CommonCarrier](CommonCarrier.lean) to lift a finite basis on one
relatively compact open $H\subseteq B\cap R$ that also carries the
original signed witness.

[SharedNerve](SharedNerve.lean) adjusts this section in the kernel.
If $T$ is the initial section and $w$ is the signed witness on $H$,
choose a rational linear form $\ell$ with $\ell(P b)=1$ and put

$$
T'(y)=T(y)+\ell(y)\bigl(w-T(P b)\bigr).
$$

The correction preserves the measurement, and $T'(P b)=w$. For every
sufficiently fine grid, one decoder works for all subordinate encoders.
With $a$ such an encoder and $D$ the homology return to $B\cap C$,
write $E=a_*T'$ and let $j$ denote inclusion into $U\cap V$. Then

$$
M j_* D E=\mathrm{id}_Q.
$$

Thus $E$ is injective and its value at $P b$ recovers both signed
readings, whose sum is one. [SharedDetection](SharedDetection.lean)
constructs the data from Hodge failure. It uses the geometric deletion
lemma with depth $k+1$, independently of the cohomological index $p$.
The compact carrier may depend on the cut, the deleted set and the
decomposition. The proof gives no algebraic realization of the
continuous decoder or height bound on these choices.

### Integer labels and a single return map

Use the compact carrier $H$, its regular coordinates $q$, the overlap
$J$ and the tolerance $r>0$ of the construction below. Take **any**
integer $m\ge 0$ with $2^{-m}<r/4$. A label is a list of $d$ pairs
of integers. Its point has coordinates

$$
c_j=2^{-m}(a_j+i b_j).
$$

[DyadicChartNet](DyadicChartNet.lean) rounds the two real components
separately. Their two errors add to less than $r/2$. Compactness gives
a finite set $F$ of labels whose open balls of radius $r/2$ cover
the chart image of $\overline H$. We take a cover of minimum
cardinality among all such grid covers at this mesh.

The finite nerve consists of the faces of the probability simplex
on $F$ whose active balls meet at a point of that image. In
[NerveWeights](NerveWeights.lean), normalize the weights

$$
w_c(y)=\max(0,r/2-\lVert q(y)-c\rVert),\qquad c\in F.
$$

Their sum is positive on $H$. On the whole nerve the weighted
barycenter is within $r/2$ of **every** common point of the active
balls. Thus [NerveReturn](NerveReturn.lean) maps the entire complex
into the chart window. Composing with the previous return gives
one map $b$ from the nerve to $J$.

[NerveRecovery](NerveRecovery.lean) proves that $b_* a_*$ is the
inclusion map in every degree for **every** continuous choice $a$
of normalized nonnegative weights supported on balls containing
$q(y)$. [NerveTransition](NerveTransition.lean) recovers both
signed values from the same degree $2p-1$ image. They sum to one,
so the image is nonzero. [NerveDetection](NerveDetection.lean)
constructs this data under the negation of the Hodge statement.
The carrier and its cover may depend on the chosen decomposition.

This measures a finite label count for a continuous map.
It gives no bound on the integer heights, the cost of the real
weights, or the complexity of an algebraic cycle.

### A regular coordinate detector with positive tolerance

[ChartDetection](ChartDetection.lean) first restricts a primitive
neighborhood to the source of the algebraic coordinate chart at the
chosen point. The earlier open is then selected for this smaller
neighborhood. After the algebraic levels are chosen, the lower lift
and filtered remainder have a common matched boundary.

Write $J$ for the overlap and $H$ for the open carrying the boundary,
with $\overline H$ compact inside $J$. Write $i:H\to J$ for inclusion.
Use all $d$ coordinates of the chart $e$.
[RegularEmbedding](RegularEmbedding.lean) constructs a tuple $q$ of
regular sections on a Zariski neighborhood that restricts to $e$ on
$H$. [ChartWindows](ChartWindows.lean) chooses a positive radius $r$
and a finite set of centers $S$ with

$$
W=\bigcup_{c\in S} B(c,2r)\subseteq e(J),\qquad
\overline B(e(y),r)\subseteq W\quad(y\in\overline H).
$$

The norm is the maximum of the complex coordinate norms.
The inverse chart gives a single continuous $b:W\to J$ with
$b\circ q=i$. For **every** continuous $a:H\to\mathbb C^d$ with
$\|a(y)-q(y)\|\le r$ throughout $H$, the segment from $q$ to $a$
stays inside $W$. [PerturbedChart](PerturbedChart.lean) and
[CompactDetector](CompactDetector.lean) give the exact identity
in all degrees

$$
b_* a_* = i_*.
$$

In degree $2p-1$ the actual class $w$ satisfies $i_*w\ne 0$.
Consequently $a_*w\ne 0$. [RegularTransition](RegularTransition.lean)
pulls both readings back along $b_*$. Their values on this one
image are the prescribed two terms and their sum is one.

| Cost on this carrier | At c59350f | Coordinate construction |
| --- | --- | --- |
| Detector on an actual open carrying the cycle | No map supplied | $d$ regular coordinates |
| Target | No target supplied for a detecting map | Finite union of balls in $\mathbb C^d$ |
| Tolerance for exact recovery | Unavailable | $r>0$ on this carrier |
| Error in the two recovered readings | Unavailable | Both zero |

The centers and radius may depend on the carrier. There is no uniform
bound here on the number or heights of centers, or on $1/r$.
The coordinate excess describes this construction only. Reducing the
number of coordinates would still require controlling the target and
obtaining algebraic support for the original observer.

### A compact overlap cycle after finitely many algebraic levels

Work under the failure hypothesis of
[LevelObstruction](LevelObstruction.lean) at depth $k<p$.
Write $B,C$ for the old open and chart after the initial cut.
[BoundaryRestriction](BoundaryRestriction.lean) proves vanishing
of the derived boundary on each side. [MatchedEvaluation](MatchedEvaluation.lean)
uses both vanishings to express the value of this degree $2p$ boundary
as a rational functional on the matched degree $2p-1$ cycle.
The functional is fixed before the algebraic levels are selected.
Its values away from the matched cycles need not be unique.

Give any finite family of continuous tuples $q_i:C\to\mathbb C^p$
with closed algebraic scalar levels and an infinite set of allowed
shifts for each coordinate. [LevelBoundary](LevelBoundary.lean)
chooses one shift $a_i$ per tuple and one closed algebraic $Z$ of
codimension at least $p$ covering all the selected levels.
It suffices to add the part of $Z$ on the current stratum to the
previous proper cut. The old open covers the rest of the levels.
The resulting cut still attains the intersection of the images.

For each lower lift and filtered remainder, rational return and
calibration as in **levelChart**, there is one open $H$ with compact
closure in the overlap of $B$ and $R=C\setminus Z$. Here the set
difference uses the analytic points of $Z$. The cycle $w$ on $H$
pushes to a nonzero matched boundary carrying both readings, whose
sum is one. It maps to zero in $R$. In particular all the shifted
tuples $q_i-a_i$ send it to zero in punctured affine space.

[CompactLink](CompactLink.lean) applies even to maps chosen after
$w$. Let $g$ on $H$ detect $w$ in the homology of
$\mathbb C^p\setminus\{0\}$, and let $h$ be the restriction of
any map from $R$ to this punctured space. At some $y\in H$,

$$
\|h(y)-g(y)\|=\|h(y)\|+\|g(y)\|>\|g(y)\|.
$$

The point can depend on both maps. No fixed margin above one or
existence of a detecting map is asserted. The bound rules out
uniform relative error at most one on this carrier, including for
the selected shifts. The carrier may change with the shifts.
Whether one can choose different shifts
after fixing the carrier and still obtain a support that works
for all required lifts remains open.

### A common singular representative for finite readings

Fix the observer $b$ with period one. Write $S$ for the union after
the first cut and $T$ for the part of $S$ left after a further
allowed algebraic deletion. A calibrated reading $L$ agrees with
the period on $b$ whenever the arrow agrees with an ambient class
after a cut.

[ArrowEvaluation](ArrowEvaluation.lean) identifies the rational
degree $2p$ arrows on $S$ with the dual of its rational singular
homology. Pullback of arrows transposes pushforward of cycles.
[JointRepresentative](JointRepresentative.lean) starts with any
lift of $b$ on $T$ and changes it by an element of the kernel of
the pushforward to $X$. For every prescribed finite dimensional
space of tests on $S$, one lift $d$ then satisfies

$$
d\mapsto b,\qquad
\langle f|_T,d\rangle=L(f)
$$

for all arrows in that space simultaneously. An equation unchanged
by every possible adjustment factors through ambient homology after
restriction to $T$. Calibration already enforces that equation.
Finite dimensional duality then gives the common lift. The open
itself can have infinite dimensional homology.

[CutRepresentative](CutRepresentative.lean) bounds the cost for a
list of $m$ tests whose span $H$ contains the ambient unit class.
If $J$ sends a change of lift to the induced change in the readings,
then

$$
\dim_{\mathbb Q}\mathrm{im}(J)<\dim_{\mathbb Q} H\le m.
$$

[GeometricReading](GeometricReading.lean) takes the actual lower
lift and filtered remainder on the overlap. Their returned
boundaries add to the unit class, so $m=2$ and the adjustment rank
is at most one. The class $d$ may depend on the two terms and on the
later cut. There is no bound on its coefficients or denominators.

The same theorem selects a closed subset of codimension at least
$k+1$ attaining the intersection of the cut images on $S$.
The observer still belongs to that intersection. To save the required
ambient rank, a deletion must exclude a surviving direction in the
image from the complement of the old support. The adjustment estimate
alone leaves this step open.

### An exact reading of the analytic transition

Keep the center and observer $b$ from the two-open construction
below. Fix a chart $V$, its maximal quiet open $U$, and a proper
cut $D$. Write $B=U_D$, $C=V_D$ and $S=B\cup C$. The cut may
affect both opens. [OpenReading](OpenReading.lean) prescribes a
rational evaluation on a subgroup of degree $2p$ rational arrows
on $S$. If an arrow agrees with the restriction of an ambient
class $a$ after some further cut, its value is $\langle a,b\rangle$.
Two such descriptions can be checked on the union of their cuts.
The observer has a representative there, so the values agree.

[CutReading](CutReading.lean) extends this evaluation additively
to all degree $2p$ rational arrows on $S$ using divisibility of
$\mathbb Q$. Write $L$ for any such extension. No uniqueness away
from the prescribed subgroup, continuity or height bound is used.

Let $q_D$ be the actual rational transition on $B\cap C$.
Write $c$ for the rational comparison and $r$ for any additive
retraction in the derived category. On odd de Rham classes define

$$
P(h)=L\big(\partial(r(h))\big).
$$

[OverlapReading](OverlapReading.lean) computes the connecting
arrow with the shift undone. Its value on $q_D$ is the restriction
of the original class $v$ with positive sign. [ReturnedReading](ReturnedReading.lean)
therefore gives $P(c(q_D))=\langle v,b\rangle=1$. If a de Rham class
splits into contributions from the two opens after a further cut,
its reading is zero. These values hold for **every** allowed
extension and retraction.

Write $\pi$ for projection to the lower complex, $i$ for the
filtered inclusion and $u$ for the restriction of the signed lower
reading on the old open. [ReadingObstruction](ReadingObstruction.lean)
proves $\pi c(q_D)=u$. For any de Rham lift $g$ of $u$ there is
a filtered class $w$ with

$$
c(q_D)=g+i(w),\qquad P(g)+P(i(w))=1.
$$

The equality holds for every such $w$. When $P(g)=0$, the
filtered contribution reads one and cannot split after any
further proper cut. This conclusion requires no splitting of $g$.

[LowerSeparation](LowerSeparation.lean) gives the following
alternative **before choosing any unit transition**.

* If $P$ vanishes on the filtered image, it factors through
  $\pi$. Every lift of the signed lower reading then costs the
  whole unit.
* Otherwise, complex scalar multiplication inside the filtered
  complex supplies one $w_0$ with $P(i(w_0))=1$. For every $h$
  with $P(h)=1$, the same subtraction $g=h-i(w_0)$ gives
  $\pi g=\pi h$ and $P(g)=0$.

Thus the second case constructs an actual lift with zero scalar
reading without first solving the joint lower correction. The lift
may depend on $P$ and on $h$. A zero reading alone gives neither
a geometric splitting nor a rank saving. A strict upper bound
$P(g)+P(i(w))<1$ for even one admissible choice on the forced
chart would contradict the identity. Achieving that bound from
the geometric hypotheses remains open, including control of the
filtered term after normalization.

### Allow the same cut on both opens

Keep the original closed omission $A$ and codimension $k$ stratum
$Z$. A cut is a closed $D\subseteq Z$ missing the generic point of
$Z$. For an analytic open $W$ put

$$
W_D=W\setminus(A\cup D),\qquad
I_D(W)=\mathrm{im}\big(H_{2p}(W_D,\mathbb Q)\to H_{2p}(X,\mathbb Q)\big).
$$

Previously the common observer was available in $U\cup V_D$ for
one fixed quiet $U$. A correction defined only on $U_D$ could fail
to evaluate on such representatives. The new proof constructs an
observer for $U_D\cup V_D$. There is a tradeoff in the order of choice.

**One observer.** Suppose the period is quiet off $A\cup Z$ and no
cut makes it quiet off $A\cup D$. [QuietFamily](QuietFamily.lean)
takes a maximal directed family of opens for which each member
can be made quiet by some cut. Compactness gives a center $x$ such
that every neighborhood $V$ admits a member $W$ for which $W\cup V$
remains charged after every cut. An infinite union of members
could require infinitely many cuts. The proof uses directedness
only for finite collections.

[CutImage](CutImage.lean) proves that for every open $T$ one
admissible cut realizes the intersection

$$
K(T)=\bigcap_D I_D(T).
$$

Indeed, minimize the ambient image dimension and combine the
minimizing cut with any other cut. [FixedCharge](FixedCharge.lean)
forms the directed union of $K(W\cup V)$ over the family members
$W$, then minimizes the dimension of this subspace over $V$.
The order lets one choose $b$ of period one **before** choosing $V$.
After that choice of $V$ we may cut the old member to make it quiet
and enlarge it to a maximal quiet open.

[TwoSidedCharge](TwoSidedCharge.lean) gives the resulting quantifiers

$$
\exists x,b\quad \langle v,b\rangle=1,\qquad
\forall V\ni x\quad\exists U\ \mathrm{maximal\ quiet}\quad
\forall D\quad b\in I_D(U\cup V).
$$

Here $V$ ranges over analytic neighborhoods and $D$ over the cuts
above. The old open $U$ may depend on $V$. The homology
representative may also depend on $D$. We do not identify the center
or observer with those obtained for a previously fixed $U$.

**One transition.** Choose a reduced representative and a chart
$V$ with zero chart primitive. [CutTransition](CutTransition.lean)
restricts the same rational transition $q$ on $U\cap V$ to
$U_D\cap V_D$. [CutObstruction](CutObstruction.lean) proves that
on a failed Hodge input this restriction never splits into the two
sides. The very same $b$ has the integral period and tensor price
tests of [ConiveauPeriods](ConiveauPeriods.lean).

For each cut $D$ the joint lower test of the following sections
now uses $U_D$ and $V_D$. If that test passes, every corrected filtered
lift on $U_D\cap V_D$ remains nonsplit under restriction to every
larger admissible cut $E\supseteq D$. This holds even after any
rational retraction chosen after $E$.

The missing construction can therefore use **two** cuts. Obtain a
joint correction after one cut, then split the return of its filtered
lift after a possibly larger cut. It suffices to do so for a suitable
chart at each putative center and observer, against every possible
maximal quiet open there carrying the observer after all cuts. The obstruction also allows the first
test to fail for every cut. Neither case has been excluded.
Excluding all such observers gives a proper closed support by
**support_of_no_mobile**, with depth at least $k+1$, a strict
outside rank drop and terminal component detection when $k+1=p$.

### The least deletion from two analytic loci

Fix the same $A,Z,U,v$ and a filtered representative $s$. For a
point of $W$ consider two tests on neighborhoods of that point.

* Put the point in $L$ if the joint correction on the union in the
  next section fails on every neighborhood.
* Put it in $F$ if there is a single odd filtered class on the
  intersection with $U$ whose image fails to split into contributions
  from the two opens on **every** smaller neighborhood. The same
  failure must hold after every additive return to the rational
  complex that retracts the comparison.

[RelativeLower](RelativeLower.lean) and
[RelativeCorrection](RelativeCorrection.lean) let us work on $U$.
If the joint correction exists, a lower class on $U$ with the required
boundary vanishes on the overlap after shrinking. Adding it to the
signed reading cancels the boundary. The resulting de Rham correction
on $U$ then works on all smaller patches with zero chart primitive.

[FilteredLocus](FilteredLocus.lean) restricts a single corrected lift.
At an exceptional point, any rational splitting on a sufficiently
small patch would enlarge $U$. Conversely the two tests cannot hold
at points of $U$, since lower classes vanish locally and the filtered
restriction there already comes from the smaller open.
[TransitionLoci](TransitionLoci.lean) proves the exact union
$E=L\cup F$. The proof allows overlap.

[LocusSupport](LocusSupport.lean) constructs the closed algebraic set

$$
D=\overline{L}^{\mathrm{Zar}}\cup\overline{F}^{\mathrm{Zar}}\subseteq Z.
$$

Here closure is taken after mapping complex points to scheme points.
For any closed $C$, the test $D\subseteq C$ is equivalent to
$X\setminus(A\cup C)\subseteq U$ on complex points. This minimality
is relative to the fixed open $U$. For a period-one observer from
the complement of $A$ the construction gives

$$
v|_{X\setminus(A\cup D)}=0,\qquad
\dim I(A\cup D)<\dim I(A).
$$

It gives depth $k+1$ if $D$ misses the generic point of $Z$.
At $k+1=p$ that extra depth yields a component detecting the observer.

**Cost of the construction.** [LocusRank](LocusRank.lean) applies
this to the stratum obtained from failure of the pinned conjecture.
For every thin carrier there, $D=Z$. At a center of the recurring
bands one fixed choice $S=L$ or $S=F$ already has closure $Z$.
For all regular section families on the charts above and every
neighborhood $N$ of this same center, the least number of complex
linear coordinates for $S\cap V\cap N$ is $R(Z\cap V)$. The choice
of locus precedes the chart, sections and neighborhood. The proof
uses a common refinement and the union of two proper cuts. It does
not bound the degree of $D$ or construct a cycle of codimension $p$
when the deletion fills the stratum.

To force a proper cut by interpolation one would need to rule out
that full price for **each** possible locus. At a full-price center
a saving would be a code of length $m$ with $m+1\le R(Z\cap V)$
for some family and neighborhood. No such upper estimate from
the Hodge conditions has been proved.

### A zero chart primitive and the joint condition on the two opens

Fix $p>0$, a rational Hodge class $v$ with a filtered lift $s$,
a reduced representative $e$ with boundary $v$ and a quiet open $U$.
Choose a primitive $a$ for $e$ on $U$ before choosing any center.

[PrimitiveGerm](PrimitiveGerm.lean) proves that every point has a
neighborhood $V$ on which $e$ itself is zero. In particular $b=0$
is an available chart primitive. The complex of lower forms modulo
constants has zero term in degree $2p-1$. The proof represents the
restriction by a roof in the derived category, lifts the open
generator to a cycle on a smaller neighborhood and uses that zero
term to kill the actual morphism. This works for each $e$ separately.
The proof does not assume that the free sheaf on the open is projective.

For $J\subseteq V$ let $W=U\cup J$. On $U\cap J$, write $u$ for the
restricted rational transition. Let $P$ take holomorphic de Rham
classes to forms below degree $p$ and $c$ be the rational comparison.
[LowerTransition](LowerTransition.lean) computes $P(c(u))$ from one
signed reading of $a$ restricted from $U$. This reading includes
the sign and change of shift from the comparison triangle.

Write $\delta$ for the connecting map from degree $2p-1$ in lower
forms to degree $2p$ in the filtered complex, and $\Delta$ for the
difference of restrictions from the two opens. With the shift
conventions of [FilteredBoundary](FilteredBoundary.lean) and
[PrimitiveBoundary](PrimitiveBoundary.lean), the exact test is

$$
\begin{aligned}
&\exists b_U,b_J\quad P(c(u))=P(\Delta(b_U,b_J))\\
&\quad\Longleftrightarrow\quad
\exists z\in\mathbb H^{2p-1}(W,L_p)\quad
(s-\delta z)|_U=0,\quad (s-\delta z)|_J=0.
\end{aligned}
$$

Here $s$ on the right is restricted to $W$ and $L_p$ is the lower
complex. The left side permits complex de Rham classes on the two
opens. [SideObstruction](SideObstruction.lean) proves both directions.
The same $z$ has to work on both sides. For fixed opens the test
is independent of the choice of filtered lift of the class. It also
ignores the choice of reduced representative and primitive whenever
the chart primitive is zero and the transition is compatible.

In the special situation where the induced filtered class of $e$
vanishes on $U$, one correction on $U$ works for every zero chart
primitive and every smaller $J$. It can be chosen before the chart
and the radii. Vanishing on $U$ in Betti cohomology alone has not
been shown to imply that filtered vanishing.

[GermCarrier](GermCarrier.lean) carries this calculation to the
annuli below. Under the joint condition and the rational splitting
test on the resulting filtered lifts at arbitrarily small inner radii,
the support proof gives a strict outside rank drop. The chart
primitive has been eliminated unconditionally. The joint condition
and the splitting test remain open in general.

### Complex corrections on whole annuli

Fix the class, the stratum, the thin carrier with quiet open $U$
and the observer from the separated bands. Let $V$ be a neighborhood
of the center $x$ and $f$ a regular function on a Zariski neighborhood
whose central level misses the generic point of the stratum. In the
domain of $f$ set

$$
J_l=\{y\in V\setminus A:l<|f(y)-f(x)|<R\}.
$$

[FilteredAnnulus](FilteredAnnulus.lean) and
[FilteredCarrier](FilteredCarrier.lean) prove a uniform obstruction.
If Hodge fails then on the resulting stratum, for every thin carrier,
there is one center and one period-one observer. For each chart $V$, section $f$ and outer radius $R>0$,
there is $0<d\le R$
such that **every** $0<l<d$ carries the same observer on $U\cup J_l$.
This $d$ works before choosing any analytic representative, pair of
primitives or transition. There is no effective estimate for $d$.

Write $u$ for the transition restricted to $U\cap J_l$, $c$ for the
rational comparison with holomorphic de Rham cohomology, $P$ for
projection to forms below degree $p$, and $\Delta$ for the signed
difference on the overlap. In degree $2p-1$, take **any complex**
de Rham classes $s$ on the two sides satisfying

$$
P(c(u))=P(\Delta s).
$$

[FilteredTransition](FilteredTransition.lean) uses the holomorphic
Poincaré lemma and a rational linear retraction of the constants.
[FilteredCorrection](FilteredCorrection.lean) lifts $c(u)-\Delta s$
to the filtered complex on this intersection. Write $w$ for any
lift and $i$ for its map into de Rham cohomology. Every additive
retraction $r$ of $c$ in the derived category satisfies

$$
r(i(w))+\Delta(r(s))=u.
$$

Consequently neither $i(w)$ nor any $r(i(w))$ comes from the two
sides in this obstruction. A rational correction leaving a class
in the lower comparison kernel also has such a filtered lift.
No purity assertion is used on the noncompact intersection.

**What would save a rank.** At each center admitting a proper central
level, choose one such level, chart and outer radius. For arbitrarily
small positive inner radii, find a complex match as above for which
every lift in that particular fiber splits after inclusion or after
at least one retraction. The representative, primitives and match
may all depend on the inner radius. Under these conditions
`support_from_filtered` constructs a closed algebraic support of depth
at least $k+1$ modulo $A$ and strictly decreases the outside rank.
The proof leaves the existence of those matches and the splitting
on that fiber open. The retraction gives no height or wire bound.

### Analytic lifts on the actual opens

Let $L_p$ be the complex of holomorphic forms in degrees below $p$,
and let $R_p$ be its quotient by rational constants. For $p>0$
fix one reduced analytic class $e$ of degree $2p-1$ with rational
boundary $v$ of degree $2p$. The proof works in the analytic derived
category of $X$. Restriction to an open uses the free abelian sheaf
on that open as source.

[OpenPeriodExt](OpenPeriodExt.lean), [DerivedOpen](DerivedOpen.lean)
and [OpenPrimitive](OpenPrimitive.lean) compare the singular period,
sheaf restriction and the connecting map of the actual complexes.
They give, for every analytic open $U$,

$$
v|_U=0\quad\Longleftrightarrow\quad
e|_U\text{ lifts to }\mathbb H^{2p-1}(U,L_p).
$$

Call such a lift a primitive. Fix a quiet open $U$ and a contractible
chart $V$. Primitives $a,b$ on the two opens exist for this same $e$.
[PrimitiveSupport](PrimitiveSupport.lean) produces one rational
transition $q$ of degree $2p-1$ on the intersection, for any such
choices of $a,b$. It compares to $a|_{U\cap V}-b|_{U\cap V}$ in
lower forms. Its Mayer–Vietoris boundary gives the boundary of $e$
on the union, with the shift isomorphism and signs fixed by the
two triangles in `comparesPrimitives`.

**What must survive shrinking.** For $J\subseteq V$ let $\Delta_J$
be the signed restriction from the two opens $U,J$ to their
intersection. Let $\lambda$ be the rational comparison to lower
forms with the same shift convention. If a correction $r$ on the
two sides matches the lower-form difference, the remaining class

$$
u=q|_{U\cap J}-\Delta_J r
$$

satisfies $\lambda(u)=0$. [PrimitiveBand](PrimitiveBand.lean)
proves that if $J\cup U$ carries a period-one observer then
$u$ cannot itself come from the two sides. The proof pulls back
the connecting map of the cover before testing that observer.
It allows a different correction on each $J$.

**Cost and support.** [AnalyticCarrier](AnalyticCarrier.lean)
applies this test on each of the separated bands. In a failure
of Hodge, the point and observer can be fixed before choosing the
reduced representative $e$, the two primitives and the transition.
For any compatible choices the same ATG price below holds.
An exact lower-form match on a band leaves a nonsplit rational
remainder there.

For the positive implication, near each point choose a chart $V$
and an algebraic deletion $D$ missing the generic point of the
stratum. On $J=V\setminus(A\cup D)$ it suffices to match the
lower-form difference and prove that every rational overlap class
killed by $\lambda$ comes from the two sides.
`support_from_analytic` then constructs an algebraic support of
depth at least $k+1$, strictly decreases the outside rank and
gives component detection when $k+1=p$. The two local conditions
are open in general. No vanishing of all the lower local cohomology
sheaves of the thin carrier is assumed.

### One observer on a sequence of annuli

[AnnularSupport](AnnularSupport.lean) takes a class forced by a
failure of Hodge. On a stalled stratum with generic point $z$,
each thin carrier gives a common point $x$ and one ambient
homology class $b$ with period $1$. They are fixed before the
following choices.

Choose a regular function $f$ near $x$ whose level through $x$
extends to an algebraic closed set missing $z$. Such a function
exists. Choose any neighborhood $N$ of $x$, another algebraic
closed set $E$ missing $z$, and any $R>0$.
[AnnularLift](AnnularLift.lean) first deletes the central level
from the new part. A finite carrier for the singular homology
class gives a positive inner radius.
[SeparatedBands](SeparatedBands.lean) iterates this with one $b$.
It gives opens $P_i$ in $N$ outside $A\cup E$ and positive radii with

$$
r_0=R,\qquad 2r_{i+1}<r_i,\qquad
2r_{i+1}< |f(y)-f(x)|<r_i\quad(y\in P_i).
$$

Here $A$ is the original omission. Each $P_i\cup U$ represents $b$.
The common open $U$ is kept intact. The representative may use
points of $U$ on the deleted level.

**One fixed union.** Put $Z=U\cup\bigcup_{i\ge0}P_i$.
[FilteredBands](FilteredBands.lean) recovers the same rational
class from both filtered inputs using injectivity of comparison.
There are classes $d_i$ on $Z$ pushing to $b$ and classes $a_i$
on the ambient pair $(X,Z)$ with

$$
\partial a_i=d_{i+1}-d_0.
$$

For each sequence of bits $w$, [BandBoundary](BandBoundary.lean)
and [FilteredBands](FilteredBands.lean) give a local reading $L_w$.
It uses the period on the selected side and vanishes on the other,
including $U$ and the reference band. For every such reading,

$$
L_w(d_0)=0,\qquad L_w(\partial a_i)=w_i.
$$

The selection supplies the bits. The construction does not recover
them from the ambient class. For any function $F$ from ambient
homology to the rationals, even a nonlinear one, a selected bit gives

$$
L_w(d_{i+1})-L_w(d_0)-
\bigl(F(b)-F(b)\bigr)=1.
$$

**Cost.** [BandCost](BandCost.lean) keeps $Z$ fixed.
One reference and $n$ further bands give $n$ independent
boundaries modulo $U$. Single-bit columns give an identity table.
For a real reconstruction $T$ with $B^kT$ integral and a correction
$G$ with entries in $B^q\mathbb Z$, the proved ATG bound for
integers $B\ge2$, $k\ge0$, $q\ge1$ and $e\ge0$ with
$\|I-T-G\|_F^2\le e^2 n$ is

$$
n\big((q\log B-\log 2)(1-e^2)+\log 2-\log(1+e)\big)
\le (k+q)\,\mathrm{rank}(T)\log B.
$$

The proof applies [Matrix.two_error_rank_log](../LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean)
at SHA-256 `528a85e4fc66ad03382f983b9b446970207441420bb8698cdb26d28c784ea6c9`.

**Support test.** For each center and unit observer where a
function as above exists, choose one such function, neighborhood,
deletion and radius. It suffices that on every resulting sequence
carrying this observer the relative boundary image has some finite
rank bound. The bound can depend on the entire sequence.
`support_from_annuli` then gives a deeper algebraic support,
a strict decrease in the outside rank and detection at final depth.
The required geometric control for even one suitable thin carrier
of a general filtered class remains open.

### Where the cancelled dimensions go

Fix the old algebraic set $A$, a maximal open $U$ on which the
period vanishes, and the old outside image rank $d$. Given $n$
disjoint new patches inside the complement of $A$, let $Z$ be
their union with $U$. Use rational homology and consider

$$
H_{2p+1}(X,Z)\xrightarrow{\partial} H_{2p}(Z)
\xrightarrow{\pi} H_{2p}(Z,U).
$$

[PatchLift](PatchLift.lean) represents each fixed unit lift on
its own patch joined to $U$. [WindowCut](WindowCut.lean) constructs
a linear functional for each patch that reads that unit, kills the
other units and kills the image of $U$. The units therefore stay
independent modulo $U$. Their images in $X$ span at most $d$
dimensions. [LocalTransfer](LocalTransfer.lean) exhibits a finite
subspace of the image of $\pi\partial$ of dimension at least
$n-d$. This argument allows the full image to be infinite dimensional.

[TransferBoundary](TransferBoundary.lean) applies this to the
filtered class forced by failure of Hodge. On a stalled stratum
with generic point $z$, every thin carrier has a point where,
in every neighborhood and after excluding any closed algebraic
set missing $z$ from the **new patches**, one can take

$$
n=d+m+1,\qquad \dim_{\mathbb Q}\mathrm{im}(\pi\partial)\ge m+1
\qquad (m\ge 0).
$$

One algebraic level misses $z$, meets a marked center and avoids
all other new patches. An odd relation puts one ambient unit on
both sides. In the union the two representatives differ by a
boundary. A relative class reading the marked side and killing
the other side evaluates to exactly $1$ on that boundary.
The common open $U$ can still meet the marked level.

An upper bound $m$ for these images on all sufficiently small
open additions after one such deletion at each point would
contradict the displayed lower bound. The bound and deletion
may vary with the point. Under that hypothesis,
`support_from_boundary` constructs a deeper algebraic
support, strictly decreases the outside rank and supplies a
detecting component at final depth. The filtered lifts have yet
to provide this bound or otherwise exclude the detected pairs.
The marked level alone does not establish support.

### One signed test per tuple

Write $d$ for the rational dimension of the old outside image.
A unit period makes $d$ positive. Fix a charged reference $y$ and
$d$ charged centers $t_i$ on one patch. Choose fixed lifts $b,u_i$
of their unit transitions. [OddPivot](OddPivot.lean) constructs
integers $w_i$ and a marked index $j$ with

$$
\sum_{i=1}^d w_i(u_i-b)=0,\qquad w_j\ \text{odd}.
$$

The proof splits the map on integer coefficients onto its image.
If every residual coefficient were even, the complementary matrix
would realize the identity modulo two with only $d-1$ calibrated
columns. The simultaneous rank bound rules this out. The relation
can be chosen before the coordinate is known.

Let $f$ be a regular coordinate varying on the stratum and set
$c=f(t_j)$. For this tuple it suffices to find **one** choice of
fixed lifts, relation, odd mark, rational-linear real probe $L$
and integer $k$ such that

$$
\left|\sum_{i=1}^d w_i\left(
\mathbf{1}_{f(t_i)=c}-\mathbf{1}_{f(y)=c}-L(u_i-b)
\right)-2k\right|<1.
$$

The probe contribution cancels exactly. If the marked center is
alone at its level, the expression is $|w_j-2k|\ge 1$ for every
probe and correction. Thus a successful test identifies a zero
or duplicate row. [FoldCharges](FoldCharges.lean) reconstructs
**all** requested columns with the same copying matrix. The
reconstruction uses $d-1$ columns, with zero error at both places.
The cost is $(d-1)\log 2$ against $d\log 2$.
[MarkedSupport](MarkedSupport.lean) proves that the preceding
parity probes imply this test on the same lifts. Successful charts
around the entire exception and its limit points yield a closed
algebraic support and a strict decrease in the outside rank.

### What a counterexample would force

[LevelTransport](LevelTransport.lean) constructs a stronger failure
witness. On a stalled stratum, every thin carrier would have
arbitrarily small patches with a varying regular section. For
**each** such coordinate there is a tuple of charged centers at
distinct levels. For every choice of fixed lifts an odd mark exists
and the signed test fails. One proper algebraic level isolates that
mark from this tuple. An odd multiple of its unit lift belongs to
the integer span of the other lifts, including the reference.

The level separates the chosen points. There is no proof that it
supports the Hodge class. An argument using the filtration must
still exclude these transfers or force a rank drop independently.

### What the saved rank measures

The constant complex sections already permit arbitrary calibrated
readings when $p>0$. [RationalProbes](RationalProbes.lean) extends
a rational-linear functional fixing the unit to a reader on the actual
stalk. [GermCalibration](GermCalibration.lean) realizes every real
table with $m$ columns using the same $m$ sections, even at coincident
points. Those sections require exactly $m$ reduced generators. Taking
the identity as the target leaves no strict saving.

Now keep the old omission $A$ and write $d$ for the rational rank of
the image of homology from its complement. The specified unit makes
$d$ positive. At each charged center [SharpSamples](SharpSamples.lean)
constructs one ambient class that lifts a unit transition on every
smaller admissible patch. Let $b$ be the reference lift and $u_i$ the
other lifts. Since they all have period one, $u_i-b$ belongs to a
kernel of dimension $d-1$. All the tables

$$
Z_{ij}=L_j(u_i-b)
$$

for rational-linear real probes factor through the same $d-1$ columns
of calibrated readings. This bound applies to the probe outputs.
A separate comparison with the required labels remains open.

### Which bit must survive

For a regular coordinate $f$ varying on the stratum, use one reference
point $y$ and $d$ charged points $t_i$. Choose their fixed lifts
together. For each requested complex value $c$, seek one probe $L_c$
such that, for every $i$,

$$
\mathbf{1}_{f(t_i)=c}-\mathbf{1}_{f(y)=c}
= L_c(u_i-b) + 2k_i,\qquad k_i\in\mathbb Z.
$$

The lifts must stay fixed across requests. The probe and integers
can depend on $c$. [SharpRecovery](SharpRecovery.lean) combines
these individual queries. At base two, with no denominator,
one divisibility digit and zero real error, the price comparison is

$$
(d-1)\log 2 < d\log 2.
$$

If this works on a chart around every point meeting the exception,
including accumulation points in $A$, the constructed support has
codimension at least $k+1$ on the current stratum of codimension $k$.
Adding it to $A$ strictly decreases the outside rank. A failure of
Hodge forces a point where, in every neighborhood, each admissible
coordinate and transition has a tuple defeating the queries.
Fixed lifts exist there. For every choice of them, some single value
cannot be recovered even with the even-integer allowance.

### What survives reduction by rational constants

Fix $p>0$. [GermPeriods](GermPeriods.lean) computes the kernel
on each degree-zero stalk of the actual projection from lower
forms to reduced forms. Its elements are precisely the rational
constant germs. [ConstantDescent](ConstantDescent.lean) shows that
a section in this kernel at one point is a single rational constant
on a neighborhood of that point.

This rules out a direct construction of coordinate multiplication.
Suppose a multiplier preserves zero and respects equality modulo
rational constants. Its value on the unit must vanish in the quotient.
If these unit images are the germs of one section, every evaluation
that reads rational constants correctly gives a locally constant
rational value. On a connected chart this cannot give a coordinate
that varies on the stratum. This argument applies to multiplication
on the whole quotient. A measurement on a selected family of links
has different requirements.

### Charging a family of analytic sections together

[GermRank](GermRank.lean) starts with $m$ degree-zero sections and
$r$ generators for their reduced germs at a center $x$. The relations
are rational, with an explicit positive denominator for each section.
Subtract the same reference reading from each sample reading.
The readers are additive on sections and return $q$ whenever the
germ at their own point equals the rational constant $q$.

There is one neighborhood of $x$ on which the centered matrix $C$
satisfies $\mathrm{rank}(CD)\le r$ for every number $n$ of sample
points and every real $m$ by $n$ matrix $D$. The neighborhood
is chosen before the reference point, samples, readers and $D$.
The reference need not be $x$. This matters when $x$ lies in the
old omission.

[CoupledLinks](CoupledLinks.lean) uses the actual transition on the
overlap. A charged center outside the omission has a unit reading
on every sufficiently small patch, from a boundary dying in both
patches. Excision gives this property at every exceptional point.
For a regular coordinate $f$, test $n$ values $c_j$ at a charged
reference $y$ and charged points $t_i$. The matrix is

$$
 T_{ij}=[f(t_i)=c_j]-[f(y)=c_j].
$$

For each test allow new calibrated readers, a new $D$ and a new
divisible correction $G$. Write $Z=CD$. With integer base $a\ge 2$,
integers $b\ge 0$, $q\ge 1$ and $0\le e<1$, require $a^b Z$
and $a^{-q}G$ integral and

$$
 \|T-Z-G\|_F^2\le n e^2,
$$

$$
 (b+q)r\log a <
 n\big((q\log a-\log 2)(1-e^2)+\log 2-\log(1+e)\big).
$$

The required bound for the actual analytic family is open.
The definition allows readers to depend on the joint test.
It does not identify a period with point evaluation.

[ActionCosts](ActionCosts.lean) proves that if the tests pass,
at most $n$ values occur on the exception near $x$. Otherwise
$n+1$ distinct values realize the identity, contradicting the
two-error rank bound. Excluding the finitely many levels missing
$x$ leaves only $f(x)$. The transition period itself now gives
a one-dimensional measurement and multiplication by $f(x)$
acts exactly on the tested links.

[GermSupport](GermSupport.lean) takes a coordinate varying on the
stratum in the original chart. The single remaining algebraic
level misses its generic point. Given the test on charts covering
the exception and its limit points, a finite subcover gives a
closed support with a strict drop in the original ambient image.
The construction includes $k=0$ and keeps the old omission.
It bounds neither the number of charts nor the degrees of the cuts.

### From coordinate multiplication to an algebraic support

On a chart $V$ choose a regular function $f$ varying on the part of
the stratum in the chart. Let $T$ be the transition functional.
Fix $m$ rational-linear complex measurements $R$ of overlap homology
and one complex endomorphism $L$ on their $m$ output coordinates.
Both are fixed before the center and precision are chosen.

The analytic test in [CoordinateAction](CoordinateAction.lean) is the
following. For every $y\in V$ outside the old omission and every
$B>0$, choose a smaller neighborhood of $y$. For boundaries on the
smaller overlap dying in both patches, write $w$ for their image on
the original overlap. Whenever $T(w)\ne0$, require

$$
 B\left\| L R(w)-f(y) R(w)\right\| < \left\|R(w)\right\|.
$$

At each exceptional center, excision supplies such a nonzero reading
on every smaller neighborhood. If $L-f(y)I$ were invertible, the
operator norm of its inverse plus one would be a forbidden $B$.
Thus $f(y)$ is a root of the characteristic polynomial of $L$.
The cost is at most $m$ distinct levels, including for nonnormal $L$.
The proof needs no uniform estimate on the inverse across centers.

[LinkSpectrum](LinkSpectrum.lean) forms the union of the algebraic
level sets for these roots. Each misses the generic point since
$f$ varies on the stratum. Allow a different chart and operator at
each point, including limit points in the old omission. Charts
missing the exceptional set need no measurements. A finite subcover
and intersection with the stratum give a closed set $D$ satisfying

$$
 \mathrm{codim}(D)\ge k+1,\qquad
 v|_{X\setminus(A\cup D)}=0,\qquad
 \dim I(A\cup D)<\dim I(A).
$$

At $k+1=p$ a component of $D$ detects the original unit and gives
the one-rank saving. The local charge counts levels. It does not
bound their projective degrees or the number of charts. The open
step is constructing $R,L$ with the stated relative estimate on
the actual filtered input. In particular, a measurement vector
that vanishes on a tested nonzero transition cannot pass.

### Excision with the observer fixed before the measurements

[JointObstruction](JointObstruction.lean) strengthens the failure
implication at the common point $x$. One normalized observer $b$
with period one lies in the ambient image from

$$
U\cup\bigl(N\setminus(A\cup D)\bigr)
$$

for every neighborhood $N$ of $x$ and every Zariski closed $D$
missing the generic point of $Z$. The quiet open $U$ stays intact.
The representative may vary. [JointLocalization](JointLocalization.lean)
minimizes the image dimension over both choices at once. This works
even when $x$ lies in $A$ or $D$.

**The measured object.** Take a contractible analytic neighborhood
$V$ of $x$, which can be chosen arbitrarily small.
[TransitionClass](TransitionClass.lean) constructs a rational
cohomology class on $V\cap U$ in degree $2p-1$. Its functional $T$
reads the period of each matched class on $V\cup U$.
[LocalExcision](LocalExcision.lean) retains a boundary on a smaller
overlap inside $V$. That boundary dies in the two smaller patches
separately. Its image $w$ on the original overlap still lifts to $b$.

**A simultaneous collision.** Suppose each measurement takes its
value at zero on boundaries dying in both patches after a suitable
shrinking and algebraic deletion. Each measurement may use different
choices. [PoleReadings](PoleReadings.lean) intersects the finitely
many neighborhoods and combines the deletions before excising.
Thus every finite family $F_i$ has one common $w$ satisfying

$$
T(w)=1,\qquad T(-w)=-1,\qquad F_i(rw)=F_i(0)
\quad(r\in\mathbb Q).
$$

Every decoder, including a nonlinear one, therefore has absolute
error at least one on one of the two signs. The zero output attains
one on both signs.

**Regular sections.** [SectionLinks](SectionLinks.lean) applies
this test to the maps on rational homology induced by regular tuples
on $V$ with values on $V\cap U$ avoiding a finite set $K$.
The tuple dimension is arbitrary. There is no positive distance
requirement. Thinness gives a point of $Z$ in the overlap. For each
omitted value, one coordinate differs at that point. Its scalar level
lies in a closed set missing the generic point of $Z$. Removing
the finite union lets the tuple extend as a map avoiding $K$.

[LinkRecovery](LinkRecovery.lean) allows an arbitrary collection of
these section measurements. Suppose for every $\epsilon>0$ agreement
with the zero boundary on some finite list forces the decoder output
to be within $\epsilon$ of its output on the zero boundary. Then
for every $\rho<1$ there is a pair $w,-w$ on which the error
exceeds $\rho$ on at least one sign. The list and the pair may depend
on the precision. This includes decoders with an exact finite
certificate on the zero input.

**A positive support construction.** [TransitionCut](TransitionCut.lean)
proves that if the transition on a smaller overlap splits as a sum
of restrictions from the two patches, the period vanishes on their
union. To get a global cut, it suffices at every point to obtain
such a splitting after a shrinking and a generic-point-preserving
deletion, or a finite recovery with error strictly below one on
both signs as specified in **linkFit**. This constructs a closed
$D'\subseteq Z$ of codimension at least $k+1$ with

$$
v|_{X\setminus(A\cup D')}=0,\qquad
\dim I(A\cup D')+1\le\dim I(A).
$$

At the last step the support contains a component with nonzero
period on the original unit. The missing input is a construction
from the filtered representatives. The collision concerns induced
homology maps. It leaves open transfers using additional information
and does not equate a period to a sum of point evaluations.

### Analytic lifts of all missing directions

Let $L_p$ be the quotient of the holomorphic de Rham complex by its
filtered subcomplex starting in degree $p$. Let $D_p$ be the mapping
fiber of the rational constants mapping to $L_p$. The coefficient
map is the one in the pinned statement. The terms of $D_p$ are
isomorphic to the rational constants in degree zero and to the
holomorphic $(j-1)$-forms in each degree $1\le j\le p$. The other
terms vanish. For $p=1$ only the constants and functions remain.

Projection gives a Betti class $B(d)$ for $d\in\mathbb H^{2p}(X,D_p)$.
The theorem **deligne_image** identifies its image with $H$. Write
$g=\dim_{\mathbb Q} J(V)-\dim_{\mathbb Q} P(V)$. We can choose
$g$ lifts $d_i$ and $g$ rational homology classes $x_j$ with

$$
\langle B(d_i),x_j\rangle=\delta_{ij}.
$$

Each $x_j$ lifts to the complement of every individual codimension
$p$ component. The choice of representative may depend on the
component. Each diagonal pair satisfies the arithmetic tests of
[ConiveauPeriods](ConiveauPeriods.lean) at every positive depth.
The integral bases in those tests may depend on the pair.

[DeligneFrame](DeligneFrame.lean) proves that $g$ is the largest
possible size of such an identity matrix. It takes a basis of the
image of $H$ in $V/A$ and realizes the dual coordinates by homology.
In the other direction the tests force independence modulo $A$.
The empty matrix covers $g=0$.

The theorem **hodge_iff_no_frame** requires ruling out every positive
size on every input. Even for one unit entry we still need a geometric
reason for the observer to detect a cycle, or an arithmetic construction
forcing a strict saving for that observer. The Deligne lift is
unconditional. A uniform upper bound of zero on the size was open in
the parent and remains open.

### One degree lower

The map from the rational constant complex to $L_p$ is injective for
$p>0$. Let $R_p$ be its cokernel. Thus degree zero is the quotient
of the holomorphic functions by the rational constants. The terms
in every nonzero degree agree with those of $L_p$. For $p=1$ only
degree zero remains.

[ReducedPeriods](ReducedPeriods.lean) uses the boundary map

$$
\partial:\mathbb H^{2p-1}(X,R_p)\longrightarrow H^{2p}(X,\mathbb Q).
$$

Its image is exactly $H$. In particular each lift used in a maximal
period matrix admits a representative one degree lower with the same
Betti class. The observer and its unit reading are unchanged.

The theorem **hodge_iff_reduced** asks for a strict local saving for
every rational observer $x$ with $\langle\partial e,x\rangle=1$.
The degree change alone gives no rank bound. The construction below
handles readings satisfying additional geometric conditions. Producing
an algebraic representative directly from arbitrary degree-one
transition functions remains open.

### A support construction that saves one rank

Fix $X,p,e,x$ as in **hodge_iff_reduced**, so $p>0$ and $x$ reads
one on $v=\partial e$. Take analytic opens $U,V$. The transition
input is a rational functional on $H_{2p-1}(U\cap V;\mathbb Q)$.
For each matched overlap cycle and union class, its value is the
period of $v$ on that class mapped into $X$. This is the existing
[overlap reading](OverlapBoundary.lean). In particular a class
from $U$ matches zero and has period zero.

Suppose a flat algebraic map $f:X\to Y$ to another smooth projective
integral complex variety has $\dim Y\ge p$, and the set

$$
f\bigl(X(\mathbb C)\setminus U\bigr)
$$

is totally disconnected. Countability suffices. This is a condition
on the **image** of the exceptional set. An individual fiber can
have positive dimension.

[TransitionSelection](TransitionSelection.lean) constructs a larger
analytic open $D$ with the same homology image as $U$. Write
$I(U)$ for the image of rational homology in degree $2p$ from $U$
in $X$, and $B$ for the dimension of the ambient homology in degree
$2p$. The exceptional values of $D$ form a finite set $S$ satisfying

$$
|S|+\dim I(U)\le B.
$$

To see how the selection works, take an observer still present on
the current open but absent on $U$. Enlarge $U$ maximally while
keeping that observer absent. Finite carriers justify unions of
chains. The remaining closed set is connected. A separation would
give two larger opens carrying the observer, and their union would
be the full space, so the two lifts would glue. The image of this
remaining set under $f$ contains at most one point. Intersecting
with the current open therefore costs at most one exceptional
value and removes at least one dimension. The selection uses
classical choice and gives no time bound for an algorithm.

[TransitionFibers](TransitionFibers.lean) takes the inverse image
of the corresponding closed scheme points. This supplies a closed
algebraic support $Z$ of codimension at least $p$ and a rational
class supported on $Z$ mapping to $v$. The proof finds a point
$z\in Z$ of codimension exactly $p$ whose component period $a$
on $x$ is nonzero. This also forces $\dim Y=p$.

[TransitionSaving](TransitionSaving.lean) uses the single component
with coefficient $1/a$. This counts one component for the correction
and at most $B-\dim I(U)$ fibers for the full support. The scaled
component recovers the unit reading on $x$. Its class may differ
from $v$. The proof gives no bound on the degrees of those fibers
or the height of $1/a$.

| Same normalized pair under the stated conditions | Identity | Constructed correction |
| --- | --- | --- |
| Size, base, denominator exponent, precision exponent | $1,2,0,1$ | $1,2,0,1$ |
| Local matrix $C$ | $0$ | $1$ |
| Residual $Z$ in the matrix test | $1$ | $0$ |
| Divisible error and real error | $0,0$ | $0,0$ |
| Paid rank | 1 | 0 |
| Right side minus left side | $0$ | $\log 2$ |

The parent constructs a detectable cycle from the stated analytic
and geometric data. For $h=\dim H$, the signed rank difference is at most
$h-1$ on this branch. Thus $h=1$ closes the inclusion on that input.
We have no proof supplying the required patches and maps on every
input. No uniform rank improvement is claimed.

The transition test uses rational homology on analytic opens. An
arbitrary class in the reduced complex does not come with the
required overlap reading. The theorem **finite_transition_saving**
uses the readings already constructed by **finiteWitness**. Each
choice of the last label gives a candidate $U$ formed by erasing that
label. One successful projection for one such $U$ suffices for that
observer. The separate theorem **contractible_saving** works on a
contractible first patch with countably many exceptional values and
requires no overlap reading.

### Connected exceptional sets

[ChartSupport](ChartSupport.lean) keeps the same normalized pair
and the same overlap reading. Write $K=X(\mathbb C)\setminus U$.
Suppose $K$ lies in the image of an open embedding

$$
c:F\times E\longrightarrow X(\mathbb C)
$$

with $F$ compact and $E$ a proper real normed space. The chart
comes with an inverse on its image. Take a flat algebraic map $f$
as above and require $f(c(a,0))=y$ for all $a\in F$. The chart
need not respect $f$ away from its center. There is **no restriction
on the number or connectedness of the values in** $f(K)$.

The inverse image of $K$ has bounded normal coordinate. Choose
$r\ge0$ strictly larger than all those norms. On the complement
of the algebraic fiber over $y$, the normal coordinate $w$ in the
chart is nonzero. Move it by

$$
w\longmapsto\max\left(1,\frac{t r}{\lVert w\rVert}\right)w,
\qquad 0\le t\le1.
$$

The motion fixes the exterior of a compact part of the chart and
extends by the identity. At time one its image is in $U$. Homotopy
invariance gives the same ambient homology class. The transition
therefore vanishes off the **single closed fiber** over $y$.
The fiber supports the full class. A component in it realizes the
unit reading with the exact cost in the table above.

For the observer alone the chart condition may hold separately
on relatively clopen pieces of $K$. Each exceptional point must have
such a neighborhood, with its own chart and center over a point of
the same target. A connected missed set meets just one side of each
clopen separation. The proof selects one chart and hence one detected
fiber. The one-fiber bound for the whole class requires a single
chart covering $K$.

In a single point chart with $F$ the one-point space, the identity
of $X$ serves as the algebraic map. For $p\le\dim X$ the unit reading
then forces $p=\dim X$ and the class is algebraic. This case assumes
that the exceptional set lies in the chart.

| Same normalized transition with a single chart | Identity or projection test | Chart test |
| --- | --- | --- |
| Full support when $f(K)$ can be connected with interior | No general bound from the projection test | One fiber |
| Paid rank in the identity or constructed correction | 1 for the identity | 0 |
| Margin at size one | 0 for the identity | $\log 2$ |
| Uniform availability of charts on all inputs | Open | Open |

### From the last overlap to signed points

[PointPeriods](PointPeriods.lean) takes each specified degree
$2p-1$ overlap class below all the way to a finite combination of
points. The construction works for **every** choice of last patch.
It preserves the same unit period and all the required lifts.
The choices at later steps can depend on the last patch.

[ConstrainedOverlap](ConstrainedOverlap.lean) keeps the entire
linear space of compatible lifts at each step. Only its image
under the connecting map is eligible at the next step. The new
functional reads exactly the parent value on this image. To fix
the initial vector, start with its line and require value one.

At the final overlap let $a$ be the degree-zero class and $F$ the
transferred functional. [PointChains](PointChains.lean) gives a
finite set $I$, points $y_i$, integers $z_i$ and a positive integer
$D$ with

$$
\sum_{i\in I} z_i=0,\qquad
\sum_{i\in I} z_i [y_i]=D a,\qquad
\sum_{i\in I} z_i F([y_i])=D.
$$

The first equality uses the map to the patch in degree zero.
The point classes are distinct in rational singular homology.
No uniform bound on $|I|$, $D$ or the sizes of the $z_i$ is known
from this argument.

This descent works for arbitrary normalized rational readings.
It supplies no codimension-$p$ algebraic cycle on the original
variety. In `hodge_iff_point_descent` the open step is to use
both filtered representatives to obtain a strict saving for **one**
such observer whenever a witness exists. The arithmetic comparisons
below use the same observer before and after descent.

### A finite family and one shared period

Start with the open $U$ off the selected smooth piece inside $R$,
as defined below. Add contractible open patches, each contained in
a neighborhood where the relative class vanishes. If a unit period
exists on $R$, [FiniteOverlapPeriods](FiniteOverlapPeriods.lean)
finds a family of minimum cardinality $m$ carrying such a period.
Every family of fewer eligible patches gives zero, including
every single patch. Thus $2\le m<\infty$. There is no uniform
upper bound on $m$ in the proof.

Fix the resulting degree $2p$ class on $R$. Pick **any** of the
$m$ patches as the last patch $T$. Let $W$ be $U$ together with
the other patches. There is a cycle class $z$ in degree $2p-1$ on
the overlap and a rational functional $b$ there with

$$
z\in\ker\big(H_{2p-1}(T\cap W)\to H_{2p-1}(W)\big),
\qquad b(z)=1.
$$

Each choice of last patch recovers the same class on $R$, and thus
the same ambient observer. The corresponding $b$ cannot come from
$W$, since every functional from $W$ reads zero on $z$. These $m$
tests give one period. Counting them as $m$ independent tensor
coordinates would require a separate argument.

The theorem `hodge_iff_finite_overlap` requires one witness with a
strict local matrix saving whenever witnesses exist for an input.
The proof quantifies over all varieties, both filtered representatives,
all eligible smooth pieces and every relative reading. A failure of
gluing yields an exclusion after which **all** minimum-size witnesses
fail the arithmetic comparison.

| Test | Parent | This revision | Required |
| --- | --- | --- | --- |
| Location of a unit reading | Signed points in degree zero | Signed points in degree zero | One witness with a strict saving |
| Reading on the stated kernel if gluing fails | 1 | 1 | 0 for an extension from $W$ |
| Guaranteed matrix rank decrease at the identity threshold | 0 | 0 | At least 1 |

### What must glue

Use the smooth piece of codimension $k<p$ described below. After a
further algebraic deletion $D$ of codimension at least $k+1$, write
$R=X\setminus(A\cup D)$ and let $U$ be the complement of the piece in $R$.
The restricted relative class $c$ has degree $2p$. At every point of
the piece there are arbitrarily small analytic neighborhoods on which
the relative cohomology group in this degree is zero. This works for
every such $D$.

[NeighborhoodPeriods](NeighborhoodPeriods.lean) proves that Hodge is
equivalent to finding, for each input, some such $D$, one open
$V\subseteq R$ with $V\cup U=R$, and a rational linear functional
$b$ on $H_{2p-1}(U;\mathbb Q)$ satisfying

$$
\langle c|_V,a\rangle=b(\partial j_*a)
\qquad\text{for all }a\in H_{2p}(V,V\cap U;\mathbb Q).
$$

Here $j$ includes the pair into $(R,U)$ and $\partial$ is its
homology boundary after applying $j_*$. The same $b$ must work for
all $a$. The duality and subdivision arguments allow any one covering
neighborhood. The class itself may remain nonzero there.

A counterexample would give a single period-one observer for which
every such $D$ and $V$ admit an $a$ with $\partial j_*a=0$ and
$\langle c|_V,a\rangle=1$. Thus the discrepancy on this test would
be **1 for every choice of $b$**. Its required value is 0. The local
vanishing theorem alone supplies no bound on that discrepancy over
a covering neighborhood.

### What a dimension drop would prove

Let $v$ be a rational class of degree $2p$ with both filtered
representatives. Write $I(A)$ for the image of rational homology in
degree $2p$ from the complement of a closed algebraic subset $A$
into the homology of $X$. Fix $0\le k<p$. On that complement suppose
the restriction of $v$ is supported on one smooth piece of codimension
$k$ and evaluates to one on some homology class there. Here $A$ has
codimension at least $k$ and contains the singular locus of the
component. [ConiveauPeriods](ConiveauPeriods.lean) proves that the full
Hodge statement is equivalent to finding a closed $D$ of codimension
at least $k+1$ with

$$
\dim I(A)-\dim I(A\cup D)\ge 1.
$$

The lost direction may be unrelated to the specified period.
In a counterexample, the first failed increase in support codimension
gives one $A$ for which this difference is **zero for every such $D$**.
This includes the possibility $k=0$. At $k=p-1$ even a prescribed
lift on the open survives. At earlier steps the representative may
change. The relative class still reads one in each case.

| Test on the same input | Parent | This revision | Needed |
| --- | --- | --- | --- |
| Available lower bound for the dimension lost | 0 by inclusion | 0 by inclusion | At least 1 for some $D$ |
| Guaranteed decrease in the matrix rank at the identity threshold | 0 | 0 | At least 1 |
| Excess in the exhibited plane weight exponent | $27M$ bits | $27M$ bits | At most 0 |

The first row measures the geometric target. Constructing a
deletion from the filtered representatives is open.

### Plane comparison

For a counterexample the period comparison fixes a prime
$8t<q\le16t$. Set $M=tq^2$ and $C=q^2+8tq$. At $M\ge21840$ the
sufficient test requires a spectral placement and one simultaneous
representation with memory $m>0$, common error allowance $r$ and
compatible weight $s$ satisfying

$$
t^{10}r\le m,\qquad
39\log(m^C2^M)\le M\log(t^6/294912),\qquad
s^{28}\le 2^M.
$$

| Quantity | Parent | This revision |
| --- | --- | --- |
| Best exhibited weight | $2^M$ | $2^M$ |
| Excess in the exponent of the best exhibited $s^{28}$ | $27M$ bits | $27M$ bits |
| Mixtures of univariate charts with total degree at most $r$ | At least $2^M$ for $t\ge2$ | Same |
| Commutative domains with common loss and whole-word evaluations | At least $2^M$ for $t\ge8$ | Same |
| General geometric construction passing all three tests | Missing | Missing |
| Spectral placement without additional hypotheses | Missing | Missing |

### Local corrections

[CoherentPeriods](CoherentPeriods.lean) proves `hodge_iff_repair`
through [the dyadic drop criterion](PrimeProducts.lean). Fix a
basis with integral periods for the Hodge class. For each lattice
element where the period is odd, one may choose any positive size
$n$. Every entry of the rational matrix $C$ is an independent local
reading of that same element. A reading pairs a lift on an open
complement with a rational cohomology class there. The class must
vanish on a further complement. The excluded supports have
codimension at least $p$. Here $C$ denotes the matrix of corrections.

Take an integer base $a\ge2$, integers $b\ge0$ and $q\ge1$, and
$0\le e<1$. This $q$ is a precision exponent. For real matrices
$Z,G$ require $a^b Z$ and $a^{-q}G$ integral. A saving requires

$$
\|I-C-Z-G\|_F^2\le n e^2,
$$

$$
(b+q)\,\mathrm{rank}(Z)\log a <
n\left((q\log a-\log 2)(1-e^2)+\log 2-\log(1+e)\right).
$$

| Local comparison | Parent | This revision |
| --- | --- | --- |
| Full set of allowed entry values | Rational cycle periods | Same |
| Identity with $a=2$, $b=0$, $q=1$, $e=0$ and $C=G=0$ | Equality | Both sides equal $n\log 2$ |
| Required rank at these parameters | At most $n-1$ | At most $n-1$ |
| Construction for every odd period | Missing | Missing |

[LocalReadings](LocalReadings.lean) explains the obstruction.
A single observer annihilating the rational cycle span forces
$C=0$ even with all the independent local choices. The two-error
rank bound then precludes the strict inequality. One detectable
cycle suffices to give a saving at size one. Producing the
correction from the Hodge conditions remains open.

This local criterion has no spectral premise. Its equality margin
is a separate measurement from the $27M$ bits of the plane comparison.
[BoundaryPeriods](BoundaryPeriods.lean) and
[BoundaryPrice](../LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/BoundaryPrice.lean)
retain the earlier bound for $t\ge8$. The optimum for unrestricted
matrix limits remains unmeasured.

<details>
<summary>Lean declarations and source hashes for this comparison</summary>

The hashes below are SHA-256 digests of the Lean sources. The unchanged
arithmetic benchmarks use the same files as the parent revision.

| Module | Declarations | SHA-256 |
| --- | --- | --- |
| [CyclotomicSeparation](../LegendreTensor/Mathlib/LinearAlgebra/CyclotomicSeparation.lean) | `binaryField_dimension`, `exists_binaryRoot_kernel` | `2a82480600a075016ce50a9afafecf3cab0828c12eec2f0e8109a4c8ad9c1da7` |
| [RationalFiltration](RationalFiltration.lean) | `comparison_fixed`, `hodge_mem_iff_single` | `94f6375a6add1de4325ed38a135d947d25da8326a7e2991aed8696686fad318e` |
| [PeriodDetector](PeriodDetector.lean) | `combine_forms`, `detector_exists` | `2423d2c48d788011079580c990e899b9d326c4896f3b5e4ec64fc6cae23a6520` |
| [DetectorPeriods](DetectorPeriods.lean) | `detector_gap`, `hodge_iff_joint_rank` | `89ede34aaa6e3a02a4eaf0967393e054f06d46f7282c0cbc40d887db42e22111` |
| [AnalyticSequence](AnalyticSequence.lean) | `shifted_lift`, `hyper_exact`, `hyper_fiber_iff` | `9df881da81d00fd1fc8183bc6d0008de1b123431de9ba465a9fd2c20bbad7dc2` |
| [LowerForms](LowerForms.lean) | `low_projection_iso`, `lower_one`, `lower_kernel_iff` | `10785961e088e099a84116aff1d2b1d8d4f12eb3d0aa9afa8003fb4d089507d0` |
| [DelignePeriods](DelignePeriods.lean) | `forget_zero_iso`, `formTerm`, `deligne_outside`, `deligne_image` | `888205944ca9c957efca5f00b766655fe19cdea211b6df0084e42babb7d4de86` |
| [DeligneFrame](DeligneFrame.lean) | `missing_rank_eq`, `maximal_deligne_frame`, `deligne_frame_bound`, `frame_gap`, `hodge_iff_no_frame` | `8e4d38d0aae0bb200729cc4ab085eee2930452b0ee7ebd3b3778dc5be6a5a73a` |
| [ReducedPeriods](ReducedPeriods.lean) | `compareLow_mono`, `reduced_one`, `reduce_lift`, `reduced_image`, `hodge_iff_reduced` | `2c0df40c43af352fd7271d0b0919c96c31d4285b4478f25b8c1f45786d516f07` |
| [TransitionFibers](TransitionFibers.lean) | `defect_depth`, `detect_inside`, `from_first_zero`, `fibers_carry`, `fiber_witness` | `1fd1c3a3ebb52724be55b30a77226e6d82916347cf67d4bf478de8b589c01d8f` |
| [TransitionSelection](TransitionSelection.lean) | `connected_defect`, `step_fiber`, `select_fibers` | `027f72dd0f512e9f72287ec36bd289ab9c0532fb0f8dca62e72e112a2462e523` |
| [TransitionSaving](TransitionSaving.lean) | `scalarRepair`, `price_component`, `scalarRepair.saving`, `transition_saving`, `transition_gap`, `contractible_saving`, `finite_transition_saving` | `7b49ca7978cd569053c1a46e2217f8f63fcae57783f61d81e3826e41ab8e3b6c` |
| [ChartSupport](ChartSupport.lean) | `chart_move`, `centralFiber`, `displace_fiber`, `centralRepair`, `repair_missed`, `chart_support`, `chartPieces`, `pieces_save`, `chart_transition_saving`, `point_chart_support` | `6027496d73ed7fbd4bf96de5750fcbf2bcc1e44222d7a36785cc38712c074000` |
| [TopChart](TopChart.lean) | `compact_exterior_zero`, `chart_intersection_zero`, `chart_injective` | `e35cd3bd10bf40eae0bd9ac9b987604e46ff5f1200a3cb74002e02cc1b81505d` |
| [TopCycles](TopCycles.lean) | `missed_chart`, `top_repair`, `top_transition`, `top_span`, `top_inclusion`, `high_observer_zero`, `upper_span`, `upper_gap`, `hodge_iff_interior` | `8f0095280047e7ff3c09151482fd4a723e14039e46497d70aa1a6e8f9bd3ba1d` |
| [TopPush](TopPush.lean) | `push_repair`, `pushKernel`, `save_outside_kernel`, `restrictedPeriods`, `restricted_frame`, `push_gap`, `hodge_iff_push_kernel` | `a62d0c1b827ce06302738148d572e92a4e7910afc03f569e1fb4d6c448e92403` |
| [OpenFiber](OpenFiber.lean) | `mapDomain`, `closeOnX`, `close_depth`, `exact_in_domain` | `7cb7d857450ff3bb66f829c1efdbfa4cf8d88986de38a7c0ae345d8771ec1353` |
| [OpenPush](OpenPush.lean) | `omitPoint`, `move_to_every_point`, `full_depth_point`, `openPush`, `openPush_avoids`, `openRepairAt`, `openRepair`, `shared_open_fiber`, `open_push_repair`, `open_push_zero`, `open_push_unique` | `6e5968f788137a4c0e8f2d28f628d1bcb206c7e0984fdc92ba9e9557b0052a97` |
| [OpenKernel](OpenKernel.lean) | `unobserved`, `open_saving`, `openResidual`, `residual_le`, `residualPeriods`, `restricted_kernel`, `open_gap`, `residual_zero_algebraic`, `deep_domain`, `transition_cut`, `hodge_iff_unobserved` | `4b52777f27d2952ffd47ad7f152ec695b9d689177ed8fb942c12d4349fcab52d` |
| [MovingLevels](MovingLevels.lean) | `closedLevels`, `select_levels` | `13feb02cc240280474fa5807dca0e1fa655eb48605d1f6c8763728c2a0aa8dfa` |
| [LinkBoundary](LinkBoundary.lean) | `LinkSpace`, `LinkMap`, `linkTest`, `link_vanish`, `link_stable` | `81b5ce44b0c34876f68a122afc532c9b2c9827d9795da6c4e66a12d6d77d7a97` |
| [LinkSupport](LinkSupport.lean) | `linkApprox`, `link_support`, `hasLink`, `link_repair`, `hodge_of_links` | `47319b4fa2166057c53ac29040fa77b4440b7a0ef0799054d3f4e52209068aa9` |
| [ExteriorTests](ExteriorTests.lean) | `ProbeSpace`, `exteriorMap`, `exterior_tests` | `ccc943b95377ca50ae00db2e297c645c2c5f6d6a34c524a23a64dd5b7ced1702` |
| [LevelTests](LevelTests.lean) | `levelClosure`, `dense_levels`, `levelFamily`, `simultaneous_match`, `overlapTuple`, `exteriorReading`, `level_tests` | `9124e1f9bf37d7cf18db584610d4f263ef66f1f11791e142a7145dcfbb999f16` |
| [MeasuredSupport](MeasuredSupport.lean) | `level_lifts`, `measured_support`, `measured`, `measured_repair`, `silentObserver`, `silentSpan`, `silentPeriods`, `silent_algebraic`, `measured_gap`, `measured_cut`, `hodge_iff_silent` | `33c9f33b424edc33e114a0310cc53cf260a39ef23801c6e47087553716a73a5c` |
| [CoordinateProbe](CoordinateProbe.lean) | `LocalSection`, `section_levels`, `sectionTuple`, `fromSections`, `sectionTuple_levels`, `chart_sections`, `chart_tests` | `903baefb52ad0d5e23ef2c3e2309699633df1cac9ee428454663f9a32c940d12` |
| [ProbeTransition](ProbeTransition.lean) | `probeSupport`, `joint_measure`, `joint_support`, `nonlinear_reading`, `hasProbes`, `probes_of_sum`, `probe_support`, `probeSpan`, `probe_gap`, `probe_repair`, `hodge_of_probes` | `5a61390e8f0ce652313bc5ee73f2be2de1ba3cad9eb58e788ae10347f1e00e5f` |
| [DenseOverlap](DenseOverlap.lean) | `away_meets`, `overlap_adherent`, `raw_exterior_zero`, `confined`, `shrink_iff`, `finite_witness_collision` | `21bcccb6c4c554791497fed803568126ddb12cdd867aaab7d5a9fe9f5792d3f5` |
| [AnalyticMovement](AnalyticMovement.lean) | `localRange`, `localRange.move` | `3128711d0beb64b1312f7578a10f47e4ff35ba566a5df24fdb6f5bf6fdd56ab6` |
| [AnalyticRefinement](AnalyticRefinement.lean) | `analytic_move`, `analytic_injective`, `analytic_refine` | `1fc9d3cc322fb8ff20c76efd23415883c91dcd3e83aca34e09af96fdbe0343b8` |
| [ProperLevels](ProperLevels.lean) | `dense_proper_levels` | `6aec5dbe0defe096ad63b486c1e4f771cfd9683435d0f891364b7da60be38342` |
| [LocalMeasurements](LocalMeasurements.lean) | `matched_unique` | `42d6e5294c93e5cb44c9d0f1998ffcf9b06aacd80ff374a8999321b637d73a79` |
| [WitnessSupport](WitnessSupport.lean) | `earlier_zero`, `puncture_zero`, `chargedCut`, `paidLevel`, `pay_reading`, `paidLevel.saving`, `witness_levels`, `readsLift`, `visibleBoundary`, `selectedLevel`, `finite_levels`, `support_by_levels`, `hodge_of_one_reading` | `6291aaf0cc98fb7d82a13e9cc41d3f04840f20b84bcd11be9af3716f810d2b3a` |
| [LocalCrossing](LocalCrossing.lean) | `away_connected` | `fc22870f70c1014771170412fb5e54ce5a3b95395d93d20557a9bd995ef47917` |
| [ChartEscape](ChartEscape.lean) | `canExit`, `chart_exit` | `83e7061e53a4f91a598d184d89fdf63617e34b14eebc92dc5b40fdc0ba253f07` |
| [BarrierTest](BarrierTest.lean) | `exit_adherent`, `exit_zero`, `chart_projection_zero`, `witness_chart_zero` | `bde979da9cab966192d36ee8875d662e212fe951b9c9bb84eeb3d5b05c92228e` |
| [CutRetraction](CutRetraction.lean) | `project_relative_map`, `saturated`, `saturated.inf`, `saturated.sup`, `onPatch`, `patch_natural`, `split_retraction` | `350fefb63cf82fb298d96a6b11b94ec943575a215700e11b171df597266dcf46` |
| [LocalRetraction](LocalRetraction.lean) | `assemble_zero`, `fixedLocally`, `fixedLocally.everywhere` | `85574275dd2b372e0d1edd257a25ff665ee9ccf1318141e53ff6d8b6673fad8b` |
| [FiberSlices](FiberSlices.lean) | `sliceProduct`, `baseMap`, `normalMap`, `sliceAtPoint`, `retractAt`, `retract_fixed`, `test_slices` | `ae7e759caac953ebb8febe85cd19855913fc6e89d4e0b82f9ded239eec0f0ff3` |
| [RoundLink](RoundLink.lean) | `joint_slices`, `joint_normal` | `bdeebdf0511c3efccba728fc8ae9bf4fd397e8e4720248650b6462adbe01f3b5` |
| [TubeBoundary](TubeBoundary.lean) | `outerRegion`, `normalTube`, `tube_gap`, `tube_boundary` | `f42426d520b1f94c10e82931d288dbf5f0814c8481ed2c13c7143bf8c0b5fe6b` |
| [TubeTransition](TubeTransition.lean) | `transitionOnly`, `transitionOnly.zero`, `product_tube`, `normalSlack`, `tube_level` | `c854479f838db6f272bcbdc31f465ebb1002649f0a05d79df6cfba89f9225d2d` |
| [TubeCost](TubeCost.lean) | `tube_charges`, `product_support`, `silent_rank_drop`, `product_rank_drop`, `tubeFor`, `tubeFor.saving`, `hodge_of_tubes` | `aee17c9e35faff862dea31e18f31667015341b17324246757a8e16133f9c447f` |
| [TubeSlice](TubeSlice.lean) | `one_fiber`, `spherePoint`, `spherePoint_norm`, `move_to_sphere` | `4ec677633bdd41fb65bc1c283c6b681c0375759e5cd8bc2f4e6e706523b92209` |
| [SphereTest](SphereTest.lean) | `sphereFit`, `sphereFit.of_slack`, `sphereFit.tube`, `sphereFit.gap`, `sphere_detects` | `3eefd7543a3ceddd529553753516a76d1d77d28657a1f580b7e6514eba687c31` |
| [SphereCut](SphereCut.lean) | `sphere_excludes`, `tube_excludes`, `excluded_component`, `sphere_charges` | `6691ca727194c4b1ef2680723abb083aaf0c3dd81a94937430af8c41217d3c01` |
| [SphereCost](SphereCost.lean) | `sphere_support`, `sphere_rank_drop`, `sphereFor`, `tubeFor.sphere`, `sphereFor.saving`, `hodge_of_spheres` | `9b2f50ce7e4abf1cc370a7a4c6be08723cc19342d23a9b271a9c2aefbbb4fc16` |
| [ScalarCollar](ScalarCollar.lean) | `diskCollar`, `collar_extension` | `c8d3d13467310ae36a6b243504022ef04addc567e7b0bdabe1c5e1899adec19e` |
| [CircleClamp](CircleClamp.lean) | `circleFit`, `circle_zero` | `fcb86aed9ac45152f8cc6388e2286e22419bd3c2a6823d93db100005adcec589` |
| [StratumCut](StratumCut.lean) | `markedCut`, `markedZero`, `marked_proper`, `marked_depth`, `marked_vanish` | `79e58233b352519b9a1db09af1b33b923dec565d37a759ec41c28485f9fe688d` |
| [PhaseSection](PhaseSection.lean) | `phaseSamples`, `common_phase` | `325b0d29b92146cc0cd24b4cd0c5460680411ef7ba1473077e95f4ef8fcc4a77` |
| [PhaseMargin](PhaseMargin.lean) | `phase_equation` | `f12c8e61778f77cb6a55bd9694a89ea9c772a9139a544d2b71ffd3d699277768` |
| [CircleDescent](CircleDescent.lean) | `circleSystem`, `circle_support`, `circle_drop`, `stable_collision`, `hodge_of_circles` | `4ba0fd6cc9c435f740364482e6dfb133de2f9c9b744f897a8455bda2a480c7b1` |
| [BoundaryRatios](BoundaryRatios.lean) | `markedRim`, `rimEnds`, `endPhase`, `endPhase_value`, `endPhase_norm`, `rimEval`, `rimEval_value`, `rimRatios` | `aff6fff03a47aac235c998b640fc249b5abec10c9bc733c00692a76622cf5d99` |
| [CompactReadings](CompactReadings.lean) | `rimClosure`, `distinguishesPhase`, `phase_from_pairs` | `6e1b3a45601d57977bcd74535282d5674eebd29976e378fd470519ffb850a797` |
| [ProductCut](ProductCut.lean) | `extend_ratio` | `833d7a63ef161f3363014b83c116e1d20b019244276bfdf9083736124394d6ad` |
| [RatioCollision](RatioCollision.lean) | `ratio_drop`, `ratio_price`, `ratio_collision` | `06ea59fee80bffa43bf8dc77cf6353ff67dd2fc0b4f5c237e26dc9a2489b39e7` |
| [BoundaryPair](BoundaryPair.lean) | `separate_section`, `compact_collision`, `conjugate_gap` | `670627c9dc96103fc2860fa5a707e9d6ea117c96928c5cd33ab930368f73de94` |
| [PhaseQuotient](PhaseQuotient.lean) | `conjugate_ratio`, `simplePairs`, `simplePairs.distinguish`, `ratioSystem`, `ratio_unstable`, `hodge_of_ratios` | `fa23b1ac9dd484bebe709c364a694a2c23857fe483916684dbe346561dda76d4` |
| [MovingPatch](MovingPatch.lean) | `moving_patch` | `a725f7f26e8c33151ee6f414fa2b5b774f6e02e2a2a3ec1af9249b0a4585b8ee` |
| [SliceRank](SliceRank.lean) | `sectionRow`, `rowSpan`, `rowCode`, `row_price`, `row_attained`, `row_equation` | `e58808d73417ba2db2800e61b5d1bb832a2434a87a4e684406c0491d983781d4` |
| [SliceSupport](SliceSupport.lean) | `markedLevel`, `level_equation`, `level_drop` | `7b7a6b2e2f3616955fff0ce9f06a0f3a1f0114abf45124f052731287b6a76e84` |
| [SliceDescent](SliceDescent.lean) | `level_price`, `sliceSystem`, `slice_unstable`, `hodge_of_slices` | `65618fa278ae6c8ac0db5ee5f56dfb4eca6c5cd6e6539e404d06166b68bb2966` |
| [QuietCarrier](QuietCarrier.lean) | `quietOn`, `quietOn.shrink`, `maximalQuiet`, `maximal_quiet` | `bd143c72779201688b26d6028a76e20d221e39faaa357c13eb2b64b888757faa` |
| [ThinCarrier](ThinCarrier.lean) | `exceptionSet`, `exception_inside`, `exception_charge`, `thinCarrier`, `thin_carrier` | `b1091165074e13bb59cb56f843452fd0879a65526641fc2b5395a42ac6690af5` |
| [CarrierCut](CarrierCut.lean) | `fullGerm`, `carrier_drop` | `f5a0fa159e249c63837f96cdb9daa12e72fb4bdf6203cb3730eff414247a2f72` |
| [CarrierPrice](CarrierPrice.lean) | `stratumRows`, `localRows`, `local_span`, `local_price` | `958869ca362c07495a73ad3a2c43ddbd4d827f3351515432ef9d92e114965645` |
| [CarrierProducts](CarrierProducts.lean) | `anchorTable`, `anchor_products` | `c5be912930673b9bbbd77e78d20c39a9dd4d34c715a94c56a34f322664066012` |
| [CarrierPowers](CarrierPowers.lean) | `power_price`, `momentCost`, `inverse_price` | `3a675a7b63554656bb048cedef862da261ed031b8444b7ac63bb704d2884d7ba` |
| [CarrierObserver](CarrierObserver.lean) | `nearImage`, `fixed_observer` | `431740f248e4e276fbe4c73ee947aa9e7649e02370e7f92aec9de417e9f0ae9e` |
| [CarrierDescent](CarrierDescent.lean) | `carrierPrices`, `carrier_prices`, `localizedObserver`, `obstruction_at_point`, `forcedCarrier`, `carrier_of_failed_class`, `hodge_failure_at_point` | `c762da956b14efb19298ce5e3ee3a64e6a90b9648f2be89040b8d550e730a410` |
| [JointLocalization](JointLocalization.lean) | `genericPatch`, `genericPatch.neighborhood`, `genericPatch.inter`, `genericPatch.hit`, `jointLift`, `observer_after_deletions` | `dd9b147ce6cd8bcb9e4aec7d42f00ddf23222d39eaa59109d6c4a560225d65f9` |
| [LocalExcision](LocalExcision.lean) | `linkLift`, `transition_exists`, `read_link`, `excise_link` | `67c8ab2751a02f899425e0e6bfeafa16fd0b6337c50529037f03abf4c977f392` |
| [PoleReadings](PoleReadings.lean) | `blindAfter`, `common_invisible`, `link_collision` | `35bdab0234cf099d4c78dd24c2548e429db98d119582791b8eb9003fb6d6066c` |
| [SectionLinks](SectionLinks.lean) | `sectionLink`, `section_link_blind` | `2cb3c88eaa0420747e15e72de49a0517df3d2bcbad520ef22c028dfd381b43fd` |
| [TransitionClass](TransitionClass.lean) | `linkClass`, `linkDual`, `linkRestrict`, `link_pairing`, `readsTransition`, `transition_class`, `splitOnPatch`, `split_kills_link`, `quiet_of_split` | `95608b1567dd7eaba8fb535c4b0ccb1b8e9105af1d63210e64b921c73fe8ebbd` |
| [TransitionCut](TransitionCut.lean) | `linkFit`, `linkRepair`, `full_no_split`, `full_no_repair`, `support_from_local_transitions` | `85985ad6f627981cf3b9503016d642660ae9ce15aac44e831fb7e71e52e53f22` |
| [JointObstruction](JointObstruction.lean) | `linkTests`, `link_tests_at`, `coversByTransitions`, `forcedLinks`, `links_of_failed_class`, `hodge_failure_on_links` | `50b3c778358ca58d655e309cadedceddc00d5fda19258c5ca92f063039e308e3` |
| [LinkRecovery](LinkRecovery.lean) | `finiteControl`, `recoveryFloor`, `recovery_floor`, `control_of_certificate`, `sectionFloor`, `section_floor`, `hodge_recovery_obstruction` | `6d628cdb5ccec11da07400253ddcffdea1189ccbfbec93d43ec8c34c5dd94c28` |
| [CoordinateAction](CoordinateAction.lean) | `actsOnLinks`, `transition_eigenvalue`, `transition_levels` | `139365c428fc26ee530b8530c2dacfe41b2d12acbd336bc98c10f436ff8bf0f7` |
| [LinkSpectrum](LinkSpectrum.lean) | `coordinateChart`, `coordinate_cut`, `coordinateAtlas`, `support_from_coordinates`, `hodge_coordinate_obstruction` | `615fb69420c9aae267d1a3e5e1499e0ed5811dc1c5317ecf8b171a76763f515e` |
| [GermPeriods](GermPeriods.lean) | `rationalZeroIso`, `rationalRaw`, `rationalGerms`, `rationalGerms_iso`, `lowSections`, `rationalSections`, `reduceGerm`, `rationalGerm`, `rational_as_germ`, `reduce_germ_zero` | `659c3c74c8e95d908d99528211cd74861b32dfe400ca10605efafdc2b5f88bd7` |
| [ConstantDescent](ConstantDescent.lean) | `lowSample`, `sampleGerm`, `readsRationals`, `locally_rational`, `respectsReduction`, `zero_cost_near`, `descended_unit`, `no_varying_descent` | `c288825340cf107da5bec74b9f0a93ca12822eb5db908cf797a217a8a86bf297` |
| [GermRank](GermRank.lean) | `germGenerators`, `sampleReader`, `calibratedAt`, `sampleDifferences`, `local_germ_rank` | `68f36927322722b6a0c3ad1b6ef24d5af2ac60df96d38d16a8b5902755288406` |
| [CoupledLinks](CoupledLinks.lean) | `chargedCenter`, `charge_at_exception`, `linkBudget`, `germ_identity_price`, `levelTests`, `fitsCharges`, `chart_unit_obstruction` | `04e3b448827aa311d952d4b4d92bdf793b7d53061b5b441a352123b60b0f1b32` |
| [ActionCosts](ActionCosts.lean) | `no_separated_charges`, `charged_levels`, `sole_level`, `transitionLine`, `lineMultiplier`, `line_action` | `0143b6b13c2078ba5bd530d5721515844dbb6014027feaca305616f291d20ef6` |
| [GermSupport](GermSupport.lean) | `germ_cut`, `germChart`, `germAtlas`, `no_germ_chart`, `support_from_germs`, `hodge_germ_obstruction` | `2492ba9daa6984bfd9fe5053f734ba68afa43ec8936880993b0abd601e42f63e` |
| [ConstantAxis](ConstantAxis.lean) | `complexRaw`, `complexZeroIso`, `complexGerms`, `complexGerms_iso`, `complexSections`, `complexAxis`, `complexAxis_mono`, `complexSample`, `sample_complex` | `449eedc4cd5f86604fc31b97f244950a2957de47022af11022370cdf18aa2b9a` |
| [RationalProbes](RationalProbes.lean) | `rawRatCast`, `section_cast`, `axis_rat`, `extend_reader` | `d919d5c1d9136a4b305cf3326bc632b0bc6549d99ff0acce13c9d4a167ade931` |
| [FreeReaders](FreeReaders.lean) | `free_samples`, `own_generators` | `223f744bc17a051215c428de32d72f54847142bbb544da0dd1aade0f4a012b79` |
| [GermCalibration](GermCalibration.lean) | `readsTables`, `tables_width`, `exact_test_capacity` | `231cccc099a2aeafdb96ac88d20e2798ea501be1f12a73f46e9941cdfef8ec18` |
| [SharpSamples](SharpSamples.lean) | `fixedLift`, `fixedLift.period`, `fixed_lift_exists`, `liftKernel`, `lift_width`, `liftTable`, `centered_samples` | `f4ffff5c5ef79c63268d8151d5947864d1858e9c2b32751b98ad02f9741d3fdb` |
| [SharpRecovery](SharpRecovery.lean) | `parityQuery`, `parityTests`, `parity_fit`, `parityChart`, `parityAtlas`, `parity_to_germs`, `support_from_parity`, `missedQuery`, `missedAt`, `missed_of_no_atlas`, `hodge_parity_obstruction` | `8fa58afeaa3fe1efad03d99ab610b287b29f51a52d0823ba7caf968f5dd35403` |
| [LiftRelations](LiftRelations.lean) | `liftSum`, `liftSum_apply`, `liftResidual`, `lift_residual_exists` | `5f453acafeee0c7eeeaaf801082d7ba08a96e892242f96b0c1ec88943bc416dc` |
| [OddPivot](OddPivot.lean) | `residual_odd`, `odd_lift_relation` | `4d8bb6dafb591755531d47c9caadc561185fcfdeec24b405f86917d3f1562e38` |
| [MarkedCharge](MarkedCharge.lean) | `markedError`, `markedAlone`, `isolated_error`, `isolated_floor`, `oneMark`, `repeated_mark` | `5dc48bf97d01059e22d81ac18f33a12b458206c323d59a895714e3e82e900e52` |
| [FoldCharges](FoldCharges.lean) | `fold_level_rows`, `folded_budget` | `f686cf2eb010a849d810bd7ce59cfa924a76c6a4edd65e57dfcbb11f3f488c1b` |
| [MarkedSupport](MarkedSupport.lean) | `markTests`, `marks_of_parity`, `mark_fit`, `markChart`, `markAtlas`, `mark_to_germs`, `support_from_mark` | `97aa8f3e6c5df83c63baf5791e475b8a2de41b3f723ab8e32c31f1ac291bd1c6` |
| [LevelTransport](LevelTransport.lean) | `transfer_row`, `full_levels`, `levelTransfer`, `transfer_at_level`, `recurrentTransfer`, `recurrence_of_full`, `forcedTransfer`, `transfers_of_failed_class`, `hodge_odd_transfer` | `97089ca73a8c976a3a4d1e1ba780e430e012d6a13ea625326a38fdec9cac0bc1` |
| [OpenIntersection](OpenIntersection.lean) | `shared_open_class` | `cd4878e4fb4a6bdef721635210b49c49d39b5eecd0f49eec6afdd4a90e54d4d4` |
| [PatchLift](PatchLift.lean) | `matched_enlarge`, `matched_difference`, `fixedLift.on_union` | `41281837f3f77523a2e09ce80b40da6af03fcbdb5e4931d31bebbabd047c913c` |
| [LocalDifference](LocalDifference.lean) | `windowPair`, `windowClass`, `windowValue`, `readsLeft`, `window_right`, `window_class`, `ambientWindow`, `windowBoundary`, `window_boundary_iff`, `window_difference` | `5e7029377a2be9add1372ae14383eb7358463ee7a5515cdfb8d30aa05d2656fa` |
| [WindowCut](WindowCut.lean) | `disjoint_windows`, `allWindows`, `otherWindows`, `window_cover`, `window_overlap`, `window_selector` | `357ab28fb2e5f30d1394ba4d8f896401f2562a12a33cab75b2934bbe55c65d4d` |
| [LocalTransfer](LocalTransfer.lean) | `windowBoundaryImage`, `boundaryRoom`, `visible_rank`, `windows_rank`, `detectedPair`, `odd_window_pair` | `5eaeff23760cef9b69e3583e3a69170c56bef9082d20624a5d47410a826c2f44` |
| [TransferBoundary](TransferBoundary.lean) | `full_after_cut`, `largeBoundary`, `localBoundaryBound`, `boundaryGrowth`, `growth_at_full`, `support_from_boundary`, `forcedBoundary`, `boundaries_of_failed_class`, `hodge_boundary_growth` | `bcded82392b28a3751b4f41f6322e45acaaa96f930fe5efefa0598f6dce9c41e` |
| [AnnularLift](AnnularLift.lean) | `punctureAt`, `sectionRadius`, `carriesUnit`, `jointLift.annulus` | `c83f3432308a45bf39dd3389485f9b810938afb92be700474ddbbef4afb47d51` |
| [SeparatedBands](SeparatedBands.lean) | `bandFamily`, `bandFamily.separation`, `bandFamily.disjoint`, `jointLift.bands` | `5f9a9782d2695464621993102b3ca899c508ea94f0138c010a45f7539a707251` |
| [BandBoundary](BandBoundary.lean) | `bandUnion`, `bandSide`, `bandSide_le`, `in_bandSide`, `band_partition`, `band_partition_overlap`, `readsBands`, `select_bands`, `bandMap`, `readsBands.selected`, `readsBands.omitted`, `readsBands.base` | `bd1f6dc4c603c250a2a2a7708fefbca54b464fee2e6b0d507040843f4a69ac8c` |
| [FilteredBands](FilteredBands.lean) | `rationalInput`, `inputs_of_pair`, `bandHom`, `bandHigher`, `bandPush`, `bandMask`, `filteredBandRead`, `realizesWords`, `band_words` | `1c6b87a02127272d1067db2348d57ce6eb83e7846c62c2fa30de915b9836162c` |
| [BandCost](BandCost.lean) | `realizesWords.missed_bit`, `realizesWords.boundaries`, `bandTable`, `bandPrice`, `realizesWords.price` | `90f075d6e1d34065687482085f10c4cc84a57bcbbfa2c8206430d77bbf20c7da` |
| [AnnularSupport](AnnularSupport.lean) | `puncture_of_full`, `bandObstruction`, `bandChart`, `recurringBands`, `bands_at_full`, `boundedBands`, `support_from_annuli`, `failedBands`, `bands_of_failed_class`, `hodge_annular_obstruction` | `0f1b7b985772c8c42241018be39e206e2ab1bbaa7f15e7c83d464fb88c9acc1e` |
| [OpenPeriodExt](OpenPeriodExt.lean) | `siteFree`, `openFree`, `ambientGenerator`, `constantRat`, `generatorIso`, `openGenerator`, `onOpenExt`, `openExt_support`, `quiet_open_iff` | `97fe60ccfcba648b467f04f97e4f02f69ee512c4835f0d0f31c96de636ce8f02` |
| [DerivedOpen](DerivedOpen.lean) | `openSource`, `integralSource`, `analyticTarget`, `integerChange`, `rationalChange`, `openArrow`, `open_comparison`, `open_comparison_zero` | `cc11092f0b5ef1ada22a7697869da6b7f5a81acd7a31f5f07a6f042a318246f0` |
| [OpenPrimitive](OpenPrimitive.lean) | `ReducedInput`, `primitiveTriangle`, `primitive_distinguished`, `analyticOn`, `LowerInput`, `isPrimitive`, `analytic_boundary`, `quiet_iff_primitive`, `chart_primitive` | `d18007086323cf90f2db596449e1160b91ad8ccf48019d7d918a0b9a654b4dd3` |
| [PrimitiveSupport](PrimitiveSupport.lean) | `openIn`, `openArrow_natural`, `analyticOn_natural`, `coverTriangle`, `cover_distinguished`, `onBoth`, `both_restrict`, `both_difference`, `OverlapInput`, `comparesPrimitives`, `compare_primitives` | `47d6cfae00960f34d07c39714309a057a7ec8861c0c973d600a16bdbe1a27934` |
| [PrimitiveBand](PrimitiveBand.lean) | `cover_boundary_natural`, `splitsOver`, `split_kills_boundary`, `split_primitive`, `split_quiet`, `charged_nonsplit`, `matchedLower`, `oddRemainder`, `oddCorrection`, `remainder_of_match` | `0affaaa63f9d508de7f52901534577c6f35b35637e4807d41bd705e98c04d819` |
| [AnalyticCarrier](AnalyticCarrier.lean) | `analyticCover`, `support_from_analytic`, `bandTransition`, `analyticFailure`, `analytic_of_bands`, `analyticStratum`, `analytic_stratum_of_failure`, `hodge_analytic_obstruction` | `5e26b0bcd5341eef2adca670ac2d29557fc255c9eb872c252590b2ed83d05142` |
| [FilteredTransition](FilteredTransition.lean) | `oddFunctor`, `oddComparison`, `odd_retraction`, `odd_killed`, `OddForms`, `OddFiltered`, `lift_odd_forms` | `a2582b3894c9fb1c61170862cb442638e602451b830e3c738bacb79350668ac4` |
| [FilteredCorrection](FilteredCorrection.lean) | `OddRational`, `OddReturn`, `SideForms`, `OnMeeting`, `fromSides`, `complexMatch`, `filteredImage`, `correctedImage`, `lift_complex_match`, `recover_filtered`, `recover_sides`, `persistentFiltered`, `persistent_of_match`, `filtered_of_remainder` | `7b98524e8e1c8bb04a287efe24340df25be3a99bd4f8278c21bee47042962178` |
| [FilteredAnnulus](FilteredAnnulus.lean) | `fullAnnulus`, `jointLift.full_annuli`, `restrictOdd`, `filteredTest`, `filtered_on_patch`, `filtered_threshold` | `b65083ba63440f7560f810e3777266479e7527f03a7d154fdbe873e465ad7f08` |
| [FilteredCarrier](FilteredCarrier.lean) | `recurringBands.joint`, `annularCover`, `support_from_filtered`, `filteredStratum`, `filtered_stratum`, `hodge_filtered_obstruction` | `5e1ff32a3447c7e814546f1f678c627439e6f5c0d5a6c89a08e6d0e1c097695c` |
| [PrimitiveGerm](PrimitiveGerm.lean) | `locally_zero_arrow`, `zero_primitive_near` | `6167f8a714d244c4922fa5a9308786d9c218d01ca1b449e98a8afa3a3f4cbfbc` |
| [LowerTransition](LowerTransition.lean) | `OddLower`, `lowerChange`, `lowerChange_iso`, `signed_change`, `lowerReading`, `zero_side_value`, `shrunk_value` | `b8f4c8555a02dfba238bcb8f62704f70b053023aa75d8a1946f4353099991aea` |
| [FilteredBoundary](FilteredBoundary.lean) | `lowerTriangle`, `lower_distinguished`, `shifted_inclusion`, `shifted_projection`, `EvenF`, `EvenD`, `lowerConnecting`, `upInclusion`, `upComparison`, `FromReduced`, `relatesBoundary`, `boundary_comparison` | `d20fb2a16e13fb75b2b00dd5c168579534c40365335ace18abc4e0a66e6f4117` |
| [PrimitiveBoundary](PrimitiveBoundary.lean) | `fromPrimitive`, `onFiltered`, `onDeRham`, `onFiltered_map`, `fromPrimitive_map`, `reading_boundary`, `fromPrimitive_natural` | `557a865f9dc4b8b544d3cfd62a41c4cf455094260eaedc0cfca9fe83018b8ba5` |
| [SideObstruction](SideObstruction.lean) | `JoinedF`, `JoinedLower`, `clearsSides`, `clearsSides.change`, `SideLower`, `oneCorrection`, `fixed_correction`, `match_iff_clears` | `5e4caa705ed11b864355a011edbcd4323d2c1453061169023959f0f4f4d35db3` |
| [GermCarrier](GermCarrier.lean) | `germControl`, `control_germ`, `localReturn`, `germCover`, `support_from_side_boundary`, `germStratum`, `germs_at_failure`, `hodge_side_boundary_obstruction` | `0779b1b7d94bd7b99feb80867773f2cba44a0bc5f09d9699817ac4ca983877f3` |
| [RelativeLower](RelativeLower.lean) | `lowerOn`, `evenOn`, `lowerPair`, `lowerPair_distinguished`, `relativeLower`, `relativeNear`, `relative_lower_iff`, `lower_zero_near`, `openIn_trans`, `relative_inside` | `5374ef795dac2e6aa6e2c7ab70abec914373cf0a53ebcee5e5241b0d59f8186b` |
| [RelativeCorrection](RelativeCorrection.lean) | `relative_of_clear`, `relative_of_filtered_clear`, `OldCorrection`, `oneCorrection_value`, `correction_of_relative` | `a2b4bc08b342737e4c582f2584fa8472bf20d85054429fb17e6794a59ccf9f48` |
| [FilteredLocus](FilteredLocus.lean) | `pullFiltered`, `filteredGerm`, `filteredGerm.outside`, `pull_corrected`, `filteredGerm_of_match` | `7fbf509d113da9900d271b4b8452e240c05066f181369759e939e24a3134c674` |
| [TransitionLoci](TransitionLoci.lean) | `lowerFailure`, `residueLocus`, `lower_test`, `transition_loci` | `5da09b8c52ba3b1a8d14489a3802c698f92ee70a4a51a974d659ae70b6dee95c` |
| [LocusSupport](LocusSupport.lean) | `locusClosure`, `locusClosure_le`, `transitionSupport`, `transitionSupport_le`, `proper_depth`, `transition_drop` | `a4a8635377b802d30fbbce6abf9c5ef982f1ad247acadbd6a70a6d603fe2f968` |
| [LocusRank](LocusRank.lean) | `locusFull`, `full_union`, `locusRows`, `fullPrice`, `price_of_full`, `locusStratum`, `price_at_failure`, `hodge_locus_obstruction` | `8691dc87a96fed219c75a1c4421585c74ca3cef67fb5252ee108649042c7c60b` |
| [QuietFamily](QuietFamily.lean) | `PatchOpen`, `stratumCut`, `afterCut`, `quietFamily`, `resistant_point` | `f68b64f116b464dd8f4eac5601dea21ef643fbde75510c6051c8f6a1bcbf89b1` |
| [CutImage](CutImage.lean) | `cutOpen`, `cutImage`, `allCuts`, `cut_join`, `cutImage_mono`, `allCuts_le`, `allCuts_mono`, `allCuts_attained`, `unit_after_all_cuts` | `d4558bb80ef3c879aa33773ac87db5b9145aff30b7f7fa3d44998cec1cdd4d5a` |
| [FixedCharge](FixedCharge.lean) | `familyImage`, `familyImage_mono`, `common_charge`, `mobileUnit`, `mobile_of_failure` | `33798d4a3f38591212d71d5b98cd4306e418440fa3b05fac6ba274305e0d79ed` |
| [TwoSidedCharge](TwoSidedCharge.lean) | `cut_carries`, `mobileUnit.mem_outsideImage`, `mobileUnit.maximal`, `support_of_no_mobile` | `d94d10147e7b53cbad1c86bea6ca865e8157cdee2d65d113888c99cae5b58e08` |
| [CutTransition](CutTransition.lean) | `first_boundary_natural`, `restrictFirst`, `first_primitive`, `compare_first`, `cutOdd`, `cut_test`, `cut_nonsplit`, `cutOdd_natural`, `pullCutLift`, `persist_after_cut` | `0f7f7250f7d38fe1e39dbb431cd31c18a21cbf96cc1865551d3ebaf49042cb5a` |
| [CutObstruction](CutObstruction.lean) | `clearsCut`, `lastingLift`, `chargedChart`, `charge_chart`, `cutStratum`, `cut_at_failure`, `hodge_cut_obstruction` | `07cf8676f653e63fdd92de30d87c9ffa5d7a7415ebaedb62d689522d2452ac76` |
| [OpenReading](OpenReading.lean) | `EvenReading`, `rationalArrow`, `rationalArrow_ext`, `rationalArrow_add`, `rationalArrow_zero`, `rationalArrow_sub`, `rationalArrow_natural`, `rationalArrow_quiet`, `representsAfter`, `representsAfter.ambient`, `representsAfter.zero`, `representsAfter.sub`, `representsAfter.add`, `representsAfter.unique` | `db0aaf09a91e8b141ee97686d5e23b5db6f7d9551d3f09ab82d08773c0650d9b` |
| [CutReading](CutReading.lean) | `ambientAfter`, `calibrated`, `choose_calibrated`, `calibrated.value`, `calibrated.dies` | `1d762258029943054516309ce9a77a984f5ee0eacdb18279b2e0d964f1bc36c4` |
| [OverlapReading](OverlapReading.lean) | `derivedOverlapBoundary`, `derivedOverlapBoundary_add`, `derivedOverlapBoundary_sides`, `derivedOverlapBoundary_first`, `derivedOverlapBoundary_second`, `derivedOverlapBoundary_natural`, `transition_boundary` | `27a907491f500f9282ebeaf2cbb4d5d56b939feac11a1bfc53603c065b692ee1` |
| [ReturnedReading](ReturnedReading.lean) | `FormReading`, `meetCut`, `splitLater`, `returnedValue`, `returned_dies`, `returned_global`, `cut_boundary`, `cut_allCuts` | `487ff37277e9e1185de3ef61d3087e1a9c94f653eaeedef871fe2cfd68b57ec0` |
| [LowerSeparation](LowerSeparation.lean) | `LowReading`, `lowMap`, `filtered_in_kernel`, `read_lower`, `scaleLift`, `normalize_filtered`, `separatedValue`, `separate_value` | `a791e79882f5a525f704230aa7ee1f546433e53ee76a3342cf5e55c9a59cfbb1` |
| [ReadingObstruction](ReadingObstruction.lean) | `signedOnCut`, `comparedCut`, `cut_low`, `measuredUnit`, `measure_unit`, `chartValues`, `values_on_chart`, `readingStratum`, `readings_at_failure`, `hodge_reading_obstruction` | `e51c9651f74c8dce25e74f50652dc50a744c0b3d218fc85006f2f3a03e1387bb` |
| [PatchSingular](PatchSingular.lean) | `voidOpen`, `voidOpen_bot`, `void_le`, `voidIn`, `voidPair`, `voidClass`, `voidForget`, `voidMap`, `voidSingular`, `voidSingular_natural` | `9a338833b4b4a918eb121e90a9f4f446929f97de0a6bd93fd6ce92e85a6159bf` |
| [PatchEvaluation](PatchEvaluation.lean) | `patchPull`, `voidForget_natural`, `voidPair_empty`, `patchPeriods`, `patchPeriods_apply`, `patchPeriods_natural`, `patchPeriods_ambient` | `ee2318a2dd5cdd8fd15cece90de104dace7898bbca11f669a69a11905236c053` |
| [ArrowEvaluation](ArrowEvaluation.lean) | `readingExt`, `readingExt_hom`, `readingExt_pull`, `integrateArrow`, `integrateArrow_pull`, `integrateArrow_global` | `0fdb33d36f16744b18368103839e51748e900c252c596d2d8c3123a1ce9aed9d` |
| [JointRepresentative](JointRepresentative.lean) | `cutInclusion`, `cutPush`, `cutInside`, `patchTests`, `requested`, `fixed_test`, `testAdjustment`, `solve_adjustment`, `joint_representative` | `eba171208fc6c5c61a66db04aa0367ea9503cb2e4c58f597e75339e88f91ffc8` |
| [CutRepresentative](CutRepresentative.lean) | `adjustmentRank`, `adjustment_saving`, `testSpace`, `finite_readings` | `af9a55e038474bb97cc33cc9bd7889d6f0ed9e3a72efffc4592ffda3d3301506` |
| [GeometricReading](GeometricReading.lean) | `termBoundary`, `twoTerms`, `realizedPair`, `realize_two`, `geometricChart`, `realize_chart`, `geometricStratum`, `geometric_at_failure`, `hodge_geometric_reading_obstruction` | `e1433b20fc5416f7a757c7bed93353eaac3b05b64c0e18d8e0c07516b8f29dd6` |
| [BoundaryRestriction](BoundaryRestriction.lean) | `derived_boundary_zero`, `boundaryPeriod`, `boundaryPeriod_sides` | `7765005b4fd25b39d243204a40a811ab8600544a7ff7d480cfa862314727c525` |
| [MatchedEvaluation](MatchedEvaluation.lean) | `boundary_reader`, `oddPeriod`, `oddPeriod_match`, `match_chart` | `0919399b4553568700fe1ba5f1827412cf974900cf485a1642da539346c72719` |
| [CompactBoundary](CompactBoundary.lean) | `inner_carrier`, `compact_match` | `875023917d2f132f9d58e03b9369a8530b565cc54a89a0e2d40ef884964672f0` |
| [CompactLink](CompactLink.lean) | `patchLink`, `extremeError`, `pullLink`, `compact_link_cost` | `3ec20c546d200f2cba2666350acd7f47c29713d9b4d007394d3deafb75fd6743` |
| [LevelBoundary](LevelBoundary.lean) | `readTerm`, `compactTerms`, `readTerm_cut`, `compact_terms`, `offLevel`, `sharedLevels`, `select_shared_levels` | `b40a4001f6bf1c0088779ef25083c7aa460eda2f45b58d91b6fce9e2dd39706f` |
| [LevelObstruction](LevelObstruction.lean) | `puncture_chart`, `levelChart`, `levels_on_chart`, `levelStratum`, `levels_at_failure`, `hodge_level_obstruction` | `882d2d1cebe9b134c775496616a306ddb50acd970533cec9415011feb4ac68fc` |
| [ChartWindows](ChartWindows.lean) | `chartSpace`, `fullChart`, `chartWindow`, `buffered`, `chart_window` | `86155b56fc6cff7092ccdc1f899bf33c79b0c7c143d9de924a51386d9e7a8e3c` |
| [RegularEmbedding](RegularEmbedding.lean) | `carrier_sections`, `windowSpace`, `patchSpace`, `window_inverse`, `chartMap`, `exact_coordinates` | `506159e3f1f175621cbf39f5b42bad67bde4c05223ef7095e00fdac6ba45ca36` |
| [PerturbedChart](PerturbedChart.lean) | `stable_chart` | `c8dc3ca1a4839b67acaac1eb11d37d2131c9c02e4b100058bf65313356a3c2b1` |
| [CompactDetector](CompactDetector.lean) | `chartRecovery`, `recover_in_chart`, `detect_in_chart` | `590b8b7f3c7c772a22a0bfc939191106d458e7b1f0ab187df7c3f874f1520497` |
| [RegularTransition](RegularTransition.lean) | `detectedTerms`, `detect_terms` | `a62ac45b2a1c038d0ad4c02beaf6fba8b66c04631645334600f5500cc36bc25f` |
| [ChartDetection](ChartDetection.lean) | `detectingChart`, `chart_detection`, `detectingStratum`, `detector_at_failure`, `hodge_chart_detection` | `510180f74c7d59c6972ffa9f0a3e0325bb5e0d45f701e424ead640b6f7642dc0` |
| [DyadicChartNet](DyadicChartNet.lean) | `gridLabel`, `gridCenter`, `coversChart`, `leastChartNet`, `round_chart`, `chart_net_at`, `dyadic_chart_net` | `6de7cfd6fa021b5a78475a224881ba4a56eab790b09526e695fcd3f44a247827` |
| [NerveWeights](NerveWeights.lean) | `activeNear`, `chartNerve`, `chart_weights` | `ade6b931886ded1a30fd51c142c44cfc705e7366aa2d21e37ea96b288d566a3a` |
| [NerveReturn](NerveReturn.lean) | `nervePoint`, `nerve_error`, `nerveSpace`, `realize_nerve` | `1f6fa86061879b47ab618f8211f6572a48cd959329a9ce8016bc9cc3911c5c08` |
| [NerveRecovery](NerveRecovery.lean) | `nerveEncoder`, `nerveDecoder`, `recover_nerve` | `3d2be94e3fa4e4c14adeda6828b0a2b92bc15d96fe534545141ce17957be0616` |
| [NerveTransition](NerveTransition.lean) | `nerveTerms`, `encode_terms` | `8c2fb1a89ac9adf4d4de4d189b1504a877e3565c8cd604339ee2bd3240657215` |
| [NerveDetection](NerveDetection.lean) | `nerveChart`, `nerve_detection`, `nerveStratum`, `nerve_at_failure`, `hodge_nerve_detection` | `b353fb5ef6c5db8ff1125b8ac82d68f59dcb4fb474ee9a35982c54b2ade62532` |
| [PersistentDirections](PersistentDirections.lean) | `sideDirections`, `persistentDirections`, `persistent_finite`, `ambientProjection`, `projectsDirections`, `project_directions`, `persistent_unit` | `214771ec485ab83d332eed2c57a992cfa38b24950ce89943050cb95a9cb34eba` |
| [OverlapProjection](OverlapProjection.lean) | `overlapProjection`, `readsDirections`, `overlap_projection`, `read_smaller` | `285ea53fef2573c6bbe6ba09f886983bbf4ec5e1b07a7dec0e5e26d332fbd348` |
| [CommonCarrier](CommonCarrier.lean) | `directionLift`, `common_carrier` | `61d8ef7dfc2fb65dd40f7573c5bb4a082a699545da17b6af228b0ef2778b57fc` |
| [PersistentCarrier](PersistentCarrier.lean) | `actualBoundaries`, `actual_iff`, `carriesDirections`, `carries_after_cuts`, `simultaneousLift`, `persistent_carrier` | `0c68f081e9ac1d56ee4d04d03a8472eac0408e15dafe2b09bc268133a416be99` |
| [SharedNerve](SharedNerve.lean) | `align_section`, `sharedNerve`, `share_nerve` | `a7c77b872153ed3731801d18f914a79a2e72c56de92b617db8939f23bc425a21` |
| [SharedDetection](SharedDetection.lean) | `preserve_period`, `periodOnMatches`, `sharedChart`, `shared_chart`, `sharedStratum`, `shared_at_failure`, `hodge_shared_detection` | `9841f697b062b530a411d1206af89fad7c40d93cbfe9128e442936a32b793b33` |
| [AmbientReadout](AmbientReadout.lean) | `ambientPair`, `intoRelative`, `chargeSpace`, `chargeMap`, `charge_finite`, `charge_kernel`, `chargeReturn`, `retractsCharges`, `charge_return`, `readsCharges`, `charge_period` | `ade04c8d92e2ad24c07c8695c4cdc884206c75991df293073dec45b28c4ce23f` |
| [NaturalReadout](NaturalReadout.lean) | `chargeRead`, `charge_natural`, `charge_matched`, `charge_transition` | `abe2ea824002d5b611dbca98ec53bfbc297889c79715a3ea67f704a9177a406d` |
| [LocalDirections](LocalDirections.lean) | `chargeImage`, `charge_mono`, `localDirections`, `local_le`, `local_stable`, `nearby_directions`, `charge_image_iff` | `3711eb3af08289a820147052e73deed83a4f6b9fbdc5be2ec76ebe0d4ce5ad1b` |
| [StableCharges](StableCharges.lean) | `lift_charge`, `exceptional_unit`, `localizedAt`, `localize_charge`, `pairedCharges`, `pair_near` | `bcc4f0a3bdf17ce10a4704cb4ebfb97663d637e8b9dc4b50c64f387e0641f2fb` |
| [ScalarMultiplication](ScalarMultiplication.lean) | `pairedRows`, `paired_germ_rank`, `pairedTable`, `paired_cancel`, `representativeAt`, `pairedBudget`, `paired_price` | `c238155d8044d9e584994d450875433bda1b30d09d85c87b5f3df8a295a40631` |
| [ScalarAtlas](ScalarAtlas.lean) | `scalarWindow`, `pricedLevels`, `scalar_or_price`, `readsSeparated`, `exactLevelCost`, `level_optimum`, `measuredCover`, `measure_cover`, `pricedPoint`, `price_full`, `hodge_paired_tests` | `68a03a31c7b9b11fc76098bba0a5509c0f1439a7f669bdf64c801431a0637e4e` |
| [CoherentPeriods](CoherentPeriods.lean) | `patch_equality`, `patchSaving_iff` | `323053e846d3b8e9f7f46fddff63e927589655a0e9d06b02e70a9925b8636d97` |
| [ConiveauPeriods](ConiveauPeriods.lean) | `hodge_iff_deeper_drop`, `price_stratum` | `c460d9d0af802b15139d6b110420516b45885c7e1696d79ed5d16eb18cc1c404` |
| [BoundaryPeriods](BoundaryPeriods.lean) | `boundary_of_exchange` | `4b48598244ff7ff974545541234b7c96a38a70326eba3db6954982f6b986c971` |
| [PointPeriods](PointPeriods.lean) | `hodge_iff_point_descent` | `8dc243db5c1f6ab3ffb42dfe4e714c36ccd348cc238ca1d90cacdbb1b644785e` |
| [JointPrice](../LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/JointPrice.lean) | `rankBill` | `cdd39f955965d1e388cf5d503087b5d8a5e2a226be908a1a6c26b3ed2c9687c7` |
| [SupportPrice](../LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/SupportPrice.lean) | `support_price` | `bae7edbd73b865039e0c4e1914754c9e6045c7997de898bba76dc9874b62d762` |
| [SelectedPrice](../LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/SelectedPrice.lean) | `exact_cost`, `selected_price` | `dec13ab9758bf75a8ae6267d25276d92b74587db0dc24c3a48d03987963669e2` |
| [CurvePrice](../LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/CurvePrice.lean) | `curve_price` | `e4a474701fe10935a297ce701cc7d964d9c54d48b9f6a1a1bcc367e824a9af8c` |
| [BoundaryPrice](../LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/BoundaryPrice.lean) | `boundary_price` | `8fff9257315545be8f6d455abcab267cc42053e59b13f3bc4abc493d838b9b35` |

</details>
