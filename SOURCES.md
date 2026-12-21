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

### A trace obstruction for a common quotient

[TraceDescent](LegendreTensor/Mathlib/LinearAlgebra/TraceDescent.lean)
proves a linear obstruction to lifting every entry of an array at once.
The following proposed application still needs geometric review. It
concerns the curve modification with a twist of the diagonal bundle.

Let $S$ be a complex K3 surface with a volume form. Let $U$ be the
rank-two bundle above, with determinant $(-D,D)$ and section cutting
out the diagonal. For a line bundle $H$ write $N=D+H$. Suppose $N$ is
ample and generated, and $H^1(S,\Omega^1_S(-N))=0$. One sufficient
test for this vanishing, by duality and Burt Totaro,
[*Bott vanishing for algebraic surfaces*, Theorem 5.1](https://www.math.ucla.edu/~totaro/papers/public_html/bott.pdf#page=11),
is $N^2\ge 74$ with no square-zero curve of $N$-degree one through
four. This test applies to the proposed large twists when their
intersection bounds hold. For a fibre class $f$ with $d=N\cdot f>4$
and $N^2>8d$, a horizontal square-zero curve has $N$-degree at least
$N^2/(2d)$ by the Hodge index theorem. A vertical square-zero divisor
is numerically proportional to the fibre, which is primitive in a
pencil with a section.

Fix a smooth curve $C$ and any line $M$ on it. Write $L=M(-D)$,
$T=\Omega^1_S(N)$ and $F=T|_C\otimes L$. Put $E$ equal to the
inverse modification of $n$ trivial lines along a subbundle
$j:F(-C)\to O_C^n$ with $n>0$. Thus $E$ consists of vectors with
at most a simple pole on $C$ and polar part in the image of $j(C)$.
Write $d_0:O_C^n\to E|_C$ and $p:E|_C\to F$ for the restricted
inclusion map and the polar part map. Let $P$ be the kernel of
evaluation of $N$ and $q:P\to T$ its first derivative.

1. A quotient on $C\times S$ from the pullback of $E|_C$ to
   $U(0,H)$ twisted by $M$, equal to $p$ on the graph, gives a map
   $b:E|_C\to P|_C\otimes L$ with $qb=p$. Use the Koszul map of
   the diagonal section and take the derivative in the second slot.
   Identify $U$ on the diagonal by this derivative. Write $a_i$ for
   the columns of $bd_0$ and $j_l$ for the rows of $j(C)$.
2. Each $a_i j_l$ lifts uniquely to $B_{il}:T\to P(C)$.
   First lift in the constant space of sections of $N$ using the
   vanishing above and $H^0(T^*)=0$. Evaluation vanishes since the
   residual section lies in $H^0(\Omega^1_S)=0$. The diagonal sum
   of the lifts vanishes by uniqueness and $d_0 j=0$. As $qa_i=0$,
   $qB_{il}$ is the equation of $C$ times an endomorphism of $T$.
   This is scalar by the K3 holonomy argument above. Call the
   coefficients $c_{il}$. Their trace is zero.
3. For fixed $l$, the column of lifts extends to $E$ because its
   restriction kills $j$. Subtract this extension on $C$ from
   $b\otimes j_l$. The difference factors through $p$. After
   applying $q$ its bilinear expression in local frames is
   $x j_l(y)-y\sum_i c_{il}j_i(x)$. Alternation therefore lifts
   $j_l+\sum_i c_{il}j_i$ through $q$, with the determinant twist
   from the identification of alternating maps with covectors in
   rank two.
4. For any section $s$ of $M(H)$ on $C$, multiply by $s$ and take
   the boundary of $\Omega^1_S(C)$ along $C$. The alternating lift
   places this boundary in the image of $H^1(P(-N))$, a line mapping
   to the span of the first Chern class of $N$ by the evaluation
   sequence. Modulo divisor classes the observations $x_l$ of
   $s j_l$ satisfy $x_l=-\sum_i c_{il}x_i$. Independence forces
   the negative identity, contradicting trace zero in characteristic
   zero. This is the exchange of inputs in `negative_identity`.
   The theorem `exists_nonliftable_entry` also allows the coefficient
   map to vanish on a nontrivial restriction kernel.

Thus the scalar construction would give rank at most nine when ten is
required, even for variable $M$. The proposed extension to arbitrary
maps from $U$ also uses the trace-free calculation in QuadraticJet.
Both applications remain separate from the Lean proof.

### Can a smaller polarization avoid the trace test?

[PencilBounds](LegendreTensor/Mathlib/LinearAlgebra/PencilBounds.lean)
proves the two numerical estimates below. Here is the proposed
geometric reduction for the order-thirteen K3 above. It requires
independent review. It uses [Artebani, Sarti and Taki, Theorem 8.4
and Table 5](https://sarti.pages.math.cnrs.fr/home/auto11jan.pdf#page=20)
and [Schütt and Shioda, §§6, 11.8 and 11.10](https://arxiv.org/pdf/0907.0298#page=29).

For any ample integral $N$, minimize $d=N\cdot f$ over nonzero
effective square-zero classes. A minimizer is primitive and nef.
Otherwise divide by its content or reflect in a rational curve
of negative intersection. The positive cone and Riemann–Roch
give effectivity after the operation. Thus $f$ defines an elliptic
pencil. The Picard lattice has rank ten and absolute determinant
thirteen. A primitive isotropic vector has divisibility one since
its divisibility squared divides the determinant. A divisor of
fibre degree one gives a section on the generic fibre.

The automorphism fixes the Picard lattice since a nontrivial
rational representation of order thirteen has dimension at least
twelve. It preserves the pencil and each section. It acts with
order thirteen on the base since a smooth elliptic curve with
origin cannot admit such an action. The fibres at the two fixed
points contribute at most twelve in total to the Euler number
by Shioda–Tate. Their sum is therefore eleven modulo thirteen
and equals eleven. A smooth fixed fibre would force excess root
rank. Two multiplicative fibres would do the same. With one
multiplicative fibre the root rank is eight and the root
determinant would be divisible by thirteen, impossible for these
Euler numbers. Two additive fibres give three possibilities.
Type $I_1^*$ with IV is impossible because both adjacent
trivalent components would be fixed pointwise.

Choose the section of least $N$-degree $t$ as origin. The two
remaining cases have rank one and no torsion by the height
formula. Choose the sign of a generator so its height projection
pairs nonpositively with $N$. In the Lean formulas $z$ is the
negative of this pairing scaled by six or two. Orthogonal
projection onto the fibre and section plane contributes
$2d^2+2dt$ to $N^2$. Subtract the inverse Cartan form on the
remaining components and the squared pairing divided by the generator height.

- For $IV^*$ and III the generator has height $13/6$, is disjoint
  from the origin and meets a nonidentity component in each
  reducible fibre. Write $o,a,b,c$ for the degrees on the centre and
  its neighbours and $p,q,r$ for the outer degrees, with the
  two sections meeting the first two arms. Let $g$ be the degree
  on the nonidentity component of III. The two sections together
  with vertical part of degree $4o+3a+3b+2c+2p+2q$ form an
  effective square-zero divisor by the intersection diagram.
  Comparing its degree with $d$ gives the second bound on $z$.
  The first follows from minimality of $t$. With the two bounds
  together, `six_bound` gives $N^2\ge 115$.
- For $III^*$ and II the height is $13/2$. The sections meet twice,
  so their sum has square zero. The two long arms have successive
  degrees $(a,p,r)$ and $(b,q,s)$, with the origin at the first
  end. Again the second bound compares with $d$. Here `seven_bound`
  gives $N^2\ge 104$.

Thus $d\ge 12$ by fibre multiplicities and both square bounds
exceed 74. If the curve $C$ in the preceding construction is
ample, a genuine quotient forces $N$ ample and generated. Indeed
for every $x$ in $C$ it generates the ideal of $x$ twisted by $N$
on the second surface. Varying $x$ removes base points. A
contracted curve would meet $C$, contradicting separation of an
intersection point from another point on that curve. This would
extend the vanishing test to every line twist in that construction.
It leaves other quotient bundles and the general cycle problem open.

### Testing general rank-two quotients on the curve product

[ContactRelations](LegendreTensor/Mathlib/LinearAlgebra/ContactRelations.lean)
checks a simultaneous linear test. Here is its proposed use on the
same K3 surface. Let $Q$ be any rank-two quotient of the pullback of
$E|_C$ to $C\times S$ by a map $b$ equal to $p$ on the graph. Write
$F$ for the graph restriction, $K$ for the canonical bundle of $C$,
and $\det Q=L\boxtimes N$. Thus $\det F=L\otimes N|_C$. Write
$j_i$ for the rows of $j(C)$ in $H^0(F^\vee\otimes K)$.

For any $u:U|_{C\times S}\to Q$, put $z=u\sigma$ and form the row
$\beta(e)=z\wedge b(e)$. Its value on the graph is zero. Its
derivative there records $u$ on the graph by the derivative of
$\sigma$ and the perfect determinant pairing on $F$. Write $a_i$
for the columns of $\beta d_0$. Both factors vanish on the graph,
so each $a_i$ vanishes to second order. Also $\sum_i a_i j_i=0$.

The proposed test is to restrict all $a_i$ to $C\times C$. If they
vanish there, the marked classes vanish. To see this, choose a basis
of the image of $H^0(S,N)$ on $C$ by interpolation at general points.
Each coefficient of the restricted row $\beta$ kills $d_0$ and so
descends through $p$. Lift the second factors back to sections on $S$.
The descended row still vanishes on the graph. Pair its first input
with the vector corresponding to $j_l$ under determinant duality.
The result is a section of $P_N(-N)|_C\otimes K$, where $P_N$ is
the evaluation kernel of $N$. Its derivative in the second variable
agrees with the desired row in tangent directions along $C$. The
difference is a section of the conormal bundle tensored with $K$.
Its boundary is a multiple of the class of $C$.

The derivative of the descended section contributes only a divisor
class as well. For big and nef $N$, apply the evaluation sequence
as in the trace argument. A nontrivial generated line of square zero
comes from an elliptic pencil. Its derivative factors through the
pullback of the cotangent bundle of the base, whose first cohomology
on $S$ is one-dimensional by the pencil sequence. The trivial line
has zero derivative. For the line bundle facts see D. Huybrechts,
[*Lectures on K3 Surfaces*, Chapter 2, Propositions 3.1 and 3.10](https://ncatlab.org/nlab/files/HuybrechtsLecturesOnK3.pdf#page=32).

Consequently a successful family requires a nonzero relation
at a general point $y$ with coefficients in $H^0(L(-2y))$.
All the coefficients must use the same $y$. If this space has
dimension at most one, cancel a common nonzero section in the
relation. This contradicts independence of the rows $j_i$, which
is necessary for ten independent observed classes. For at least
two sections the value and derivative together have rank two at
general $y$ in characteristic zero, by differentiating the ratio
of two independent sections. Thus $h^0(L)\ge 4$ is necessary.
This argument uses no generic invertibility assumption on $u$.

The Lean result `visible_requires_gap` proves the dimension bound
under explicit descent and observation hypotheses. `observation_bound`
bounds the dimension of the image of a linear family. A single
observed tensor can have several independent entries. The geometric
application, including the boundary calculation, still needs review.

**Open question for contributors.** Can a quotient bundle on the
curve times the surface escape the trace constraint and detect all
ten marked directions?
The Lean results cover the algebraic tests. The geometric applications
and existence of a detecting family remain open.

The [root manifest](lake-manifest.json) and [bridge manifest](HodgeBridge/lake-manifest.json)
record package revisions. See [Licensing](LICENSING.md) for terms governing
code and third-party material.
