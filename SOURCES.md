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

### A stronger test using all two-row minors

[ContactMinors](LegendreTensor/Mathlib/LinearAlgebra/ContactMinors.lean)
uses the preceding relations for every row of the alternating matrix
$M_{ik}=\det(bd_i,bd_k)$, where $d_i$ are the columns of $d_0$.
Both generic ranks of the graph map are allowed. The following
application assumes ten independent projected classes.

**Some minor survives on the curve product.** Fix general $y$ in $C$.
All entries as functions of the first variable have zero value and
derivative at $y$. Add evaluation at a point where a minor is nonzero.
The three tests are independent. At that point the matrix consists
of minors of the same two rows. Eliminate the two pivot rows by
the Plücker relation. A nonzero residual row must remain, since
otherwise the pivot column would be a proportional relation.
Thus $h^0(L)\ge 5$ by `minor_rank_gap`. More generally if the entries
span $t$ sections for fixed $y$, the span of the rows over the
ground field has dimension at most $2(t-1)$. Indeed choose $t-1$
evaluations leaving one coefficient direction. Each evaluated matrix
has rank at most two. Apply `row_dimension` to their joint image.

**All minors vanish on the curve product.** In this case the proposed
bound is $h^0(L)\ge h^0(S,N)+4\ge 7$. Here are the geometric steps.

1. If $N\cdot C\ge C^2$, each row $\det(bd_i,b(-))$ on the curve
   product descends through $p$. The coefficients belong to
   $H^0(F^\vee L)=H^0(F(-N))$, and $j(C)$ embeds $F(-N)$ into
   ten copies of $K(-N)$. This line has nonpositive degree. Even
   in the trivial case the embedded coefficients are constant, so
   vanishing on the diagonal forces the row to vanish everywhere
   on the curve product. Surjectivity of $b$ kills every $bd_i$
   there, contradicting the preceding test. Thus $N\cdot C<C^2$.
   Now $H^0(N-C)=0$, so all minors vanish on $C\times S$.
2. The columns $bd_i$ span a line generically. Saturate it in $Q$
   to obtain $A=A_C\boxtimes A_S$ with quotient $I_W B$, where
   $B=B_C\boxtimes B_S$ and $W$ has codimension at least two.
   Locally divide a column by the greatest common divisor of its
   two entries, using [Stacks, Tag 0AG0](https://stacks.math.columbia.edu/tag/0AG0).
   The map to $I_W B$ factors through the pullback of $F$.
   The image of $z$ there must be nonzero, since otherwise every
   $a_i$ vanishes. In particular $B_S$ is nontrivial.
3. The graph cannot lie in $W$. Otherwise on a general surface
   fibre the two generators from $F$ have a nonempty finite base
   scheme containing $x$. Thus $B_S$ is big and nef. Every section
   of the ideal twisted by $B_S$ is a constant combination of the
   generators by the Koszul sequence and $H^1(-B_S)=0$. They form
   a basis in the ideal fibre at $x$. The image of $z$ there is
   zero, forcing both coefficients to vanish.
4. The columns in $A$ therefore vanish along the graph. At general
   $y$ their first-variable sections vanish at $y$ and satisfy
   the same relation among the $j_i$, so $h^0(A_C)\ge 3$.
   The two generators of $I_W B$ are independent as sections on a
   general surface fibre, since a single nonzero section of the
   nontrivial $B_S$ would have a divisorial zero. Taking a minor
   gives a nonzero section of $B_C^2/(\det F)=B_C/(A_C N|_C)$.
   Hence $L$ contains $A_C^2\otimes N|_C$ as a subsheaf.
5. Multiplication by two spaces of sections on an integral smooth
   curve gives at least the sum of their dimensions minus one.
   Remove the base divisor of the second space, fix a nonzero
   section in the first and choose a section in the second avoiding
   its finite zero set. The two multiplication images meet just on
   their common product by division on the curve. Apply
   `product_dimension` twice. The restrictions of the sections of
   $N$ are independent, and at least three are needed for the
   nonzero $a_i$ by the same value and derivative test in the
   second variable.

Lean checks the linear estimates. The geometric deductions above
remain proposals for review. Passing either dimension test still
leaves the construction of the actual quotient and marked classes.

### Reconstructing a quotient from a mixed pairing

[AlternatingPivot](LegendreTensor/Mathlib/LinearAlgebra/AlternatingPivot.lean)
gives an inverse construction over a commutative ring. Write $E_0$
for the pullback of $E|_C$ to $Z=C\times S$ and $D=L\boxtimes N$.
Choose an identification of $D$ on the graph with $\det F$. Seek
two global tensors on $Z$,

- an alternating form $w$ on $E_0$ with values in $D$,
- a bilinear pairing $\lambda$ of $U|_Z$ and $E_0$ with values in $D$.

The intended values are the determinants of $(b(x),b(y))$ and
$(u(t),b(x))$. Impose $w|_\Gamma=\det p$ and require $w$ nonzero
in every fibre. On a chart where $w(p_0,q_0)=1$, the quotient
coordinates of $x$ are $(w(x,q_0),w(p_0,x))$. The auxiliary
coordinates of $t$ are $(\lambda(t,q_0),-\lambda(t,p_0))$.
The theorem `realize_iff` checks the necessary and sufficient
relations. The quotient is a split surjection on this chart.

One can fix a nonzero $\lambda$ first. On an integral chart,
the quadratic Plücker relations for $w$ follow from the linear
equations $\lambda(t,-)\wedge w=0$ by `realize_of_mixed`.
Use a nonzero coefficient as a ring element. It need not be
invertible. On the graph, $\lambda$ must factor through $p$ in
the second input. This fixes $u|_\Gamma$ by the determinant
pairing on $F$ before the search for $w$. The graph condition,
the linear equations and the requirement of nonvanishing at
every point must hold for the same $w$.

If the auxiliary map has generic rank two on $Z$, there is
a further test. Its determinant is a nonzero section $d$ of
$D\otimes(\det U)^{-1}$. In a local frame the two-row minors
of $\lambda$ must equal $d w$. Conversely, after removing this
factor, `realize_of_minors` reconstructs the maps as long as the
remaining entries generate the unit ideal locally. A common
zero left in codimension two still fails this requirement.
The factor $d$ may vanish along the graph. Generic rank on $Z$
and generic rank on the graph are distinct tests.

The theorems `chart_equiv`, `change_aux` and `change_unique` compare
two pivot frames, allowing a unit change of determinant coordinates.
Uniqueness gives agreement of the direct and composite changes on
a triple overlap. The global application uses ordinary gluing of
bundles. No global pair realizing the ten marked classes has been
constructed.

### Which changes of a lift can the marked classes detect?

[SkewObservation](LegendreTensor/Mathlib/LinearAlgebra/SkewObservation.lean)
tests a proposed formula for the marked classes. Take a list of
coefficients $t_i$ in a finite dimensional space $A$, a linear map
$r$ giving their lifting errors, an alternating array $P$ and a
bilinear pairing $B$. Form the outputs

$$
X_j=\sum_{i=1}^m B(r(t_i),P_{ij}),\qquad 1\le j\le m.
$$

For $m>0$, independence requires rank at least two for $r$. Indeed,
if $r(t_i)=c_i v$, then the sum of $c_j X_j$ over all columns
vanishes by pairing each term with its transpose. If all $c_i$ vanish
then every output is zero. The proof works in characteristic two.

Suppose the sum of $t_i P_{ij}$ over all rows vanishes in each
column and $B(e(t),P)=f(tP)$ for one linear map $f$.
Replacing $r$ by $r+e$ leaves every output unchanged.
Apply the same rank test to this new map. By `corrected_gap`,
the dimension of $A$ must exceed the dimension of its kernel by
at least two. In particular, if a common correction can kill one
nonzero coefficient, at least three coefficient dimensions are needed.

Here is the proposed geometric input for review. In a double cover
model with $y^2=q$, write $\beta=\lambda(\sigma,-)$, where $\sigma$
cuts out the diagonal. Write $\beta_1,w_1$ for the coefficients
of $y$ in $\beta,w$. When only the equation changes, the variation
of $\beta\wedge w$ is $\dot q\,\beta_1\wedge w_1$ by
[the double cover calculation](LegendreTensor/Mathlib/Algebra/DoubleCover.lean).
On the graph $\beta=0$. Evaluating this variation on a kernel
vector and two vectors of determinant one extracts the variation
of $\beta$ on the kernel of $p$.

Take $t_i$ to be the corresponding evaluations of $\beta_1\wedge w_1$
on the images of the original generators in that kernel. Take $P$
to be the minors of the two-column inclusion defining the modification.
The proposed $r$ measures failure to lift the $t_i$ to the first
infinitesimal neighborhood of the curve. The pairing uses multiplication
by $\dot q$ and Serre duality. The identification of these outputs
with the marked classes is a geometric argument still to be checked.
The rank test alone cannot supply a quotient.

### Interpolating the outputs and testing the lift

[AlternatingInterpolation](LegendreTensor/Mathlib/LinearAlgebra/AlternatingInterpolation.lean)
shows how much freedom the preceding rank test leaves. Suppose each
output label has a block of samples spanning the target vector space.
Choose two distinct labels $p,q$. In block $j$ put $w_l=1$ for
$l\in\{p,j\}$ and $w_l=0$ otherwise. Assign column $l$ the vector
$(\delta_{lq},w_l)$. The minor on $(q,p)$ equals one. For a third
label $r$, column $r$ equals $w_r$ times column $p$.

At each sample use the residual $c(e_q-w_qe_p)$ where the $e_l$
are coordinate vectors. Contraction with the minors gives $cw_l$.
Thus each block contributes its vector to its own output and to $p$,
counting $p$ just once. Adjust the input to block $p$ to compensate.
The Lean theorem `realize` proves this gives every target, with the
same planes for all targets, over any field.

A stronger test concerns the space in which these residuals originate.
If a single linear functional at each sample reads them from vectors
whose contractions with every column vanish, `zero_of_lift` forces
every output to vanish. For the displayed planes, `coefficient_zero`
needs just the column $p$ at that sample to force $c=0$.

In the proposed K3 calculation the samples are points on the smooth
branch of the double cover. Take three sections on the surface with
simple common zeros at those points. On a smooth curve through the
points, remove that base divisor. The three values on the curve are
then the tangential derivatives, while normal derivatives give the
lifting errors as principal parts. The candidate assigns the column
relation to the former and the residual to the latter.

For a sufficiently ample curve, one can try two general line bundles
with prescribed product as the two summands of $F$. This uses the
[dimension of the Picard variety](https://stacks.math.columbia.edu/tag/0B9R)
and [Serre duality](https://stacks.math.columbia.edu/tag/0FVU) to test
evaluation. The difficulty is that the same generic choice can leave
no sections of $F(-N|_C+D)$, where $D$ is the divisor of sample points.
In the proposed lift the normal derivatives of the mixed coefficients
must then satisfy the column relations before readout. This is the
geometric hypothesis of the vanishing test. These geometric deductions
require independent review. The finite interpolation theorem alone
does not establish a global pairing.

### Choosing distinct sample points

[DistinctSamples](LegendreTensor/Mathlib/LinearAlgebra/DistinctSamples.lean)
handles pairs $(a_i,b_i)$ indexed by possible samples. Several indices
can refer to the same location. The outputs are sums of the $b_i$ with
coefficients that make the corresponding sum of the $a_i$ zero.

For a finite list of length $d$ carrying ten independent outputs,
`sample_cost` gives $d\ge 10+\dim\langle a_i\rangle$.
The theorem `projected_cost` also permits a common linear projection
and nonzero pointwise rescaling of the constraints.

The converse test uses duality. After excluding any finite set of
locations, suppose every linear functional vanishing on the remaining
pairs also vanishes on $(0,y)$ for every requested $y$.
Then `recover_distinct` selects a single finite list with no repeated
locations that supplies all these outputs. The list length equals
the constraint rank plus the dimension of the entire recovered space.
This follows by adding independent pairs at fresh locations until
no further addition is possible. It gives no bound on how hard it
is to find each pair.

In the proposed branch curve application a sample consists of a
smooth point $P$ and a section $s$ with double contact there.
The constraint is $s\otimes\mathrm{ev}_P$. The output reads the
normal displacement of the branch equation against the differential
of the corresponding hyperplane. A functional hiding that displacement
at every point would give a single projective vector field with the
same normal component. The resulting test concerns the branch curve
embedded in a projective space. One still has to lift the chosen data
to a common quotient on the product.

For the proposed comparison with the marked tangent space, see
[Huybrechts, Chapter 6, Proposition 2.8](https://ncatlab.org/nlab/files/HuybrechtsLecturesOnK3.pdf#page=107)
for the infinitesimal period map and
[Cohen, Chapter 3, Theorem 3.10](https://math.stanford.edu/~ralph/fiber.pdf#page=95)
for the Thom isomorphism. The geometric comparison and the passage
from finite samples to bundles are outside the Lean theorem.

### When do the product tests see all global sections?

[ResiduePresentation](LegendreTensor/Mathlib/LinearAlgebra/ResiduePresentation.lean)
proves a criterion for lifting a joint list of residues. In an exact
sequence of the form $A\to B\to H\to J$, it suffices to show that
the dual of the last arrow is onto. The theorem `products_onto`
checks this using a commuting square with a surjection on one side
and a quotient map on the other. In `lift_iff` the resulting
surjection onto $B$ lets the product tests detect the entire
obstruction by duality. All rows must lift together.

For the proposed application fix a generated line $N$ on the surface
$S$, with $r$ basis sections. Use their evaluation vector as the
first column of a presentation

$$
0\longrightarrow N^{-1}\oplus (B^{-1})^{\oplus(r-3)}
\longrightarrow \mathcal O_S^r\longrightarrow V\longrightarrow 0.
$$

Here $B$ is a sufficiently positive line. At each selected point
choose the remaining columns so that the prescribed contact section
gives a functional on the two-dimensional quotient. Twisting by $N$
shows why the evaluation column matters. It supplies the relation
that vanishes on the graph, while vanishing of the first cohomology
of the twisted kernel makes the products generate every section
of $V\otimes N$. This uses [Serre vanishing](https://stacks.math.columbia.edu/tag/0B5U)
and [duality](https://stacks.math.columbia.edu/tag/0FVU).

Imposing a common relation on the ten rows introduces another
cohomology group. The proposed argument uses the same presentation
tensored by the dual of the bundle of relations. The critical dual
map is induced by multiplication by the original basis sections.
The Lean results cover the exact sequence argument and the local
choice of two directions for any nonzero weight vector. Constructing
the bundles and finding a compatible alternating form on the product
are separate geometric steps.

### A degree test for the rank-two construction

[DeterminantDescent](LegendreTensor/Mathlib/LinearAlgebra/DeterminantDescent.lean)
proves the algebraic and numerical steps of the following proposed test.
Use the mixed row and every column of the ordinary minors as measurements.
If one mixed entry is nonzero at the generic point, those measurements
detect the kernel on the original generators. The theorem `descend`
shows that removing this kernel preserves the quotient. Its proof also
uses only injectivity of multiplication by the chosen entry, even
when that entry has no inverse.

Let $H$ be very ample on the K3 surface $S$. Suppose $n\ge16$ and
$C-nH$ is nef, with $C$ a smooth connected ample curve. For the
rank-two quotient on $C\times S$ write its determinant as $L\boxtimes N$.
Set $q=H^2$, $s=H\cdot N>0$ and $d=\deg L$. The proposed necessary
condition for nonzero marked projection is

$$
2d\ge 4+\lfloor n/16\rfloor^2 q \qquad\text{or}\qquad 256d^2\ge n^3 s q.
$$

Here is the geometric argument for review.

1. Put $m=\lfloor n/16\rfloor$. Below the first threshold, choose a
   divisor of a nonzero coefficient in $L$. There is a section of
   $mH$ vanishing on that divisor by Riemann–Roch and dimension.
   It induces an inclusion of $L$ into $mH|_C$. Duality and vanishing
   for $C-mH$ now lift all the coefficients to the surface.
2. Keep $r$ independent measurement rows over the function field of
   $C$. The two relations supplied by the inclusion into the ten
   generators give $r\le8$. Remove the common divisor of the maximal
   minors of the lifted rows. Let $P$ be their remaining line, $u=H\cdot P$
   and $e$ the length of their common zeros on $C$, with multiplicity.
   The quotient has a nonzero determinant on the graph. Appending
   its two rows to the measurements preserves the removed factor by
   `dvd_det` and recovers a maximal minor on the graph by `det_at_frame`.
   The resulting section needs $e\ge N\cdot C$.
3. The moving minors give $nu\le rd+e$. Two members without a common
   curve bound $e$ by $P^2$ using
   [intersection lengths](https://stacks.math.columbia.edu/tag/0B01).
   The Hodge index bound gives $eq\le u^2$ and effectivity gives
   $u\le rmq$. The theorem `eight_rows` proves the displayed disjunction
   from these numerical inputs.

For fixed $H,N$ and positive $s$, neither alternative permits $d$
to grow only linearly in $n$ along an unbounded family. The geometric
passage to the inequalities still needs independent verification.
The test leaves higher degree families and other constructions open.

### Testing restriction to the common zeros

The determinant above gives a stronger proposed test. Let $\Xi$ denote
the common divisor on $C$ of the residual minors. Their enlarged
determinant restricts on the graph to the defining section of $\Xi$.
Thus $H^0(C,\Xi-N|_C)$ must be nonzero. Put $B=C+N$ on $S$.
For a complete intersection $Z$ of two residual members without a
common curve, restriction from $Z$ to $\Xi$ is surjective. The
principal parts of sections of $\Xi-N|_C$ give independent functionals
on $H^0(\Xi,B|_\Xi)$ by adjunction and the residue pairing. They
annihilate sections coming from $S$ by the residue theorem. The
[exact Koszul sequence](https://stacks.math.columbia.edu/tag/062D)
of the two members then gives

$$
0<h^0(C,\Xi-N|_C)\le 2h^1(S,B-P)+h^2(S,B-2P).
$$

If the last term is positive, intersect $2P-B$ with $H$ to get
$n\le2rm$. If the first cohomology is nonzero and $n>rm$, write
$B-P=(C-nH)+N+(n-rm)H+A$, where $A$ is the fixed divisor.
This class would be big if nef, so vanishing forces a negative
intersection with a component of $A$. Its multiplicity $c$ and
degree $t$ against $H$ satisfy $ct\le rmq$ and $nt\le rmt+2c$
by adjunction. Either possibility requires $n\le rm(1+2q)$.

For $n>8(1+2q)$ choose the largest integral twist strictly below
$n/(8(1+2q))$. The same lifting argument as above now requires

$$
2d\ge 4+q\left\lfloor\frac{n-1}{8(1+2q)}\right\rfloor^2.
$$

[BaseLocusObstruction](LegendreTensor/Mathlib/LinearAlgebra/BaseLocusObstruction.lean)
proves the linear dimension bound from exactness, the numerical
implication from the two alternatives, and the tests for sections
lifting through a line of generators. The geometric inputs still
need verification. This rules out a degree range under those inputs
and leaves the general period comparison open.

**Open question for contributors.** Can a quotient bundle on the
curve times the surface escape the trace constraint and detect all
ten marked directions?
The Lean results cover the algebraic tests. The geometric applications
and existence of a detecting family remain open.

## A uniform test on one power of each variety

[TensorInsertion](LegendreTensor/Mathlib/LinearAlgebra/TensorInsertion.lean)
proves the linear algebra of the following proposed reduction. It
applies to the dual formulation in [CycleObserver](HodgeBridge/CycleObserver.lean).
The geometric identifications below are arguments for review.

Let $X$ be smooth, projective and integral over the complex numbers.
Write $b$ for the dimension of its **total** rational Betti cohomology
$V$, including odd degrees. For $X^n$ write $h_n$ for the sum of the
dimensions of its rational Hodge classes over all codimensions and
$a_n$ for the corresponding dimension of the cycle span.

**Sufficient condition.** It suffices to produce one subspace of
algebraic classes on $X^{2b}$ of dimension at least $3h_{2b}/4$.
There is no requirement that it contain any prescribed class.
The condition for every $X$ would also follow from rational Hodge.
Proving this lower bound uniformly remains open.

### Recovering the classes on the original variety

Use the point and unit classes on $X$. For two classes $A,B$ in the
proposed subspace, let $e_i$ set slot $i$ to a fixed complex point,
leaving the other slots unchanged. Let $p_i$ project to slot $i$.
Keep the codimension-$p$ part of

$$
\sum_{i=1}^{n} (p_i)_*(e_i^* A \smile B).
$$

These operations preserve algebraicity by
[compatibility of cycle classes](https://stacks.math.columbia.edu/download/weil.pdf#page=16).
If the resulting classes and the point and unit miss a Hodge class
on $X$, take a separating functional on the codimension-$p$ Hodge
space. Duality and [semisimplicity](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/weyllecturesformat.pdf#page=33)
represent it by a nonzero complementary rational Hodge class $\lambda$
of positive degree. This uses a splitting of Hodge structures only.
No algebraicity of the splitting or of $\lambda$ is required.

By the projection formula the operator
$D(A)=\sum_i p_i^*\lambda\smile e_i^*A$ has zero pairing with every
$B$ in the subspace whenever $A$ belongs to it. The full Hodge pairing
is perfect. Thus twice the dimension of the subspace is at most
$h_n+\dim\ker D$, by `isotropic_bound`.

### Counting the kernel

Split $V$ into the unit, the line of $\lambda$ and a graded Hodge
complement $W$ in positive degrees. Let $w_j$ count all rational
Hodge dimensions of the tensor power of $W$ of length $j$.
On a summand with $j$ slots from the first two lines, $D$ changes one
unit at a time to $\lambda$. These lines have even degree. The
remaining slots can include arbitrary odd cohomology. Compare
[Srinivasan, Theorems 1.1 and 1.2](https://emis.de/ft/43935#page=3)
for the Boolean lattice. The Lean proof splits the last slot and
injects a kernel of order $k+1$ into kernels of orders $k$ and $k+2$
on one fewer slot. This gives

$$
h_n=\sum_{j=0}^n\binom{n}{j} 2^j w_{n-j},
\qquad
\dim\ker D\le\sum_{j=0}^n\binom{n}{j}\binom{j}{\lfloor j/2\rfloor} w_{n-j}.
$$

The central coefficient squared times $j+1$ is at most $4^j$.
Cauchy–Schwarz across the same residual summands at lengths $n$ and
$n+1$ gives the following consequence of a missing class on $X$,
taking the entire cycle span upstairs.

$$
2(n+1)\max(2a_n-h_n,0)^2\le h_n(h_{n+1}-w_{n+1}).
$$

### Why twice the Betti dimension suffices

For $n=2m$ put $M=V^{\otimes m}$. Work up to Tate twist and sum
morphism dimensions over all twists. Then $h_{2m}$ counts endomorphisms
of $M$ and $h_{2m+1}$ counts maps from $M$ to $V\otimes M$ by
duality. Decompose $M$ into simple rational Hodge structures up to
twist using [semisimplicity](https://www.jmilne.org/math/xnotes/svh100.pdf#page=21).
For a simple type $S_i$ let $q_i$ be its endomorphism dimension,
$t_i=\dim(S_i)/q_i$, and $m_i$ its multiplicity. Let $B_{ij}$ count
maps from $S_j$ to $V\otimes S_i$ over all twists. Duality of $V$
up to twist makes $B$ symmetric. Counting summands gives
$\sum_j B_{ij}t_j\le b q_i t_i$. Hence

$$
h_{2m+1}=\sum_{i,j} B_{ij}m_i m_j\le b\sum_i q_i m_i^2=b h_{2m}.
$$

This is `symmetric_growth` with $y_i=m_i/t_i$. At $n=2b$, the
three-quarter supply would force $(b+1/2)h_n^2\le b h_n^2$ under
non-recovery, impossible since $h_n\ge1$. The abstract theorem
`pair_span` accepts the slot maps, pairing identity, dimension
growth and supply as inputs. The application to actual products,
including the cycle operations, still needs formalization.

## Testing the supply with Euler characteristics

Here is a proposed uniform source of polynomial systems for the
preceding test. Let $Z=X^{2b}$, $h=h_{2b}$. It would suffice to find
two lists of vector bundles $E_i,F_j$ on $Z$ such that for some prime
$\ell$ the integer matrix

$$
C_{ij}=\chi(Z,E_i\otimes F_j)
$$

has rank at least $3h/4$ modulo $\ell$. Indeed
[Riemann–Roch](https://stacks.math.columbia.edu/tag/02UO) factors the
matrix through the algebraic span by pairing the Chern characters
with the Todd class. A nonzero modular minor stays nonzero over the
rationals. Conversely, if rational Hodge holds universally, the
[rational Chern character](https://stacks.math.columbia.edu/tag/0FEX)
and invertibility of the Todd class give full rank on some lists.
Take a prime avoiding a nonzero full minor.

For a fixed projective embedding every bundle has a presentation by
a matrix between sums of negative twists. Apply
[global generation](https://stacks.math.columbia.edu/tag/01Q3) to the
bundle and then to the kernel. Require constant rank everywhere.
Impose the larger minors as zero and exclude the image of the locus
where all the required minors vanish, using projectivity. On the
resulting parameter spaces the cokernels are locally free. Euler
characteristics are locally constant by
[perfect pushforward and base change](https://stacks.math.columbia.edu/tag/0DHZ).
For fixed presentation sizes, twists, ranks and prime, affine charts
of the qualifying locus therefore give finite polynomial systems.
There is no uniform bound here on which presentations to use.

[RankTransfer](LegendreTensor/Mathlib/NumberTheory/NumberField/RankTransfer.lean)
checks the rank comparison and a method for passing from local tests
to a common zero. For each finite list of monomial multiples of the
equations, form a matrix $A$ of selected coefficients. A linear
functional after reduction must kill the columns and detect the
constant polynomial. The same reduction must preserve the rank of
$A$. Both the functional and the place may depend on the list. If
these tests hold for every list, the
[Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV) gives a
point over the chosen algebraically closed extension. The Lean proof
needs no effective degree bound.

The joint test permits several reductions. Suppose that whenever a
maximal minor vanishes at all of them, its selected integer coordinate
is divisible by a common integer $M$. Require a nonzero coordinate of
absolute value below $M$ for every nonzero maximal minor. Then some
reduction preserves rank. Over a number field, `prod_absNorm_rank_excess_le`
also charges the excess of independent local readings to rank loss
in $A$ alone, using the actual archimedean sizes.

The vector bundle application is a geometric argument for review.
Producing the necessary rank and compatible local tests for every
variety remains open.

### A joint cost test for the polynomial charts

[MixedRecovery](LegendreTensor/Mathlib/LinearAlgebra/Matrix/MixedRecovery.lean)
combines the finite-place comparison, common-zero theorem, Euler
rank transfer and tensor insertion in `TensorInsertion.pair_span_of_cost`.

For a possible polynomial identity expressing $1$ in the ideal, pick
finite multiplier supports. Multiply this identity by each of several
marked monomials. Use the union of the translated supports for each
equation. Let $A$ be the matrix of the shifted equations on selected
coefficient rows. Form $B$ by adjoining the marked monomials on the
same rows. The identity would force both ranks to agree.

At an integral number field model, let $a_J,b_J$ be the ranks of
$A,B$ modulo a maximal ideal $J$. A candidate rank $r$ for $A$ must
be at least every $b_J$ if the identity exists. For every remaining
candidate up to the smaller matrix dimension, the strict test is

$$
\prod_{v\mid\infty}
\left(\frac{\sum_{i,j}|A_{ij}|_v^2}{r}\right)^{r m_v}
<
\left(\prod_J N(J)^{r-a_J}\right)^2.
$$

Here $m_v$ is the real or complex multiplicity, the ideals are distinct
and the displayed quotient uses $r>0$. At rank zero the formal
comparison has both sides equal to one. The strict inequality would
violate the product formula on a common nonzero minor of rank $r$.
For a coefficient ring with parameters, allow a number field
specialization avoiding any one prescribed nonzero element. This
keeps one maximal minor alive. Clear denominators independently
in the two matrices before measuring sizes and residue ranks.

For an algebraic check on the cost, take $N\ge1$ copies of the block

$$
\begin{pmatrix}1&0&1\\0&2&2\\1&2&3\end{pmatrix}
$$

on the diagonal of $A$. Append the first coordinate vector of each
block to form $B$. At both 5 and 7 the ranks are $2N$ and $3N$.
Only $r=3N$ survives the marked tests. The squared entry sum is
$24N$, so the left side is $512^N$. The separate right sides
$25^N$ and $49^N$ fall short. Together they give $1225^N$.
This calculation illustrates the finite comparison. The rank gain
is also visible directly from the third row being the sum of the
first two before adjoining the extra columns.

### Cancelling a common factor

Suppose the mixed products $U_i=E_i\otimes F_1$ and
$V_j=E_1\otimes F_j$ admit bounded presentations over a dense set
of reductions, including $G=U_1=V_1$ of rank $t>0$. Put $D=\dim Z$
and $g=\mathrm{ch}(G)$. In the rational Chow ring $(t-g)^{D+1}=0$,
so the polynomial

$$
L(T)=\sum_{k=0}^{D}t^{D-k}(t-T)^k
$$

satisfies $gL(g)=t^{D+1}$. Riemann–Roch gives

$$
\chi(Z,U_i\otimes V_j\otimes L(G))=t^{D+1}C_{ij},
$$

interpreting $L(G)$ in the Grothendieck group. These corrected
Euler numbers stay constant on connected presentation charts.
Only the row and column products must be realized on the new
fibre. The common scalar is cancelled over the rationals.
The Lean rank proof requires no inverse modulo $\ell$.

The open input is a family producing the required high rank and
the strict comparisons for every proposed support, or sufficiently
many bounded mixed presentations for a direct density argument.
The application of the chart and insertion hypotheses to the
geometric Hodge statement remains to be formalized.

### Counting precision on the same minor

[ThickReadings](LegendreTensor/Mathlib/LinearAlgebra/Matrix/ThickReadings.lean)
allows a single prime ideal to contribute multiple orders of
precision. Let $B$ contain the ordinary columns of $A$. At a place
with error ideal $J$, suppose $d$ rows of $Y$ kill those columns
modulo $J$ and give an invertible square matrix on $d$ marked
columns modulo $J$. If adjoining the marked columns does not
raise rank, every maximal nonzero minor of $A$ belongs to $J^d$.
Indeed, append the readings and the marked columns to that minor.
The new matrix has rank at most the size of the original minor.
Clearing the lower left block costs a perturbation in $J$.
The resulting determinant belongs to $J^d$, and the marked
determinant cancels there.

For pairwise coprime ideals $J_a$, a sufficient test for strict
rank increase is the following inequality at every possible
positive rank $r$ of $A$, from one through its smaller dimension.

$$
\prod_{v\mid\infty}
\left(\frac{\sum_{i,j}|A_{ij}|_v^2}{r}\right)^{r m_v}
<
\left(\prod_a N(J_a)^{d_a}\right)^2.
$$

Also test rank zero with left side one. Taking $J_a$ to be a prime
power of exponent $e_a$ charges $e_a d_a$ powers of the prime.
There is no charge for the size of $Y$. For measurements in an
extension, `reading_minor_mem_over` requires descent of ideal
membership for the indicated power.

The earlier test `RankBarrier` is equivalent to a strict rank gap
over a number field. Once the gap is known, one can take a prime
whose norm exceeds all the height bounds and the absolute norm
of a nonzero maximal minor of $B$. The useful direction for
discovery is to obtain the local data independently.

For possible geometric inputs, [Bloch, Esnault and Kerz, Theorem 1.3](https://math.uchicago.edu/~bloch/padic_cycle_final.pdf#page=3)
treat smooth projective Witt lifts in characteristic $p>\dim Z+6$.
[Antieau, Mathew, Morrow and Nikolaus, Theorem D](https://arxiv.org/pdf/2003.12541#page=5)
treat the continuous K-theory lifting problem over a complete
mixed-characteristic discrete valuation ring with perfect residue
field. The filtration criterion concerns a given special-fibre
class. Producing sufficiently many such classes and controlling
the presentations of actual bundles representing their lifts
remain open here. The geometric application is separate from
the verified matrix statements.

### One Grassmannian and a common determinant

Here is a proposed equivalent search for rational Hodge. The
linear algebra and passage from congruences to a common zero are
checked in [QuotientPairing](LegendreTensor/Mathlib/LinearAlgebra/Matrix/QuotientPairing.lean).
The geometric steps below are arguments for review.

Use the notation of the power test above. For $b\ge 3$, put
$s=2b$, $Z=X^s$, $D=\dim Z$, and $h=h_s$. Fix a very ample
line bundle $L$ on $Z$. Seek a single integer $N$ and a finite
list of maps

$$
f_i : Z\longrightarrow {\rm Gr}(D,2D),\qquad
Q_i=f_i^*Q,\qquad \det Q_i\simeq L^N,
$$

where $Q$ is the [universal quotient](https://stacks.math.columbia.edu/tag/089R)
of rank $D$. The test is

$$
4\,{\rm rank}_{\mathbb Q}
\big(\chi(Z,Q_i^\vee\otimes Q_j)\big)_{i,j}\ \ge\ 3h.
$$

Success for every such $X$ would prove rational Hodge by the
Euler factorization and the power test. If $b\le 2$, the unit and
point already span by duality. Work componentwise for a disconnected
variety.

**Why universal Hodge would supply these maps.**
Let $\rho$ count rational Hodge dimensions in degree two on $Z$.
In addition to the $2^s$ tensors made from units and points,
each independent degree-two direction in a fixed Künneth summand
uses at most two slots. Fill the other slots independently with
units or points. On curves omit the $s$ directions already given
by points. All resulting spaces are independent by their degree
in each slot, with a basis chosen inside each summand. Thus with
$r=\rho$ in dimension at least two and $r=\rho-s$ for curves,

$$
h\ \ge\ 2^s+r\,2^{s-2}\ \ge\ 8(1+s+r)\ \ge\ 8(1+\rho).
$$

Assume rational Hodge on $Z$. For a basis in codimensions at
least two, clear denominators in the rational Chern character
description above. Write each resulting class as the Chern
character of $E_i-F_i$ with equal ranks. Replace the two bundles by
$E_i\oplus\det F_i$ and $F_i\oplus\det E_i$. Their determinants
now agree and the cohomological difference stays unchanged since
the original first Chern classes agree. Pad each pair by the same
trivial summands to a common rank $a\ge D$. Denote its common
determinant by $M_i$.

Twist everything by $L^t$ for a common sufficiently large $t$.
Adjoin the same line $L^{N-at}\otimes M_i^{-1}$ to both members
of pair $i$. For every sufficiently large $N$ these bundles are
globally generated and have determinant $L^N$. For each bundle
of rank $a+1$, choose $a+1-D$ everywhere independent sections
and take the rank $D$ quotient. This removes a trivial subbundle.
Choose $2D$ sections generating that quotient. Both choices
are possible since at any point the bad matrices have codimension
$D+1$, larger than the dimension of $Z$. Evaluation is onto and
the incidence of bad pairs cannot dominate the space of choices.

Differences of the resulting quotients span the part in
codimensions at least two. Multiplication by the Chern character
of $L^t$ preserves that subspace invertibly. The dual Euler form
on all rational Hodge classes is perfect by duality, the sign
on each codimension and invertibility of the Todd class.
Restricting to this list on both sides loses at most $2(1+\rho)$
in rank, hence leaves at least $3h/4$. A nonzero minor shows
that at most $2\lceil 3h/4\rceil$ maps suffice by taking its
row and column indices together.

**Use at one prime.** Work over a discrete valuation ring with
fraction field embedded in the complex numbers, on a smooth
projective model giving the specified complex variety. Fix $N$
large enough that the spaces of sections used in the
[Plücker embedding](https://sites.math.washington.edu/~jarod/moduli-versions/moduli-2-21-24.pdf#page=55)
and its equations are free and commute with base change.
Coefficients of sections of $L^N$, the scheme-theoretic equations
and the open condition of having no base point give a scheme
of finite type. On tuples of maps the Euler entries are locally
constant by perfect pushforward. The locus passing the rank
test therefore has a finite affine cover. For this fixed $N$,
points there modulo every power of the maximal ideal suffice.
They may lie in different charts and need no compatibility.
The proof in Lean uses evaluation of all shifts, a single
nonzero minor, and separatedness. Producing the required rank
with $N$ bounded independently of precision is still open.

### When the degree varies with precision

[ParameterPrecision](LegendreTensor/Mathlib/LinearAlgebra/Matrix/ParameterPrecision.lean)
checks two parts of a quantitative alternative to a fixed degree.

* For matrices $A,B$ over a field with $AB=0$ and intermediate
  dimension $m$, nonzero minors of sizes $r,s$ respectively with
  $r+s\ge m$ force both ranks exactly.
* Let $F_i\in\mathbb Z[T][x]$ and suppose $0\ne a(T)$ lies in
  their ideal. At each of several distinct primes, evaluate into
  a domain in which $p$ is nonzero. Require the residual parameters
  to satisfy no polynomial relation over the prime field. If every
  equation evaluates into $(p^{e_p})$, every nonzero integer
  coefficient $c$ of $a$ satisfies

$$
\sum_p e_p\log p\ \le\ \log |c|.
$$

The checked statement uses products and applies also to pairwise
coprime moduli with the stated coefficient test. The upper bound
on the size of an eliminant is external.

Here is a proposed application to the preceding search. Fix the
variety, its polarization, a spread and $k=2\lceil3h/4\rceil$.
Use a transcendence basis $T$ for the field of definition and
one primitive element over $\mathbb Q(T)$. After shrinking the
base, take smooth projective models over unramified discrete
valuation rings of mixed characteristic with the parameters
still algebraically independent in the residue field. Work modulo
$p^{e_p}$ in each ring and lift the coordinates to the ring
before applying the coefficient test. At a given $N$, use any finite
set of distinct such primes where the maps exist modulo $p^{e_p}$
and their special-fibre Euler matrix passes the rank test.
If the characteristic-zero search fails, the proposed bound is

$$
\sum_p e_p\log p\ \le\ \exp(C N^D)
$$

for all sufficiently large $N$. The constant depends on the
fixed data. The following derivation is for review.

1. Use Plücker coordinates in a basis of sections of $L^N$.
   There are $O(N^D)$ unknowns by the Hilbert polynomial.
   Impose the fixed homogeneous equations of the Grassmannian
   as identities of sections. Retain the primitive element as
   one more unknown satisfying its fixed polynomial.
2. On the product of two Grassmannians, present the dual tensor
   product of the two universal quotients by sums of negative
   twists of the product polarization. Continue the resolution
   for at least $D+4$ steps by global generation. The successive
   kernels are vector bundles, so pullback preserves exactness.
   A fixed twist of degree $a$ there pulls back to $L^{2aN}$.
   After twisting on $Z$ by $L^t$ for $t=cN,\ldots,cN+D$ with
   $c$ sufficiently large, the line bundle terms have [no higher cohomology](https://stacks.math.columbia.edu/tag/01XO). Dimension shifting through the resolution gives
   exactness on sections at the first terms and vanishing of
   higher cohomology of the target. These $D+1$ values determine
   its Euler polynomial, including the value at zero.
3. For successive matrices $B,A$ of sections, select complementary
   nonzero minors. They certify the exact rank of $A$ and hence
   the dimension of its cokernel. Basepoint freeness can also
   be required by one surjective multiplication map on sections
   at a large linear twist, using the same argument with the
   coordinate sections on projective space. These checks use a
   fixed number of matrices of size $O(N^D)$. The nonvanishing
   conditions use one equation $yM-1=0$ for the product $M$ of
   the selected minors. Only this equation has growing degree.
4. Work with a fixed homogeneous Gröbner basis of the embedded
   model over the field of definition. Invert its finitely many
   denominators and leading coefficients. Standard monomials give
   bases in all sufficiently large degrees after shrinking.
   Reduction in degree $O(N)$ takes a polynomial number of ordered
   monomial elimination steps in a fixed ambient space. Clearing
   common denominators therefore costs polynomial parameter degree
   and logarithmic height, also for the determinants by expansion.
   The fixed resolution maps can be written in homogeneous
   coordinates by choosing the successive twists sufficiently
   negative. Reduce coefficients in the primitive element
   before counting degrees. All fixed denominators must stay
   units in the tests.
5. For an empty system over the algebraic closure of $\mathbb Q(T)$,
   apply [D’Andrea, Krick and Sombra, Theorem 4.28](https://arxiv.org/pdf/1103.4561#page=68)
   on affine space. Keep the inverse equation. For $n$ unknowns,
   if needed replace the remaining equations by $n$ generic linear
   combinations with new independent parameters. On the inverse
   hypersurface of dimension $n-1$, every point imposes one
   independent condition on each combination, so the generic
   system is empty. A nonzero coefficient in the new parameters
   of the resulting identity gives an eliminant for the original
   system. The product of degrees is at most a polynomial in $N$
   times a fixed constant to the power $O(N^D)$. The other factors
   of the logarithmic height bound grow polynomially in $N$.
   Thus the eliminant has logarithmic height at most $\exp(O(N^D))$.
   A solution over the algebraic closure for any conjugate of
   the primitive element would give one for the chosen embedding
   by conjugation.
6. Group the primes by the selected minors. There are at most
   $\exp(O(N^D))$ choices of index sets. Within a group apply the
   checked coefficient bound to a single eliminant. Summing the
   bounds preserves the asserted form. The same prime cannot be
   charged twice.

For one fixed prime and unbounded precision $e$, it would therefore
suffice to produce qualifying maps along a sequence with
$N^D=o(\log e)$. A bounded subsequence already works by the
finite-chart argument. No such growth estimate or source of
the required ranks is established here.

### Let different primes choose different minors

[RankSelector](LegendreTensor/Mathlib/LinearAlgebra/Matrix/RankSelector.lean)
uses two arrays $U,V$ of independent variables. For any matrix
$A$ and requested size $r$, take the determinant of $UAV$ using
the initial rectangles giving an $r$ by $r$ product. Call this
polynomial $D_r(A)$. It specializes to any chosen minor by
coordinate projections. If the polynomial is nonzero, the rank
over the fraction field of the polynomial ring gives the rank
lower bound over the original field.

For each test $i$ suppose the image of $B_i$ is the kernel of
$A_i$ in an intermediate space of dimension $b_i$. List the
permitted simultaneous ranks as vectors $r_z$ with entries
between zero and $b_i$ in slot $i$. Use one more
independent variable $w_z$ per vector and form

$$
G=\sum_z w_z\prod_i D_{r_z(i)}(A_i)D_{b_i-r_z(i)}(B_i).
$$

Lean proves that $G$ is nonzero precisely when the actual ranks
match one of the listed vectors. It commutes with coefficient
change. The same two arrays can serve every factor and summand.
Test formal nonvanishing, even over finite fields.

In the proposed application above, one can replace the separate
choices of minors by a single inverse equation $yG-1=0$.
Multiply $G$ by the analogous determinants for basepoint freeness.
At each prime where these tests succeed, adjoin the variables
as independent parameters and localize at the ideal generated
by $p$. The product is a unit there, even when the successful
minors or rank vector change with the prime. The parameters
remain independent in the residue field. Now a single eliminant
must pay the entire sum of precisions.

In particular, suppose the same polynomial family at degree $N$
covers all counted primes and uses at most $c$ free coordinates
besides the primitive element and the inverse. Set $n=c+2$.
For fixed $u\ge a\ge0$, assume the ordinary equations and the
entries of the matrices have degree $O(N^a)$ in the unknowns,
parameter degree and logarithm of the sum of absolute integer
coefficients both $O(N^u)$ after clearing denominators.
Keep the same fixed number of matrices of size $O(N^D)$, with
polynomially many equations and parameters. The number of possible
rank vectors is polynomial in $N$.

Under these assumptions, the proposed bound for an empty search
improves to

$$
\sum_p e_p\log p \ \le\ C' N^{D+u+na}\log(2N).
$$

Indeed the inverse equation has degree $O(N^{D+a})$, and its
parameter degree and logarithmic coefficient cost are at most
$O(N^{D+u}\log(2N))$. In the height sum of Theorem 4.28 cited
above, cancel each equation's own degree against the product
before estimating. Group the auxiliary parameters together so
only the logarithm of their count enters. This deduction and
the existence of suitable families are outside the Lean proof.

### Signed insertions and the restricted pairing

[TensorPlacements](LegendreTensor/Mathlib/LinearAlgebra/TensorPlacements.lean)
proves `TensorInsertion.signed_obstruction`. Its conclusion is
about the rank $r$ of a pairing restricted to a subspace $A$ of
a space of dimension $h$. It assumes the ambient pairing separates
points. It allows the restricted pairing to have a radical.

The hypotheses require two families of square-zero maps
$D_i,Q_i$ on $n$ slots that anticommute across distinct slots.
The operators $D_iQ_i+Q_iD_i$ must count occupied slots on
the specified coordinates. The $D_i$ send $A$ into its orthogonal
space. Either they preserve $A$, or the $Q_i$ also send $A$
into its orthogonal space. With at most $w_n$ coordinates left
when no slot is occupied, `signed_bound` proves

$$
2r\le h+w_n.
$$

The following bounds use the same $h$, $r$ and slot count.
The combined theorem assumes $b>2$, even $n$, $h>0$ and the
displayed dimension and growth hypotheses, where

$$
M_j=\sum_{i=0}^j\binom ji 2^i w_{j-i},\qquad
h=M_n,\qquad M_{n+1}\le bh,\qquad
w_{m+2}\le (b-2)^2 w_m\quad(m\text{ even}).
$$

| Condition | Conclusion of `signed_obstruction` |
| --- | --- |
| $n\ge 2b$ | $8r<5h$ |
| $n\ge b$ | $4r<3h$ |
| $n\ge2$ and $2n(n-1)>(b-2)^2$ | $4r<3h$ |

The module also checks the independence of two pair placements
in coordinates and a separate support bound. Under the layer
hypotheses of `projected_supply`, a subspace of dimension at
least $3h/4$ has image of dimension strictly greater than $h/28$
modulo the first four support layers. This last conclusion does
not follow from a $5h/8$ supply.

**Open application.** The proposed use for Hodge is to construct
the slot maps from a failure of the cycle-span statement, identify
the restricted rank with the geometric pairing rank and prove
the growth estimates for the actual Hodge spaces. The signed
obstruction does not yet establish any of those steps or the
existence of high-rank Euler families. See the earlier references
on [cycle operations](https://stacks.math.columbia.edu/download/weil.pdf#page=16)
and [semisimplicity](https://www.jmilne.org/math/xnotes/svh100.pdf#page=21)
for the intended geometric inputs.

## Countable families and ranks of matrix pencils

The proof in [BaireSpecialization](HodgeBridge/BaireSpecialization.lean)
uses the same rational Hodge statement as [Challenge](Challenge.lean).
It uses the existing period marking, `placeSaving_iff`, the signed
contraction inequality in `uniformRecovery_le`, and finite Betti
dimension. See [PeriodSpecialization](HodgeBridge/PeriodSpecialization.lean),
[AdelicSpecialization](HodgeBridge/AdelicSpecialization.lean),
[UniformContraction](HodgeBridge/UniformContraction.lean) and
[ContractionSpecialization](HodgeBridge/ContractionSpecialization.lean)
at [the base revision](https://github.com/kimihiro64/hodge-tensor/tree/a31078abcc3463bc605d850c0e8c12ba42dd152d).

The [rank estimate](LegendreTensor/Mathlib/LinearAlgebra/Matrix/RankSelector.lean)
adapts the row expansion of [RankDivisor](LegendreTensor/Mathlib/LinearAlgebra/Matrix/RankDivisor.lean)
and uses `Matrix.exists_rank_minor` from
[FrobeniusRank](LegendreTensor/Mathlib/LinearAlgebra/Matrix/FrobeniusRank.lean).
The [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
supplies `MultilinearMap.map_add_univ`, `Polynomial.natDegree_sum_le_of_forall_le`,
`minpoly.dvd`, `isMeagre_iUnion` and
`Submodule.exists_finset_span_eq_linearIndepOn`. The local tests of
parameter precision, Plücker equations and bounds for intersection
forms do not supply equations for the image of a cycle family. Its
rank description is an explicit hypothesis in the matrix test.
The alternative test uses
[Mathlib's Nullstellensatz](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Nullstellensatz.lean)
through `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal`.
The coefficient field can have different embeddings at different
points. One ideal must describe the image on the chosen dense subset.
No external proof of that geometric input is assumed.

## Conjugation and finite cycle presentations

[ConjugateCycles](HodgeBridge/ConjugateCycles.lean) uses the
[upstream projective presentation](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ProjectiveSpace.lean)
from Paul-Lez/HodgeConjecture. The map on the base of the pullback is
an isomorphism. Mathlib’s `pullback.map_isIso` transports the closed
immersion. The coefficient splitting uses the rational vector space
structure of the 2-adic field and `LinearMap.exists_leftInverse_of_injective`.

At [the base revision](https://github.com/kimihiro64/hodge-tensor/tree/545ce6165a4553cc12c22206f719cecab1e358ce),
[PeriodSpecialization](HodgeBridge/PeriodSpecialization.lean) defines
the finite cycle presentations. [OpenChains](HodgeBridge/OpenChains.lean)
gives finite Betti dimension. [PeriodRecovery](HodgeBridge/PeriodRecovery.lean)
identifies the actual component periods and supplies the finite test.
[GeometricReduction](HodgeBridge/GeometricReduction.lean) defines
`conjX`, the two comparison actions and `full_reduction`, the conditional
application of Goel’s theorem. A comparison on cohomology still needs
a proof of compatibility with the geometric component classes. The
transport theorem constructs no algebraic cycle on the chosen conjugate.

## Prescribed images in a two-adic comparison

[ComparisonRelations](HodgeBridge/ComparisonRelations.lean) uses
[ConjugateCycles](HodgeBridge/ConjugateCycles.lean) at
[the base revision](https://github.com/kimihiro64/hodge-tensor/tree/4a082711cb7e8d6e424017f10a322cd16f76a5b1)
for the rational splitting, component condition and descent.
The equivalence is constructed on the ranges of the two rational
linear maps using
[`LinearMap.quotKerEquivRange`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Isomorphisms.lean).
Mathlib's
[`Submodule.exists_linearEquiv_restrict_eq`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean)
extends this map after identifying the ambient spaces. Scalar extension
then matches the rational labels. The converse uses injectivity on
rational classes. [GoelReduction](LegendreTensor/Proof/Hodge/GoelReduction.lean)
requires the given comparison maps on all vectors of the input, so the
existence test alone does not discharge its geometric hypotheses.

## Purity and restriction to open complements

[ComponentPurity](HodgeBridge/ComponentPurity.lean) uses the definition of
the normalized class in [FundamentalClass](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Cycle/FundamentalClass.lean).
The pinned package's auxiliary library supplies
[Bhavik Mehta's connectedness theorem](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/ComplexPoint/SmoothConnected.lean),
[generation by the normal homology class](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/Cycle/Local/LocalHomology.lean),
[nonvanishing of the normal germ](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/Cycle/SmoothPair/CoclassNonzero.lean) and the
[criterion for a germ to vanish](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicTopology/Support/RelativeCohomologyGerm.lean).
The proof uses [restriction of relative germs](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Support/RelativeCohomologySheaf.lean)
and [transport through open embeddings](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Support/RelativeCohomologyOpenTransport.lean).
These results are imported at the same revision as the statement.
The auxiliary library is used on the proof side only. The project
builds these modules with Lean 4.35.0 and the locked Mathlib revision.

The new argument clears denominators in the stalks. Equality of two
germs persists on a neighborhood. A nonzero germ stays nonzero along
the smooth support locally because an integer multiple of it agrees
there with a nonzero multiple of the normal section. Connectedness
allows one relation at a single point to determine the whole section.
The normalization isomorphism transports this relation across the
singular locus.

[SupportDescent](HodgeBridge/SupportDescent.lean) combines this result
with the project's [support pairing](HodgeBridge/SupportPairing.lean),
[Betti contractions](HodgeBridge/BettiContraction.lean) and
[conjugate cycle constructions](HodgeBridge/ConjugateCycles.lean) from
[the base revision](https://github.com/kimihiro64/hodge-tensor/tree/d3c0638d47ab4bbfc3f126db8e972889431e6910).
The period map is tested on homology of each open complement. The
restriction and evaluation maps use the same scalar extension. The
proof supplies no comparison between two different complex structures.

## Common representatives and closed supports

[CommonLifts](HodgeBridge/CommonLifts.lean) uses the short exact sequence
and subdivision comparison in [OpenChains](HodgeBridge/OpenChains.lean).
The proof applies exactness to the difference of the two classes on
the pieces. It uses the connecting map one degree higher to propagate
injectivity. The closed-set induction uses Mathlib's
[finite irreducible decomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/NoetherianSpace.lean),
[generic points](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Sober.lean),
[coheight inequality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Order/KrullDimension.lean)
and [homology sequence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/HomologySequence.lean).

[ClosedSupports](HodgeBridge/ClosedSupports.lean) uses the following
declarations from the pinned statement repository.

- [Smooth support purity](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SmoothSupportPurity.lean)
  gives local vanishing off the purity degree. The
  [open restriction theorem](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Sheaf/OpenRestrictedVanishing.lean)
  yields vanishing on the smooth ambient open in lower degrees.
- [Singular boundary vanishing](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SupportExtensionVanishing.lean)
  and [nested localization](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Support/FiniteFiltrationVanishing.lean)
  combine the two parts of the support. The
  [injective model](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SupportedInjectiveModel.lean)
  compares those sections to cohomology with support.
- [Closed supports of complex points](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Support.lean)
  and the [dimension bound](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Smooth/DimensionFormula.lean)
  relate algebraic closed sets to the opens used in the induction.

The new argument takes one fixed rational homology class through
the induction. The resulting simultaneous lift and the existing
[period comparison](HodgeBridge/PeriodRecovery.lean) identify the
cycle span with the classes coming from supports of the required
codimension. No existence assertion for arbitrary Hodge classes
is used or proved here.

## One open for the cycle span

[UniformSupport](HodgeBridge/UniformSupport.lean) uses the pinned
[naturality of the singular pairing](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean#L185)
and its [compatibility with forgetting support](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean#L291)
to compare the actual restriction of a class with its periods on the open.

The argument here minimizes the dimension of the image in ambient
homology. Taking a union of two admissible supports preserves the
codimension condition and shrinks the image. Finite dimensionality
from [OpenChains](HodgeBridge/OpenChains.lean) makes any minimizing
image a least one under inclusion. The equivalence in
[ClosedSupports](HodgeBridge/ClosedSupports.lean) then identifies the
kernel, and rank-nullity computes the minimum rank on each subspace.
The obstruction uses the same unit pairing in the open restriction and
the [tensor contraction test](HodgeBridge/BettiContraction.lean).
These arguments leave open the vanishing of the minimum on Hodge classes.

## Flat pullback and restriction ranks

[FlatMaps](HodgeBridge/FlatMaps.lean) uses the pinned
[specialization order](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Scheme.lean#L158),
[lifting of generalizations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Morphisms/UniversallyOpen.lean#L129)
and [coheight recursion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Order/KrullDimension.lean#L434)
to keep the inverse image of an admissible support in the same
codimension range for a flat morphism.

The pinned definitions of [underlying points](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean#L202)
and [continuity](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean#L368)
give the map of complements. [Functoriality of singular homology](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean#L170)
carries representatives through this square. The argument here defines
the cohomology map by duality in the project's rational period model.
It proves preservation of the cycle span without computing component
multiplicities. It does not identify a specific cycle representative or
prove that arbitrary Hodge classes are algebraic. The [rank comparison](HodgeBridge/FlatPullback.lean) uses
rank-nullity on the image of the chosen rational subspace. The Hodge
obstruction then uses equality after restriction to a single open.

## Choosing a fiber for restriction

[FiberSection](HodgeBridge/FiberSection.lean) uses the
[closed point dimension formula in the reduced closure](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/ClosedPointDimension.lean#L142)
and the [ambient dimension bound](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Smooth/DimensionFormula.lean#L123).
[Mathlib's Jacobson space result](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/JacobsonSpace.lean)
supplies closed points in the prescribed open. The
[separated morphism lemma](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Morphisms/Separated.lean#L238)
makes the section a closed immersion.

The argument uses the closed-set induction in
[CommonLifts](HodgeBridge/CommonLifts.lean). At each point of a flag it
removes the images of components with generic point over a proper
specialization. Moving one step down the flag increases the required
ambient codimension by one. The dimension formula supplies a step
inside the shrinking open. Starting with the common support from
[UniformSupport](HodgeBridge/UniformSupport.lean) makes the choice
independent of the individual class. The retraction identity follows
from composition on complex points and singular homology. A source of
algebraic pullbacks for arbitrary Hodge classes remains open.

## The difference of the two projection periods

[ProductDifference](HodgeBridge/ProductDifference.lean) uses the
scheme pullback over the complex base. Local finite type and compactness
give [Noetherianity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Noetherian.lean#L236).
[Composition of smooth morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean#L201)
gives the sum of the relative dimensions. These are the two properties
of the total space used by [FiberSelection](HodgeBridge/FiberSelection.lean).
The argument requires no choice of a projective embedding of the product.

A [closed point over an algebraically closed field](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/AlgClosed/Basic.lean#L52)
gives a section of the first projection. After choosing the fiber for
the proposed support, a homology class on the complement of its inverse
image maps to a class on the product complement. The second projection
is constant along this section. It factors through a point, whose
[positive-degree singular homology vanishes](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Contractible.lean#L93).
The first projection recovers the original observer. Conversely, for
an algebraic class the union of the two inverse images of a supporting
closed set makes both projection periods vanish. The proof of
`algebraic_iff_difference` handles degree zero separately, and
`hodge_iff_difference` uses the pinned [rational Hodge subspace](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L917).
To apply the equivalence, it remains to construct the support from Hodge type.

## Exact rank of the two projected period families

[ProductDifference](HodgeBridge/ProductDifference.lean) uses the symmetry
of the scheme pullback (`pullbackSymmetry` in the pinned Mathlib) to
interchange the two projections. For positive codimension we first pull
the chosen exclusion back by this symmetry. We then push the second
representative through the symmetry and add it to the first representative
in the original complement. This realizes all pairs of observers from
[SupportDescent](HodgeBridge/SupportDescent.lean). Applying
`least_outside_image` from [UniformSupport](HodgeBridge/UniformSupport.lean)
on each factor supplies a single exclusion with exactly that image.

[JointPeriods](HodgeBridge/JointPeriods.lean) evaluates two independent
cohomology inputs on the projections of the same homology class and
adds the two rational values. At the chosen exclusion its kernel on
$S \times S$ is the product of two copies of the algebraic part of $S$.
For every other admissible exclusion the kernel is contained in this
product. The Lean proof uses Mathlib's `Submodule.prodEquiv` and
`LinearMap.finrank_range_add_finrank_ker`. A minimum rank of at most
one therefore forces all of $S$ to be algebraic. Applied to the pinned
Hodge subspace this gives an equivalence with a rational factorization
through one scalar. Degree zero follows by taking the whole product as
support in the difference criterion. This calculation concerns exact
linear maps. It supplies neither an approximation bound nor a construction
of the required factorization from Hodge type.

## Period powers and row labels

[PeriodPowers](HodgeBridge/PeriodPowers.lean) uses the two geometric
lifts in [ProductDifference](HodgeBridge/ProductDifference.lean).
For a nonalgebraic Hodge class $v$ of degree $2p$ with $p>0$,
`algebraic_iff_lift_tests` gives a rational observer, which we
normalize to pair to one with $v$. For a binary column word $j$ of
length $m$ and position $i$, choose a representative off the prescribed
support in the product whose projection to factor $j_i$ is the observer
and whose other projection vanishes. The same representative is used
across rows. For row $r$, multiply the $v$-periods of projections to
factors $r_i$. This gives one when the words agree and zero otherwise.

The lower bound uses the local proof
[`Matrix.two_error_rank_log`](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean)
of the determinant estimate inspired by Theorem 2.1 of
[Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex).
Write $N=2^m$ and approximate the period matrix by $UV+G$ with inner
dimension $R$. For integers $B\ge 2$, $b\ge 0$, $q\ge 1$, require
$B^b UV$ integral and $G$ entrywise divisible by $B^q$. If squared
Frobenius error is at most $e^2 N$ with $0\le e<1$, the identity forces

$$
N\big((q\log B-\log 2)(1-e^2)+\log 2-\log(1+e)\big)
\le (b+q) R \log B .
$$

[RowLabels](LegendreTensor/Mathlib/LinearAlgebra/Matrix/RowLabels.lean)
proves a separate estimate without a denominator constraint. Consider a
group of $s$ rows with the same principal term. In a column indexed by
a member of the group, the difference between the diagonal error and
any other error in that group is one plus an integer multiple of
$M\ge 2$. Its square is at least one. `star_bound` sums the differences
with their common diagonal term and `fiber_energy` charges at least
$s-1$ across the group. Summation gives squared error at least $N-k$
for $k$ row labels. [PeriodLabels](HodgeBridge/PeriodLabels.lean)
applies both tests to the same representatives. The supports are
chosen before these representatives. The strategy, labels and costs
may be chosen afterwards. An upper construction for all rational Hodge
classes remains open.

## Finite samples and arithmetic normalization

[PeriodFrame](HodgeBridge/PeriodFrame.lean) uses the normalized
observer in [PeriodPowers](HodgeBridge/PeriodPowers.lean) and the
simultaneous lifts in [ProductDifference](HodgeBridge/ProductDifference.lean).
On a fixed product complement, choose preimages of a basis for
the joint projection image in the product of two copies of rational
homology. Its dimension is at most twice the degree $2p$ Betti number.
For a nonalgebraic class, both coordinate axes can be tested in that
image. A dependence between the two period rows on the chosen list
would extend to the image and vanish on both axes. Hence some two
columns form an invertible matrix. The argument uses Mathlib's
`Module.finBasis`, `LinearMap.rangeRestrict` and `Submodule.span_le`.

[FrameArithmetic](HodgeBridge/FrameArithmetic.lean) builds the two
by two inverse from its four rational coefficients, then uses
`Fintype.prod_sum` to count the mixed words in every power. Let $T$
be the period matrix of the two original samples at length $m$, $W$
the tensor power of their inverse and $N=2^m$. If $D$ clears the
four inverse entries, $D^m$ clears $W$.

[ClearedReadout](LegendreTensor/Mathlib/LinearAlgebra/Matrix/ClearedReadout.lean)
combines [`Matrix.exists_padded_minor`](LegendreTensor/Mathlib/LinearAlgebra/Matrix/FrobeniusRank.lean)
with [`Matrix.modulus_pow_le_det`](LegendreTensor/Mathlib/LinearAlgebra/Matrix/RankDivisor.lean).
For $TW=I$, take real matrices $A,G$ with $aA$ integral,
$G$ divisible entrywise by $d$ and $\mathrm{rank}(A)\le R$.
The parameters $a,d,D$ are independent positive integers. Write
$\|(T-A-G)W\|_F^2\le e^2N$ with $0\le e<1$. The determinant estimate
gives some integer $t$ with $(1-e^2)N\le t\le N$ and

$$
d^t 2^{N-t}\le (ad)^R D^{mt}(1+e)^N.
$$

Thus a strict reversal for every such $t$ excludes an invertible
sample pair. [FrameCosts](HodgeBridge/FrameCosts.lean) also checks
the singular case. The cofactor formula divided by a zero determinant
returns the zero matrix under Lean's convention for division. The
length-one comparison then has zero decoded error. This is a convention
for the singular test, with no inverse identity claimed in that case.
`frame_saving_iff` identifies the test exactly with vanishing of the
minor. The passage from a Hodge spanning list to all classes uses
`algebraic_from_frame`. Degree zero is inherited from the earlier
product criterion. Constructing the support for general Hodge inputs
remains open.

## Integral samples and prime congruences

The [lattice retraction](LegendreTensor/Mathlib/LinearAlgebra/LatticeRetraction.lean)
uses the projective lifting and free module results in the pinned
Mathlib modules `Algebra.Module.Projective` and `LinearAlgebra.FreeModule.PID`.
The quotient image of the lattice is finitely generated and torsion free.
Splitting over the integers avoids a prime-dependent denominator.

[PeriodLattice](HodgeBridge/PeriodLattice.lean) and
[IntegralSamples](HodgeBridge/IntegralSamples.lean) work with the integer
span of a specified rational basis. No comparison with integral singular
homology is assumed. [PrimeProjection](HodgeBridge/PrimeProjection.lean)
uses `joint_observer` and `least_joint_image` from
[ProductDifference](HodgeBridge/ProductDifference.lean). A persistent
observer occurs on both coordinate axes. Divisibility of the determinant
there gives divisibility of the square of its period. Primality then
gives divisibility of the period itself.

[PrimeProducts](HodgeBridge/PrimeProducts.lean) uses the prime and
coprimality lemmas from Mathlib and the unit observer from
[PeriodPowers](HodgeBridge/PeriodPowers.lean). For an integral-period
input, write $M$ for the product of distinct primes detected on potentially
different exclusions. On one fixed frame every minor is divisible by
$M^2$. For a nonalgebraic input, clearing an observer of period one
gives a positive integer $D$ with $M$ dividing $D$. The witness $D$
depends on that observer. It gives no a priori search bound in terms
of the variety. The single-prime formulation instead quantifies over
lattices. The missing implication starts from the
[pinned filtration](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L906-L920)
and must construct the rank drop on actual product complements.

## Testing direct reduction of period entries

[FilteredReadings](HodgeBridge/FilteredReadings.lean) extracts preimages
for the de Rham class and its conjugate from the
[upstream definitions of filtered hypercohomology and Hodge classes](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L766-L920).
It applies the obstruction in [PeriodPowers](HodgeBridge/PeriodPowers.lean)
to the original class and tracks a common denominator through every
factor of the same word matrix.

The transfer rule `preservesWords` retains the integer equations on
the cleared entries. The rank argument uses Mathlib's
`Matrix.rank_mul_le_left` and `Matrix.rank_one`. The result distinguishes
a missing transfer at a bad prime from a decrease of rank. It does
not construct a reduction of a variety or its cohomology, and it
does not rule out a different computation using the filtered representatives.

## Comparing cyclic labels

The [Tate divisors manuscript, pp. 2-10](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=2)
motivated the distinction between producing a growing set of labels,
testing equality by rank, and paying for that test. The authors use
twisted bundles and a separate interpolation argument. These geometric
steps are external to the Lean results here.

[PeriodCharacters](HodgeBridge/PeriodCharacters.lean) uses the standard
injective character of a finite cyclic group from the pinned Mathlib
module `Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar`.
The normalized geometric sum gives the comparison. Its exact separated
width follows from a factorization by powers of the character and the
rank of the identity. This only addresses exact scalar factorizations.
It gives no lower bound for the cost of an approximate procedure on
auxiliary vector spaces.

## A constant gap with small scalar width

[Agreement](LegendreTensor/Mathlib/LinearAlgebra/Matrix/Agreement.lean)
uses a finite packing argument. For a word of length $t$ on sixteen
symbols, at most $8^t$ words agree with it on at least half the positions.
There are at most $2^t$ choices for the positions of disagreement, with at
most $4^t$ fillings for any eligible set of positions. Until $2^t$ words
have been selected, another word remains. This is an existence argument
with no bound on the cost of finding or evaluating the encoding.

Each position and symbol gives one separated product of indicators.
Their sum divided by $t$ is the agreement fraction.
[PeriodAgreement](HodgeBridge/PeriodAgreement.lean) uses that score
for the cycle congruences on the same labels as the exact test.
The entrywise power bound makes the resulting table strictly diagonally
dominant. Mathlib's `det_ne_zero_of_sum_row_lt_diag` in
`Mathlib.LinearAlgebra.Matrix.Gershgorin` gives full rank again.
The scalar approximation and the diagonal rank test do not supply the
simultaneous local operator approximations in Definition 2.3 of the
[Tate manuscript](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=8).

## Independent messages for a distributed sum

[FiniteEntropy](LegendreTensor/Mathlib/Combinatorics/InformationTheory/FiniteEntropy.lean)
and [SumChannels](LegendreTensor/Mathlib/Combinatorics/InformationTheory/SumChannels.lean)
derive a finite information bound from the logarithm inequality in
Mathlib. After a message, resample its addend twice from the conditional
law. Their difference tests the score gap. The conditional entropy of
the running sum can increase by at most the logarithm of the group size
over all steps. The proof allows zero message probabilities and a
different encoder at every position.

[SplitPeriods](HodgeBridge/SplitPeriods.lean) applies this argument to the
same matrix used for full label access. The comparison with quadratic
length is motivated by Definitions 2.3 and 2.5 through 2.7 of the
[Tate divisors manuscript, pp. 8–9](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=8).
The independent channel model and the entropy proof are developed here.
The bound does not cover coordinated sampling, arbitrary operator tuples
or limits in the Zariski closure. No obstruction to the full construction
in the manuscript or to the Hodge conjecture follows.

## A common test for a sum of dyadic labels

[SharedSum](LegendreTensor/Mathlib/Combinatorics/InformationTheory/SharedSum.lean)
selects multipliers simultaneously for all nonzero differences. A shift
by an element of order two pairs the multipliers for each fixed difference.
The potential sums two to the power of the number of near hits over
nonzero differences. One more choice can increase the potential by a
factor of at most three halves. This gives a list of $8t$ multipliers
that works at every length. The proof is existential.

With one multiplier fixed, each input gives a residue modulo $8s+1$
by rounding down. The decoder sees their sum modulo the same integer
and the proposed answer. Two labels compatible with this residue differ
after multiplication by at most one eighth of a turn. The decoder is
specified by an integer feasibility condition. Its Fourier expansion
uses the standard additive character of the pinned Mathlib module
`Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar`.
[SharedPeriods](HodgeBridge/SharedPeriods.lean) counts the resulting
products and uses the congruence equivalence from
[PeriodCharacters](HodgeBridge/PeriodCharacters.lean) on the same labels.

For every positive length, the table of symbols of a single input over
all common choices is injective. To check this, keep that input and
fill the other positions with zeros. Equal tables would give the same
votes on a match and a mismatch.

The comparison is over complex scalars. The factors depend on the
common choice, and a sender may read its own whole residue. The count
gives no height bound, no simultaneous approximation of a local operator
tuple and no realization of the factors by algebraic correspondences.

## Simultaneous approximation of the Fourier factors

The model follows [Definition 2.3 of the Tate divisors manuscript, p. 8](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=8).
That definition prompted the use of a single identification for the
whole tuple, an error vanishing on a common subspace and a Zariski
closure taken after fixing the bounds. The argument here treats a
finite level over a field. It allows a separate restriction on the
permitted direct sums for each input.

[JointTemplates](LegendreTensor/Mathlib/LinearAlgebra/Matrix/JointTemplates.lean)
uses one product of determinants for all wrong alphabet values.
At the target it is nonzero. An approximant on which it stays nonzero
gives a single selection of blocks for all tests. Each forbidden
eigenspace of the selected sum injects into the quotient by the
common subspace on which the errors vanish.

[TemplatePacking](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TemplatePacking.lean)
uses independence of eigenspaces for distinct eigenvalues. For two
words agreeing at fewer than $6t$ of the $8t$ positions, a block of
dimension $d$ cannot assign more than $7td$ dimensions of eigenspaces
to each word. A short list therefore misses a word. For that word,
on a memory of dimension $m$ with error codimension bounded by $r$,
the total ordinary eigenspace dimension of a permitted sum is at most
$7tm+8t(8s+1)r$ over the full alphabet at frequency one.

[PeriodTemplates](HodgeBridge/PeriodTemplates.lean) takes the precise
local factors from `FiniteChannel.Dyadic.votes_response`. Padding with
zeros converts the vote gap into the required word separation. The
alphabet here is the image of the standard complex character on the
residues modulo $8s+1$. For $t$ at least two and $s$ between one and
$t^2+1$, the allowed error fraction $t^{-10}$ leaves at least one
sixteenth of the total $8tm$ dimensions uncovered when the list is
shorter than $2^t$. The bound permits blocks with other eigenvalues or
nontrivial Jordan structure. It does not establish an obstruction for
arbitrary operator tests or realize the comparison by algebraic cycles.

## Total dimension of a list of templates

[TemplateDimension](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TemplateDimension.lean)
uses the same determinant argument with a larger finite alphabet.
Over an algebraically closed field, choose one eigenvalue for each
letter of each positive-dimensional type. This uses
`Module.End.exists_eigenvalue` in
`Mathlib.LinearAlgebra.Eigenspace.Triangularizable`. The letters
need not have a common eigenvector. Each type now specifies one word.

If these words miss a target, each nonempty type has a letter with a
wrong eigenvalue. All its copies contribute to the same forbidden
eigenspace for that letter. A single permitted selection satisfies all
of the resulting copy bounds, so summing their dimension costs counts
the whole memory. [PeriodDimension](HodgeBridge/PeriodDimension.lean)
uses frequency one to separate the actual Fourier response tuples at
every positive length. The proof applies to the scalar realization of
this comparison and gives no general upper bound on the geometric cost.

## Exact comparison on disjoint lines

[PlaneReadout](LegendreTensor/Mathlib/Combinatorics/InformationTheory/PlaneReadout.lean)
and [PlanePeriods](HodgeBridge/PlanePeriods.lean) adapt the line storage
and controlled addition in the [Tate divisors manuscript, Section 2.3, pp. 11-12](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=11).
Here the rounded dyadic tests have a stronger property. The same
difference of totals bounds acceptance for every decomposition on
each line. Assign a separate multiplier to each slope. This gives
zero error on every wrong guess in the scalar model. The argument
uses Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) for
the plane size. It does not estimate the cost of replacing the scalar
responses by operators on common memory.

For the separate geometric price question we consulted the
[Euclidean spectrum statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md)
and its [EveryField](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean)
and [NonTreePlane](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/NonTreePlane.lean)
sources. This checkout uses them only as references. The proof here
does not rely on a spectral plane or import that development.

## Joint error in the plane computation

[DisjointLayers](LegendreTensor/Mathlib/LinearAlgebra/Matrix/DisjointLayers.lean),
[DisjointClosure](LegendreTensor/Mathlib/LinearAlgebra/Matrix/DisjointClosure.lean)
and [PlaneAction](LegendreTensor/Mathlib/LinearAlgebra/Matrix/PlaneAction.lean)
formalize the propagation of a common rank error in the
[Tate divisors manuscript, Section 2.3](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=11).
For each layer the product of the good column spaces works at once
for all terms, including every guess. A rank estimate for a difference
of ordered products handles reuse between layers. Substituting one
tuple at a time in a polynomial identity preserves simultaneous closure.
[PlaneOperators](HodgeBridge/PlaneOperators.lean) obtains the resulting
statement for the actual dyadic comparison. This calculation gives
a rank allowance for the full register. It gives no saving in the
number of scalar terms in an exact separated expansion.

## From addition to exchange

The proof of Theorem 2.7 in the
[Tate divisors manuscript, Section 2.3, pp. 11-13](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=12)
conjugates a controlled addition by local Fourier transforms.
[BlockClosure](LegendreTensor/Mathlib/LinearAlgebra/Matrix/BlockClosure.lean)
first assembles the separate approximations without increasing
relative rank loss. [ExchangeAction](LegendreTensor/Mathlib/LinearAlgebra/Matrix/ExchangeAction.lean)
allows each side to control a step using its own auxiliary memory.

[FourierExchange](LegendreTensor/Mathlib/LinearAlgebra/Matrix/FourierExchange.lean)
uses the character of the coordinate pairing on a product of finite
cyclic groups. In our convention rows index the starting state.
Both character matrices act locally, and only the original controller
needs auxiliary memory. The same block diagonal operator is used in
all three steps. [PeriodExchange](HodgeBridge/PeriodExchange.lean)
applies both comparisons to the actual message group and one common
family of period coefficients. The rank allowance concerns the
closure of corrected computations.

## Packing repeated actions

The proof of Theorem 2.7 and the discussion of Lemma 2.12 in the
[Tate divisors manuscript, pp. 12 and 16-17](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=16)
motivate separating repeated copies from the part of the memory
that participates in the joint operation.

[CellSplitting](LegendreTensor/Mathlib/LinearAlgebra/Matrix/CellSplitting.lean)
and [LayerBlocks](LegendreTensor/Mathlib/LinearAlgebra/Matrix/LayerBlocks.lean)
track the same local splittings through the entire product and the
direct sum over control messages.
[PackedBlocks](LegendreTensor/Mathlib/LinearAlgebra/Matrix/PackedBlocks.lean)
gives a finite construction with integer rounding. Each copy gets a
slot and a row. Local encoding and decoding preserve every copy, while
the joint operation acts identically on every row.
[ExchangeBlocks](LegendreTensor/Mathlib/LinearAlgebra/Matrix/ExchangeBlocks.lean)
chooses the row count before polynomial closure.
[PeriodBlocks](HodgeBridge/PeriodBlocks.lean) applies this to the
period responses. A small list realizing those responses and a
spectral lower bound for the corrected exchange remain open.

## Exchange wires and powers

The closure argument in [Lemma 2.21 of the Tate divisors manuscript, pp. 15-16](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=15)
uses interpolation of powers at fixed external dimensions.
[WirePass](LegendreTensor/Mathlib/LinearAlgebra/Matrix/WirePass.lean)
expands our packed operation over one straight row index and two
short indices. It checks both Fourier transforms, the final sign,
the crossed target and a separate factorization of the correction
through its rank, as in the networks of Figure 2.3.

[WireExchange](LegendreTensor/Mathlib/LinearAlgebra/Matrix/WireExchange.lean)
uses all coordinate monomials with each exponent from zero through
the power. A separating linear form would be a polynomial vanishing
on the permitted points and nonzero at the target. A basis chosen
from the permitted evaluations supplies the common coefficients.
This box of exponents gives a larger polynomial than the homogeneous
count in the manuscript. It works for all fields and all powers.
[PeriodWires](HodgeBridge/PeriodWires.lean) applies the result over
the complex numbers, retaining the conditional local test. The
argument does not assume a spectral functional on the rectangle.

## Spectral cost of the exchange

[PowerPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/PowerPrice.lean)
applies the fixed-format interpolation idea of
[Lemma 2.21 in the Tate divisors manuscript, pp. 15-16](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=15).
The weights on summands act locally at one site. A common spectral
upper bound on actual points passes to the target by taking powers,
without assuming continuity.

[ExchangePrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/ExchangePrice.lean)
reads the matrix on four sites. The masks fix only unused coordinates.
The exchange itself supplies the three equalities. The two message
distances change between straight and crossed transport, while the
memory distance stays fixed. The relative test uses a single point
for both summands, the baseline and the target. The finite factor of
five fourths follows from the strict inequality $(5/4)^3<2$.
[PeriodSpectrum](HodgeBridge/PeriodSpectrum.lean) specializes the test
to the period comparison. The four-bit excess in the proof of
[Lemma 2.12, pp. 16-17](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=16)
motivates the threshold. We have not established the required joint
distances or the two upper bounds on that rectangle.

## Pricing the correction

The routing follows the two interior points in
[Lemma 2.12 and Figure 2.3 of the Tate divisors manuscript, pp. 16-17](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=16).
[WireRouting](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/WireRouting.lean)
uses the pair labels of MarkedContraction to express a factored
matrix as a restriction of five wires. The middle wire carries
only the rank index. The identity allows coincident sites.
[CorrectionCost](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/CorrectionCost.lean)
charges the two slants at the full controller dimension. It handles
zero rank separately and states every required distance explicitly.

[ForcedProduct](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/ForcedProduct.lean)
uses our finite budget $t^{10}e\le 294912t^4 AB$ for rank $e$,
controller dimension $A$ and message dimension $B$. With $M=tq^2$,
the controller uses at most $(2k+1)M$ bits if $m\le 2^{kt}$ and
$q>8t$. Our sufficient cutoff $t\ge 2^{13k+10}$ makes the rank
saving pay for the detour.
[PeriodCorrection](HodgeBridge/PeriodCorrection.lean) applies the
bound to the period comparison on the same plane. The calculation
assumes the six-site placement and tests local approximations. We
have yet to construct the placement, bound the three-pass product
or derive the necessary approximations from geometry.

## A dimension bound from three packed passes

[MatrixRoute](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/MatrixRoute.lean)
sums the intermediate labels at their own sites. This makes matrix
multiplication a tensor restriction even when sites coincide.
[PassRouting](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/PassRouting.lean)
implements each pass with five wires and realizes each local basis
change and the final sign using the unit class. The architecture follows
[Figure 2.3 of the Tate divisors manuscript, pp. 16-17](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=16).

[PassPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/PassPrice.lean)
and [WidthPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/WidthPrice.lean)
give our finite comparison. Assume the row and external paths both
have length one and the six short wires have total length at most
$1+78/M$. With packing parameter eight, the padding factor is below
$9/8$. The strict factor of $5/4$ forces
$M\log(10/9)<78\log(9D^C)$, where $M=tq^2$, $C=8tq+q^2$ and
$D$ is the total listed dimension. We use $(10/9)^7>2$ and $C\le 2q^2$
to obtain $D^{1093}>2^t$ at the stated cutoff.
[PeriodWidth](HodgeBridge/PeriodWidth.lean) uses the original period
coefficients. The finite placement is an explicit hypothesis. The
proof does not use an external spectral existence theorem or produce
local representations from algebraic cycles.

## One rectangle for the entire exchange

[WalkScale](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/WalkScale.lean)
bounds the normalization by the length of a walk through all readers.
[ExchangeRectangle](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/ExchangeRectangle.lean)
uses the rectangle of
[Figure 2.3 of the Tate divisors manuscript, pp. 16-17](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf#page=16).
At $M\ge 12$ each of the six short edges has length at most
$1/6+13/M$. [RectanglePoint](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/RectanglePoint.lean)
works on the finite image of all eleven positions. It proves both
distance conditions and the normalization bound at the same point.
[PeriodRectangle](HodgeBridge/PeriodRectangle.lean) applies this at
$M=tq^2$ for the actual prime and every positive depth.

OpenAI's [scope statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md) describes a Euclidean system.
[NonTreePlane](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/NonTreePlane.lean) derives a plane from a four-point defect
in a CAT(0) realization with spectral prices.
[EveryField](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) supplies the non-tree witness and states
`matrix_spectral_plane` over any field. These upstream results use
their own tensor classes and
[Lean 4.34.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/lean-toolchain).
This project uses Lean 4.35.0. The local application assumes
`IsSpectralSystem` on the plane. It uses only the existence of
one monotone point and a positive scale realizing the distances on
the occupied set. We have not imported the upstream proofs or verified
the comparison between the two tensor semirings.

## Keeping both costs in the exchange

The following refinement is local to this project. It starts from
[the interpolated exchange](LegendreTensor/Mathlib/LinearAlgebra/Matrix/WireExchange.lean),
before the two summands are bounded by the same cap. For $M=tq^2$,
$C=8tq+q^2$, total listed dimension $D$ and full controller dimension
$A=m^C2^M$, define the two log costs at each integer $h>0$ by

$$
P_h=\log\frac{h+1}{h}+\frac{78}{M}\log((h+1)D^C),
\qquad
R=\frac{13}{M}\log A-\frac13\log\frac{t^6}{294912}.
$$

[PackedPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/PackedPrice.lean)
charges row padding once and short-wire detours at the padded width.
[JointPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/JointPrice.lean)
uses the rank allowance on the middle third. Both network values
are bounded relative to the same straight transport. Interpolation
then gives the necessary inequality

$$
\exp(4\log(2)/w)\le \exp(P_h/w)+\exp(R/w).
$$

[SharpRectangle](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/SharpRectangle.lean)
regroups to the occupied sites. The external and short paths share
the tables, so their union gives a scale at most $2+78/M$.
[CostFrontier](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/CostFrontier.lean)
shows that $w\le21/10$ and $R\le0$ force $P_h>3\log 2$.
[ExchangeTradeoff](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/ExchangeTradeoff.lean)
selects the scale before the local list and packing parameter.
At $h=8$ the full bound gives $2^t<D^{56}$ for $M\ge21840$.
[PeriodTradeoff](HodgeBridge/PeriodTradeoff.lean) uses the original
period coefficients. The comparison retains the local approximation
and spectral inputs.

## Simultaneous selections in the exchange

This refinement uses the project's direct sums and exchange comparison.
[CompatibleBlocks](LegendreTensor/Mathlib/LinearAlgebra/Matrix/CompatibleBlocks.lean)
keeps the selection and memory dimension from each split. For a cell $c$
and message $y$, let $L_c(y)$ consist of types occurring in at least one
permitted list of total dimension $m$ at that cell. For the cell set $U$,
the paid weight is

$$
s=\sum_{b\in\bigcup_y\prod_{c\in U}L_c(y)}\prod_{c\in U}d_{b(c)}.
$$

The sum runs over a union, so a shared tuple is billed once. The
action still uses every copy in each split. A list allowed by the
selection need not occur in a successful approximation, so the union
can still overestimate what the matrices require.

[SupportPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/SupportPrice.lean)
replaces $D^C$ by $s$ in $P_h$ and keeps $R$ unchanged. The weight of
the complementary set of tuples adds to $s$ to give exactly $D^C$.
For $M\ge21840$ with the same placement, $R\le0$ forces $s^{28}>2^M$.
[PeriodSupport](HodgeBridge/PeriodSupport.lean) applies the result
before the selection is discarded, using the same coefficients as the
period test. Constructing an approximation below this threshold from
geometric data and supplying the spectral input remain open.

## Optimization over supports and the exact benchmark

[FixedSupport](LegendreTensor/Mathlib/LinearAlgebra/Matrix/FixedSupport.lean)
partitions the allowed sums by their finite sets of distinct types.
The product of hypothetical separating polynomials rules out failure
of closure on every part. Repetitions remain in the action. At zero
error the simultaneous eigenvalue test in
[JointTemplates](LegendreTensor/Mathlib/LinearAlgebra/Matrix/JointTemplates.lean)
assigns distinct positive-dimensional allowed types to distinct words.

[SelectedPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/SelectedPrice.lean)
uses the stored point values to inject all messages into the compatible
tuples at zero error. One unit type per residue gives equality. It also
minimizes the joint weight among support choices preserving the entire
local response at each residue, keeping the original templates and
rank allowance. Existence of this minimum does not give a decision
procedure for closure.

[PeriodSelection](HodgeBridge/PeriodSelection.lean) uses the previously
proved dimension test on the image of the response map to verify
injectivity for the specific coefficients in the exchange. The
[gap comparison](HodgeBridge/README.md#distance-to-the-hodge-implication)
records the missing geometric upper bound separately from this optimum.

## Filtered representatives and agreement at positive error

[ResponseSlots](LegendreTensor/Mathlib/LinearAlgebra/Matrix/ResponseSlots.lean)
uses products of affine operators to separate distinct joint eigenvectors.
It counts independent directions inside a permitted type. A direct
approximation with common error codimension strictly below memory has
at least one such direction per input. The argument applies separately
to the dual operators for a quotient readout.

[RetainedPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/RetainedPrice.lean)
counts messages using these directions at the negated point cells.
The line cells need only a single permitted coordinate each. This gives
a lower bound on the same weighted union used by the joint cost test.
Repeating one unit type per residue attains the direct lower bound.

[FilteredSlots](HodgeBridge/FilteredSlots.lean) uses the pinned
[definition of the Hodge filtration](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean).
The proof splits the rational coefficient map on constant sheaves
using a rational-linear retraction and then applies the complex
comparison equivalence. The retraction is only additive on coefficients.
For a nonzero output pair, a separating functional detects one copy
in the direct sum. Conversely, a nonzero left eigenvector gives a
readout by multiplying the pair by its value. Stability of the Hodge
filtration under complex scalars supplies representatives in both
coordinates. The [gap comparison](HodgeBridge/README.md#distance-to-the-hodge-implication)
keeps arbitrary limits separate from direct approximations.

## Moving a grid on the filtered line

[MovingGrid](LegendreTensor/Mathlib/LinearAlgebra/Matrix/MovingGrid.lean)
uses polynomial evaluation and interpolation from the pinned
[Mathlib Lagrange module](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Lagrange.lean).
At a nonzero parameter the evaluation nodes remain distinct.
Multiplication by any response polynomial of degree at most $r$
preserves the interpolation identity on inputs of degree below
$m-r$. This gives one subspace for every letter. A polynomial test
vanishing off zero also vanishes at the collision. Adding the nodal
polynomial preserves all target values and changes the constant
frequency at every reference node, excluding a common quotient.

[CurvePrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/CurvePrice.lean)
uses the actual alphabet of at most $8q+1$ values per letter.
A nonconstant coordinate of degree at most $h$ takes these values
at at most $(8q+1)h$ parameters. A constant tuple supplies at most
one word. The degree bound summed over all copies forces a permitted
type with enough dimensions to distinguish the inputs assigned to it.
The point cells then give the same weight floor as direct agreement.

[CurvePeriods](HodgeBridge/CurvePeriods.lean) uses a complex linear
functional on the pair of filtered images for each positive divisor.
The same template recovers all residues for that pair in closure.
The [comparison](HodgeBridge/README.md#distance-to-the-hodge-implication)
accounts for the full register dimension and surviving weight.

## Actual loss under simultaneous multiplication

[ProductGrowth](LegendreTensor/Mathlib/LinearAlgebra/ProductGrowth.lean)
uses a subspace version of the intersection step in Mathlib's
[finite-set Plünnecke–Petridis proof](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean#L119).
The independent Lean argument uses dimensions of sums and intersections
and injectivity of multiplication by a nonzero element. Products of
subspaces use the pinned [algebra operations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Algebra/Operations.lean)
and [finite generation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Finiteness/Subalgebra.lean)
APIs.

[EvaluationCapacity](LegendreTensor/Mathlib/LinearAlgebra/EvaluationCapacity.lean)
counts $N$ letter and alphabet pairs. If $(8N+1)$ times the common
multiplication loss is less than the register dimension $d$, the space
spanned by products of $4N$ generators has dimension at most $2d$.
For each marked word, a product of $N$ factors vanishes at every
other word. When there are at least two words, multiplying all these
separators by the product of two different ones gives a second family.
The two families together are independent. This uses the absence of
zero divisors. Zero and one word are handled separately.

[BoundarySlots](LegendreTensor/Mathlib/LinearAlgebra/Matrix/BoundarySlots.lean)
uses the summed allowance to select a copy for each input.
[BoundaryPrice](LegendreTensor/Mathlib/LinearAlgebra/TensorProduct/Geometry/BoundaryPrice.lean)
checks $N=8t(8q+1)^2$ and $8N+1<t^{10}$ for $q\le16t$ and $t\ge8$.
[BoundaryPeriods](HodgeBridge/BoundaryPeriods.lean) applies the result
to the same response words as the exact period comparison. The
[gap calculation](HodgeBridge/README.md#distance-to-the-hodge-implication)
records the full surviving weight. The hypothesis of evaluation at one
point for all letters in a retained copy is essential to this argument.

## Preserving local classes under further exclusions

[OpenRefinement](HodgeBridge/OpenRefinement.lean) combines the
Mayer–Vietoris lift in [CommonLifts](HodgeBridge/CommonLifts.lean)
with the relative vanishing range in
[ClosedSupports](HodgeBridge/ClosedSupports.lean). For algebraic
closed sets $A$ and $B$ write $U_A=X\setminus A$ and likewise
for $B$. The new support $B$ has codimension at least $p$.
The precise range statement on rational homology is

$$
\mathrm{im}\big(H_{2p}(U_A\cap U_B)\to H_{2p}(U_A)\big)
=
j_A^{-1}\big(\mathrm{im}(j_B)\big),
$$

where $j_A$ and $j_B$ map to $H_{2p}(X)$. The argument retains
a prescribed class on $U_A$. For an irreducible component of $B$
outside $A$, its intersection with $A$ has codimension at least
$p+1$. This gives injectivity on the union of the two opens in
the Mayer–Vietoris step. Closed-set induction adds the components.
Use the minimizing support of
[UniformSupport](HodgeBridge/UniformSupport.lean) to obtain a
linear section on every subsequent admissible refinement.

[LocalReadings](HodgeBridge/LocalReadings.lean) takes $A\subseteq B$.
If a local class vanishes on $U_B$, its functional on $H_{2p}(U_A)$
kills the kernel of $j_A$. Extend the resulting functional on the
image of $j_A$ by rational linear duality. Its ambient class is
supported on $B$ by the period test in
[ClosedSupports](HodgeBridge/ClosedSupports.lean). This gives a
rational cycle class realizing all the original local periods at once.

[CoherentPeriods](HodgeBridge/CoherentPeriods.lean) applies
[the arithmetic two-error rank bound](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean)
to the residual after all local corrections. The exact identity
calibration uses zero real error and unit precision at base two.
The Hodge equivalence uses
[PrimeProjection](HodgeBridge/PrimeProjection.lean) and
[PrimeProducts](HodgeBridge/PrimeProducts.lean). The compatible
lifts are constructed for each nested sequence separately.
No coherent choice over an arbitrary diagram is asserted.

## Increasing the codimension of support

[ConiveauStep](HodgeBridge/ConiveauStep.lean) uses the finite
irreducible decomposition of a Noetherian closed set and
[the support criterion](HodgeBridge/ClosedSupports.lean).
[CleanBoundary](HodgeBridge/CleanBoundary.lean) uses the pinned
[image of the component inclusion](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Support.lean#L45),
[density of the smooth locus](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/NormalGeometry.lean#L48)
and [singular filtration at index zero](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Cycle/Component/SingularClosedFiltration.lean#L48).
Removing this boundary costs at least one more unit of codimension.
The construction takes relative singular cohomology of the pair of
opens before and after deleting the smooth piece. Its comparison with
absolute periods uses the kernel description in
[SupportPairing](HodgeBridge/SupportPairing.lean).

[ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean) adapts the
basis splitting in [PrimeProducts](HodgeBridge/PrimeProducts.lean)
to keep the period-one observer chosen on that open. The same vector
goes into the local matrix test and
[the plane cost comparison](HodgeBridge/BoundaryPeriods.lean).
The remaining implication asks the two
[filtered representatives](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L906-L920)
to force a drop after a deeper exclusion. No geometric construction
of that exclusion is assumed.

## Cutting a relative class down to a neighborhood

[RelativeCut](HodgeBridge/RelativeCut.lean) uses the pushout and
subdivision comparison in [OpenChains](HodgeBridge/OpenChains.lean).
For two opens, projection of the first chain and deletion of the
second agree on their overlap in the relative complex. The homology
boundary comes from the short exact sequence of singular chains.
The pinned [triad excision](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicTopology/Singular/Excision/Triad.lean)
and [relative Mayer–Vietoris construction](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicTopology/Singular/RelativeMayerVietoris.lean)
were consulted to check the direction of the maps.

[LocalPurity](HodgeBridge/LocalPurity.lean) uses the
[open pair](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Sheaf/CochainOpenCone.lean#L89)
and its [identification with a neighborhood pair](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Support/SingularSectionCohomology.lean#L40)
in the [normalization of support](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/LocalHomology/FundamentalClass.lean#L52).
The [smooth support vanishing theorem](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SmoothSupportPurity.lean#L39)
applies in degree $2p$ since $k<p$. The neighborhoods can depend on
the point and on the deletion.

[NeighborhoodPeriods](HodgeBridge/NeighborhoodPeriods.lean) compares
a single correction in degree $2p-1$ against all relative cycles on
one neighborhood. The same period-one observer enters the cost tests
of [ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean). The missing
input is the construction of a common correction from the filtered
representatives.

## The finite overlap calculation

[FiniteCarrier](HodgeBridge/FiniteCarrier.lean) uses compactness of the
image of a standard simplex, the coproduct description of the chain
groups and injectivity of the chain map for a subspace. The pinned
[singular simplex lift](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/SubsetChains.lean#L117)
and [naturality of simplex generators](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicTopology/Singular/Cap/Simplicial.lean#L375)
were consulted for the maps. The proof constructs the lift directly
for nested opens. It needs no finite subcover of a noncompact open.

[OverlapBoundary](HodgeBridge/OverlapBoundary.lean) uses the
[short exact sequence of singular chains](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean#L251-L280),
[naturality of relative projection](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativeHomotopyInvariance.lean#L197)
and [positive-degree vanishing on a contractible space](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Contractible.lean#L93).
The homology boundary identifies the relative group of the last patch
with the homology of the overlap one degree lower. Exactness and the
chain projection in [RelativeCut](HodgeBridge/RelativeCut.lean)
determine which overlap cycles can carry an absolute period.

[FiniteOverlapPeriods](HodgeBridge/FiniteOverlapPeriods.lean)
uses [contractible neighborhoods](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Manifold.lean#L227)
inside the neighborhoods supplied by [LocalPurity](HodgeBridge/LocalPurity.lean).
The proof minimizes the number of added patches carrying a unit reading,
then varies the last patch while preserving the same homology class.
The [neighborhood criterion](HodgeBridge/NeighborhoodPeriods.lean)
and [arithmetic comparison](HodgeBridge/ConiveauPeriods.lean)
apply to this observer. The required strict saving remains open.

## Testing the filtration with one complex form

[RationalFiltration](HodgeBridge/RationalFiltration.lean) uses the pinned
[constant sheaf coefficient map](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L80-L106),
the [conjugation map of complexes](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean#L541-L557)
and [transport of conjugation and definition of Hodge classes](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L864-L921).
The proof follows the [upstream scalar compatibility calculation](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L193-L251)
for the functorial passage from sheaves to complexes, with the identity
that complex conjugation fixes rational scalars.

[PeriodDetector](HodgeBridge/PeriodDetector.lean) uses
[the complex filtration submodule](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L803-L809),
finite rational dimension from [ComparisonRelations](HodgeBridge/ComparisonRelations.lean),
and [the finite choice of coefficients](LegendreTensor/Mathlib/LinearAlgebra/CyclotomicSeparation.lean).
The latter uses Mathlib's primitive complex roots, the cyclotomic
minimal polynomial, the degree of a simple extension, and linear
separation over an intermediate field. The proof that each new
failure imposes an independent equation on pairs of readings and
the application to the minimum rational kernel are local.
[DetectorPeriods](HodgeBridge/DetectorPeriods.lean) uses rank-nullity
on the rational comparison and its product with the cycle quotient.
The signed rank test is equivalent to the full conjecture. No general
proof that the rank difference vanishes is asserted.

## From the filtration to analytic lifts

[AnalyticSequence](HodgeBridge/AnalyticSequence.lean) works with the
[pinned small shifted morphisms and hypercohomology maps](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L282-L407)
and the [upstream comparison lemmas](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/Filtration.lean#L140).
The proof uses Mathlib's [triangles of short exact sequences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/ShortExact.lean),
[triangle shifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/TriangleShift.lean),
[exactness of the represented functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean#L258)
and [mapping cocones in the derived category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Basic.lean#L218).

[LowerForms](HodgeBridge/LowerForms.lean) takes the cokernel of the
[actual filtered inclusion](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L695-L741).
It uses the [degreewise truncation](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/Algebra/Homology/StupidTruncation.lean#L45-L80).
[DelignePeriods](HodgeBridge/DelignePeriods.lean) uses the
[components and projections of the mapping cocone](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/HomotopyCategory/MappingCocone.lean#L43-L106).
The coefficient convention is the upstream rational comparison.
No comparison with an integral cycle regulator is assumed.

[DeligneFrame](HodgeBridge/DeligneFrame.lean) uses
[extension of linear maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/VectorSpace.lean#L240),
[dimension under a subspace inclusion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L131)
and the [dimension bound on independent families](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Finite.lean#L155).
The simultaneous pairing argument combines the lift above with
[realization of period tests](HodgeBridge/SupportTransfer.lean) and
[the arithmetic bounds on normalized observers](HodgeBridge/ConiveauPeriods.lean).
The construction gives analytic classes and rational tests. The
existence of algebraic representatives remains open.

## Removing the rational constants

[ReducedPeriods](HodgeBridge/ReducedPeriods.lean) uses the pinned
[coefficient comparison](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L80-L114)
and [holomorphic de Rham quasi-isomorphism](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean#L599-L613).
Injectivity in degree zero follows by
[naturality of the homology projection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean#L424)
and a rational linear retraction of the scalar embedding.
The connecting map uses the
[inverse rotation of a triangle](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Rotate.lean#L70)
and [composition of shifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Shift/Basic.lean#L182).
The proof of the image equality and the application to the same unit
observer use the previous local exactness and frame results.

## Paired measurements on the whole chart cover

- [AmbientReadout](HodgeBridge/AmbientReadout.lean) uses
  [OpenChains](HodgeBridge/OpenChains.lean), the pinned Mathlib
  [extension of linear maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/VectorSpace.lean)
  and exactness of the relative projection.
  [NaturalReadout](HodgeBridge/NaturalReadout.lean) uses the relative
  boundary isomorphism of [OverlapBoundary](HodgeBridge/OverlapBoundary.lean)
  and the projection formula in [SupportRestriction](HodgeBridge/SupportRestriction.lean).
- [LocalDirections](HodgeBridge/LocalDirections.lean) and
  [StableCharges](HodgeBridge/StableCharges.lean) use
  [LocalExcision](HodgeBridge/LocalExcision.lean) and
  [ThinCarrier](HodgeBridge/ThinCarrier.lean). They extend the
  single-center stabilization in [SharpSamples](HodgeBridge/SharpSamples.lean)
  to an ambient representative common to two points.
- [ScalarMultiplication](HodgeBridge/ScalarMultiplication.lean) adapts
  the rational relations in [GermRank](HodgeBridge/GermRank.lean) to
  row-dependent readers at both ends and applies the existing
  [two-error bound](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean).
  [ScalarAtlas](HodgeBridge/ScalarAtlas.lean) uses
  [ActionCosts](HodgeBridge/ActionCosts.lean),
  [LinkSpectrum](HodgeBridge/LinkSpectrum.lean),
  [GermCalibration](HodgeBridge/GermCalibration.lean) and
  [AnnularSupport](HodgeBridge/AnnularSupport.lean). The upper
  construction concerns calibrated readers on the separated tables.
  It does not supply an algebraic representative of a Hodge class.

## One vector measurement through the later cuts

- [PersistentDirections](HodgeBridge/PersistentDirections.lean) uses
  [CutImage](HodgeBridge/CutImage.lean), the ambient finiteness proof in
  [OpenChains](HodgeBridge/OpenChains.lean), and the pinned Mathlib
  [extension of a linear map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/VectorSpace.lean).
- [OverlapProjection](HodgeBridge/OverlapProjection.lean) follows the two
  relative factorizations of [MatchedEvaluation](HodgeBridge/MatchedEvaluation.lean)
  with a vector codomain. It uses the
  [kernel quotient isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Isomorphisms.lean),
  [quotient lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Quotient/Basic.lean) and both
  enlargement formulas in MatchedEvaluation and
  [PatchLift](HodgeBridge/PatchLift.lean).
- [CommonCarrier](HodgeBridge/CommonCarrier.lean) uses
  [CompactBoundary](HodgeBridge/CompactBoundary.lean).
  [PersistentCarrier](HodgeBridge/PersistentCarrier.lean) uses
  [OverlapBoundary](HodgeBridge/OverlapBoundary.lean) and the
  [linear section of a surjection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/Projective.lean).
- [SharedNerve](HodgeBridge/SharedNerve.lean) uses the prescribed-value
  extension theorem in the vector space file above to adjust a section,
  then applies [NerveRecovery](HodgeBridge/NerveRecovery.lean).
  [SharedDetection](HodgeBridge/SharedDetection.lean) applies
  [GeometricReading](HodgeBridge/GeometricReading.lean),
  [LevelBoundary](HodgeBridge/LevelBoundary.lean) and
  [LevelObstruction](HodgeBridge/LevelObstruction.lean) at the required
  deletion depth. This construction keeps the analytic measurement
  fixed. An algebraic support giving an ambient drop is still missing.

## A finite nerve for regular coordinate readings

- [DyadicChartNet](HodgeBridge/DyadicChartNet.lean) uses the pinned
  [integer floor bounds](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/Floor/Ring.lean),
  [Archimedean powers](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Order/Archimedean/Basic.lean),
  [complex norm estimate](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Norm.lean)
  and [finite product norm](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Group/Constructions.lean).
  The compact image and uniform radius come from the local
  [ChartWindows](HodgeBridge/ChartWindows.lean) construction.
- [NerveWeights](HodgeBridge/NerveWeights.lean) and
  [NerveReturn](HodgeBridge/NerveReturn.lean) use
  [continuity of finite sums](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Monoid.lean).
  The normalized distance weights, the estimate on each face and
  the application to the two signed readings are proved here.
- [NerveRecovery](HodgeBridge/NerveRecovery.lean) composes the maps
  with [CompactDetector](HodgeBridge/CompactDetector.lean).
  [NerveTransition](HodgeBridge/NerveTransition.lean) and
  [NerveDetection](HodgeBridge/NerveDetection.lean) use
  [RegularTransition](HodgeBridge/RegularTransition.lean)
  and [ChartDetection](HodgeBridge/ChartDetection.lean).
  The result concerns singular homology of a finite complex.
  Algebraic support is still open.

## Regular coordinates on a finite target

- [ChartWindows](HodgeBridge/ChartWindows.lean) uses the pinned
  [analytic manifold charts from étale coordinates](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Manifold.lean)
  and [Mathlib's compact neighborhood theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/MetricSpace/Thickening.lean).
  [RegularEmbedding](HodgeBridge/RegularEmbedding.lean) uses
  [CoordinateProbe](HodgeBridge/CoordinateProbe.lean) with every
  coordinate of the same chart. We also inspected the construction of
  [chart balls in the holomorphic Poincaré lemma](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/HolomorphicPoincare.lean).
  The cited Lean sources are under Apache 2.0.
- [PerturbedChart](HodgeBridge/PerturbedChart.lean) uses the homotopy
  method of [CompactLink](HodgeBridge/CompactLink.lean) inside the
  finite union of balls. [CompactDetector](HodgeBridge/CompactDetector.lean)
  composes with the inverse chart and uses functoriality of singular homology.
- [RegularTransition](HodgeBridge/RegularTransition.lean) uses the actual
  matched class of [LevelBoundary](HodgeBridge/LevelBoundary.lean).
  [ChartDetection](HodgeBridge/ChartDetection.lean) restricts the
  primitive using [PrimitiveSupport](HodgeBridge/PrimitiveSupport.lean)
  before applying [GeometricReading](HodgeBridge/GeometricReading.lean)
  and [LevelObstruction](HodgeBridge/LevelObstruction.lean).
  The full tuple has a different target from the projections studied
  in [BarrierTest](HodgeBridge/BarrierTest.lean).

## Compact overlap readings after choosing algebraic levels

- [BoundaryRestriction](HodgeBridge/BoundaryRestriction.lean)
  uses the two inclusions from [PrimitiveSupport](HodgeBridge/PrimitiveSupport.lean)
  and the [zero composite of consecutive triangle arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean)
  in Mathlib (Apache 2.0). [MatchedEvaluation](HodgeBridge/MatchedEvaluation.lean)
  applies [ArrowEvaluation](HodgeBridge/ArrowEvaluation.lean),
  [SupportRestriction](HodgeBridge/SupportRestriction.lean) and
  [RelativeCut](HodgeBridge/RelativeCut.lean). The chart enlargement
  proof adapts [PatchLift](HodgeBridge/PatchLift.lean) to the other open.
- [CompactBoundary](HodgeBridge/CompactBoundary.lean) uses the finite
  carrier theorem of [FiniteCarrier](HodgeBridge/FiniteCarrier.lean) and
  [OverlapBoundary](HodgeBridge/OverlapBoundary.lean).
  [CompactLink](HodgeBridge/CompactLink.lean) adapts the straight
  homotopy from [LinkBoundary](HodgeBridge/LinkBoundary.lean) to
  locate an actual zero of the segment when the homology maps differ.
- [LevelBoundary](HodgeBridge/LevelBoundary.lean) uses
  [MovingLevels](HodgeBridge/MovingLevels.lean) and the level
  restriction in [LinkSupport](HodgeBridge/LinkSupport.lean).
  [LevelObstruction](HodgeBridge/LevelObstruction.lean) applies this to
  the same pair from [GeometricReading](HodgeBridge/GeometricReading.lean).
  Earlier tests in [LevelTests](HodgeBridge/LevelTests.lean) and
  [SectionLinks](HodgeBridge/SectionLinks.lean) motivated testing one
  boundary after the levels were chosen.

## Singular periods of the two transition terms

- [PatchSingular](HodgeBridge/PatchSingular.lean) and
  [PatchEvaluation](HodgeBridge/PatchEvaluation.lean) use the Formal
  Conjectures Authors' [relative sheaf comparison](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Support/CohomologyInjectiveModel.lean),
  its [restriction law](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Support/CohomologyInjectiveModel.lean) and the
  [ambient injective model](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SupportedInjectiveModel.lean). They apply
  [SupportNaturality](HodgeBridge/SupportNaturality.lean) and
  [PeriodRecovery](HodgeBridge/PeriodRecovery.lean) to the pair
  with empty excluded open, allowing the larger open to vary.
- [ArrowEvaluation](HodgeBridge/ArrowEvaluation.lean) uses the pinned
  [transport across an isomorphism](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/Algebra/Homology/DerivedCategory/KInjectiveHom.lean),
  Mathlib's [additive Ext comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean) and
  [composition with a map in degree zero](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Ext/ExactSequences.lean).
  [JointRepresentative](HodgeBridge/JointRepresentative.lean) uses
  [rational linearity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/LinearMap/Rat.lean), the [evaluation map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/Defs.lean)
  and [annihilators and duality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/Lemmas.lean).
  [CutRepresentative](HodgeBridge/CutRepresentative.lean) uses
  [finite rank](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Finrank.lean) and [the rank of a span](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Constructions.lean).
  The cited Lean sources are under Apache 2.0.
- [GeometricReading](HodgeBridge/GeometricReading.lean) applies the
  construction to [ReadingObstruction](HodgeBridge/ReadingObstruction.lean).
  The adjustment bound concerns the changes of a lift of the same
  observer. The rank of the ambient homology image is a separate cost.

## Rational readings on the analytic overlap

- [OpenReading](HodgeBridge/OpenReading.lean) uses
  [extensionality and additivity of Ext](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean)
  with [DerivedOpen](HodgeBridge/DerivedOpen.lean) and
  [OpenPeriodExt](HodgeBridge/OpenPeriodExt.lean).
- [CutReading](HodgeBridge/CutReading.lean) and
  [LowerSeparation](HodgeBridge/LowerSeparation.lean) use
  [divisibility of the rationals](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/Divisible.lean),
  [Jujian Zhang's Baer criterion for divisible groups](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Category/Grp/Injective.lean)
  and the [additive extension property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/Injective.lean).
  These Mathlib files are under Apache 2.0. The extension is algebraic.
  No estimate for the norm of this extension is imported.
- The normalization uses the pinned Hodge library's
  [scalar on filtered forms](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean)
  and [additivity of the holomorphic de Rham scalar](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean).
  The proof uses the naturality of the truncation inclusion in Mathlib.
- [OverlapReading](HodgeBridge/OverlapReading.lean),
  [ReturnedReading](HodgeBridge/ReturnedReading.lean) and
  [ReadingObstruction](HodgeBridge/ReadingObstruction.lean) combine
  [OpenPrimitive](HodgeBridge/OpenPrimitive.lean),
  [LowerTransition](HodgeBridge/LowerTransition.lean) and
  [CutObstruction](HodgeBridge/CutObstruction.lean).
  We also inspected the pinned repository's
  [open comparison](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicTopology/Sheaf/CohomologyOpenComparison.lean)
  and [singular comparison](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SingularComparison.lean).
  The scalar proof uses the restriction of an ambient class and
  does not identify the extended reading with a singular cycle.

## Cutting both opens and fixing the observer

This step uses existing Lean proofs in this repository and the same
pinned sheaf and homology APIs as the preceding analytic work.
No new external papers were used.

- [QuietFamily](HodgeBridge/QuietFamily.lean) and
  [TwoSidedCharge](HodgeBridge/TwoSidedCharge.lean) adapt
  [QuietCarrier](HodgeBridge/QuietCarrier.lean),
  [CarrierCut](HodgeBridge/CarrierCut.lean) and
  [LocusSupport](HodgeBridge/LocusSupport.lean). The maximal family
  uses a different cut for each member.
- [CutImage](HodgeBridge/CutImage.lean) and
  [FixedCharge](HodgeBridge/FixedCharge.lean) build on
  [JointLocalization](HodgeBridge/JointLocalization.lean) and
  [CarrierObserver](HodgeBridge/CarrierObserver.lean). The finite
  dimension used in both minimizations is that of the ambient image.
- [CutTransition](HodgeBridge/CutTransition.lean) adapts the first
  open of the Mayer-Vietoris comparison in
  [PrimitiveBand](HodgeBridge/PrimitiveBand.lean). The return
  calculation follows [FilteredCorrection](HodgeBridge/FilteredCorrection.lean).
  [CutObstruction](HodgeBridge/CutObstruction.lean) uses
  [ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean) for the
  arithmetic measurements on the new observer and
  [LocusRank](HodgeBridge/LocusRank.lean) for the Hodge input.

## The algebraic deletion from two analytic loci

- [RelativeLower](HodgeBridge/RelativeLower.lean) uses the
  [exact sequence of free sheaves for a pair](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/CategoryTheory/Sites/SheafCohomology/Pair.lean)
  from the pinned Hodge formalization. The derived category steps use
  [the triangle of a short exact sequence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/SingleTriangle.lean)
  and [exactness of the Hom sequences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean).
  The signed convention in [RelativeCorrection](HodgeBridge/RelativeCorrection.lean)
  follows the maps in [Mayer-Vietoris](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Sheaves/MayerVietoris.lean).
  The cited Lean sources are under Apache 2.0.
- [FilteredLocus](HodgeBridge/FilteredLocus.lean) and
  [TransitionLoci](HodgeBridge/TransitionLoci.lean) use the local
  calculations of [FilteredCorrection](HodgeBridge/FilteredCorrection.lean)
  and [GermCarrier](HodgeBridge/GermCarrier.lean).
  [LocusSupport](HodgeBridge/LocusSupport.lean) and
  [LocusRank](HodgeBridge/LocusRank.lean) adapt the arguments of
  [CarrierCut](HodgeBridge/CarrierCut.lean) and
  [CarrierPrice](HodgeBridge/CarrierPrice.lean) to the new deletion.
  The strict rank test and the cost calculation concern the same
  quiet open. The required extra codimension remains open.

## Vanishing of the chart primitive and the remaining obstruction

- [PrimitiveGerm](HodgeBridge/PrimitiveGerm.lean) uses
  [the free abelian sheaf generator](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/CategoryTheory/Sites/SheafCohomology/Pair.lean)
  and [local surjectivity of a sheaf epimorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Sheaves/LocallySurjective.lean).
  The proof adapts the degree-zero cycle calculation from
  [Ext for projectives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughProjectives.lean) to a local lift of a section.
  Mathlib contributors, including Joël Riou, Apache 2.0.
  It uses [right fractions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Fractions.lean), [maps from single complexes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/Single.lean),
  [homology of a single complex](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/SingleHomology.lean) and [complex shifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/HomotopyCategory/Shift.lean).
  I also checked [the derived localization](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Basic.lean), [refinements](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/Refinements.lean),
  [full faithfulness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/FullyFaithful.lean), [Ext](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean),
  [section cohomology on stalks](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Sheaf/CohomologyStalkVanishing.lean) and
  [stalk vanishing lemmas](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Sheaf/CohomologyStalkVanishing.lean).
- [LowerTransition](HodgeBridge/LowerTransition.lean) and
  [FilteredBoundary](HodgeBridge/FilteredBoundary.lean) compare the
  signed arrows using [inverse rotation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Rotate.lean),
  [the shift of a triangle](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/TriangleShift.lean) and
  [completion and exactness of distinguished triangles](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean).
  [PrimitiveBoundary](HodgeBridge/PrimitiveBoundary.lean) evaluates
  the comparison on the original class using
  [AnalyticSequence](HodgeBridge/AnalyticSequence.lean) and
  [OpenPrimitive](HodgeBridge/OpenPrimitive.lean).
- [SideObstruction](HodgeBridge/SideObstruction.lean) and
  [GermCarrier](HodgeBridge/GermCarrier.lean) use
  [FilteredCarrier](HodgeBridge/FilteredCarrier.lean).
  Vanishing on a small chart leaves the original open to control.
  The universal matching and splitting estimates remain open.

## Filtered corrections on full annuli

- [FilteredTransition](HodgeBridge/FilteredTransition.lean) extends the
  coefficient splitting in [ReducedPeriods](HodgeBridge/ReducedPeriods.lean)
  through the quasi-isomorphism on the complex of holomorphic forms.
  The pinned comparison and shift sources are listed below.
  I also checked [Definitions HolomorphicDeRham](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean),
  [Lemmas HolomorphicDeRham](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean), [Lemmas HolomorphicPoincare](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/HolomorphicPoincare.lean),
  [Definitions AnalyticDifferentialForms](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/AnalyticDifferentialForms.lean) and [Lemmas AnalyticDifferentialForms](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/AnalyticDifferentialForms.lean).
- [FilteredCorrection](HodgeBridge/FilteredCorrection.lean) uses the
  actual quotient of [LowerForms](HodgeBridge/LowerForms.lean) and
  the signed transition of [PrimitiveBand](HodgeBridge/PrimitiveBand.lean).
  The retraction is additive. No size bound for the retraction is claimed.
- [FilteredAnnulus](HodgeBridge/FilteredAnnulus.lean) uses the placement
  in [AnnularLift](HodgeBridge/AnnularLift.lean).
  [FilteredCarrier](HodgeBridge/FilteredCarrier.lean) takes the observer
  of [SeparatedBands](HodgeBridge/SeparatedBands.lean) back to the
  simultaneous lifting property of [JointLocalization](HodgeBridge/JointLocalization.lean).
  The conditional support uses [CarrierCut](HodgeBridge/CarrierCut.lean)
  on the same failure stratum as [AnalyticCarrier](HodgeBridge/AnalyticCarrier.lean).
  Constructing matches whose filtered lifts split remains open.

## Analytic comparison on two opens

- [OpenPeriodExt](HodgeBridge/OpenPeriodExt.lean) uses
  [PeriodRecovery](HodgeBridge/PeriodRecovery.lean) and the support
  argument of [ClosedSupports](HodgeBridge/ClosedSupports.lean).
  I checked the upstream [free sheaf and pair sequence](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/CategoryTheory/Sites/SheafCohomology/Pair.lean),
  [cohomology sheaf definitions](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Sheaf/Cohomology.lean), Mathlib's
  [sheaf cohomology](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean), [Ext definitions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean) and
  [contravariant exact sequence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/Ext/ExactSequences.lean).
- [DerivedOpen](HodgeBridge/DerivedOpen.lean) follows the pinned
  [filtration and comparison definitions](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean) and
  [filtration lemmas](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/Filtration.lean). The change of universe and the
  degree-zero maps use [localized shifted morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Localization/SmallShiftedHom.lean),
  [shifted composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Shift/ShiftedHom.lean) and the
  [derived category conventions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/SmallShiftedHom.lean).
- [OpenPrimitive](HodgeBridge/OpenPrimitive.lean) applies
  [AnalyticSequence](HodgeBridge/AnalyticSequence.lean) and
  [ReducedPeriods](HodgeBridge/ReducedPeriods.lean). I checked
  [triangle exactness and completion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean), [rotation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Rotate.lean),
  [shifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/TriangleShift.lean) and [the even-degree sign](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Ring/NegOnePow.lean).
- [PrimitiveSupport](HodgeBridge/PrimitiveSupport.lean) and
  [PrimitiveBand](HodgeBridge/PrimitiveBand.lean) use
  [the open-cover square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Sheaves/MayerVietoris.lean), [its short exact sequence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Sites/MayerVietorisSquare.lean)
  and [naturality of the triangle of a short exact sequence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/DerivedCategory/SingleTriangle.lean).
  I checked the [Mayer–Vietoris signs](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Sites/SheafCohomology/MayerVietoris.lean) against the
  [triangle morphism definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Basic.lean).
  [AnalyticCarrier](HodgeBridge/AnalyticCarrier.lean) applies these
  calculations to [AnnularSupport](HodgeBridge/AnnularSupport.lean)
  and [CarrierCut](HodgeBridge/CarrierCut.lean). General existence of
  the analytic match and control of the rational remainder remain open.

## Annular representatives of one observer

- [AnnularLift](HodgeBridge/AnnularLift.lean) uses the finite
  singular carrier in [FiniteCarrier](HodgeBridge/FiniteCarrier.lean),
  the simultaneous choice in [JointLocalization](HodgeBridge/JointLocalization.lean)
  and the regular evaluation construction in
  [CoordinateProbe](HodgeBridge/CoordinateProbe.lean). I also checked
  [QuietCarrier](HodgeBridge/QuietCarrier.lean),
  [CarrierObserver](HodgeBridge/CarrierObserver.lean) and
  [CarrierProducts](HodgeBridge/CarrierProducts.lean).
- [BandBoundary](HodgeBridge/BandBoundary.lean) uses the relative
  class in [LocalDifference](HodgeBridge/LocalDifference.lean)
  for a partition of the sequence. [FilteredBands](HodgeBridge/FilteredBands.lean)
  uses the injectivity proof in [FilteredSlots](HodgeBridge/FilteredSlots.lean)
  and conjugation in [RationalFiltration](HodgeBridge/RationalFiltration.lean).
  The local choices are separate from the global filtered representatives.
- [BandCost](HodgeBridge/BandCost.lean) uses the rank computation
  in [LocalTransfer](HodgeBridge/LocalTransfer.lean) and the local
  ATG inequality in [TwoErrorRank](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean).
  I compared the budget in [CoupledLinks](HodgeBridge/CoupledLinks.lean).
  [AnnularSupport](HodgeBridge/AnnularSupport.lean) applies
  [CarrierCut](HodgeBridge/CarrierCut.lean) and the failure argument
  in [TransferBoundary](HodgeBridge/TransferBoundary.lean).
  The geometric upper estimate on a suitable carrier is open.

## Local representatives and relative boundaries

- [OpenIntersection](HodgeBridge/OpenIntersection.lean) uses the
  small-chain sequence in [OpenChains](HodgeBridge/OpenChains.lean).
  [PatchLift](HodgeBridge/PatchLift.lean) follows
  [OverlapBoundary](HodgeBridge/OverlapBoundary.lean),
  [RelativeCut](HodgeBridge/RelativeCut.lean),
  [LocalExcision](HodgeBridge/LocalExcision.lean) and
  [SharpSamples](HodgeBridge/SharpSamples.lean) to keep the same
  ambient lift when shrinking a neighborhood.
- For the duality and connecting maps in
  [LocalDifference](HodgeBridge/LocalDifference.lean) and
  [LocalTransfer](HodgeBridge/LocalTransfer.lean), I consulted the
  pinned HodgeConjecture
  [singular definitions](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Cohomology.lean)
  and [singular cohomology lemmas](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean).
  [WindowCut](HodgeBridge/WindowCut.lean) uses
  [Set.Finite.t2_separation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Separation/Hausdorff.lean)
  in the pinned Mathlib checkout.
- [TransferBoundary](HodgeBridge/TransferBoundary.lean) combines
  the marked relation in [LevelTransport](HodgeBridge/LevelTransport.lean)
  with [CarrierProducts](HodgeBridge/CarrierProducts.lean),
  [CarrierCut](HodgeBridge/CarrierCut.lean) and the failure argument in
  [ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean). The input is
  the same class as in [ReducedPeriods](HodgeBridge/ReducedPeriods.lean)
  and [FilteredReadings](HodgeBridge/FilteredReadings.lean).
  A bound from the filtered lifts on the indicated relative image
  remains open.

## Signed tests on integral relations

- [LiftRelations](HodgeBridge/LiftRelations.lean) uses the integral
  splitting argument in the local [LatticeRetraction](LegendreTensor/Mathlib/LinearAlgebra/LatticeRetraction.lean)
  and the extension method in [RationalProbes](HodgeBridge/RationalProbes.lean).
  In the pinned Mathlib sources I checked
  [torsion-free restriction of scalars](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/Torsion/Free.lean),
  [freeness over a PID](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/FreeModule/PID.lean)
  and [injective additive groups](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Category/Grp/Injective.lean).
  I also compared the relation tests in [SignedRelations](LegendreTensor/Mathlib/LinearAlgebra/SignedRelations.lean),
  [PeriodLattice](HodgeBridge/PeriodLattice.lean)
  and [ComparisonRelations](HodgeBridge/ComparisonRelations.lean).
- [OddPivot](HodgeBridge/OddPivot.lean) uses the simultaneous rank
  obstruction from [CoupledLinks](HodgeBridge/CoupledLinks.lean).
  [MarkedSupport](HodgeBridge/MarkedSupport.lean) uses
  [SharpRecovery](HodgeBridge/SharpRecovery.lean) for the old
  hypothesis and [GermSupport](HodgeBridge/GermSupport.lean) for gluing.
  The argument in [LevelTransport](HodgeBridge/LevelTransport.lean)
  uses the stalled stratum from [ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean),
  the local separation in [CarrierProducts](HodgeBridge/CarrierProducts.lean)
  and the failure argument from [JointObstruction](HodgeBridge/JointObstruction.lean).
  The geometric condition excluding the resulting transfers remains open.

## Calibrated readers and ambient lifts

- The [pinned analytic comparison](https://github.com/Paul-Lez/HodgeConjecture/tree/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry)
  supplies the holomorphic complex, filtration and constant maps.
  I checked the definitions and lemmas for analytic sheaves,
  analytic differential forms, the filtration and holomorphic de Rham
  comparison at this revision.
- In [Mathlib at the project pin](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib),
  I used the constant sheaf, stalk and sheafification maps, the single
  complex and extension isomorphisms, and the injectivity of divisible
  additive groups. The complex cardinality result and basis API supply
  independent coordinates away from the support of the unit.
  The relevant files include
  [Stalks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Sheaves/Stalks.lean),
  [Injective](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Category/Grp/Injective.lean)
  and [Cardinality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Cardinality.lean).
- The local argument uses [LocalExcision](HodgeBridge/LocalExcision.lean)
  and the image minimization in [JointLocalization](HodgeBridge/JointLocalization.lean).
  [SharpSamples](HodgeBridge/SharpSamples.lean) applies them to the same
  normalized transition at each scale.
  [SharpRecovery](HodgeBridge/SharpRecovery.lean) sends single value
  queries to the support construction in [GermSupport](HodgeBridge/GermSupport.lean).
  Recovery of those queries from the filtration remains open.

## Rational germs and simultaneous link tests

[GermPeriods](HodgeBridge/GermPeriods.lean) applies the exact sequence
in [ReducedPeriods](HodgeBridge/ReducedPeriods.lean) to the degree-zero
term. We used the pinned HodgeConjecture checkout at
`2ead713179628a3c738197d5996f51c8a9c886ac`. The definitions in
Definitions/AlgebraicGeometry/Hodge/Filtration.lean supply the constant
field complex and its isomorphism with a single term. We inspected
AnalyticDifferentialForms.lean for the product rule and
HolomorphicDeRham.lean for the constant sheaf maps. The
corresponding lemmas for constant scalars give no variable
coordinate action here.

The stalk proof uses the pinned Mathlib files Topology/Sheaves/Abelian.lean,
Sheafify.lean and Stalks.lean and Algebra/Homology/ShortComplex/Ab.lean.
[ConstantDescent](HodgeBridge/ConstantDescent.lean) also uses
Topology/LocallyConstant/Basic.lean. [GermRank](HodgeBridge/GermRank.lean)
proves the centered factorization for additive measurements.
[CoupledLinks](HodgeBridge/CoupledLinks.lean) combines
[LocalExcision](HodgeBridge/LocalExcision.lean) with the
[two-error rank theorem](LegendreTensor/Mathlib/LinearAlgebra/Matrix/TwoErrorRank.lean)
used in [PeriodPowers](HodgeBridge/PeriodPowers.lean).
[ActionCosts](HodgeBridge/ActionCosts.lean) and
[GermSupport](HodgeBridge/GermSupport.lean) use the coordinate action
and support construction in the next section. The strict cost bound
on the filtered representatives remains open.

## Multiplication on localized transitions

[CoordinateAction](HodgeBridge/CoordinateAction.lean) uses
[ThinCarrier](HodgeBridge/ThinCarrier.lean) for the nonzero local
period, [LocalExcision](HodgeBridge/LocalExcision.lean) for the
smaller boundary and [TransitionClass](HodgeBridge/TransitionClass.lean)
for its cohomology pairing. The finite level bound uses the pinned
Mathlib files LinearAlgebra/Eigenspace/{Basic,Charpoly}.lean and the
characteristic polynomial root count. We also checked the finite
spectrum result in Eigenspace/Minpoly.lean.

[LinkSpectrum](HodgeBridge/LinkSpectrum.lean) uses the regular level
construction of [CoordinateProbe](HodgeBridge/CoordinateProbe.lean)
and the finite union argument in [SectionLinks](HodgeBridge/SectionLinks.lean).
[CarrierCut](HodgeBridge/CarrierCut.lean) supplies the rank comparison
and [ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean) the full Hodge
caller. We compared the filtered data in
[ReducedPeriods](HodgeBridge/ReducedPeriods.lean) and the limitations of
the earlier measurements in [LinkRecovery](HodgeBridge/LinkRecovery.lean).
The coordinate action is an open input.

## Excision and simultaneous link measurements

[JointLocalization](HodgeBridge/JointLocalization.lean) adapts the
minimum rank argument of [CarrierObserver](HodgeBridge/CarrierObserver.lean).
The excision proof retains the smaller cycle from
[LevelTests](HodgeBridge/LevelTests.lean), with
[RelativeCut](HodgeBridge/RelativeCut.lean) and
[OverlapBoundary](HodgeBridge/OverlapBoundary.lean) supplying projection
and naturality. For the topology of the exception and comparison with
the earlier tests we used [ThinCarrier](HodgeBridge/ThinCarrier.lean),
[LocalMeasurements](HodgeBridge/LocalMeasurements.lean) and
[MeasuredSupport](HodgeBridge/MeasuredSupport.lean).

The section test uses the level sets of
[CoordinateProbe](HodgeBridge/CoordinateProbe.lean) and the punctured
target of [ExteriorTests](HodgeBridge/ExteriorTests.lean).
For the cohomology comparison we followed
[LocalReadings](HodgeBridge/LocalReadings.lean) and the pinned singular
cohomology duality interface. The application uses
[CarrierCut](HodgeBridge/CarrierCut.lean),
[ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean) and the filtered
and intermediate-degree reductions of
[CarrierDescent](HodgeBridge/CarrierDescent.lean).
The decoder estimates are proved directly using the triangle
inequality and the real part of a complex number.

## Localizing a hypothetical failure

The argument from [QuietCarrier](HodgeBridge/QuietCarrier.lean) to
[CarrierDescent](HodgeBridge/CarrierDescent.lean) uses the existing
[finite carrier](HodgeBridge/FiniteCarrier.lean),
[local purity](HodgeBridge/LocalPurity.lean) and
[relative cut](HodgeBridge/RelativeCut.lean) results.
The transfer of a vanishing condition uses the relative duality
argument in [LocalCrossing](HodgeBridge/LocalCrossing.lean) and the
projection in [AnalyticMovement](HodgeBridge/AnalyticMovement.lean).
The rank and component argument adapts
[SliceSupport](HodgeBridge/SliceSupport.lean). The interpolation
products use [affine separation](HodgeBridge/BoundaryPair.lean),
[regular combinations](HodgeBridge/SliceRank.lean) and
[closed points](HodgeBridge/TransitionFibers.lean). The minimum
image argument follows [CleanBoundary](HodgeBridge/CleanBoundary.lean)
on analytic neighborhoods. The last implication uses
[TopCycles](HodgeBridge/TopCycles.lean),
[ReducedPeriods](HodgeBridge/ReducedPeriods.lean),
[FilteredReadings](HodgeBridge/FilteredReadings.lean) and
[ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean).

We checked the pinned Mathlib interfaces for Zorn's lemma, directed
families, the affine open basis, finite subcovers, the coordinate
basis and norm estimates in Lean. The local inverse estimate
uses the complex absolute value. It does not assume a product
formula for the sampled values.

## The cost of an interior level

The homotopy in [MovingPatch](HodgeBridge/MovingPatch.lean) uses
the singular homology comparison from
[CircleClamp](HodgeBridge/CircleClamp.lean) and the inclusion maps
of [CompactImage](HodgeBridge/CompactImage.lean).
[SliceRank](HodgeBridge/SliceRank.lean) adapts the evaluation of
regular linear combinations in [PhaseSection](HodgeBridge/PhaseSection.lean)
and uses the pinned Mathlib declarations
`Submodule.exists_le_ker_of_lt_top`, `LinearMap.exists_extend`
and `LinearMap.pi_apply_eq_sum_univ`.
[SliceSupport](HodgeBridge/SliceSupport.lean) combines the closed
levels of [CoordinateProbe](HodgeBridge/CoordinateProbe.lean) with
[StratumCut](HodgeBridge/StratumCut.lean) and the component argument
of [RatioCollision](HodgeBridge/RatioCollision.lean).
[SliceDescent](HodgeBridge/SliceDescent.lean) follows the caller in
[PhaseQuotient](HodgeBridge/PhaseQuotient.lean).

## Regular quotients on the marked circles

The six modules from BoundaryRatios to PhaseQuotient use the
project's circle and support constructions. For the compact image
argument and the passage to a common pair, we consulted Mathlib's
[Stone–Weierstrass theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean),
[star subalgebras](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/StarSubalgebra.lean),
[Stone–Čech compactification](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactification/StoneCech.lean)
and [compactness lemmas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean).

For evaluation and separation on an affine chart we checked
the pinned Hodge project's [complex point definitions](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean)
and the complex point lemmas in
[Basic](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Basic.lean),
[AffineScheme](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/AffineScheme.lean),
[Open](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Open.lean),
[ProjectiveHausdorff](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/ProjectiveHausdorff.lean)
and [ProjectiveCompact](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/ProjectiveCompact.lean).
These sources supply topology and evaluation facts. The product
extension and the rank comparison are proved in this repository.

## One scalar cut on a stratum

[ScalarCollar](HodgeBridge/ScalarCollar.lean) and
[CircleClamp](HodgeBridge/CircleClamp.lean) apply the extension test in
[LevelTests](HodgeBridge/LevelTests.lean) on the original overlap.
[StratumCut](HodgeBridge/StratumCut.lean) uses Zariski closure and
the dimension argument of [CleanBoundary](HodgeBridge/CleanBoundary.lean).
[PhaseSection](HodgeBridge/PhaseSection.lean) uses Mathlib's
[complex geometric Hahn–Banach separation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/LocallyConvex/Separation.lean)
and the section evaluation argument of
[CoordinateProbe](HodgeBridge/CoordinateProbe.lean).
[PhaseMargin](HodgeBridge/PhaseMargin.lean) uses
[complex squared norms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Norm.lean).
[CircleDescent](HodgeBridge/CircleDescent.lean) applies
[ConiveauPeriods](HodgeBridge/ConiveauPeriods.lean) and
[OpenRefinement](HodgeBridge/OpenRefinement.lean).
The marked disk motion, selection of the scalar and application to
the rank of the open were developed in this project.

## Testing one normal sphere

[TubeSlice](HodgeBridge/TubeSlice.lean) uses the joint projection
lemma in [RoundLink](HodgeBridge/RoundLink.lean) and the exterior
retraction in [TubeBoundary](HodgeBridge/TubeBoundary.lean).
[SphereTest](HodgeBridge/SphereTest.lean) applies
[link stability](HodgeBridge/LinkBoundary.lean) on the returned
sphere. [SphereCut](HodgeBridge/SphereCut.lean) and
[SphereCost](HodgeBridge/SphereCost.lean) use the definitions in
[MeasuredSupport](HodgeBridge/MeasuredSupport.lean), the level
selection in [ProperLevels](HodgeBridge/ProperLevels.lean) and
the rank argument in [TubeCost](HodgeBridge/TubeCost.lean).
The one-sphere comparison and the exclusion of Zariski lifts
were developed here with the pinned dependencies below.

## Normal measurements on a product neighborhood

[CutRetraction](HodgeBridge/CutRetraction.lean) and
[LocalRetraction](HodgeBridge/LocalRetraction.lean) use the
[singular homology maps](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean)
and the project proofs in [RelativeCut](HodgeBridge/RelativeCut.lean),
[ConstrainedOverlap](HodgeBridge/ConstrainedOverlap.lean) and
[FiniteCarrier](HodgeBridge/FiniteCarrier.lean). We consulted the
[open inclusion squares](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainOpenConeNaturality.lean)
for the pair maps.

[FiberSlices](HodgeBridge/FiberSlices.lean) and
[RoundLink](HodgeBridge/RoundLink.lean) use Mathlib's
[contractibility](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Homotopy/Contractible.lean),
[homotopies](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Homotopy/Basic.lean) and
[paths](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Connected/PathConnected.lean).
The low homology and path connectedness of punctured space use
[Euclidean vanishing](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/EuclideanVanishing.lean)
and the [complex to real coordinate identification](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/LocalHomology/ComplexClass.lean).
We also examined the pinned
[normal slice](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/NormalSlicePurity.lean),
[normal coclass](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/NormalProjectionCoclass.lean)
and [overlap](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/NormalProjectionOverlap.lean)
results when comparing local and global normal projections.

[TubeBoundary](HodgeBridge/TubeBoundary.lean) extends the radial
homotopy from [ExteriorTests](HodgeBridge/ExteriorTests.lean) to
a product and uses the joint projection calculation above.
[TubeTransition](HodgeBridge/TubeTransition.lean) and
[TubeCost](HodgeBridge/TubeCost.lean) combine it with
[LinkBoundary](HodgeBridge/LinkBoundary.lean),
[ProperLevels](HodgeBridge/ProperLevels.lean) and
[WitnessSupport](HodgeBridge/WitnessSupport.lean).
The gluing argument, the tube criterion, and the comparison
with the remaining rank were developed in this project.

## Crossing a clean stratum inside a chart

[LocalCrossing](HodgeBridge/LocalCrossing.lean) uses the pinned
[contractible neighborhood basis and analytic chart](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Manifold.lean)
and [smooth relative vanishing](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SmoothSupportPurity.lean).
We checked [naturality](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/HomologyZeroNaturality.lean)
and Mathlib's [degree zero augmentation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SingularHomology/HomologyZero.lean)
for the comparison of point classes. The local duality argument
follows [AnalyticRefinement](HodgeBridge/AnalyticRefinement.lean).

[ChartEscape](HodgeBridge/ChartEscape.lean) uses Mathlib's
[preconnectedness of convex sets](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Convex/PathConnected.lean).
[BarrierTest](HodgeBridge/BarrierTest.lean) applies the crossing
argument to the projection tuples of [CoordinateProbe](HodgeBridge/CoordinateProbe.lean)
and the retained lift from [WitnessSupport](HodgeBridge/WitnessSupport.lean).
The crossing test and its use after shrinking the earlier patch
were developed here.

## Cutting one analytic lift by algebraic levels

[AnalyticMovement](HodgeBridge/AnalyticMovement.lean) and
[AnalyticRefinement](HodgeBridge/AnalyticRefinement.lean) use the pinned
[local purity theorem](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SmoothSupportPurity.lean#L39)
and [relative homology and duality](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean).
The proof of [LocalMeasurements](HodgeBridge/LocalMeasurements.lean)
uses the comparison of short exact sequences also used in
[point excision](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativePairExcision.lean).
The open cover here uses [OpenChains](HodgeBridge/OpenChains.lean),
[RelativeCut](HodgeBridge/RelativeCut.lean) and Mathlib's
[cokernel isomorphism for a pushout](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Kernels.lean).
We also checked the [open cover construction](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Excision/OpenCover.lean)
and its [field case](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Excision/Field.lean)
when locating the excision results.

[ProperLevels](HodgeBridge/ProperLevels.lean) extends the exceptional
value argument of [MovingLevels](HodgeBridge/MovingLevels.lean) to two
simultaneous closed sets and controls their closures at the patch boundary.
[WitnessSupport](HodgeBridge/WitnessSupport.lean) combines that construction
with [ExteriorTests](HodgeBridge/ExteriorTests.lean) and the component
normalization of [TransitionSaving](HodgeBridge/TransitionSaving.lean).
The selection of levels by a strict drop of the surviving homology
dimension is developed here.

## Testing the unmodified overlap

[DenseOverlap](HodgeBridge/DenseOverlap.lean) uses the pinned
[neighborhood pair](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/LocalHomology/FundamentalClass.lean#L52) and [vanishing for smooth support](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SmoothSupportPurity.lean#L39)
at degree zero. The mass test uses
[PointChains](HodgeBridge/PointChains.lean). The comparison uses
the actual minimum family, lift and overlap theorem from
[FiniteOverlapPeriods](HodgeBridge/FiniteOverlapPeriods.lean) and
the exterior reading from [LevelTests](HodgeBridge/LevelTests.lean).
The collision test and the condition for shrinking the earlier open
were developed here.

## Joint measurements on an analytic overlap

[ExteriorTests](HodgeBridge/ExteriorTests.lean) uses the pinned
[real model of complex coordinate space](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/LocalHomology/ComplexClass.lean#L43), the
compact exterior theorem in [TopChart](HodgeBridge/TopChart.lean)
and the intersection test in [CommonLifts](HodgeBridge/CommonLifts.lean).
[LevelTests](HodgeBridge/LevelTests.lean) uses
[infinitude of neighborhoods](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Separation/Basic.lean#L819),
[MovingLevels](HodgeBridge/MovingLevels.lean) and the same relative
homology construction as [LinkBoundary](HodgeBridge/LinkBoundary.lean).
[MeasuredSupport](HodgeBridge/MeasuredSupport.lean) uses the
refinement and normalization proofs in
[OpenRefinement](HodgeBridge/OpenRefinement.lean) and
[TransitionSaving](HodgeBridge/TransitionSaving.lean).

[CoordinateProbe](HodgeBridge/CoordinateProbe.lean) uses the upstream
[evaluation homomorphism](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean#L168),
[analytic topology](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean#L272),
[evaluation of constants via global sections](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/AffineSpace.lean#L45) and
[principal open criterion](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Basic.lean#L109).
The chart calculation uses the
[ambient coordinate sections](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/SmoothCoordinates.lean#L334) and their
[values on the chart source](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Manifold.lean#L149).
[ProbeTransition](HodgeBridge/ProbeTransition.lean) uses the pinned
[finite-dimensional nonzero test](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Finite.lean#L377)
and the previous period and quotient maps. The joint construction
and the bound on independent recovered directions were developed
here. The uniform geometric detection statement remains open.

## Approximating a transition on an overlap

[MovingLevels](HodgeBridge/MovingLevels.lean) uses the specialization
step in [ClosedSupports](HodgeBridge/ClosedSupports.lean) and the
Noetherian induction in [CommonLifts](HodgeBridge/CommonLifts.lean).
[LinkBoundary](HodgeBridge/LinkBoundary.lean) uses upstream
[composition in relative homology](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean#L212) and the
[map of open pairs](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainOpenConeNaturality.lean#L25), with the cut and boundary maps in
[RelativeCut](HodgeBridge/RelativeCut.lean) and
[OverlapBoundary](HodgeBridge/OverlapBoundary.lean).
[LinkSupport](HodgeBridge/LinkSupport.lean) uses the lift refinement
in [OpenRefinement](HodgeBridge/OpenRefinement.lean) and compares
the kernels of the maps defined in
[DeligneFrame](HodgeBridge/DeligneFrame.lean) and
[OpenKernel](HodgeBridge/OpenKernel.lean). The construction and
its estimates were developed here. Existence of the analytic inputs
for arbitrary Hodge classes remains open.

## Maps defined on an open

[OpenFiber](HodgeBridge/OpenFiber.lean) uses the pinned
[scheme of the open and its inclusion](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Open.lean#L43-L51)
and [coheight under a strictly monotone map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Order/KrullDimension.lean#L325).
The specialization argument uses the Noetherian induction of
[CommonLifts](HodgeBridge/CommonLifts.lean).

[OpenPush](HodgeBridge/OpenPush.lean) uses the upstream
[underlying point of an image](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean#L202),
[continuity on complex points](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean#L368),
[openness of the analytic locus](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Basic.lean#L95)
and [homeomorphism for an open subscheme](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Open.lean#L173).
[OpenRefinement](HodgeBridge/OpenRefinement.lean) preserves the specified
lift on a further complement. We combine the radial argument of
[ChartSupport](HodgeBridge/ChartSupport.lean) with the pinned
[connectedness of the complex points](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/ComplexPoint/SmoothConnected.lean#L36)
to move the target point detected by [TopCycles](HodgeBridge/TopCycles.lean).
[FiberSelection](HodgeBridge/FiberSelection.lean#L163) supplies a closed
point with the required dimension bound. Mathlib provides the
[closed point section](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/AlgClosed/Basic.lean#L52-L63)
and [uniqueness on complex points](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/AlgClosed/Basic.lean#L89).
[TransitionFibers](HodgeBridge/TransitionFibers.lean) detects a component
of the closed inverse image.

[OpenKernel](HodgeBridge/OpenKernel.lean) applies the same
[frame argument](HodgeBridge/DeligneFrame.lean) as
[TopPush](HodgeBridge/TopPush.lean) to the span of surviving observers.
It uses [ReducedPeriods](HodgeBridge/ReducedPeriods.lean) and
[TransitionSaving](HodgeBridge/TransitionSaving.lean) for the strict
comparison on a normalized transition.

## Pulling a detected point back to its fiber

[TopPush](HodgeBridge/TopPush.lean) uses
[TopCycles](HodgeBridge/TopCycles.lean) for the point detected by
the singular pushforward and [FlatMaps](HodgeBridge/FlatMaps.lean)
for the supported pullback, its period and the codimension bound.
The support comparison on the target uses
[ClosedSupports](HodgeBridge/ClosedSupports.lean) and the component
period test. The component on the source comes from
[TransitionFibers](HodgeBridge/TransitionFibers.lean) and is priced by
[TransitionSaving](HodgeBridge/TransitionSaving.lean).
The restriction rank argument applies the dual-coordinate proof of
[DeligneFrame](HodgeBridge/DeligneFrame.lean) on the common kernel.
[DetectorPeriods](HodgeBridge/DetectorPeriods.lean) supplies the signed
comparison. This step uses the same pinned libraries as those files.

## The point construction in top degree

[TopChart](HodgeBridge/TopChart.lean) starts with
[vanishing on punctured Euclidean space](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/EuclideanVanishing.lean#L70)
from the pinned Hodge library. The compact convex case uses a radial
homotopy and the same homotopy invariance as ChartSupport. Finite unions
use [intersection detection](HodgeBridge/CommonLifts.lean).
The passage to arbitrary compact sets uses
[finite carriers](HodgeBridge/FiniteCarrier.lean).

[TopCycles](HodgeBridge/TopCycles.lean) obtains the actual charts from
the pinned [local complex chart](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Manifold.lean),
[compressed embedding](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/ChartFundamentalClass.lean#L64) and
[real coordinate identification](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/LocalHomology/ComplexClass.lean#L43).
The empty-open calculation follows [CompactImage](HodgeBridge/CompactImage.lean).
The finite-cover gluing, the chart test and the point correction use
[CommonLifts](HodgeBridge/CommonLifts.lean),
[ChartSupport](HodgeBridge/ChartSupport.lean) and
[TransitionSaving](HodgeBridge/TransitionSaving.lean).
[OverlapBoundary](HodgeBridge/OverlapBoundary.lean) provides the
connecting map in higher degrees. The consumers are the period tests
in [DetectorPeriods](HodgeBridge/DetectorPeriods.lean) and the full
criterion in [ReducedPeriods](HodgeBridge/ReducedPeriods.lean).

We also examined
[Euclidean local homology](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/Euclidean.lean),
[punctured spaces](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/PuncturedEuclidean.lean),
[chart generators](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/ChartFundamentalClassGenerator.lean),
[flattened supports](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/FlattenedSupport.lean),
[normal slices](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/NormalSlicePurity.lean),
[chain stalks](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/ChainStalk.lean)
and [point excision](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativePairExcision.lean)
when choosing the proof. The top-degree case is classical. This
formalization uses no external assumption that Hodge classes are
algebraic.

## Moving observers in normal coordinates

[ChartSupport](HodgeBridge/ChartSupport.lean) uses Mathlib's pinned
[homotopy of topological maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Homotopy/TopCat/Basic.lean#L31)
and [homotopy invariance of singular homology](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SingularHomology/HomotopyInvariance.lean#L58).
The radial expansion, its extension by the identity and its action on
the same ambient observer are proved here. The argument then uses
[closed points and detection](HodgeBridge/TransitionFibers.lean),
[connected missed sets](HodgeBridge/TransitionSelection.lean),
[component costs](HodgeBridge/TransitionSaving.lean) and the pinned
[identity on complex points](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean).

During the search for a construction without an auxiliary projection
we also inspected the upstream
[chart model](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/ChartFundamentalClass.lean),
[local cycles](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/FundamentalClass.lean),
[Euclidean vanishing](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/EuclideanVanishing.lean),
[complex local homology](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/LocalHomologyVanishing.lean)
and [relative homotopy invariance](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativeHomotopyInvariance.lean).
The comparison also considered Mathlib's
[ball homeomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/Ball/Homeomorph.lean),
[radial equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/Ball/RadialEquiv.lean),
[radial functions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Group/RadialFunction.lean)
and [continuous homotopies](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Homotopy/Basic.lean).
These sources do not supply a chart containing an arbitrary exceptional
set.

## Selecting algebraic fibers from analytic transitions

[TransitionFibers](HodgeBridge/TransitionFibers.lean) uses the pinned
[underlying point of a complex point](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean#L68-L110),
[coheight at a closed point](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/NormalCoordinates.lean#L68-L81)
and [analytic preimage of an algebraic closed set](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Support.lean#L174-L184).
Closedness of the individual points follows by the
[section argument](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/AlgClosed/Basic.lean#L66-L75)
and [closed immersion criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean#L425).
The support and component computations specialize
[flat pullback](HodgeBridge/FlatMaps.lean), [simultaneous avoidance](HodgeBridge/CommonLifts.lean),
[dimension bounds on complements](HodgeBridge/OpenRefinement.lean) and
[the supported pairing](HodgeBridge/ClosedSupports.lean).

[TransitionSelection](HodgeBridge/TransitionSelection.lean) uses
[Zorn's lemma](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Order/Zorn.lean#L126-L135) with
[finite carriers of singular homology classes](HodgeBridge/FiniteCarrier.lean).
The maximal open argument, connectedness of its complement and the
decreasing image dimension calculation are proved here.
[TransitionSaving](HodgeBridge/TransitionSaving.lean) uses
[total disconnectedness of countable subsets](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Separation/CompletelyRegular.lean#L319),
[rank-nullity and the detector gap](HodgeBridge/DetectorPeriods.lean),
[the analytic boundary](HodgeBridge/ReducedPeriods.lean),
[the finite overlap witnesses](HodgeBridge/FiniteOverlapPeriods.lean)
and [the local comparison](HodgeBridge/CoherentPeriods.lean).
The construction requires a flat map on which the exceptional values
are totally disconnected. No external algebraicity assertion is used.

The search for a direct local description also inspected the upstream
[analytic zero-form quotient](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/AnalyticDifferentialForms.lean#L812-L841),
[holomorphic functions](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ComplexPoint/AnalyticSheaf.lean),
[local constants calculation](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/HolomorphicPoincare.lean#L690-L713)
and [point excision](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativePairExcision.lean).
These checks do not establish a general construction of divisors from
multiplicative transitions.

## Descent to signed points

[ConstrainedOverlap](HodgeBridge/ConstrainedOverlap.lean) uses the
[positive-degree exactness for contractible spaces](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Contractible.lean#L93)
and the [short exact sequence of relative and absolute chains](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean#L251-L280)
in the pinned dependency. It constructs the constrained space of
compatible lifts and proves exact transfer of the functional.

[PointChains](HodgeBridge/PointChains.lean) uses the
[degree-zero cycle isomorphism and natural augmentation](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/HomologyZeroNaturality.lean#L33-L92)
to prove that point classes span and the terminal coefficients
balance. [PointPeriods](HodgeBridge/PointPeriods.lean) applies
the [contractible neighborhood basis](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/Manifold.lean#L227)
to the actual opens of the complex manifold. The recursion, the
common clearing and the comparison with the minimum family are
proved in this repository.

## Transport of the homology test

[SupportTransfer](HodgeBridge/SupportTransfer.lean) builds on
[SupportDescent](HodgeBridge/SupportDescent.lean), [BettiSlot](HodgeBridge/BettiSlot.lean)
and [ConjugateCycles](HodgeBridge/ConjugateCycles.lean) at
[the base revision](https://github.com/kimihiro64/hodge-tensor/tree/5ed28513a1d45d8ffffb550ec742fe2de9029172).
The map on the scalar extensions need only be rational linear.
The proof takes a rational retraction of the inclusion of the scalars
into the 2-adic numbers and applies it after evaluating the pulled
back class. Finite Betti duality realizes this functional by a
single rational homology class. No continuous retraction is asserted.

The following sources were also inspected for the geometric comparison
that remains to be constructed. The pinned
[Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Sites/ElladicCohomology.lean)
uses [the pro-étale site](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Sites/Proetale.lean)
and [sheaf cohomology](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean).
The pinned Hodge library uses
[cohomology of pairs](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/CategoryTheory/Sites/SheafCohomology/Pair.lean)
on the analytic side. This module does not identify those two realizations
or produce [Goel's inputs](https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/blob/6d2ac3a014ac447c137fde849d8ad34a2911102e/lean/AbsoluteHodge/Defs/Inputs.lean).

## A rank test motivated by the withdrawn K3 manuscripts

The October 4, 2026 manuscript
[*The rational Hodge conjecture for products of K3 surfaces*, Sections 3.2 and 4.1–4.3](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-rational-Hodge-conjecture-for-products-of-K3-surfaces-October-4-2026/hodge-conjecture-products-k3.pdf)
was [withdrawn](https://github.com/openai/math/blob/main/preprints/The-rational-Hodge-conjecture-for-products-of-K3-surfaces-October-4-2026/README.md).
The [split-eightfold notice](https://github.com/openai/math/blob/main/preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/README.md)
explains the sign error in the stabilization count. The
[companion Kuga–Satake manuscript](https://github.com/openai/math/blob/main/preprints/Algebraicity-of-Kuga-Satake-Correspondences-for-K3-Surfaces-October-3-2026/README.md)
also depended on that step. Lekili and Sheridan,
[*Rigidity, flexibility, and a sign error*, Sections 3–4](https://arxiv.org/abs/2610.30976v2),
describe a degree-two obstruction and a regime where a local disc gives
a nonzero leading term. A dimension allowance alone cannot provide
the missing geometric object.

[CliffordRecovery](LegendreTensor/Mathlib/LinearAlgebra/CliffordRecovery.lean)
and [CapRecovery](HodgeBridge/CapRecovery.lean) give independent proofs
of linear implications inspired by equations (3.9) and (4.7)–(4.9).
They use none of the withdrawn existence claims. In the proposed
interpretation, evaluation goes from degree-two Hochschild cohomology
to the second self-extension space. The trace then gives the cap
action. Three auxiliary coordinates and the middle coordinate supply
the four markers. Two auxiliary operators constrain the multiplicity
space. The translation of these hypotheses into equations for a
geometric object is still required.

The proof uses any nonzero reading of a rank-one commutator,
including one arising from an isotropic direction. Commuting with
squares forces the output to anticommute with all generators.
The joint commutant then identifies its line. With the stated
readings, the open-complement criterion proves membership in the
rational cycle span. The proof does not fix the scalar of a prescribed
Kuga–Satake correspondence or imply semiregularity with slack.
The separate September 30 manuscript on
[the K3 quadratic locus](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Algebraic-Kuga-Satake-correspondences-and-Hodge-conjectures-on-a-K3-quadratic-locus-September-30-2026/build/paper.tex)
was consulted for the distinct requirement of recovering an exact
Clifford tensor.

The [root manifest](lake-manifest.json) and [bridge manifest](HodgeBridge/lake-manifest.json)
record package revisions. See [Licensing](LICENSING.md) for terms governing
code and third-party material.
