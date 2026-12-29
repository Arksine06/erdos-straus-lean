# Guide to the Lean modules

Start with the [project overview](README.md). Each entry describes the
hypotheses and conclusion of a local result. The Lean declarations are
authoritative if the summary leaves a detail implicit.

This project checks individual lemmas for [Erdős problem 242](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/FormalConjectures/ErdosProblems/242.lean). The upstream statement asks for three strictly increasing positive denominators for every natural number greater than two. The universal step remains open in this project. The local `Decomposition` predicate records positivity and the cleared-denominator identity. The order lemmas below handle the additional condition.

## Build

Install Lean through [elan](https://lean-lang.org/install/). From the repository root, run `lake exe cache get` to fetch precompiled mathlib dependencies, then `lake build`. The **Check proofs** workflow runs on pushes and pull requests.

## Upstream references

The reference statement is [`Erdos242.erdos_242` in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/FormalConjectures/ErdosProblems/242.lean#L39-L43). The project uses the same [Lean version](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/lean-toolchain) and [mathlib revision](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/lake-manifest.json) as that snapshot. The standard symbols come from [mathlib's Jacobi symbol module](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/JacobiSymbol.lean).

After building, run `python scripts/check-upstream.py` with Python 3.11 or later. It retrieves the pinned problem, verifies its Git blob and the dependency versions, and passes the complete theorem signature to Lean. Lean checks definitional equality with the project target. Only the type is used. The upstream open proof is omitted.

## Spacing and finite estimates in v0.4.1

The ten new modules export 38 theorems and 15 definitions or abbreviations.
The [axiom audit](scripts/check-upstream.py) checks all 53 declarations.
Names below omit the `ErdosStraus` prefix.

### From the equation to the gap

The [spacing note](https://github.com/Arksine06/erdos-straus/blob/v0.4.1/papers/paired-solutions.md)
uses $H=4x-p$. Every triple satisfies `PairSpacing.Sol`, which requires
positive, strictly increasing denominators and equality in $\mathbb Q$.

| Module | Entry points | Scope |
|---|---|---|
| [PairBijection](PairBijection.lean) | `equivalence`, `recover`, `types` | An explicit equivalence between the divisor witnesses and the ordered pairs with $4tD=px$. The inverse is $D/p$. Both type labels follow from the pair. |
| [MixedIndices](MixedIndices.lean) | `First`, `Second`, `first`, `second` | On a row with $0<H<p$, $p$ cannot divide $x$. Type I allows either of the remaining positions. The proof locates the multiple and extracts both sets of indices. |
| [GapRatio](GapRatio.lean) | `reduce` | Constructs positive $m,n$ with $an=4xbm$, $8m\le p+H$ and $n=m+jH$ for an integer $j$. |
| [GapIdentity](GapIdentity.lean) | `MixedGap.differences`, `MixedGap.normalized` | Retains the signs of both differences and proves $Gmn=(m-pj)^2$. |
| [MixedGap](MixedGap.lean) | `dichotomy`, `separation` | For prime $p\equiv1\pmod{24}$, $0<H$ and $H^2\le2p$, a pair of different types has $G=1$ or $G>16$. The equality branch fixes the order. |
| [GapThreshold](GapThreshold.lean) | `MixedGap.pair_iff`, `MixedGap.threshold_iff` | Identifies each qualifying pair and proves the row criterion for every real threshold from 1 to 16 inclusive. |

The bijection only needs primality and $0<H=4x-p<p$. The extra window
and congruence apply to separation. There is no assertion of an optimal
constant, or of a qualifying row for every prime.

### Finite estimates for many rows

The following statements implement steps of
[Sections 6 and 7](https://github.com/Arksine06/erdos-straus/blob/v0.4.1/papers/many-rows.md#6-few-successful-large-primes).

- [SwitchMoment.averaged_ranges](SwitchMoment.lean) bounds the average square by the maximum of the products of powers divided by factorials. It starts from finite probability weights and scores in $[0,1]$. The proof constructs the switch law and proves cancellation of the off-diagonal terms.
- [IntervalTransfer.systems](IntervalTransfer.lean) takes a signed expansion with each coefficient bounded by one in absolute value. A term is an intersection of congruences whose moduli divide a common period. The discrepancy on $(X,X+N]$ is at most the number of terms, even for a period larger than $N$.
- [KRKResidue.positive_residue_lower](KRKResidue.lean) supplies the lower bound for counting a single class. We use the [proof by Kandukoori, Ramesh and Kumar](https://github.com/sushaan-k/erdos-straus-lean/blob/f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660/ErdosStraus/Counting/Transfer.lean#L365-L398) unchanged, with different imports and namespace under [Apache 2.0](LICENSE-Apache-2.0.txt).
- [RowPairs.extract](RowPairs.lean) takes a finite set of hits with one row assigned to each. Given $N$ hits on $R$ rows with $N-R\ge2s$, it constructs a list of $s$ same-row pairs using $2s$ distinct hits.

These statements are separate. Applying them still requires identifying the
conditional law and scores for the arithmetic events, estimating the means
and expansion size, and bounding the probability of excess hits. The
asymptotic conclusions and all three parameter choices remain on paper.

## Paired solutions in v0.4.0

Each name in this section is relative to `ErdosStraus`. The
[axiom check](scripts/check-upstream.py) includes every named theorem and
definition in these eight modules. See the
[note on paired solutions](https://github.com/Arksine06/erdos-straus/blob/v0.4.0/papers/paired-solutions.md)
and the [residue note](https://github.com/Arksine06/erdos-straus/blob/v0.4.0/papers/row-obstructions.md)
for the proofs that go beyond these statements.

| Module | Theorems | Definitions | What Lean checks |
|---|---:|---:|---|
| [DivisorRecovery](DivisorRecovery.lean) | 1 | 0 | Both larger denominators from one divisor |
| [PairedDivisors](PairedDivisors.lean) | 4 | 0 | Two divisors and their complementary factors |
| [PairSpacing](PairSpacing.lean) | 1 | 1 | Two strict solutions with prescribed differences |
| [ReverseSpacing](ReverseSpacing.lean) | 2 | 1 | Recovery of the parameter from the two solutions |
| [ExactSpacing](ExactSpacing.lean) | 1 | 0 | Existence equivalence on a fixed row |
| [GapBound](GapBound.lean) | 2 | 0 | A window estimate and a normalized integer inequality |
| [ExponentLift](ExponentLift.lean) | 6 | 1 | Correction of a fixed exponent and an obstruction modulo 12 |
| [RowSigns](RowSigns.lean) | 10 | 2 | Two integer intervals and divisor tests at three moduli |

### Exact spacing

Let $p$ be prime, $H+p=4x$ and $0<H<p$. Write $N=px$.
[ExactSpacing.characterize](ExactSpacing.lean#L13-L17) proves that the existence
of $w>0$ with $4w\mid x$ and $H\mid4w+1$ is equivalent to the existence of
two solutions $(x,y+t,z)$ and $(x,y,z+D)$ with $t,D>0$ and $4tD=N$.
Both `PairSpacing.Sol` and `ReverseSpacing.Ordered` require strictly
increasing positive denominators and equality in $\mathbb Q$. Primality
and the row assumptions give $\gcd(H,N)=1$ inside the proof. No congruence
class for $p$ or square-root window is assumed here.

- `DivisorRecovery.recover` takes a divisor $0<u<N$ of $N^2$ with
  $H\mid N+u$. It uses $\gcd(H,N)=1$ to recover the other divisibility,
  then proves $Hy=N+u$, $Hz=N+N^2/u$ and the strictly ordered equation.
- Given $x=4wt$ with $w,t>0$ and $H\mid4w+1$, `PairedDivisors.hit1`
  and `hit2` supply $u=4xt$ and $u=pt$. Their complements are $p^2w$ and
  $4pxw$. Using these identities, `PairSpacing.paired` obtains the two
  solutions with $D=pw$.
- `ReverseSpacing.split` derives the factorization from a strict
  solution. For a pair with the prescribed spacing, `ReverseSpacing.back`
  recovers $D=pw$, $x=4wt$ and $H\mid4w+1$. The existence equivalence
  does not count pairs or label the two solution types.

The divisor condition has a precedent. In the branch $p\equiv1\bmod4$,
put $a=x/w$ and $\ell=(4w+1)/H$. Then $4\mid a$ and $p=aH\ell-a-H$,
a subfamily of [Bello Hernández et al., equation (3)](https://arxiv.org/pdf/1010.2035v2#page=2).
For the divisor tests see also [Bradford, Propositions 1 and 2](https://math.colgate.edu/~integers/z54/z54.pdf#page=2).
Here the formal statement relates that condition to the differences
between two solutions. We make no priority claim.

### The final inequalities in v0.4.0

For primes $p\equiv1\bmod24$ and $0<H$ with $H^2\le2p$, the paper
considers a pair of **different types** with the same first denominator.
In Type I, exactly one denominator is divisible by $p$. In Type II,
exactly two are divisible by $p$. If $t,D$ denote the absolute differences
of their second and third denominators, the claim is $G=1$ or $G>16$,
where $G=4tD/(px)$.

- `GapBound.window` proves $6H<p$ from $p\ge73$ and $H^2\le2p$.
- `GapBound.bound` assumes integers with $0<6H<p$, $m>0$,
  $8m\le p+H$, $n=m+jH$ and $j\ne0$. It proves $16mn<(m-pj)^2$.

The [v0.4.1 proofs](#spacing-and-finite-estimates-in-v041) derive the
parameters and the denominator bound, identify $G$ and apply these
inequalities to mixed pairs.

### Exponents and small moduli

For integers $k>0$ and fixed $t$, `ExponentLift.Reach k v t` asks for
$-v\le a\le v$ and $b\in\{0,1\}$ such that $4k\mid a+2kb+t$.
`full` proves reachability for $v\ge k$. At $v=k-1$, `boundary`
proves that exactly $t\equiv k\bmod{2k}$ fails. In the example modulo
$35$, `gap35` proves that $a+6b+9c+3e$ cannot be divisible by $12$
when $-2\le a\le2$ and $c+e$ is odd. Passing from prime factors to
group coordinates and selecting the residual exponent remain separate
arguments.

In `RowSigns`, assume $p+H=4x$, $q\mid x$ and the Jacobi symbol
$(q/H)=-1$. The predicates `HitI` and `HitII` each ask for a divisor
$d\mid x^2$. The first requires $H\mid px+d$. The second requires
$d<x$ and $H\mid x+d$. The two tests may use different divisors.

- `three` gives both predicates for $H=3$.
- `seven` and `fifteen` also assume $p\equiv1\bmod8$ and $q$ prime.
  For $H=7$ both predicates follow. For $H=15$ at least one follows.
- `window` checks the union of the two integer intervals $[-v,v]$
  and $[2,2v+2]$ for $v\ge1$. The general multiplicative-order criterion
  and the passage from these predicates to triples lie outside this module.

For the three moduli see [CENTL, Jacobi saturation, §§1–2](https://github.com/nightwarelabz/centl/blob/408009af38f7fbf919398440d95bbd19c361863e/research/erdos-straus/JACOBI-SATURATION.md).
For an earlier row test modulo seven see
[Anaxia, M7.lean](https://github.com/anaxia-research/ErdosProblem1/blob/0d3c892a55d81867f8ae0ca9429e69a43dc4097e/first-denominators/lean/FirstDenominators/M7.lean).
The present proofs use mathlib's Jacobi symbol and construct the divisors
directly. Neither an enumeration of primes nor an asymptotic estimate is
part of the formal statements.

## Signed sums and common divisors in v0.3.0

Each name below is relative to `ErdosStraus`. The [axiom check](scripts/check-upstream.py) lists 24 declarations in SignedGrowth, six in TernaryParity and six in CommonDivisor, including intermediate lemmas.

### SignedGrowth

For a finite list of nonzero elements of an abelian group, write $P$ for its ordinary subset sums and $S$ for sums with coefficients $0,1,-1$. Repetition is allowed.

- [signed_eq](SignedGrowth.lean#L267) identifies $P-P$ with $S$ for any list. [signed_card](SignedGrowth.lean#L346) gives $2n+1\le |S|$ for a list of length $n$ with nonzero entries if the only period of $S$ is zero.
- [bounds](SignedGrowth.lean#L272) assumes a finite nontrivial ambient group $G$, an aperiodic $S$, and an initial pair in no common cyclic subgroup, with the remaining entries nonzero. It proves $2n\le |P|$ and $2|P|\le |G|$. Choosing the initial pair in the application and classifying the configurations are steps in the [paper proof](https://github.com/Arksine06/erdos-straus/blob/v0.3.0/papers/signed-sums.md).

### TernaryParity

[zero_iff](TernaryParity.lean#L59) treats any finite index set of additive homomorphisms from a finite abelian group to $\mathbb Z/3$. Every point has an even number of nonzero evaluations precisely when each nonzero map, counted up to sign, occurs an even number of times. The paper applies this with the coordinate maps on a ternary kernel. This classical parity result is related to Ward's repetition theorem as described by [Kurz](https://arxiv.org/abs/2311.01947). The formal proof uses translation and filtering by kernels. The shifted count and the stabilizer calculation are separate paper arguments.

### CommonDivisor

- [scale and restrict](CommonDivisor.lean#L15) use strict positive denominators. Given $m>0$, a solution for $km/p$ exists exactly when one for $k/p$ has all three entries divisible by $m$. This is the elementary scaling step in the [descent example](https://github.com/Arksine06/erdos-straus/blob/v0.3.0/papers/rational-descent.md).
- [product and spread](CommonDivisor.lean#L41) treat the remaining equation $hyz=N(y+z)$ and a directed exchange that decreases $y$ and increases $z$. [exchange_iff](CommonDivisor.lean#L112) assumes positive coprime $h,N$ and a solution $0<y<z$. Such an exchange with larger sum exists exactly when there are $b<a$ congruent modulo $h$ with $a\mid hy-N$ and $b\mid hz-N$.
- [injective](CommonDivisor.lean#L91) assumes a positive ordered pair maximizing $y+z$ among strict positive solutions and $g$ dividing $y,z,N$. Reduction modulo $h$ is injective on divisors of $g$. No iteration or statement on simultaneous exchanges of all three pairs is implicit.

### Earlier count used in v0.3.0

[FractionPowerBound.rationalUniform](FractionPowerBound.lean#L177-L190) gives a finite set of all positive nondecreasing triples for $m/n$ and a bound $F(m,n)^{2k}m^k\le C_k n^{k+1}$ for every positive integer $k$, uniformly in positive $m,n$. Taking roots and using this estimate in a growing transfer window are deductions in the companion note. No distribution theorem on primes is proved here.

## Strict Type II triples in v0.2.0

All names in this section are relative to `ErdosStraus`. The two modules
give independent proofs and use different equation predicates. Both
evaluate the fractions in the rationals. `Oriented.Solution` includes
positivity, nondivisibility and strict order. `Completion.Equation` records
only the identity. Its hypotheses on the denominators are separate.

* [Oriented](Oriented.lean). Write $D=4w-1$. For positive $u,w$ the row
  requires $4u<p$, $u\mid w^2$ and $D\mid p+4u$. For squarefree $c$,
  positive $i$ and $D+1=4w$, `modulus` converts $ci^2\mid w^2$ to
  $4ci\mid D+1$. Given $4xw=pw+x+u$ and $xw=uz$, `orientation` proves
  $4u<p\iff w<z$. Theorems `forward` and `ordered` construct a solution
  and the ordered target from a row. For prime $p$, `backward` recovers
  a row from each solution and `equivalent` gives a bijection preserving
  $w$ and $xw=uz$. It asserts the existence of an equivalence, without
  specifying an executable enumeration.
* [Completion](Completion.lean). Set $H=4x-p$ and $d=Hw-x$.
  `Test` requires $p<4x$, $2x\le p$, $0<d\le x$ and $d\mid w^2$.
  For prime $p$, $p\nmid x$, positive $x,w$ and $w\le z$, `necessary`
  derives the test and $dz=xw$ from the equation. For prime
  $p\equiv1\pmod4$ and $w>0$, `sufficient` constructs the unique
  completion among $z\ge w$ and proves strict order. The theorem
  `criterion` combines the two directions with the indicated hypotheses.
  Theorem `sharp` uses only the test, $p>52$ and $w\ge3$.
  Theorem `six` derives $w\ge3$ and $11x\le3p+9$ from the hypotheses
  of `necessary` and the six classes $1,121,169,289,361,529$ modulo
  $840$. Equality for that solution is equivalent to $w=3,d=9$.
  The declaration `stress` is a separate numerical example at $5374009$.

The selected axiom reports include all twelve named results above.
Neither the sum over divisors nor the progression of equality examples
is asserted as a Lean theorem here. See also [HarmonicWindow](HarmonicWindow.lean)
for the earlier fixed-denominator test and [UnifiedEndpoint](UnifiedEndpoint.lean)
for the complementary divisor.

## Checked statements

| Module | Statement |
| --- | --- |
| [UniversalGlue](UniversalGlue.lean) | A positive decomposition for a divisor gives a positive decomposition for any positive multiple. |
| [WeightTen](WeightTen.lean) | For weights in 0 through 9, a sublist sum plus one of 0, 1, 2, 8, 9 is 7 modulo 10 exactly when the total weight is at least 5. If the total is 4 modulo 10, the corresponding threshold is 14. |
| [CoverWitness](CoverWitness.lean) | The squares of units modulo 840 have exactly six possible residues. Two classes modulo 629909280 lift to ten specified classes modulo 3149546400. Two of the lifted classes admit explicit positive decompositions for every input. |
| [ExactGluing](ExactGluing.lean) | If `4*k*b*j = p*s + 1` and `s` divides `b+j`, positive inputs and arms give three explicit positive denominators. The file proves the cross-multiplied identity and all three positivity claims. |
| [CharacterObstruction](CharacterObstruction.lean) | Both specified progressions have no square root modulo 11 or 23. A given factorization of a nonsquare contains a nonsquare factor. For every input congruent to 14 modulo 23, one of two explicit shifts is divisible by 23 exactly once. |
| [Jacobi253](Jacobi253.lean) | On the two progressions, the Legendre symbols at 11 and 23 both equal -1. Their product gives Jacobi symbol +1 at 253, even though the input has no square root modulo 253. For every numerator the symbol vanishes exactly on multiples of 11 or 23. |
| [NormGluing](NormGluing.lean) | Given a first denominator A with 4A = p + h, two divisors of pA whose sum is divisible by h give explicit positive denominators. A separate lemma derives that divisibility from a complementary factor identity and a coprimality hypothesis. |
| [StrictOrder](StrictOrder.lean) | For a prime congruent to 1 modulo 4, any positive decomposition has pairwise distinct denominators and can be sorted. Scaling preserves strict order. |
| [EasyOrdered](EasyOrdered.lean) | Explicit ordered witnesses cover all even inputs greater than two and all inputs congruent to 3 modulo 4. |
| [UpstreamTarget](UpstreamTarget.lean) | The upstream rational statement for all natural inputs greater than two is equivalent to the existence of a positive decomposition for every prime congruent to 1 modulo 4. The latter universal assertion remains open. |
| [UpstreamCharacters](UpstreamCharacters.lean) | The local symbol at 253 agrees with mathlib's `jacobiSym` for every natural numerator. The two specified progressions have both standard Legendre symbols equal to -1 and the standard Jacobi symbol equal to +1. |
| [FullNorm](FullNorm.lean) | A divisor of the full integer `p² + 4dc` gives a lattice point. A divisibility check on one coordinate suffices to recover three positive denominators. For `p = 41161` the full integer succeeds even though every divisor in the shorter test fails. |
| [ResidueSign](ResidueSign.lean) | If all pairs and triples of group elements with the same prescribed product have the same product of labels, those labels define a homomorphism. A defect in multiplicativity gives an explicit collision at that target. |
| [TwoArmSieve](TwoArmSieve.lean) | The two-coordinate Bonferroni bounds, the pointwise square minorant and its exact loss in a finite independent product model are kernel-checked. The arithmetic asymptotics and the signed lower bound for the real box are separate questions. |
| [NormProjection](NormProjection.lean) | Divisors covering all units modulo a base can correct the residue of an actual factor of the norm. Both complementary divisors meet the base target. Distinct short multipliers produce different quotient residues modulo any modulus coprime to their common factor. |
| [NormBudget](NormBudget.lean) | For a divisor pair of `p² + 4N` with `gcd(p,4N) = 1`, some splitting of `N` succeeds exactly when `4` divides `Q+p` and `N` divides `((Q+p)/4)²`. All successful splittings give the same three denominators. Every decomposition for an odd prime whose first two denominators are coprime to the prime recovers such a factor pair. At `p = 1129` and `N = 725` the square test succeeds while every divisor misses the original congruence modulo 2900. |
| [SignBalance](SignBalance.lean) | Bounds the ratio of the two remaining sign masses after deletion. For balanced marked weights, an exact identity recovers omitted genuine mass. Across a finite set of records, deletion and the resulting sign imbalance cost at most the original imbalance plus twice the larger deletion per record. |
| [CyclicDivisorBlock](CyclicDivisorBlock.lean) | If the available exponents of a factor cover a full cycle modulo a subgroup that stabilizes the product set, the factor can be added to that subgroup. When the product set contains the identity, each target in the enlarged subgroup has a representation by the original factors. |
| [DivisorFiber](DivisorFiber.lean) | For independent factor choices in a commutative group, if their ratios to reference factors cover the kernel of a reduction map, products reach every target with the reference reduction. For units modulo an integer, explicit divisibility budgets make each such product a divisor of the original integer. In a prime-order additive digit group, independent three-element menus reach at least `min(p, 1+2r)` digits for `r` menus and cover every digit when `2r ≥ p−1`. |
| [DivisorFiber, period construction](DivisorFiber.lean) | For positive `p`, a certificate `p+768n = Qh` and `h+1 = 96nt` gives `j = Qt−8 > 0` and three positive denominators `24nj, 24pnt, 3pnjt`. Lean checks the two complementary divisors and both arm quotients. For `Q = 2783k`, it also proves that `96n` divides `p+2783k` and that `k(96n−1) ≤ (p+768n)/2783`. |
| [SingletonGluing](SingletonGluing.lean) | Given two witnesses for residues `α` and `β`, if the product of their shared factors has square one in the quotient, the factors belonging to exactly one witness form an actual divisor representing `αβ`. For two weighted witness families such a pair exists if the expected number of shared factors with nontrivial square is below one. |
| [SquarePeriod](SquarePeriod.lean) | For positive `p` with `b+8n = qa` and `96b = p+q`, the denominators `24b, 24pa, z` give a positive decomposition exactly when `nz = 3pab`. Such a `z` exists if `n` divides `a²`. This square test is also necessary when `gcd(n,3pq) = 1`. The module also verifies the two-factor identity `(96lmt−1)(12lvt−1) = 12lpt²+1` under `t(96lmv−p) = v+8m`. |
| [SquarePeriod, norm divisor](SquarePeriod.lean) | For positive `l,p,t`, a divisor `h` of `12lpt²+1` with `96lt` dividing `h+1` suffices. Its complementary divisor `j` satisfies `12lt ∣ j+1`. With `m=(h+1)/(96lt)` and `v=(j+1)/(12lt)`, there is a positive `q` satisfying `qh=p+768lm²`, and `24lmv, 24plmt, 3pltv` are positive denominators for the same `p`. |
| [SquarePeriod, table quotients](SquarePeriod.lean) | For positive `p`, the identities `p+768m²s=QRC`, `p+QRj=96msv` and `v+8m=QRf` imply `C+j=96msf`. If `gcd(j,96ms)=1`, then `j ∣ C` is equivalent to `j ∣ f`. Whenever `j ∣ f`, the last two identities alone give positive denominators `24smv, 24psmt, 3pstv` with `t=f/j`. |
| [SquarePeriod, transfer to a norm](SquarePeriod.lean) | Suppose `bs=E²`, `h+1=96mEt`, `QA=p+768m²s`, and `12bt²Q>0`. Then `h ∣ A` exactly when some complementary factor `j` satisfies `hj=12bpt²+1` and `12bt²Q ∣ j+h+2`. If `gcd(h,Q)=1`, the condition reduces to `h ∣ 12bpt²+1`. For any `x`, one square root `w` of one modulo 2783 ensures every `h` with `h+1 ≡ wx (mod 2783)` is coprime to 2783. |
| [SquarePeriod, fixed complementary factor](SquarePeriod.lean) | For positive `p,w` with `p+QK=96sDB`, a table divisor `h` with `QKh=p+768s(Dw)²` and `96sDw ∣ h+1` exists exactly when `B=wv` and `v+8Dw=QKt` for some natural `v,t`. The pair gives the three positive denominators `24sDwv, 24psDwt, 3pstv`. |
| [SquarePeriod, adaptive prime choice](SquarePeriod.lean) | The two-color choice uses at most three points from two pools. If the prefix `Qa` divides `p+768sD²`, multiplying `D` by a square root of one modulo `Qa` preserves this divisibility. When `gcd(Qa,b)=1` and `v ≡ 1 (mod Qa)`, full divisibility at `Qab` is equivalent to divisibility at `b` alone. |

For exact power selection, suppose the order of a group element $g^2$ is a positive integer $h$ and $z$ is coprime to $h$. For any starting exponent $r$ and target exponent $t$, the module SquarePeriod proves that some $0\le j<h$ satisfies $(g^2)^r(g^z)^{2j}=(g^2)^t$. If $v^{h-1}$ divides $N$, the same $j$ gives an actual divisor $v^j$ of $N$. The field and prime selection hypotheses come from the separate arithmetic argument.

The module SquarePeriod also checks three constraints on terminal divisors. A common divisor of two shifts $p+A b_1$ and $p+A b_2$, with $A>0$ and $b_1<b_2$, divides their positive difference $A(b_2-b_1)$. If a multiplicative function takes values $\pm1$ at every prime dividing $C>0$ and has value $-1$ at $C$, some actual prime $r\mid C$ has value $-1$ and leaves a cofactor $C/r$ of value $+1$. Finally, for $0<x\le N$, $0\le y\le N$, and positive $P,r$, divisibility of either $Pxr+Hy$ or $Px+Hyr$ by $b$ implies $b\le (P+H)Nr$ for every natural $H$. These statements give necessary bounds and a sign-correcting prime. Exact divisibility by a prescribed terminal remains open.

For a finite set preserved by an involution whose only possible fixed point is $g$, the set has odd cardinality exactly when it contains $g$. In a group of odd cardinality every element has a unique square root. Consequently, in an abelian group of odd cardinality, a finite set preserved by $x\mapsto g^2/x$ contains $g$ exactly when the number of distinct elements of the set is odd. Applying this criterion to residues requires a proof that the set of distinct attainable residues has odd size.

[SignedRatios](SignedRatios.lean) allows any subset of actual factors to be skipped. For $q>0$ and $k\ge 0$, count the distinct units $t$ modulo $q$ with $t^{2k+1}=-1$ and $ty=x$ modulo $q$ for some $xy\mid H$. Inversion pairs these units except for a possible fixed point $-1$. The count is odd exactly when $q\mid x+y$ for some such pair. For $p>0$, $4A=p+q$, and $H\mid pA$, an odd count gives a positive decomposition with first denominator $A$. If $q$ and $pA$ are coprime, taking $H=pA$ detects every completion of $A$, while $H=A$ detects exactly the completions with both remaining denominators divisible by $p$. Existence of a suitable $A$ with odd count remains open.

The same module bounds the number of distinct ratios obtained from any positive $H$ coprime to $q$, even without the power condition. Multiplication by $H$ is injective on the residues and sends $x/y$ with $H=xyz$ to the residue of $x^2z$, a divisor of $H^2$. This gives the upper bound $\tau(H^2)$ for any choice of signs and omitted factors.

[BoundedShift](BoundedShift.lean) proves that the least denominator of every ordered solution at a prime $p\equiv1\pmod4$ satisfies $p<4x$ and $2x<p$. When the second denominator $y$ is below $p$, the positive difference $4xy-p(x+y)$ divides both $xy$ and $x+y$. The quotient of the sum by this difference is three modulo four. The theorem `leastGap` gives the square-root improvement $3(p-2x+1)^2\ge2(p+1)$ for every ordered solution.

The theorem `upstreamIffSplits` proves that the full ordered problem is equivalent to the following single statement. For each prime $p\equiv1\pmod4$, there exist natural numbers $q,a,b,k$ such that

$$
0<q<p,\qquad 4abk=p+q,\qquad \gcd(a,b)=1,\qquad
\bigl(q\mid a+b\quad\text{or}\quad q\mid 4a^2k+1\bigr).
$$

The additive test implies $3q\le p+4$. The quadratic test implies $3q\le4a^2k+1$. The equivalence allows composite shifts. Proving that the required factors exist for every prime remains open.

[DualTable](DualTable.lean) treats both $d=1$ and $d=p$ through $4N=d^2+pt$. If $\gcd(t,d)=1$ and $N=Wab$, then $t\mid4Wa^2+d^2$ exactly when $t\mid a+b$. For $j=(a+b)/t$, the resulting denominators are $pN/d^2,Wbj,Waj$. For a fixed coordinate, every completion of $pN/d^2$ yields a witness with $a\le b$, squarefree $W$, and distinct residues modulo $t$ for all divisors of $W$.

The theorem `upstreamIffTables` proves equivalence to finding such a witness for every prime $p\equiv1\pmod4$, allowing $0<t<p$ and $t\equiv3\pmod4$. Any shorter range obtained from least quadratic nonresidues is a separate arithmetic assertion.

The theorem `upstreamIffSquareDivisor` gives the same equivalence with a single divisor test on each coordinate. Find $E\mid N^2$ with $E\le N$ and $t\mid4E+d^2$. In fact, $t\mid E+N$ and the complementary divisor $F=N^2/E$ satisfies $t\mid F+N$. The theorem `squareDivisorRecover` directly reconstructs $pN/d^2,(E+N)/t,(F+N)/t$. The bound $E\le N$ keeps one orientation of the pair and loses no solutions. Existence for every required prime remains open.

[RatioGluing](RatioGluing.lean) allows unused factors. With $A$ fixed on one side, $uv\mid X$ and $t\mid Au+v$ mean that the actual ratios $u/v$ attain $-A^{-1}$ modulo $t$. For $X=BC>0$ coprime to $t$, the ratio set is exactly the product of the two ratio sets, even if $B,C$ share primes. Under a group homomorphism $\pi$, it suffices to find distinct ratios of $B$ and $C$ in two fibers whose images multiply to $\pi(-A^{-1})$ and whose counts sum to more than $|\ker\pi|$. If the ratios of $B$ equal the kernel, attaining the target image with $C$ is necessary and sufficient. The theorem `completionOfAdaptive` converts success on any $AX\mid N$ to a completion of the selected table.

[DivisorPath](DivisorPath.lean) gives a threshold in every finite image of the unit group modulo $t$. Let $YH\mid N$ with $\gcd(t,N)=1$ and let $A,S$ be the images of the divisors of $Y,H$ in a finite abelian group $G$. Suppose a word of length $\nu\ge1$ in $S/S$ reaches a target missed by the actual ratios of $N$. Then $2\nu|A|\le(\nu-1)|G|$. The first letter $x/y$ can be removed from the path because an intersection $a=wb$ for the remaining word $w$ would give $ax=((x/y)w)by$. The two classes $ax,by$ lift to divisors of $YH$. Cancelling their gcd makes the product of the reduced factors divide $YH$. In the original group, exceeding the bound for target $-1$ gives an actual pair whose product divides $N$ and whose sum is divisible by $t$.

[ScaledRoots](ScaledRoots.lean) treats $4h(AB)(uv)=1+pt$. The test $t\mid Au+Bv$ is equivalent to $u\in BZ$ modulo $t$, where $Z$ is the set of roots of $4h(AB)^2z^2+1=0$. When $t=ms$ with $m$ prime, $\gcd(m,s)=1$, and $m\mid4h(AB)^2+1$, the equivalent local tests are $u\equiv\pm B\pmod m$ and $s\mid4hA^2u^2+1$.

For any set of unit multipliers distinct up to sign modulo $m$, `cardScalesOfSeparated` proves that the translates are disjoint and each has $|Z|$ elements. This allows arbitrarily large multipliers. Positive multipliers with $2B<m$ are automatically separated. The count in `cardDivisorScales` takes the individual divisor and root counts as hypotheses. It does not guarantee that any divisor of $uv$ lies in the union.

[SmallRepresentatives](SmallRepresentatives.lean) assigns a fixed factor $r$ to one side of $uv=V$ and tests $t\mid ru+v$. For $2\le t$, $\gcd(t,V)=1$ and $V<t^2$, this is equivalent to finding $0<a,b<t$ with $ab\equiv V\pmod t$ and $t\mid ra+b$ such that one representative divides $V$ and has square at most $V$. No coprimality assumption on $r$ is needed for this equivalence.

On a table $4hrV=d^2+pt$ with $\gcd(t,d)=1$, the same weighted test is equivalent to a single divisor $x\mid V$ with $x^2\le V$ satisfying either $t\mid 4hr^2x^2+d^2$ or $t\mid 4hx^2+d^2$. This version has no upper bound on $V$. The theorem `recoverWeighted` gives the denominators when $p,hrV>0$ and $d^2\mid phrV$. These tests characterize a fixed choice of $h,r,V$ and do not assert that such a choice always succeeds.

The ten-class theorem describes a lifting step. The accompanying decomposition theorem currently certifies two of its children. The six-class theorem classifies unit squares. A full reduction from general inputs would also require the decomposition identities covering the other classes.

For a list of factor residues in a finite abelian group, let $S$ consist of all products obtainable by selecting occurrences from the list. If a specified target is missing and $J$ is the stabilizer of $S$, at most $[G:J]-2$ occurrences lie outside $J$. The theorem `missingTargetStabilizerBound` counts repeated entries separately and takes the stabilizer of the original set. It applies directly to the list of prime squares obtained from a factorization.

The gluing theorems construct denominators once the hypotheses hold for the chosen input. Establishing that every input admits the required factors is the open existence step.

## Detecting a negative lift

[ParitySupport](ParitySupport.lean) considers rows of signed exponents $e_{ji}\in\{-1,0,1\}$ on indexed occurrences of factors. Suppose each row product is either $1$ or a fixed target $\tau$. If a sign character separates these two values, the target occurs in an original row exactly when the binary span of the row supports contains a mask of negative sign. The selected rows may overlap. Only one original row supplies the factor pair.

For a prime $t\equiv3\bmod4$, the projection test is simply that each row product squares to $1$. Euler's exponent $(t-1)/2$ supplies the sign. If the product of the indexed factors divides $N$, a negative mask gives $uv\mid N$ and $t\mid u+v$. The theorem **completionOfXor** then applies the quarter-coordinate identities to obtain three denominators. The argument does not guarantee a suitable mask for every input.

## Reserving a prime power

[OrbitReserve](OrbitReserve.lean) treats a single coordinate $N=h^L Y$ with prime $h$, $Y>0$, $\gcd(t,h)=1$ and $t\mid h^K+1$. A pair $ab\mid N$ with $t\mid a+b$ exists exactly when some $0\le i\le L$ and $uv\mid Y$ satisfy $u\equiv h^{K+i}v\pmod t$. The correction uses the pair $u,h^iv$. This equivalence allows $h\mid Y$ and composite $t$.

If $h^L\mid Y$ and $L\le K$, a miss forces both runs in `twoRuns`. The residual ratios attain $h^{\pm i}$ and miss $h^{K\pm i}$ for every $0\le i\le L$. The theorem `windowIffCompletion` connects the window to completion of the chosen first denominator under the quarter-coordinate hypotheses. Existence of a point in the window remains open.

## Completing a pair of coordinates

[CrossTable](CrossTable.lean) relates the two coordinates $4N=pm+1$ and $4X=p+q$. If $4D+1=mq$ and $p,N,X$ are positive, then the denominators $X,pN$ admit a third positive denominator exactly when $D$ divides $\gcd(N,X)^2$. The equation for that denominator is $DY=NX$.

The specialization $qA=1+pz$ gives $m=A+z$, $N=AX$ and $D=zX$. A completion now exists exactly when $z$ divides $X$. For any split $A=Er$, the pair $qr,E$ has the same $z$. If $4z$ divides $p+qr$, the theorem `orderedOfTransfer` recovers the ordered rational target for a prime $p$ congruent to one modulo four. No existence result for such a split is assumed or proved.

## Lifting the least representatives

[CanonicalPair](CanonicalPair.lean) starts with $4gH+1=ms$ and $g>0$. For $a$ dividing $g$, the equation $(m+4gi)(s+4gj)=4ga+1$ holds exactly when $j=0$ and $a=H+is$, or $i=0$ and $a=H+jm$. If $a$ is smaller than both representatives, only $i=j=0$ and $a=H$ remain. For $m,s<4g$ the two tests for congruence to $H$ then both reduce to equality.

[CayleyDistance](CayleyDistance.lean) proves three arithmetic lemmas. If $0<dr<n$ and $d$ is coprime to $n$, reducing $(n-dr)/n$ leaves a denominator greater than $d$. The other two results identify the cross difference of two Cayley fractions and its gcd with an odd modulus. The character averages and the existence of a successful candidate remain outside this module.

Given $pm+1=4gy$ and $p+s=4gJ$, a successful lift gives the denominators $g(J+j)$, $pg(y+pi)$ and $(g/a)(y+pi)(J+j)$. The theorem `orderedOfLift` recovers the ordered rational target when $p$ is prime and congruent to one modulo four. The argument assumes the divisor and the successful lift.

## Type II residuals

[SecondEnergy](SecondEnergy.lean) sets $s=4cbJ-p$, $n=p+4cb^2$ and $r=b+J-ks$ over the integers. It proves $n-4cbr=s(4cbk-1)$ and

$$
(4cbk-1)(4cJk-1)=4ck^2p+1-4ckr.
$$

For nonzero $c,k$, the product equals $4ck^2p+1$ exactly when $r=0$. If $b=Lu$ and $k=L$, any common divisor of $4cL^2p+1$ and $u+p$ divides both $n$ and $r$. Replacing $c$ by $ct^2$ and dividing $b,J,k$ by a shared positive factor $t$ preserves $s,n$ and divides $r$ by $t$. The module proves that $0<2r<s$ persists under this change. When $t$ divides $L$, the imposed common divisor still divides the new residual. The module does not formalize the counting estimates or prove the existence of an exact hit.

## One endpoint test for both types

[UnifiedEndpoint](UnifiedEndpoint.lean) uses $p=de$ with $d=p$ for Type I and $d=1$ for Type II. Put $R=4t-d>0$. For positive $d,t$ with $\gcd(t,d)=1$, the theorem `endpointIff` proves

$$
\left(\exists z>0,\quad 4tz=d(t+z)+eA,\quad A\mid t+z,\quad A\mid tz\right)
\iff \left(A\mid t^2,\quad R\mid dt+eA\right).
$$

The proof cancels $R$ from $R(t+z)=4t^2+eA$ using coprimality with the entire square divisor. The theorem `fromTest` recovers $z=(dt+eA)/R$, $H=tz/A$ and the positive denominators $et,ez,dH$. For a prime $p\equiv1\pmod 4$, `orderedUnitOfTest` obtains the ordered rational target for any positive $t$ satisfying $\gcd(t,d)=1$, $d<4t$ and the two divisibilities. This includes $t\ge p$. The corollary `orderedOfTest` derives coprimality automatically when $0<t<p$. The existence of suitable $t,A$ for every prime remains open.

## Fixed-endpoint moves and conditional repair

[EndpointRepair](EndpointRepair.lean) treats Type II states with $V+1=4z$ and
$Vt=z+pA$, without requiring $A$ to divide $z^2$. The theorem `sameStep`
shows that an increase of the free endpoint by $pj$ changes $A$ by $Vj$
with the same nonnegative integer $j$. The theorem `residue` proves that
any move retaining $z$ preserves the other endpoint modulo $p$. Theorems
`liftState` and `liftPair` verify the formulas for increasing endpoints.

For $z=cak$, $A=2ck^2=G(V+a^2)$ and even $V+a^2$, the module proves
$t>pG$, $V(t-pG)=z+pGa^2$ and $Ga^2\mid z^2$. The theorem `repair`
recovers the denominators $pz$, $p(t-pG)$ and $z(t-pG)/(Ga^2)$.
For primes $p\equiv1\pmod 4$, `orderedRepair` gives the ordered rational
target. The existence of suitable data and the necessity of the criterion
are outside the module.

The theorem `splitWitness` takes $p+r=2H$, $b\mid H$ and $4r\mid b+1$
and obtains $H=bc$, $b+1=4rj$ and $p+2c+r=8cjr$.
Theorem `splitRepair` verifies the three denominators $2cjr$, $2pcj$
and $pjr$. Theorem `orderedSplit` passes the divisor criterion directly
to the ordered prime target.

The theorem `factorStep` replaces $A=BA'$ with $A'$ when $B=1+hV$.
The new endpoint $t'=t-phA'$ is positive and satisfies $Vt'=z+pA'$.
For $B=4z$, `fourFactor` gives $t=z(4t'-1)$.
The theorem `cancelMultiplier` takes any positive $D$ dividing $B$
and deduces $A'\mid Fz^2$ from $A\mid DFz^2$. With $F=1$,
`factorSquare`, `factorRepair` and `orderedFactor` provide the square
test, the decomposition and the ordered prime target, respectively.
These results require a supplied factor and do not assert its existence.

## Defect projection and a shared divisibility obstruction

[DefectProjection](DefectProjection.lean) takes $D\ge1$, $\gcd(V,e)=1$ and
$V\mid 4w+eD$. For every $q\mid V$, `testIff` and `divisorGcd` identify the
divisibility tests and give $\gcd(q,4w+e)=\gcd(q,D-1)$.
In particular `defectTwo` retains the full denominator $V$.

Given $gR+d=4cak$ and $gL=4ca^2+e$, `normalizedGap`, `normalizedProduct`
and `normalizedPositive` show that $b=kL-aR$ is positive when $d,a>0$
and satisfies $gb=da+ek$ and $4cab=dL+eR$.
With $c,H,J>0$, $d=H+im$ and $ms=4cdH+1$, `excludeOtherTest` rules out
$s\mid d+J$ if $J\le i$. Theorem `excludeFromOrder` derives this bound
from $2H<m$, $a+H=mJ$ and $a\le d$. These are conditional identities
and obstructions. They do not prove existence or any phase sum estimate.

For $de=p$, $Z+W=mv$, $4ZW=dm+eg$ and $gH=ZW$, `scaledCleared`
reduces the equation to the endpoint identity with $A=gv^2$.
With positive $p,Z,W,v$, `scaledDecomposition` proves the decomposition
with denominators $eZv,eWv,dH$. The two special cases `scaledFirst` and
`scaledSecond` give $Zv,Wv,pH$ for $4ZW=pm+g$ and $pZv,pWv,H$ for
$4ZW=pg+m$. For primes $p\equiv1\pmod4$, `orderedScaled` takes
$g\mid ZW$ in place of a supplied quotient and proves the ordered target.

## Simultaneous nonsquares modulo 11 and 17

[CoverElevenSeventeen](CoverElevenSeventeen.lean) proves `orderedOfLegendre`.
Every prime in the six unit-square classes modulo 840 with Legendre symbols
$-1$ at both 11 and 17 satisfies the ordered rational target.
The theorem `orderedOfNonsquares` uses the absence of square roots instead.
Both proofs cover all such primes without a size threshold.

The kernel checks a list of 31 certificates on the lifts of the six base
classes modulo 280 to modulus $52360=280\cdot11\cdot17$.
The proof lifts each certificate to the full arithmetic progression.
The lemma `orderedOfComplement` turns a divisor $w\mid t^2$ with
$4t-d\mid4w+e$ into the ordered target under its positivity and coprimality
hypotheses. The branch with a square at either prime is outside this result.

## Simultaneous nonsquares modulo 13 and 17

[CoverThirteenSeventeen](CoverThirteenSeventeen.lean) proves the ordered
target for the same six classes under negative Legendre symbols at 13
and 17. It lifts by factors $17,13,11,2$ and leaves $4,4,2,0$ residue
classes for further testing at the respective stages. At the third stage
primality excludes the zero residue modulo 11. The two additional tests
use an actual square divisor at $t=(p+h)/4$. For instance `pairedMultiples`
uses $n\mid t^2$ and $h\mid t+n$ to obtain the remaining denominators
$p(t+n)/h$ and $p(t+t^2/n)/h$ under the stated coprimality hypothesis.

The theorem `ErdosStraus.ThirteenSeventeen.orderedOfEither` combines the two
verified branches. It requires a nonsquare modulo 17 and a nonsquare modulo
at least one of 11 and 13, together with primality and the six-class condition.

## Transferring a solution between inputs

[PrimeTransfer](PrimeTransfer.lean) gives two sufficient tests for a prime
$p\equiv1\pmod4$. The source input $q$ is prime and all parameters are positive.
Both tests require $q\mid pb+a$.

* `firstToSecondOfBalance` takes $4kabt=q(a+b)+t$ and $(a+b)/t\mid p-1$.
  The theorem `firstSource` proves $t<q$, exact division $B=(a+b)/t$,
  $qB+1=4kab$ and $\gcd(q,B)=1$.
* `secondToFirst` takes $q>2$, $4fabu=a+b+qu$ and $4fu\mid p-1$.
  The source bounds imply both $\gcd(q,b)=1$ and $\gcd(q,4fu)=1$.

Each test implies the ordered rational target. Neither requires $p>q$.
The theorems `firstToSecondAt` and `secondToFirstAt` also work with the
full divisibility conditions when the source modulus is composite.
The first test uses `sourceNotDvd`, which rules out $q\mid B$ by the
positive integer descent `noPositivePair` on
$(x+y)^2+4K=4K sxy$ for $K>0$ and $s\ge3$.
These results do not guarantee a source satisfying the congruences for every $p$.

## Same-pattern descent and lifting

[SourceLift](SourceLift.lean) uses a positive parameter row with
$a+d=bs$ and either $4cad=ps+1$ or $4cad=p+s$. The lemma
`Row.solution` constructs a positive decomposition from such a row.

* For a prime $p$ with $p\equiv1\bmod 8$ and $p\equiv1\bmod 3$,
  `smallerOrBoundary` starts with a row satisfying $a<d$ and $s>1$.
  It gives a compatible source $1<q<p/2$, $q\equiv1\bmod 4$, or the
  first-pattern boundary $b=1$, $4cad=p(a+d)+1$. When $b\ge2$,
  `descend` retains the stronger inequality $bq<p$.
* The three periods for $p-q$ are $4ca$, $4cas$, and $4(4cab-1)$
  in their respective lifting rules. A source can be composite.
  The theorem `orderedOfSmaller` turns a matching source into
  the ordered rational target at a prime congruent to one modulo four.

The descent assumes a parameter row. It does not establish the existence
of a matching smaller row for an arbitrary prescribed prime.

## Reaching a prescribed prime

[Arrival](Arrival.lean) proves that $At=L^2+cy^2$, $2La=tz+y$ and
$\gcd(L,t)=1$ imply $t\mid 4ca^2+1$. Under the positivity hypotheses
and $p+t=4cW$, writing $a=mr$ and $W=mV$ reduces the exact lift to
$r\mid V$. The lemmas `orderedOfHit` and `smallerOfHit` use this
divisibility to produce the ordered target and, given an admissible
smaller input, a source witness. Producing the divisibility for every
prime remains open.

[TernaryArrival](TernaryArrival.lean) proves the algebraic steps for a primitive
representation of the shift $t$ by a binary form with Gram determinant $c$.
`splitShift` factors the ternary identity in the two coordinates $U-DZ$ and
$U+DZ$. Given a factorization $p+t=4cmV$ with $1<t<m$ and $2t<V$,
`smallerOfPrimitive` produces a reduced root $0<r<t$ and a solution row
at $1<q<p/2$ for a prime $p$ congruent to one modulo four. The condition
$r\mid V$ suffices to reach the ordered target. The representation count
and the existence of a divisor hit remain outside this formalization.

The theorem `orderedOfPairedRoots` also gives the ordered target when two
congruent representatives $u,v$ of a root of $4cm^2r^2+1$ modulo $t$
satisfy $uv\mid cV^2$. Neither representative needs to divide $V$ separately.

[DonorHeight](DonorHeight.lean) constructs a decomposition at $N=dnm$
with $vw=YNu$ and $Y=dfa^2$. For any source with such an integral label,
the identity $(u+v)(u+w)=(4Y+1)u^2$ permits testing a transfer using only
the denominators. For $0<h<p$ and $p+h=4x$, the tests $Y\mid x^2$ and
$h\mid4Y+1$ imply the ordered target for a prime congruent to one modulo four.
The file proves no claim about the frequency of compatible sources.

[QuadraticDescent](QuadraticDescent.lean) proves a strict decrease above the
square-root threshold and a bound at a stopping point. Two recovery rules
give decompositions from the stated integer witnesses. A pair of identities
over the integers allows signed coordinates in the two quadratic forms.
The existence of a successful witness and the count of smaller inputs
are outside the scope of this file.

[FiveTransfers](FiveTransfers.lean) reconstructs a decomposition from any
of five divisor tests. [FiveEquivalence](FiveEquivalence.lean) proves the
converse at a specified first denominator, then proves equivalence at a
prime and for the full upstream target. Each test uses a pair of positive
integers with `4*(r*s)^3 < p^2`. Existence of a passing pair for every
prime congruent to one modulo four remains open.

[TriangleTransfer](TriangleTransfer.lean) checks the three-factor source
identity, invariance under a shear and the recovery of denominators from
a determinant identity with the required divisibility witnesses.

The short-shift lemmas deduce a unique multiplier from a strict size
bound and reconstruct denominators from the remaining divisibility test.
The matrix argument excluding equal shifts and the analytic estimates
for the shared factor are separate from these proofs.

[AffineLines](AffineLines.lean) verifies the arithmetic behind the parallel
line count for three unit fractions. It checks the affine congruence and
spacing, the extra divisor in the linear expression, recovery on a line
with zero constant and the bound of two intersections with a nonzero
product curve. The choice of a short vector and the asymptotic estimates
are outside the scope of the module.

[DivisorRigidity](DivisorRigidity.lean) uses Vieta descent to prove that
distinct divisors `d,e` of `N > 1` satisfy `d * e = N` whenever `N - 1`
divides their squared difference. If `N - 1` divides `M^2`, each residue
class modulo `M` therefore contains at most two divisors of `N`. The
divisors with square at most `N` have distinct residues. This gives a
uniqueness test and leaves existence in a specified class open.

[PellBridge](PellBridge.lean) reconstructs both denominator patterns from
the equations `c e L² = f M² + δ` and `e f (u M)² = c t² + ε` when `u ∣ L`.
For a prime `p ≡ 1 (mod 4)`, take `(δ, ε)` in either order of `(p, 1)`,
`c` squarefree, `e ≡ 3 (mod 4)` and `u` odd. The theorem
`orderedOfQuadratics` proves the ordered rational conclusion at that
prime. The proof derives the parity and positivity needed to recover the
integer factors. Conversely, any ordered decomposition yields such data
with all three coefficients squarefree. The theorems
`orderedIffQuadratics` and `upstreamIffQuadratics` give the pointwise
and universal equivalences. Existence of suitable quadratic data for
every prime on this branch remains open.

[PellIncidence](PellIncidence.lean) puts both patterns into the same
two equations `e F R² = B S² + 1` and `e B V² = F W² + p`. The four
coordinates are positive, `e, F, B` are squarefree and `e ≡ 3 (mod 4)`.
The additional requirement is that `g = gcd(R, V)` is odd and either
`R = g W` or `V = g S`. Theorems `orderedIffIncidence` and
`upstreamIffIncidence` check both directions for one prime and for
the full target, respectively. They do not establish existence.

[PellDivisibility](PellDivisibility.lean) gives an independent sufficient
test for the same two equations. If `e ≡ 3 (mod 4)`, `W ∣ R` and `S ∣ V`,
then `ofDivisibilities` constructs a positive decomposition for any
positive input. This test needs no squarefreeness or gcd assumption.
It follows from `ofPolynomial` for `m n X = p + n + X` when at least
one of `m, n, X, m n - 1, m X - 1` is divisible by four.
`orderedOfDivisibilities` and `orderedOfPolynomial` give the ordered
rational conclusion at a prime congruent to one modulo four.
`upstreamOfPolynomial` leaves the existence of a polynomial certificate
at every such prime as a hypothesis.

[ContinuantTransfer](ContinuantTransfer.lean) uses adjacent tail values
`T, z` with `m T = Y + z` and `4 c Y = δ T + ε`. For the two orders of
`(p, 1)`, the condition `z ∣ ε c m² T` gives a third integer denominator.
If `X z = T + q`, the test can use `q` in place of `T`. Theorems
`orderedIffTail` and `upstreamIffTail` verify the converse with free
tail values. No bound on the length of an expansion is asserted.

[ContinuantSign](ContinuantSign.lean) proves that for a prime
`p ≡ 1 (mod 4)` and `m n X = p + n + X`, the five divisibility
alternatives above hold exactly when the Jacobi symbol of `m n - 1`
modulo `p` is negative. The proof of `signIff` uses mathlib's quadratic
reciprocity for odd composite denominators as well as primes.
`orderedOfSign` proves the ordered rational conclusion from that sign.
`upstreamOfNegativeSigns` explicitly assumes the remaining existence step.

The five alternatives and their Jacobi sign test have a public precedent in
[pasky's Theorem 4.5](https://github.com/pasky/erdos-straus/blob/0421c518db074e47580d6bcfcd2d5f2c0c8d274a/DEDEKIND_ES.md#L130-L154).
For the three-entry continued fraction in that statement, its `(t,u,v)`
correspond to `(m,n,X)` here, and its numerator is our `p`. The two
statements have different domains. The local theorem assumes primality
and the polynomial identity, with no requirement that all three entries
be at least two.

[ShortNegativeFraction](ShortNegativeFraction.lean) reduces that supply
to one integer `2 ≤ q < p` with Jacobi symbol `-1` modulo `p` and
`q - p % q ∣ q + 1`. The theorem `tripleIffShort` handles entries
equal to one and proves both directions. The bounded condition implies
the ordered conclusion by `orderedOfShort`. Its existence on every
prime in the branch is the hypothesis of `upstreamOfShort`.

[SeparationCore](SeparationCore.lean) proves an integer obstruction used
in the companion note on short witnesses. For integers with
`c,x,y,u > 0` and `H > 3c + 1`, the hypotheses
`aH + bu = 1`, `xy = Hu + 1`, `H ∣ x + c` and `u ∣ x + 1` are inconsistent.
The declaration `ErdosStraus.SeparationCore.exclude` takes this system
as input. Constructing the primes and deriving the system from either
kind of witness are separate arguments in the note.

For `p + r = X q` and `q + s = m r`, the same module also checks
transfers with a variable second remainder. A quadratic residue `s`
dividing `m` can be absorbed into the first quotient. When `X = 4 c`,
the divisibility `s ∣ c m²` suffices directly. For `p ≡ 1 (mod 8)` and
a negative Jacobi symbol at `q`, `ofRemainderTwo` covers `s = 2` whenever
`4 ∣ X` or `2 ∣ m`. More generally, `ofTwiceOddRemainder` allows
`X = 4 c` and `s = 2 d` for any odd quadratic residue `d` dividing
`c m²`. Reciprocity supplies the extra factor of two. Without any
sign assumption, `ofJointSupport` also allows `4 ∣ X s` and
`4 s ∣ X m²`, sharing the factor of four across entries.

[NonresidueDescent](NonresidueDescent.lean) constructs a row
`p + s = q L`, `p i + 1 = q A`, `s i = q b + 1` at every nonresidue
`q`, with `0 < s,i < q`. Multiplying by a factor `d` of positive
sign from `L` or `A` gives the new defect as the unique residue of
`b/d` modulo `s` or `i`. If a row exceeds the prime, the row at
`A < p` has strictly smaller defect. A common factor of `b` and `L`
greater than one gives an unconditional descent for positive `b`.
For `q = Q d` with `d > 1` of positive sign, division by `d` lowers
the defect exactly when `d (s mod Q) (i mod Q) ≤ s i`. Inversion at
`A` for a bounded row inverts the defect modulo `i`.
`upstreamOfCore` requires further descents only for bounded rows
stable under these last two operations, with `gcd(b, L) = 1` and
`1 < b` below the least nonresidue. That hypothesis remains open.

`shortIffPrime` reduces the complete short-fraction test to bases
`q` that are nonresidue primes. A multiplier either succeeds in one
of their two tables or supplies a positive-sign row whose defect
and common quotient factor are both exactly `q`. In the second
case, `crossCost` shows that for the multiplier `d` we must have
`d > q gcd(d, L) gcd(d, A)`. This is a criterion for short fractions,
which give a sufficient condition for the original conjecture.

[ReducedDefect](ReducedDefect.lean) constructs Type II denominators
whenever `4 ∣ z`, `4 z ∣ (q + 1)²`, and `q` divides either `p + z`
or `p z + 1`. The endpoint may exceed the modulus. If `M ∣ z`
and `4 z ∣ M²`, the defect can first be reduced modulo `M`.
A factor of the corresponding quotient in that residue class
gives the ordered target. Any nontrivial common factor with the
reduced defect lowers it, with no prior quadratic-sign restriction.

[EndpointDescent](EndpointDescent.lean) folds either side of the inverse
table to an endpoint less than half the original size. After the
inverse and quotient checks, `descent` carries both success and
failure to the specified smaller test. Two congruences give a second
exact criterion in `paired`. The theorem `orderedOfPair` recovers
the ordered target from them. A decomposition at an unrelated
endpoint of the smaller input does not by itself lift.

[ReducedSign](ReducedSign.lean) proves the Jacobi identity
`(q/p) (-z/R) = -1` at a reduced defect `R`. When `p ≡ 1 (mod 12)`,
a nonresidue at defect three succeeds unless `3 ∣ q`. In particular,
`primeThree` only needs a nonresidue prime `q` dividing one of the two
endpoint expressions and the relaxed condition `4 z ∣ (3 q + 1)²`,
with `4 ∣ z` as before. At defect five the module proves a further
criterion distinguishing the two possible endpoint residues.

[Reblock](Reblock.lean) checks transfers from a supplied smaller input
`q` to a prime `p ≡ 1 (mod 4)`. In the first pattern, `orderedOfSwap`
exchanges the two shifts when `4ca` divides `pq − 1`.
`orderedOfEndpoints` keeps both endpoints for either pattern when
`4ad` divides `p − q` or `pq − 1`. In `orderedFirstMissingPrime`,
one prime occurrence of `cad` may be missing from either period after
division by four. Each theorem gives the ordered target under its
divisibility hypotheses. Existence of a compatible row remains open.

[ExternalMultiplier](ExternalMultiplier.lean) proves that
`s = i + e`, `s*i = e*q + 1`, `K = q + 2*s`, `L + 1 = K*X`,
`p + s = L*q` and `4 ∣ X` give a short witness `q*K` at a prime
`p ≡ 1 (mod 4)`. The exact first remainder is `s + q`.
`ordered` deduces the strictly ordered target. The existence of these
parameters and the sieve estimates in the research notes are outside
the scope of this proof.

[LiftSpacing](LiftSpacing.lean) proves the spacing bound for distinct
middle quotients `A` and `B`. Under the two original divisibilities,
`gcdBound` retains the common factor of the removed parts. For positive
lift indices `u,w`, `liftSpacing` gives `2*q*(u*w) < t*z`.
For two different fractions in the relevant interval with denominators
at most their maximum \`J\`, \`intervalSpacing\` gives
\`2*q ≤ (J-1)*(J-2)\`. These bounds do not assert that any lift exists.

[FixedRowThree](FixedRowThree.lean) encodes a pair of positive labels in
an explicit source decomposition at shift three. For prime `p` with
`gcd(a*k,p*k+a) = 1`, `fixedRatioIff` proves that a decomposition with
two denominators in ratio `p*k : a` exists exactly when some divisor of
`p*k+a` is congruent to `-p` or `-1` modulo `4*a*k`. The ordered target
follows from either test when `p % 4 = 1`. This module does not prove
that any given prime has a successful pair of labels.

[RatioExchange](RatioExchange.lean) rewrites both congruence tests as
integer equations for `p*k : 1` and shows how a divisor `Q` of `p*k+1`
can be reused for the ratio `p*m : a`. For `k % 4 = 3` and `k < Q`,
`secondMoveIff` parametrizes all new hits at `-1` by `0 < t < a`,
`r % 4 = 3`, `m = a*r+t`, `k = 4*c*m*t+r` and `Q+1 = 4*c*a*m`,
with `c > 0`. The bound `12*c*Q+4*c*k ≤ (k−3)²` is an equality
exactly when `m = 3*a+1`. At `-p`, a new hit requires `Q ≤ p` if
`k² ≤ p`. Finding a compatible divisor for every prime remains open.

[NormFive](NormFive.lean) and [NormSeventeen](NormSeventeen.lean)
derive `OrderedTarget p` for a prime `p % 4 = 1` represented by
`x^2 = p + D*y^2` with positive `y` dividing `x+1`, for `D = 5` and
`D = 17` respectively. The quotient determines a signed shift.
The proofs construct positive denominators and establish the strictly
ordered identity in the rationals. They do not assert that every prime
has a representation satisfying this divisibility condition.

[InverseRowSquare](InverseRowSquare.lean) proves the inverse row
construction from `s*i = b*h+1`, `h*L = p+s`, `R+b = i*L` and
the divisibilities `4 ∣ p+s`, `4 ∣ p*i+1`, `4*b ∣ h*L^2`.
The middle denominator is `h*L*R/(4*b)`. The theorem
`orderedDoubleNegative` applies it to primes congruent to
209577601 or 2231917921 modulo 3149546400 that are also 1 modulo
243. It does not settle the two progressions in full.

[DivisorGrowth](DivisorGrowth.lean) proves a finite set growth bound
under a missing translate. If adjoining gS to S gives U and the
d-th translate of U misses U, then d times the size of S is at most
(d−1) times the size of U. The theorem `orderedOfResidueOverlap`
uses the contrapositive with residues of actual divisors when the
d-th power of g is −1. It does not assert that a suitable row exists.

[CrossShiftCarry](CrossShiftCarry.lean) derives integer quotients from a
common divisor of two shifted factors and a Type II auxiliary integer.
It proves the first two elimination identities and parity bounds for
the shifts 32 and 64. It also verifies a further square identity and
factorization, with an odd nonzero multiple in the original case. The
last section checks two product identities and a second divisibility
argument with an explicit quotient.
The later asymptotic estimates are outside this formalization.

[QuotientHit](QuotientHit.lean) lifts a quotient group match to
actual divisors and then to ordered denominators for either row.
Ratios of two divisors of the same block can cover a kernel even
when neither divisor alone ranges over the whole kernel. More than
half of a single fiber suffices. The result does not assert that
each prime admits the required match.

[FiveParity](FiveParity.lean) proves a collision lemma for subset
sums in a cyclic group of prime order with an auxiliary additive
coordinate. For the modulus 7775 it uses five independent blocks,
one with odd color, and explicit divisor ratios of 72072. Common
indices cancel before the blocks are charged. The conclusion is an
ordered solution whenever the required blocks occur.

[ShiftedCarry](ShiftedCarry.lean) changes the first denominator and
retains a specified factor of the original denominator in a new one.
It verifies the construction from a split on the two sides of the
prime and from a factorization of the original denominator alone.
For the shift 7775 the square condition reduces to a divisibility
test modulo 1555. Existence of an admissible split remains open.

[MultiplicityWindow](MultiplicityWindow.lean) gives the exact signed
ratios of equal residue labels and a single merged complement. It
also proves the six additional tests when a second block is chosen
and converts any resulting hit to ordered denominators. The finite
search over residue multisets is separate from this formalization.

## The shift 143

[Row143](Row143.lean) proves a restriction on every divisor of `V` when `p + 143 = 144 * V` and `p % 143 = 90`. If the divisor-pair construction fails, any list of factors of product dividing `V`, each different from one modulo 143, has length at most four. At length four the sorted residues are 37, 37, 58 and 72. Repetitions and composite factors are allowed. The module includes the implication to `OrderedTarget` for both specified progressions. The sharper list of 15 patterns using all signed ratios is a separate finite argument.

## The multiplier 27

[Row27](Row27.lean) handles `27 * p + 1 = 572 * Y`. It proves the equivalence between missing the specified Type I construction and restricting the divisors of `Y` modulo 27. The same restriction has an equivalent prime factor budget. Six nonidentity factors suffice even when the remaining cofactor is unknown. Other results identify the Jacobi signs, bound their negative multiplicity, and prove coprimality with seven other quotients. These statements concern a specified construction and its implications for `OrderedTarget`.

## Compressing a divisor set by its periods

[PeriodCompression](PeriodCompression.lean) proves that deleting the steps that do not enlarge the current subset-product set preserves the final set, every term outside its stabilizer, and the total product modulo the stabilizer. It also proves a cardinality bound and exact reconstruction starting with the stabilizer. These results are valid in any commutative group. The tables for the two specific moduli are checked separately.

## Quartic norm identities

[QuarticCore](QuarticCore.lean) proves the polynomial norm identities, a bound by a positive definite quadratic form squared, and the normalization of a short nonzero representative. `exactOfEllipsoid` turns a lattice point satisfying the indicated bound into an exact primitive norm at the same modular root. It takes the existence of that point as a hypothesis.

## Short vectors from a finite box

[QuarticExistence.lean](QuarticExistence.lean) proves, in the
`ErdosStraus.QuarticCore` namespace, an unconditional short-vector result
for any modular evaluation point. It uses a finite variance inequality on
the fibers of a coloring of integer boxes. The theorem `exactOfRoot`
combines it with the norm descent for any positive modulus congruent to
1 or 15 modulo 16 and a root of the quartic. It gives norm equal to the
modulus and three coprimality statements, with no prescribed short vector
as input. It does not assert an Egyptian fraction decomposition.

## A pointwise test for the second type

[HarmonicWindow.lean](HarmonicWindow.lean) derives a common integer
index from the cleared-denominator equation, handles the indices 1
and 2 by exact factor-pair tests, and proves an adjustable interval
for the smaller multiplier of the prime. At length one,
`improvedFirstIff` and `firstClassification` give an exact divisibility
criterion and uniqueness at the specified ordinary denominator.
`orderedOfFirst` converts a passing test to ordered denominators.
No assertion of a passing row for every prime is used.

## A moving divisor in two shifts

[MinusNine.lean](MinusNine.lean) turns a positive divisor of
`3 * p + 16` into ordered denominators under an explicit test on
`p - 9`. The file proves equivalent cofactor and neighboring-row tests,
the smaller source construction, and an exact criterion for the
second-type test at any fixed divisor, including the exceptional divisor
23. These implications do not use primality. They leave the existence
of a passing divisor open.

## Partial factors in the minus-nine construction

[PartialCarry](PartialCarry.lean) allows any retained common factor of the two shifts. It proves both square-divisibility tests, recovers ordered denominators, and tracks the endpoint congruences, including a zero endpoint. The hit tests remain conditional.

## Pointwise differences for the first type

[AnchorDifference](AnchorDifference.lean) derives divisibility of the difference code, injectivity at an anchor, and a finite divisor-sum bound for any sample of positive points satisfying the two displayed equations in that file. The bound includes the cost of one reference point per occupied first coordinate. No lower bound is assumed or proved.

## Differences for a general rational number

[GeneralAnchor](GeneralAnchor.lean) proves the line identity, the divisor and quadratic constraints, and the counting estimates inside one coordinate strip. A reference point only needs to satisfy linear congruences. The file works with the arithmetic parameters and makes no asymptotic or algorithmic assumption.

## From the rational identity to relative gcds

[RelativeGCD](RelativeGCD.lean) reduces the input fraction, derives the canonical factorization by elementary divisibility, and recovers all three denominators. It verifies the order, identities and size bounds used in the difference argument, including for repeated denominators.

## A finite bound for all three-term representations

[FiniteFractionCount](FiniteFractionCount.lean) combines the relative gcds, the two direct factorizations and the strip estimates. It proves finiteness and an explicit upper bound for the number of sorted triples, with repeated denominators allowed. The function `tau` here is the maximum divisor count up to a stated polynomial cutoff.

## Uniform square-root bound for three unit fractions

The theorem [`ErdosStraus.FractionPowerBound.rationalUniform`](FractionPowerBound.lean) states the result directly for the set of triples satisfying the rational equation. For every positive integer `k` a constant independent of `m` and `n` bounds its cardinality by the integer-power inequality `F^(2*k) * m^k ≤ C * n^(k+1)`. This implies the usual square-root bound up to any fixed subpower loss. It says nothing about positivity or algorithmic complexity.

## Vieta descent at a shared endpoint

[EndpointVieta](EndpointVieta.lean) proves the signed descent and its consequence for two distinct divisors at one Type II endpoint. The divisors are one modulus apart after division by their gcd. The larger multipliers are separated by exactly the input denominator times that gcd. The sharpness construction via primes in progressions is separate.

## Four-term elimination

[FourElimination.lean](FourElimination.lean) verifies integer lemmas used in the four-term counting argument. These include the nonvertical line estimate with its degenerate cases, the three-point congruence and factorization, a modular determinant test after rescaling, and bounds for the associated finite fibers. The asymptotic estimates and the count for general numbers of summands remain paper arguments.

## Two equal partial sums

[WeightedCompletion.lean](WeightedCompletion.lean) proves a signed Vieta descent for two distinct completions. A reduced remainder with numerator less than the target numerator must be a unit fraction. Alternatively, a strict product bound on the two integer errors guarantees completion. For a prime congruent to one modulo four, both criteria yield an ordered solution. Existence of a qualifying pair remains open.

## Contributing

Open an issue to discuss a precise statement, or create a branch and a pull request for a proof. State the hypotheses explicitly and link to a source when a lemma depends on a published result. All repository text, including comments, issues and pull requests, is in English.
