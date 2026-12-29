# Erdős–Straus in Lean 4

**Arksine** · Version 0.4.0 · [Citation](CITATION.cff)

This library formalizes reductions, sufficient conditions and obstructions for
[Erdős problem 242](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/FormalConjectures/ErdosProblems/242.lean#L39-L43).
The target asks whether every integer $n>2$ admits positive integers
$x<y<z$ with

$$
\frac{4}{n}=\frac{1}{x}+\frac{1}{y}+\frac{1}{z}.
$$

**The universal existence step remains open in this library.** The
[module guide](MODULES.md) describes all 104 source modules. The
[research notes](https://github.com/Arksine06/erdos-straus/tree/v0.4.0)
give the paper arguments and the scope of the computations.

## Two solutions with the same first denominator

Fix a prime $p$ and natural numbers $x,H$ with $H+p=4x$ and $0<H<p$.
[ErdosStraus.ExactSpacing.characterize](ExactSpacing.lean) proves that
these two conditions are equivalent.

1. Some positive integer $w$ satisfies $4w\mid x$ and $H\mid 4w+1$.
2. There are two strictly ordered solutions $(x,y+t,z)$ and $(x,y,z+D)$
   with $t,D>0$ and $4tD=px$.

For example, take $p=73$, $x=20$ and $H=7$. The choice $w=5$ gives
$(20,220,4015)$ and $(20,219,4380)$. The two differences are $1$ and
$365$, and $4\cdot1\cdot365=73\cdot20$.

The proof recovers $D=pw$ and $x=4wt$ from a pair with these differences.
It does not guarantee such a pair for every prime. The
[companion note](https://github.com/Arksine06/erdos-straus/blob/v0.4.0/papers/paired-solutions.md)
also studies pairs with one solution of each type. For $p\equiv1\bmod24$
and $H^2\le2p$, the paper proves that their normalized product
$4tD/(px)$ equals $1$ or exceeds $16$. [GapBound](GapBound.lean) checks
the window estimate and the final integer inequality. The reduction from
the two solutions to that inequality remains a paper argument.

See the [module guide](MODULES.md#paired-solutions-in-v040) for the
earlier parametrization, the precise scope of the gap bound and two
separate tests involving exponents and Jacobi symbols.

## Signed sums and common divisors

Three modules accompany the [v0.3.0 notes](https://github.com/Arksine06/erdos-straus/tree/v0.3.0).

- [SignedGrowth](SignedGrowth.lean) proves bounds on the size of ordinary and signed subset sums, allowing repeated entries. The ordinary lower bound uses a distinguished first pair.
- [TernaryParity](TernaryParity.lean) tests when every input has an even number of nonzero evaluations under a family of maps to $\mathbb Z/3$.
- [CommonDivisor](CommonDivisor.lean) relates numerator scaling to divisibility of three strict denominators. It also proves a divisor test for exchanging a pair of denominators.

An earlier theorem, [FractionPowerBound.rationalUniform](FractionPowerBound.lean#L177-L190), bounds the full number of weakly ordered representations for **all** positive numerators and denominators. The [three-test argument](https://github.com/Arksine06/erdos-straus/blob/v0.3.0/papers/three-tests.md) uses it at numerator four, including for composite inputs.

The classification of supports, the formula for missing residues, rational descent, the one-place construction and the simultaneous failure theorem are paper arguments. For exact hypotheses see [the module guide](MODULES.md).

## Counting strict Type II triples

Fix a prime $p$. The two larger denominators are $pw<pz$ and the first
denominator $x$ is positive, smaller than $pw$ and coprime to $p$.
[Oriented](Oriented.lean) proves a bijection between these solutions and
positive pairs $(u,w)$ with

$$
4u<p,\qquad u\mid w^2,\qquad 4w-1\mid p+4u.
$$

The cutoff selects the smaller multiple. The declaration
`ErdosStraus.Oriented.equivalent` preserves $w$ and $xw=uz$.
The two sets may be empty. [Completion](Completion.lean) proves
$11x\le3p+9$ for each Type II solution when
$p\bmod840\in\{1,121,169,289,361,529\}$. Its theorem `six` characterizes
equality for the supplied solution.

The [counting note](https://github.com/Arksine06/erdos-straus/blob/v0.2.0/papers/type-ii.md)
derives the finite sum and discusses when equality is attained. These
deductions are outside the two Lean statements. The divisor conditions
and reconstruction already occur in
[Mizony and Gardes, §1.3 and equation (4)](https://math.univ-lyon1.fr/~mizony/SurErdos_Straus2.pdf#page=3).
See also [Elsholtz and Tao, Proposition 2.6](https://arxiv.org/pdf/1107.1010v6#page=14)
and the [prior-work comparison](https://github.com/Arksine06/erdos-straus/blob/v0.2.0/REFERENCES.md).
No priority claim is made.

## Follow one proof route

1. [UpstreamTarget](UpstreamTarget.lean) proves
   `orderedTargetIffPrimeBranch`. The target is equivalent to finding a
   positive decomposition, with no order condition, for every prime
   $p\equiv1\pmod 4$.
2. For such a prime, [ShortNegativeFraction](ShortNegativeFraction.lean)
   gives a sufficient test. Find $2\le q<p$ with Jacobi symbol
   $(q/p)=-1$ and $q-(p\bmod q)\mid q+1$. The theorem
   `tripleIffShort` relates this test to a three-entry determinant.
   The theorem `orderedOfShort` produces ordered denominators from a
   witness. The hypothesis of `upstreamOfShort` still requires a witness
   for every prime in the branch.
3. [ContinuantSign](ContinuantSign.lean) and
   [PellDivisibility](PellDivisibility.lean) explain the construction.
   The sign selects one of five divisibility conditions. This criterion
   appears in [pasky's Theorem 4.5](https://github.com/pasky/erdos-straus/blob/0421c518db074e47580d6bcfcd2d5f2c0c8d274a/DEDEKIND_ES.md#L130-L154)
   for length-three negative continued fractions. The Lean version uses
   the identity $mnX=p+n+X$ and permits entries equal to one.

The [continued fraction note](https://github.com/Arksine06/erdos-straus/blob/v0.3.0/papers/short-witnesses.md)
also studies how small a witness can be.
[SeparationCore](SeparationCore.lean) proves the contradiction in the
integer system at the end of its separation argument. The declaration
`ErdosStraus.SeparationCore.exclude` assumes the equations, divisibility
conditions, size bounds and a Bézout identity. The prime construction
and the reductions to that system remain paper arguments.

## Reproduce the checks

Install [elan](https://lean-lang.org/install/) and Python 3.11 or newer.
Run the following from the repository root with network access.

```sh
python scripts/check-language.py
lake exe cache get
lake build
python scripts/check-upstream.py
```

The [workflow](.github/workflows/check.yml) fetches only the required
mathlib imports. The project pins Lean 4.33.1 and
[mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
The [upstream check](scripts/check-upstream.py) verifies those pins and
the Git blob of the referenced problem. It extracts the theorem type,
omits the upstream proof body and checks the local target by definitional
equality. It imports all 104 modules and checks axiom reports for 490
selected declarations, allowing only `propext`, `Classical.choice` and
`Quot.sound`. These reports cover the listed declarations. They cannot
validate an informal interpretation of the hypotheses.

AI agents contributed to the ideas, derivations, Lean proofs, writing,
computations and separate review passes. These checks do not constitute
human peer review. Please cite
the relevant source for a mathematical claim and give the Lean
declaration name when reporting a discrepancy. Contributions and
discussions are in English.

## Licensing

Copyright © 2026 Arksine. The Lean source files, scripts and workflows are distributed under the [MIT License](LICENSE). The original documentation is licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.md). Third-party material retains its original terms.
