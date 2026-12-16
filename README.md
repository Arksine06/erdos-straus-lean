# Erdős–Straus in Lean 4

**Arksine** · Version 0.1.0 · [Citation](CITATION.cff)

This library formalizes reductions, sufficient conditions and obstructions for
[Erdős problem 242](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/FormalConjectures/ErdosProblems/242.lean#L39-L43).
The target asks whether every integer $n>2$ admits positive integers
$x<y<z$ with

$$
\frac{4}{n}=\frac{1}{x}+\frac{1}{y}+\frac{1}{z}.
$$

**The universal existence step remains open in this library.** The
[module guide](MODULES.md) describes all 91 source modules. The companion
research note is [Short continued fractions in the Erdős–Straus problem](https://github.com/Arksine06/erdos-straus/blob/main/papers/short-witnesses.md).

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

The companion note also studies how small a witness can be.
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
equality. It imports all 91 modules and checks axiom reports for 410
selected declarations, allowing only `propext`, `Classical.choice` and
`Quot.sound`. These reports cover the listed declarations. They cannot
validate an informal interpretation of the hypotheses.

The project uses AI-assisted research and formalization. Please cite
the relevant source for a mathematical claim and give the Lean
declaration name when reporting a discrepancy. Contributions and
discussions are in English.

## Licensing

Copyright © 2026 Arksine. The Lean source files, scripts and workflows are distributed under the [MIT License](LICENSE). The original documentation is licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.md). Third-party material retains its original terms.
