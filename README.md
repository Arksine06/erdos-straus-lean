# Erdos-Straus in Lean

This project checks individual lemmas for [Erdős problem 242](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/FormalConjectures/ErdosProblems/242.lean). The upstream statement asks for three strictly increasing positive denominators for every natural number greater than two. Its proof is open. The local `Decomposition` predicate records positivity and the cleared-denominator identity; the order lemmas below handle the additional condition.

## Build

Install Lean through [elan](https://lean-lang.org/install/). From the repository root, run `lake exe cache get` to fetch precompiled mathlib dependencies, then `lake build`. The **Check proofs** workflow runs on pushes and pull requests.

## Upstream references

The reference statement is [`Erdos242.erdos_242` in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/FormalConjectures/ErdosProblems/242.lean#L39-L43). The project uses the same [Lean version](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/lean-toolchain) and [mathlib revision](https://github.com/google-deepmind/formal-conjectures/blob/28503fd490f4419ab2301b0503d9223ed764ef8a/lake-manifest.json) as that snapshot. The standard symbols come from [mathlib's Jacobi symbol module](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/JacobiSymbol.lean).

After building, run `python scripts/check-upstream.py` with Python 3.11 or later. It retrieves the pinned problem, verifies its Git blob and the dependency versions, and passes the complete theorem signature to Lean. Lean checks definitional equality with the project target. Only the type is used. The upstream open proof is omitted.

## Checked statements

| Module | Statement |
| --- | --- |
| [UniversalGlue](UniversalGlue.lean) | A positive decomposition for a divisor gives a positive decomposition for any positive multiple. |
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

The ten-class theorem describes a lifting step. The accompanying decomposition theorem currently certifies two of its children. The six-class theorem classifies unit squares; a full reduction from general inputs would also require the decomposition identities covering the other classes.

The gluing theorems construct denominators once the hypotheses hold for the chosen input. Establishing that every input admits the required factors is the open existence step.

## Contributing

Open an issue to discuss a precise statement, or create a branch and a pull request for a proof. State the hypotheses explicitly and link to a source when a lemma depends on a published result. All repository text, including comments, issues and pull requests, is in English.
