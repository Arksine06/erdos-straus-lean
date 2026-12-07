# Erdos-Straus in Lean

This project checks individual lemmas about expressing `4/n` as a sum of three positive unit fractions. The general existence conjecture remains open in this project.

## Build

Install Lean through [elan](https://lean-lang.org/install/) and run `lake build` from the repository root. The toolchain file pins the version. The **Check proofs** workflow runs on pushes and pull requests and reports the result for the corresponding commit.

## Checked statements

| Module | Statement |
| --- | --- |
| [UniversalGlue](UniversalGlue.lean) | A positive decomposition for a divisor gives a positive decomposition for any positive multiple. |
| [CoverWitness](CoverWitness.lean) | The squares of units modulo 840 have exactly six possible residues. Two classes modulo 629909280 lift to ten specified classes modulo 3149546400. Two of the lifted classes admit explicit positive decompositions for every input. |

The ten-class theorem describes a lifting step. The accompanying decomposition theorem currently certifies two of its children. The six-class theorem classifies unit squares; a full reduction from general inputs would also require the decomposition identities covering the other classes.

## Contributing

Open an issue to discuss a precise statement, or create a branch and a pull request for a proof. State the hypotheses explicitly and link to a source when a lemma depends on a published result. All repository text, including comments, issues and pull requests, is in English.
