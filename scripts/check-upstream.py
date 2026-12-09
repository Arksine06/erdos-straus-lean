"""Type-check the pinned conjecture signature independently of its proof body."""

import hashlib
import json
import re
import subprocess
import tomllib
import urllib.request
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REVISION = "28503fd490f4419ab2301b0503d9223ed764ef8a"
BASE = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{REVISION}/"
PROBLEM = "FormalConjectures/ErdosProblems/242.lean"
PROBLEM_BLOB = "f93a77af08b67f0a98d51f624dec45ec7bbb1e96"


def fetch(path):
    with urllib.request.urlopen(BASE + path, timeout=60) as response:
        return response.read()


def mathlib_rev(manifest):
    return next(pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib")


def main():
    source = fetch(PROBLEM)
    blob = b"blob " + str(len(source)).encode() + b"\0" + source
    if hashlib.sha1(blob).hexdigest() != PROBLEM_BLOB:
        raise SystemExit("The conjecture source differs from the pinned Git blob.")
    if fetch("lean-toolchain").decode().strip() != (ROOT / "lean-toolchain").read_text().strip():
        raise SystemExit("The project and the upstream problem use different Lean versions.")
    pinned_mathlib = mathlib_rev(json.loads(fetch("lake-manifest.json")))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    project = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    project_mathlib = next(pkg for pkg in project["require"] if pkg["name"] == "mathlib")
    if mathlib_rev(manifest) != pinned_mathlib or project_mathlib["rev"] != pinned_mathlib:
        raise SystemExit("The project and the upstream problem use different mathlib revisions.")

    match = re.search(
        r"^theorem erdos_242 (?P<binders>[^\n]+?) :\s*\n"
        r"(?P<body>.*?) := by\s*\n",
        source.decode("utf-8"), re.MULTILINE | re.DOTALL,
    )
    if match is None:
        raise SystemExit("The conjecture declaration could not be extracted.")
    check = (
        "import UpstreamTarget\nimport UpstreamCharacters\n"
        "import FullNorm\nimport NormProjection\nimport NormBudget\nimport ResidueSign\nimport TwoArmSieve\n"
        "import SignBalance\nimport CyclicDivisorBlock\nimport DivisorFiber\nimport SingletonGluing\n"
        "import SquarePeriod\n"
        # Preserve the source's binder name even when its proof is unused in the body.
        "set_option linter.unusedVariables false in\n"
        f"private def PinnedStatement : Prop := ∀ {match['binders']},\n{match['body']}\n"
        "example : PinnedStatement ↔ (∀ n : ℕ, 2 < n → "
        "ErdosStraus.Upstream.OrderedTarget n) := Iff.rfl\n"
        "#print axioms ErdosStraus.Upstream.orderedTargetIffPrimeBranch\n"
        "#print axioms ErdosStraus.Character.jacobi253_eq_mathlib\n"
        "#print axioms ErdosStraus.Character.doubleNegativeStandard\n"
        "#print axioms ErdosStraus.Norm.fromSingleDivisorBudget\n"
        "#print axioms ErdosStraus.Norm.fullNormStrictGain\n"
        "#print axioms ErdosStraus.Projection.projectedNormPair\n"
        "#print axioms ErdosStraus.Projection.shortQuotientsDistinct\n"
        "#print axioms ErdosStraus.Norm.anySplitIffSquare\n"
        "#print axioms ErdosStraus.Norm.denominatorsIndependentOfSplit\n"
        "#print axioms ErdosStraus.Norm.decompositionOfSquareBudget\n"
        "#print axioms ErdosStraus.Norm.projectedSquareBudget\n"
        "#print axioms ErdosStraus.Norm.projectedCoprimeSquareBudget\n"
        "#print axioms ErdosStraus.Norm.squareBudgetKernel\n"
        "#print axioms ErdosStraus.Norm.singlePrimeBudget\n"
        "#print axioms ErdosStraus.Norm.normFromDecomposition\n"
        "#print axioms ErdosStraus.Norm.projectedSquareStrictGain\n"
        "#print axioms ErdosStraus.SignBalance.afterDeletion\n"
        "#print axioms ErdosStraus.SignBalance.numericalMargin\n"
        "#print axioms ErdosStraus.SignBalance.jointDeletion\n"
        "#print axioms ErdosStraus.SignBalance.recovered_nonneg\n"
        "#print axioms ErdosStraus.SignBalance.exactRecovery\n"
        "#print axioms ErdosStraus.SignBalance.sumRecordBudget\n"
        "#print axioms ErdosStraus.DivisorBlock.enlargeStabilizer\n"
        "#print axioms ErdosStraus.DivisorBlock.enlargeByQuotientOrder\n"
        "#print axioms ErdosStraus.DivisorBlock.targetRepresented\n"
        "#print axioms ErdosStraus.DivisorBlock.periodPersists\n"
        "#print axioms ErdosStraus.DivisorBlock.imageSubproducts\n"
        "#print axioms ErdosStraus.DivisorBlock.countMovingSteps\n"
        "#print axioms ErdosStraus.DivisorBlock.missingTargetStepBound\n"
        "#print axioms ErdosStraus.DivisorBlock.missingTargetStabilizerBound\n"
        "#print axioms ErdosStraus.DivisorFiber.liftByChoices\n"
        "#print axioms ErdosStraus.DivisorFiber.divisorInFiber\n"
        "#print axioms ErdosStraus.DivisorFiber.threeChoiceGrowth\n"
        "#print axioms ErdosStraus.DivisorFiber.allDigits\n"
        "#print axioms ErdosStraus.SingletonGluing.compatiblePair\n"
        "#print axioms ErdosStraus.SingletonGluing.overlapIdentity\n"
        "#print axioms ErdosStraus.SingletonGluing.xorProduct\n"
        "#print axioms ErdosStraus.SingletonGluing.exactDivisorOfNeutralOverlap\n"
        "#print axioms ErdosStraus.SingletonGluing.exactQuotientDivisor\n"
        "#print axioms ErdosStraus.PeriodLift.armIdentity\n"
        "#print axioms ErdosStraus.PeriodLift.armProducts\n"
        "#print axioms ErdosStraus.PeriodLift.fromPeriod\n"
        "#print axioms ErdosStraus.PeriodLift.fromComplementaryPeriod\n"
        "#print axioms ErdosStraus.PeriodLift.complementaryHeight\n"
        "#print axioms ErdosStraus.SquarePeriod.productDvdIff\n"
        "#print axioms ErdosStraus.SquarePeriod.squareDvdIff\n"
        "#print axioms ErdosStraus.SquarePeriod.decompositionIff\n"
        "#print axioms ErdosStraus.SquarePeriod.fromSquare\n"
        "#print axioms ErdosStraus.SquarePeriod.factorIdentity\n"
        "#print axioms ErdosStraus.SquarePeriod.complementaryFactor\n"
        "#print axioms ErdosStraus.SquarePeriod.fromNormDivisor\n"
        "#print axioms ErdosStraus.SquarePeriod.tableSum\n"
        "#print axioms ErdosStraus.SquarePeriod.tableDvdIff\n"
        "#print axioms ErdosStraus.SquarePeriod.fromTableQuotient\n"
        "#print axioms ErdosStraus.SquarePeriod.normTransfer\n"
        "#print axioms ErdosStraus.SquarePeriod.tableDvdIffNormPair\n"
        "#print axioms ErdosStraus.SquarePeriod.tableDvdIffNormOfCoprime\n"
        "#print axioms ErdosStraus.SquarePeriod.unitRootChoice\n"
        "#print axioms ErdosStraus.SquarePeriod.fixedFactorIff\n"
        "#print axioms ErdosStraus.SquarePeriod.fromFixedFactorPair\n"
        "#print axioms ErdosStraus.SquarePeriod.liftPrefixRoot\n"
        "#print axioms ErdosStraus.SquarePeriod.fixedBlockIffTerminal\n"
        "#print axioms ErdosStraus.SquarePeriod.threePrimeColorMatch\n"
        "#print axioms ErdosStraus.SquarePeriod.boundedExponentHit\n"
        "#print axioms ErdosStraus.SquarePeriod.squareQuotientPowerHit\n"
        "#print axioms ErdosStraus.SquarePeriod.sharedDivisorTerminalSpacing\n"
        "#print axioms ErdosStraus.SquarePeriod.negativeCofactorPrime\n"
        "#print axioms ErdosStraus.SquarePeriod.terminalCofactorHeight\n"
        "#print axioms ErdosStraus.SquarePeriod.oddCardIffFixedMem\n"
        "#print axioms ErdosStraus.SquarePeriod.uniqueSquareRootOfOddCard\n"
        "#print axioms ErdosStraus.SquarePeriod.oddReflectionCardIff\n"
        "#print axioms ErdosStraus.Residue.targetTablesIffHom\n"
        "#print axioms ErdosStraus.TwoArm.productModelLoss\n"
    )
    run = subprocess.run(
        ["lake", "env", "lean", "--stdin"], input=check, cwd=ROOT,
        capture_output=True, encoding="utf-8",
    )
    print(run.stdout, end="")
    print(run.stderr, end="")
    if run.returncode:
        raise SystemExit(run.returncode)
    if "sorryAx" in run.stdout or "Lean.ofReduceBool" in run.stdout:
        raise SystemExit("The reduction depends on a placeholder or native evaluation.")
    print(f"Checked the full conjecture type from {REVISION} and both dependency pins.")


if __name__ == "__main__":
    main()
