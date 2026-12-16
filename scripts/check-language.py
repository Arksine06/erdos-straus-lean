"""Check Git paths and UTF-8 project text, or a standalone source export."""

import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
HAN = re.compile(
    r"[\u2e80-\u2fdf\u3007\u31c0-\u31ef\u3400-\u4dbf\u4e00-\u9fff"
    r"\uf900-\ufaff\U00020000-\U0002ffff\U00030000-\U000323af]"
)


def paths():
    if (ROOT / ".git").exists():
        tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        return [item.decode("utf-8") for item in tracked.split(b"\0") if item]
    # A source export may live below an unrelated working tree.
    return [
        path.relative_to(ROOT).as_posix()
        for entry in ROOT.iterdir()
        if entry.name not in {".lake", "__pycache__"}
        for path in ([entry] if entry.is_file() else entry.rglob("*"))
        if path.is_file() and "__pycache__" not in path.parts
    ]


def main():
    files = paths()
    if not files:
        raise SystemExit("No project files to check.")
    errors = []
    for name in files:
        if HAN.search(name):
            errors.append(f"{name}: path contains Han characters")
        contents = (ROOT / name).read_bytes()
        if b"\0" in contents:
            errors.append(f"{name}: expected a text file in the proof repository")
            continue
        for line_number, line in enumerate(contents.decode("utf-8-sig").splitlines(), 1):
            if HAN.search(line):
                errors.append(f"{name}:{line_number}: Han characters in project text")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked {len(files)} paths and UTF-8 text files for Han characters.")


if __name__ == "__main__":
    main()
