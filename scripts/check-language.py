"""Check tracked paths and UTF-8 project text for Han characters."""

import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
HAN = re.compile(
    r"[\u2e80-\u2fdf\u3007\u31c0-\u31ef\u3400-\u4dbf\u4e00-\u9fff"
    r"\uf900-\ufaff\U00020000-\U0002ffff\U00030000-\U000323af]"
)


def main():
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    errors = []
    for item in tracked.split(b"\0"):
        if not item:
            continue
        name = item.decode("utf-8")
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
    print("Tracked paths and project text passed the language check.")


if __name__ == "__main__":
    main()
