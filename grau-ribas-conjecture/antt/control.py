"""Ask AnTT to check the same proof against a false conclusion in a fresh tree."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys


def main(work: Path, antt: Path, name: str) -> None:
    bad = work / "negative"
    drafts = bad / "out/draft"
    shutil.copytree(work / "out/draft", drafts)
    path = drafts / "GrauRibas.CubeRoot.jsonl"
    rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
    (target,) = (row for row in rows if row.get("lean") == name)
    # Leave the proof term and every dependency intact.
    target["sig"], count = re.subn(r"(Nat-pow\s+)8\b", r"\g<1>7", target["sig"])
    if count != 1:
        raise SystemExit("Expected exactly one power of eight in the theorem type")
    path.write_text(
        "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows),
        encoding="utf-8",
    )

    check = antt / "mathlib/tools/check.py"
    with (bad / "verdict.txt").open("w", encoding="utf-8") as log:
        result = subprocess.run(
            [sys.executable, check, bad, antt, name], stdout=log, stderr=subprocess.STDOUT
        )
    if result.returncode != 1:
        raise SystemExit(f"Expected a proof rejection, got {result.returncode}. See {bad}")
    (row,) = (bad / "left-out.tsv").read_text(encoding="utf-8").splitlines()
    root, _, reason = row.split("\t", 2)
    if root != name or not reason.startswith("rejected TypeMismatch:"):
        raise SystemExit(f"Unexpected refusal: {row}")
    print(f"Negative control passed. AnTT rejected the powers-of-seven type for {root}.")
    print(reason)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
