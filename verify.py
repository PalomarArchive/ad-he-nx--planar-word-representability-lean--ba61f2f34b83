"""Build, audit, run the examples and replay the proof against its external dependencies."""

from pathlib import Path
import argparse
import os
import re
import subprocess
import sys


def check_sources():
    paths = [Path("PlanarWords.lean")]
    for folder in ("PlanarWords", "PaperLib"):
        paths.extend(sorted(Path(folder).rglob("*.lean")))
    sources = {".".join(p.with_suffix("").parts): p.read_text(encoding="utf-8") for p in paths}
    forbidden = re.compile(
        r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|"
        r"ofReduceBool|ofReduceNat|skipKernelTC)\b"
    )
    pending = ["PlanarWords"]
    seen = set()
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        source = sources[mod]
        hit = forbidden.search(source)
        if hit:
            sys.exit(f"Review {mod}, found {hit.group()!r}")
        imports = re.findall(
            r"(?m)^(?:(?:public|private|meta) )*import ((?:PlanarWords|PaperLib)\.[\w.]+)",
            source,
        )
        pending.extend(imports)
    unimported = sorted(set(sources) - seen)
    if unimported:
        sys.exit(f"Unimported proof modules {unimported}")
    print(f"Checked {len(seen)} local Lean files including the import root.", flush=True)
    return sorted(seen)


def check_axioms(output):
    expected = re.findall(r"(?m)^#print axioms (\S+)", Path("Audit.lean").read_text(encoding="utf-8"))
    found = []
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in re.sub(r",\n +", ", ", output).splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if not match:
            plain = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if plain:
                found.append(plain[1])
                continue
            if line.strip():
                sys.exit(f"Unexpected audit output {line!r}")
            continue
        found.append(match[1])
        extra = set(filter(None, map(str.strip, match[2].split(",")))) - allowed
        if extra:
            sys.exit(f"Disallowed dependencies for {match[1]} {sorted(extra)}")
    if len(expected) < 100 or found != expected or len(set(found)) != len(found):
        sys.exit("The list of audited declarations is incomplete or inconsistent.")
    print(f"All {len(found)} audited declarations use only standard Lean axioms.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on each module separately")
    opts = parser.parse_args()
    os.chdir(Path(__file__).resolve().parent)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    modules = check_sources()
    subprocess.run(["lake", "build", "PlanarWords"], check=True)
    audit = subprocess.run(["lake", "env", "lean", "Audit.lean"],
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding="utf-8")
    print(audit.stdout, end="", flush=True)
    audit.check_returncode()
    check_axioms(audit.stdout)
    subprocess.run(["lake", "env", "lean", "Demo.lean"], check=True)
    print("All executable examples passed.", flush=True)
    subprocess.run(["lake", "env", "lean", "--run", "ReplayProject.lean", *modules],
                   check=True)
    if opts.replay:
        subprocess.run(["lake", "env", sys.executable, "replay.py"], check=True)


if __name__ == "__main__":
    main()
