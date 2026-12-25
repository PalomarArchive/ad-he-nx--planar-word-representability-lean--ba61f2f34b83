"""Replay each proof module in a separate Lean kernel process.

Run with 'lake env python3 replay.py' after 'lake build PlanarWords'.
"""
from pathlib import Path
import os
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    os.chdir(root)
    modules = sorted(
        ".".join(p.with_suffix("").parts)
        for folder in ("PaperLib", "PlanarWords")
        for p in Path(folder).rglob("*.lean")
    )
    if not modules:
        raise SystemExit("No proof modules found")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    failed = []
    for module in modules:
        check = subprocess.run(["leanchecker", "--verbose", module],
                               env=env, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
        if check.returncode or f"replaying {module}" not in check.stdout.splitlines():
            print(f"FAILED {module} ({check.returncode})", flush=True)
            print(check.stdout, flush=True)
            failed.append(module)
        else:
            print(f"PASS {module}", flush=True)
    if failed:
        sys.exit(f"Failed {len(failed)} of {len(modules)} modules")
    print(f"All {len(modules)} proof modules passed Lean kernel replay.")


if __name__ == "__main__":
    main()
