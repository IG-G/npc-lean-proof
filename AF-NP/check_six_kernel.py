"""Compile generated kernel proofs against a directory of built modules.

Run with Lean 4.36.0 on PATH. The inputs SixPieces and SixSplit must have
been built from the corresponding sources. The final module also requires
SixComplete. No compiler evaluation axiom is used in this route.
"""
import argparse
import contextlib
import io
import os
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import time

import generate_six_directory as directory
import generate_six_split as split


def emit(generator, *args):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        generator(*args)
    return out.getvalue()


def run(build, lean, jobs, parts, stage):
    env = dict(os.environ, LEAN_PATH=str(build))
    start = time.monotonic()

    def check(item):
        name, source = item
        (build / f"{name}.lean").write_text(source, encoding="utf-8")
        cmd = [lean, "-j1", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"]
        proc = subprocess.run(cmd, cwd=build, env=env, encoding="utf-8",
                              errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        elapsed = time.monotonic() - start
        print(f"{elapsed:.1f}s {name} {proc.stdout.strip()}".rstrip(), flush=True)
        proc.check_returncode()
        reports = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                             proc.stdout, re.MULTILINE)
        if len(reports) != source.count("#print axioms "):
            raise ValueError(f"Missing axiom report in {name}")
        for theorem, axioms in reports:
            used = set(map(str.strip, axioms.split(",")))
            if used - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(f"Extra axioms in {theorem}: {axioms}")

    def sequence(items, final):
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = [pool.submit(check, item) for item in items]
            try:
                for result in results:
                    result.result()
            except BaseException:
                for result in results:
                    result.cancel()
                raise
        check(final)

    if stage in ("all", "directory"):
        work = [(f"SixDir{i}", emit(directory.emit, 6, i)) for i in range(64)]
        sequence(work, ("SixDirectoryProof", emit(directory.emit)))
    if stage in ("all", "walk"):
        work = [(f"SixRun{i}", emit(split.emit, 3, parts, i)) for i in range(parts)]
        sequence(work, ("SixWalkProof", emit(split.emit, 3, parts)))
    if stage in ("all", "final"):
        check(("SixKernel", """import SixDirectoryProof
import SixWalkProof
import SixComplete

namespace Six.Kernel

theorem passed : certificate = true :=
  Directory.certify Directory.ok1 Check.Split.traversal

theorem realization : Six.Realization := Six.realization passed
theorem classification : Six.Rectangle := Six.classification passed

theorem universal (a b c d e f : Nat) :
    ∃ (n : Nat) (C : Lift.Perm (Fin n)),
      0 < n ∧ n = 207*a+216*b+186*c+168*d+156*e+138*f+
        (if a+b+c+d+e+f = 0 then 204 else 0) ∧
      Completion.cycles C.f (List.ofFn id) + 6 = n ∧
      ∀ i j, Bilinear.coefficient C i j = value a b c d e f i j :=
  Six.universal (covered passed) a b c d e f

#print axioms universal
#print axioms passed
#print axioms realization
#print axioms classification
end Six.Kernel
"""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--stage", choices=("all", "directory", "walk", "final"), default="all")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--parts", type=int, default=128)
    args = parser.parse_args()
    if not 2 <= args.parts <= 2224 or args.jobs < 1:
        parser.error("Use 2 to 2224 parts and a positive number of jobs")
    run(args.build.resolve(), args.lean, args.jobs, args.parts, args.stage)
