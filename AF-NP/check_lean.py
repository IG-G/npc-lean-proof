#!/usr/bin/env python3
"""Build the NP-completeness proof with Lean 4.36.0.

Run from any directory with Python 3.10+ and elan on PATH. The compiler
always reads local imports from a fresh directory, even on a repeat run.
Use --replay to recheck the complete environment with leanchecker.
Use --kernels to check the main theorem and the other checked statements,
with their dependencies, in the six checkers bundled with the Lean 4.36.0
release.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = ["lean", "+leanprover/lean4:v4.36.0"]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.MULTILINE,
)
REQUIRED = {
    "GraphSAT.sat_iff_colourable",
    "Lift.reverse", "Reduction.graph_iff",
    "Reduction.member_iff", "Reduction.rows_bounded",
    "TreeTime.Prog.run_value", "TreeTime.Prog.polynomial", "TreeTime.P.reach",
    "TreeTime.NP_iff", "TreeTime.NP_of_uniform_circuit", "TreeTime.NP.verifier",
    "TreeTime.TapeMachine.accepts_iff", "TreeTime.NP_of_machine",
    "TreeTime.wiring_time", "TreeTime.chart_time", "TreeTime.print_time",
    "TreeTime.table_complete", "TreeTime.table_cost",
    "TreeTime.Binary.encode_time", "TreeTime.Binary.decode_time",
    "TreeTime.binary_complete", "TreeTime.binary_verifier", "TreeTime.machine_reduction",
    "TreeTime.BitRun.simulation", "TreeTime.Prefix.valid_iff",
    "TreeTime.check_polynomial", "TreeTime.verifier_bits", "TreeTime.hardness_bits",
    "TreeTime.explicit_table_np_complete",
    "TreeTime.translate_uniform", "TreeTime.translate_polynomial",
    "TreeTime.bit_many_one_iff", "TreeTime.np_iff_bit_reduction",
    "TreeTime.TapeBridge.select_prefix", "TreeTime.TapeBridge.selection_form",
    "TreeTime.TapeBridge.selection_bound", "TreeTime.TapeBridge.scan_correct",
    "TreeTime.TapeBridge.branch_correct", "TreeTime.TapeBridge.branch_polynomial",
    "TreeTime.TapeBridge.stream_form", "TreeTime.TapeBridge.of_tape",
    "TreeTime.TapeBridge.recognized_iff", "TreeTime.TapeBridge.reduction_of_compiler",
    "TreeTime.TapeBridge.complete_of_compilers",
    "TreeTime.Stack.built", "TreeTime.Stack.built_map", "TreeTime.Stack.built_fold",
    "TreeTime.Stack.Control.faithful", "TreeTime.Stack.Control.total",
    "TreeTime.Stack.compile", "TreeTime.Stack.filterCmd_sound",
    "TreeTime.Stack.filterCmd_safe", "TreeTime.Stack.word_code",
    "TreeTime.Stack.selection_total", "TreeTime.Stack.selection_code",
    "TreeTime.StackTape.instruction", "TreeTime.StackTape.halts_all",
    "TreeTime.Stack.Machine.recognizes", "TreeTime.Stack.Machine.writes",
    "TreeTime.Stack.word_bridge", "TreeTime.Stack.selection_bridge",
    "TreeTime.TapeBridge.selection_compiler", "TreeTime.TapeBridge.word_compiler",
    "TreeTime.TapeBridge.tape_iff_network", "TreeTime.TapeBridge.physical_reduction",
    "TreeTime.TapeBridge.explicit_table_complete", "TreeTime.TapeBridge.Decides.recognized",
    "TreeTime.TapeBridge.decides_iff_network", "TreeTime.TapeBridge.decides_iff_clocked",
    "TreeTime.TapeBridge.unrestricted_np_complete",
    "Lift.vmpc_iff", "Lift.image_iff", "Lift.image_member",
    "Lift.succMod_val", "Lift.physical_succMod",
    "FourPositions.mem_all", "FourPositions.length_all",
    "FourPositions.edge_count", "FourPositions.joined_irrefl",
    "FourPositions.joined_symm", "FourPositions.colour_proper",
    "FourPositions.three_needed",
    "Forcing.parts", "Forcing.onto", "Forcing.cube",
    "TreeTime.Wide.target_eq", "TreeTime.print_wide",
    "TreeTime.ChartInput.wide_target",
}


def replay(build: Path, env: dict[str, str], modules: list[str]) -> None:
    """Recheck the freshly built modules together before removing the build."""
    prefix = subprocess.check_output(LEAN + ["--print-prefix"], encoding="utf-8").strip()
    checker = Path(prefix) / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
    entry = "ReplayAll"
    imports = "".join(f"import {name}\n" for name in modules)
    (build / f"{entry}.lean").write_text(imports, encoding="utf-8")
    print("Replaying all modules and imports with a fresh kernel", flush=True)
    subprocess.run(LEAN + ["-DwarningAsError=true", "-o", f"{entry}.olean", f"{entry}.lean"],
                   cwd=build, env=env, check=True)
    subprocess.run([checker, "--fresh", entry], cwd=build, env=env, check=True)
    print("Kernel replay passed.", flush=True)


def check_kernels(build: Path, env: dict[str, str]) -> None:
    """Export the main conclusions and their definition checks."""
    prefix = subprocess.check_output(LEAN + ["--print-prefix"], encoding="utf-8").strip()

    def exe(name: str) -> Path:
        return Path(prefix) / "bin" / (name + (".exe" if os.name == "nt" else ""))

    claims = [
        "TreeTime.TapeBridge.unrestricted_np_complete",
        # Statements the paper names that lie outside the dependency
        # closure of the main theorem. Without these the external checkers
        # never see them, however often the modules are compiled.
        "Lift.vmpc_iff", "Lift.image_iff",
        "FourPositions.edge_count", "FourPositions.colour_proper",
        "FourPositions.three_needed",
        "Forcing.parts", "Forcing.onto", "Forcing.cube",
        "TreeTime.Prog.polynomial", "TreeTime.table_complete",
        # Further statements of the development, exported by name.
        "TreeTime.TapeBridge.physical_reduction", "Lift.image_member",
        "GraphSlots.partition_iff", "GraphSlots.completion", "Completion.complete",
        "Completion.factor_spare", "Completion.joinTracks",
        "Boundary.bands", "Boundary.noJoin",
        "FourPositions.joined_irrefl", "FourPositions.joined_symm",
        "GraphSlots.Solves.fixedFirst", "GraphSlots.Solves.fixedMiddle",
        "GraphSlots.Solves.fixedLast",
    ]
    export = build / "claims.ndjson"
    config = build / "nanoda.json"
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(export),
        "permitted_axioms": sorted(STANDARD), "unpermitted_axiom_hard_error": True,
        "num_threads": 2, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")
    commands = [
        [exe("leanchecker"), "--from-export", export],
        [exe("leanchecker-paranoid"), "--from-export", export],
        [exe("lean4lean"), "--import", export],
        [exe("nanoda_bin"), config],
        [exe("con-leche"), "--verified", "--jobs=2", export],
        [exe("con-ron"), "--verified", "--jobs=2", export],
    ]
    tools = [exe("leanexport"), *(cmd[0] for cmd in commands)]
    for tool in tools:
        if not tool.is_file():
            sys.exit(f"Missing tool for --kernels: {tool}")
    env = dict(env, LEAN_ABORT_ON_PANIC="1")
    print("Exporting " + ", ".join(claims), flush=True)
    with export.open("wb") as stream:
        subprocess.run([exe("leanexport"), "Exports", "--", *claims],
                       cwd=build, env=env, stdout=stream, check=True)
    for command in commands:
        print(f"Checking export with {command[0].name}", flush=True)
        subprocess.run(command, cwd=build, env=env, check=True)
    print("All six checkers accepted the export.", flush=True)


def run(build: Path, *, recheck: bool = False, kernels: bool = False) -> None:
    sources = {p.stem: p.read_text(encoding="utf-8") for p in HERE.glob("*.lean")}
    graph = {name: re.findall(r"^import (\w+)$", text, re.MULTILINE)
             for name, text in sources.items()}
    env = dict(os.environ, LEAN_PATH=str(build))
    checked = set()
    for name in TopologicalSorter(graph).static_order():
        source = sources[name]
        print(f"Checking {name}", flush=True)
        result = subprocess.run(
            LEAN + ["-DwarningAsError=true", "-o", str(build / f"{name}.olean"),
                    f"{name}.lean"],
            cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8", errors="replace",
        )
        output = result.stdout
        if result.returncode:
            sys.exit(output or f"Lean exited with code {result.returncode}")
        reports = REPORT.findall(output)
        if len(reports) != len(re.findall(r"^#print axioms ", source, re.MULTILINE)):
            sys.exit(f"Unexpected axiom report in {name}\n{output}")
        for theorem, axioms in reports:
            used = {ax.strip() for ax in axioms.split(",") if ax.strip()}
            if used - STANDARD:
                sys.exit(f"Unexpected axioms in {theorem} {sorted(used - STANDARD)}")
            checked.add(theorem)
        extra = REPORT.sub("", output).strip()
        if extra:
            print(extra)
    if REQUIRED - checked:
        sys.exit(f"Missing axiom reports {sorted(REQUIRED - checked)}")
    print(f"Passed {len(sources)} modules and {len(checked)} axiom reports.", flush=True)
    if recheck:
        replay(build, env, sorted(sources))
    if kernels:
        check_kernels(build, env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="recheck all declarations in a fresh Lean kernel")
    parser.add_argument("--kernels", action="store_true",
                        help="check the exported conclusions in all six bundled checkers")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
        sys.stderr.reconfigure(errors="backslashreplace")
    base = HERE / ".lean-build"
    base.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        run(Path(tmp), recheck=args.replay, kernels=args.kernels)
