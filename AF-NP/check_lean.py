#!/usr/bin/env python3
"""Build decision, counting, comparison and profile results with Lean 4.36.0.

Run from any directory with Python 3.10+ and elan on PATH. The compiler
always reads local imports from a fresh directory, even on a repeat run.
Use --replay to recheck the complete environment with leanchecker.
Use --six-kernel for the much longer split proof of the six-profile certificate.
Use --six-compiler to additionally check the separate compiler-backed proof.
Use --kernels to check the main theorem statements and their dependencies
in the six checkers bundled with the Lean 4.36.0 release.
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
PROFILE_RESULTS = [
    "Count.Profile.Digits.denseWord_bounds", "Count.Profile.Digits.denseWord_inj",
    "Count.Profile.Emit.construct_bound", "Count.Profile.marked_transducer",
    "Count.Profile.dense_transducer", "Count.Profile.Emit.mono",
    "Count.Profile.Emit.weighted_pair", "Count.Profile.signedBits_inj",
    "Count.Profile.plain_coefficient", "Count.Profile.plain_evaluations",
    "Count.Profile.malformed", "Count.Profile.meanTest_zero_denominator",
    "Count.Profile.meanTest_empty", "Count.Profile.genusTest_solution",
    "Count.Profile.mass_member", "Count.Profile.moment_member",
    "Count.Profile.coefficient_complete", "Count.Profile.value_complete",
    "Count.Profile.signed_complete", "Count.Profile.positive_integer_complete",
    "Count.Profile.negative_integer_complete", "Count.Profile.sign_reduction",
    "Count.Profile.sign_eq_complete", "Count.Profile.sign_gt_complete",
    "Count.Profile.mean_reduction", "Count.Profile.mean_eq_complete",
    "Count.Profile.mean_gt_complete", "Count.Profile.genus_upper_reduction",
    "Count.Profile.genus_lower_reduction", "Count.Profile.genusTest_eq_complete",
    "Count.Profile.genusTest_ge_complete", "Count.Profile.genusTest_le_complete",
    "Count.Profile.classifications",
]
BILINEAR_RESULTS = [
    "Bilinear.Check.verified_eq", "Bilinear.exhaustive",
    "Bilinear.Separation.excluded", "Bilinear.all_coords", "Bilinear.coord_inj",
    "Bilinear.cycleLength_spec", "Bilinear.cube_split", "Bilinear.orbit_partition",
    "Bilinear.labelled", "Bilinear.level_size", "Bilinear.construction",
    "Bilinear.universal", "Bilinear.addition", "Bilinear.Audit.count_eq",
    "Bilinear.Audit.plain_size", "Bilinear.Audit.plain", "Bilinear.numerical_support",
    "Bilinear.support_four", "Bilinear.support_five", "Bilinear.mixed_bounds",
    "Bilinear.five_coefficients",
    "Bilinear.Paper.cycles_eq", "Bilinear.Paper.thirds_eq", "Bilinear.Paper.size",
    "Bilinear.Paper.section15", "Bilinear.Paper.sum", "Bilinear.Paper.section120",
]
SIX_RESULTS = [
    "GapLinearity.Line.Valid.combine", "GapLinearity.Line.Valid.interval",
    "GapLinearity.Line.Valid.bounds", "GapLinearity.Line.Valid.indices",
    "Six.Endpoints.signed_data", "Six.Endpoints.valid", "Six.Endpoints.indices",
    "Six.Endpoints.request_gaps", "Six.Endpoints.request_count", "Six.Endpoints.kernel",
    "Six.Endpoints.extension_fits", "Six.Endpoints.extension_inj",
    "Six.Endpoints.extension_surjective",
    "Six.Check.lookup_mem", "Six.Check.packed", "Six.Check.unpack", "Six.exhaustive",
    "Six.Check.Split.certified", "Six.Directory.certify", "Six.rows_checked",
    "Six.Separation.excluded", "Six.surviving", "Six.gaps_sum", "Six.all_coords",
    "Six.fits_coord", "Six.coord_inj", "Six.corner_min", "Six.support_six",
    "Six.cycle_iff", "Six.target_cycles", "Six.assembly", "Six.tickets_inject",
    "Six.lower", "Six.exhaustiveFits", "Six.labelled", "Six.level_size",
    "Six.construction", "Six.universal", "Six.addition", "Six.Paper.section1",
    "Six.Paper.rectangle", "Six.certificate_iff", "Six.covered", "Six.realization",
    "Six.classification",
]
REQUIRED = {
    *SIX_RESULTS,
    *BILINEAR_RESULTS,
    *PROFILE_RESULTS,
    "GraphSAT.sat_iff_colourable", "GraphSlots.selectWiring",
    "Lift.reverse", "Lift.numberedBijection", "Reduction.graph_iff",
    "Reduction.print_eq", "Reduction.fromFormula_correct",
    "Reduction.compileSAT_size", "Reduction.compileSAT_correct",
    "Reduction.compileSAT_check", "Reduction.member_iff", "Reduction.rows_bounded",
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
    "TreeTime.DefinitionAudit.equation", "TreeTime.DefinitionAudit.language_iff",
    "TreeTime.DefinitionAudit.on_table", "TreeTime.DefinitionAudit.invalid",
    "TreeTime.DefinitionAudit.finite_run", "TreeTime.DefinitionAudit.finite_iff",
    "TreeTime.DefinitionAudit.map_iff", "TreeTime.DefinitionAudit.output_length",
    "TreeTime.DefinitionAudit.finite_complete",
    "Count.Size.arr", "Count.Size.eq", "Count.size_net", "Count.cert_size",
    "Count.synth", "Count.gridIso", "Count.tableauIso", "Count.query_uniform",
    "Count.net_verifier", "Count.readOutput", "Count.sharp_iff_network",
    "Count.frame_time", "Count.unframe", "Count.bits_inj", "Count.divide_time",
    "Count.memberIso", "Count.member_time", "Count.cnfIso", "Count.formula_time",
    "Count.testsIso", "Count.GraphLabels.tableIso", "Count.graphIso",
    "Count.paletteIso", "Count.printedIso", "Count.table_factor",
    "Count.rows_size", "Count.on_target", "Count.positive_iff", "Count.decode_count",
    "Count.membership", "Count.counted_table", "Count.exponent_time",
    "Count.postprocessing", "Count.exact_reduction", "Count.hardness",
    "Count.unrestricted_sharpP_complete",
    "Count.Audit.on_table", "Count.Audit.invalid", "Count.Audit.output_length",
    "Count.Audit.example_three",
    "Count.counted_program", "Count.Compare.uniform_shape", "Count.Compare.balanced",
    "Count.Compare.select_sharp", "Count.Compare.prefix_time",
    "Count.Compare.split_frame", "Count.Compare.split_time",
    "Count.Compare.canonical_iff", "Count.Compare.canonical_time",
    "Count.Compare.valid_iff", "Count.Compare.valid_time", "Count.Compare.on_pair",
    "Count.Compare.reject", "Count.Compare.problem_counts", "Count.Compare.reduce_pair",
    "Count.Compare.ceqp_counts", "Count.Compare.pp_counts",
    "Count.Compare.comparison_complete", "Count.Compare.equal_fibres_complete",
    "Count.Compare.more_solutions_complete", "Count.Compare.on_tables",
    "Count.Compare.test_sharp", "Count.Compare.powers_sharp", "Count.Compare.vote_count",
    "Count.Compare.half_identity", "Count.Compare.ceqp_iff_half",
    "Count.Compare.pp_iff_majority", "Count.Compare.half_complete",
    "Count.Compare.majority_complete", "Count.Compare.examples",
    "Count.Pad.bijH", "Count.Pad.bijJ", "Count.Pad.fullH", "Count.Pad.fullHJ",
    "Count.Pad.padIso", "Count.Pad.pad_time", "Count.Pad.weight",
    "Count.Pad.graph_ready", "Count.Pad.ready_program", "Count.Pad.equal_degree",
    "Count.Pad.fibreIso", "Count.Pad.count_preserved", "Count.Pad.print_padded",
    "Count.Compare.Degree.aligned_time", "Count.Compare.Degree.on_pair",
    "Count.Compare.Degree.mismatch", "Count.Compare.Degree.reject",
    "Count.Compare.Degree.problem_counts", "Count.Compare.Degree.on_tables",
    "Count.Compare.Degree.balanced", "Count.Compare.Degree.reduce_pair",
    "Count.Compare.Degree.comparison_complete", "Count.Compare.Degree.equal_fibres_complete",
    "Count.Compare.Degree.more_solutions_complete", "Count.Compare.Degree.half_complete",
    "Count.Compare.Degree.majority_complete", "Count.Compare.Degree.examples",
    "Count.Profile.involutions", "Count.Profile.F_inverse", "Count.Profile.copy_involution",
    "Count.Profile.edge_orders", "Count.Profile.score", "Count.Profile.score_cycles",
    "Count.Profile.copy_cycles", "Count.Profile.edge_cycles", "Count.Profile.triangleIso",
    "Count.Profile.wire_eq", "Count.Profile.choices_size", "Count.Profile.networkIso",
    "Count.Profile.event_size", "Count.Profile.histogram", "Count.Profile.forced",
    "Count.Profile.through", "Count.Profile.triangle_totals", "Count.Profile.block_sum",
    "Count.Profile.word_histogram",
    "Count.Profile.inv_size", "Count.Profile.Genus.defect", "Count.Profile.genus_exact",
    "Count.Profile.Core.decoratedIso", "Count.Profile.Core.core_cost",
    "Count.Profile.Core.paths", "Count.Profile.Core.normalize_track",
    "Count.Profile.marks_exists", "Count.Profile.Route.Eight.word_cost",
    "Count.Profile.Schedule.normalized_cost", "Count.Profile.Schedule.total_score",
    "Count.Profile.Routing.realize", "Count.Profile.Routing.Wiring.iso",
    "Count.Profile.Routing.Wiring.genus", "Count.Profile.Routing.Wiring.pad_J",
    "Count.Profile.numbered_genus", "Count.Profile.construction",
    "Count.Profile.network_realization", "Count.Profile.realization",
    "Count.Profile.Plain.realization", "Count.Profile.prescribed_parity",
    "Count.Profile.binary_polynomials", "Count.Profile.dense_realization",
    "Count.Profile.sharp_values", "Count.Profile.signed_values",
    "Count.Profile.selector_weighted_plus_one", "Count.Profile.signed_networks",
    "Count.Profile.mean_networks", "Count.Profile.extrema_network",
    "Count.Profile.count_of_size", "Count.Profile.Core.good",
    "Count.Profile.Core.alternating_exists", "Count.Profile.Core.xout",
    "Count.Profile.Core.Solves.forced", "Count.Profile.Routing.euler",
    "Count.Profile.Routing.full_H", "Count.Profile.Routing.full_HJ",
    "Count.Profile.Routing.Wiring.pad", "Count.Profile.Routing.Wiring.pad_K",
    "Count.Profile.Routing.Wiring.pad_size", "Count.Profile.Routing.Wiring.phaseIso",
    "Count.Profile.lift_cycles", "Count.Profile.lift_cube_cycles",
    "Count.Profile.target_cycles", "Count.Profile.output_cycles", "Count.Profile.Partition.iso",
    "Count.Profile.Schedule.full_genus", "Count.Profile.Schedule.degree_limit",
    "Count.Profile.polynomials", "Count.Profile.Plain.exact_size",
    "Count.Profile.binary_histogram", "Count.Profile.binary_size", "Count.Profile.dense_bounds",
    "Count.Profile.Schedule.flip", "Count.Profile.Evaluation.shift_flip",
    "Count.Profile.Evaluation.Two.negative_recover",
    "Count.Profile.Evaluation.Two.nonempty_mean", "Count.Profile.Evaluation.Two.extrema",
    "Count.Profile.Selector.splitIso", "Count.Profile.Selector.dimensions",
    "Lift.physical_ne", "Lift.fixed_not_reverse", "Lift.no_fixed_before_reverse",
    "Lift.fixed_run_end", "Lift.reverse_run_start", "Lift.cube_on_fixed",
    "Lift.cube_on_fixed_target", "Lift.vmpc_iff", "Lift.vmpcIso",
    "Lift.image_iff", "Lift.image_member", "Lift.succMod_val",
    "Lift.physical_succMod",
    "FourPositions.mem_all", "FourPositions.length_all",
    "FourPositions.edge_count", "FourPositions.joined_irrefl",
    "FourPositions.joined_symm", "FourPositions.colour_proper",
    "FourPositions.three_needed",
    "Forcing.parts", "Forcing.onto", "Forcing.cube",
    "Lift.Chart.succ_eq", "Lift.Chart.deviates_iff", "Lift.Chart.isBlack_iff",
    "Lift.Chart.isBlack_block", "Lift.Chart.black_count",
    "Lift.Chart.degree_ge",
    "Reduction.scaled_L", "Reduction.scaled_bound", "Reduction.scaled_correct",
    "Reduction.scaled_deviation", "Reduction.scaled_small",
    "TreeTime.P.add", "TreeTime.P.mul", "TreeTime.P.pow", "TreeTime.P.sub",
    "TreeTime.P.le",
    "TreeTime.Wide.target_eq", "TreeTime.print_wide", "TreeTime.print_scaled",
    "TreeTime.ChartInput.wide_target",
    "Reduction.deviation_range", "Reduction.deviation_ofFn",
    "Reduction.count_numbered", "Reduction.succ_compare",
    "Reduction.deviation_table", "Lift.Numbering.point_next",
    "Lift.Numbering.deviates_iff", "Reduction.output_deviation",
    "Reduction.target_deviation", "Reduction.not_member_nil",
    "TreeTime.P.deviation_time", "TreeTime.P.within_time",
    "TreeTime.NP.restrict", "TreeTime.FalseCNF.unsat",
    "TreeTime.restricted_np", "TreeTime.widen_target_spec",
    "TreeTime.graph_reduction_scaled", "TreeTime.restricted_hard",
    "TreeTime.restricted_complete", "TreeTime.restricted_word_complete",
    "TreeTime.TapeBridge.restricted_tape_complete",
    "TreeTime.TapeBridge.restricted_np_complete",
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
        "TreeTime.TapeBridge.physical_reduction",
        "TreeTime.DefinitionAudit.finite_complete",
        "TreeTime.DefinitionAudit.on_table",
        "TreeTime.DefinitionAudit.invalid",
        "TreeTime.DefinitionAudit.output_length",
        "Count.unrestricted_sharpP_complete",
        "Count.exact_reduction",
        "Count.sharp_iff_network",
        "Count.on_target",
        "Count.positive_iff",
        "Count.table_factor",
        "Count.bits_inj",
        "Count.Audit.on_table",
        "Count.Audit.invalid",
        "Count.Audit.output_length",
        "Count.Audit.example_three",
        "Count.Compare.balanced",
        "Count.Compare.reduce_pair",
        "Count.Compare.on_tables",
        "Count.Compare.reject",
        "Count.Compare.equal_fibres_complete",
        "Count.Compare.more_solutions_complete",
        "Count.Compare.ceqp_iff_half",
        "Count.Compare.pp_iff_majority",
        "Count.Compare.half_complete",
        "Count.Compare.majority_complete",
        "Count.Compare.examples",
        "Count.Pad.equal_degree",
        "Count.Pad.fibreIso",
        "Count.Pad.count_preserved",
        "Count.Pad.print_padded",
        "Count.Compare.Degree.balanced",
        "Count.Compare.Degree.reduce_pair",
        "Count.Compare.Degree.on_tables",
        "Count.Compare.Degree.mismatch",
        "Count.Compare.Degree.reject",
        "Count.Compare.Degree.equal_fibres_complete",
        "Count.Compare.Degree.more_solutions_complete",
        "Count.Compare.Degree.half_complete",
        "Count.Compare.Degree.majority_complete",
        "Count.Compare.Degree.examples",
        "Count.Profile.score",
        "Count.Profile.copy_involution",
        "Count.Profile.edge_orders",
        "Count.Profile.forced",
        "Count.Profile.through",
        "Count.Profile.triangle_totals",
        "Count.Profile.networkIso",
        "Count.Profile.event_size",
        "Count.Profile.histogram",
        "Count.Profile.word_histogram",
        "Count.Profile.inv_size", "Count.Profile.Genus.defect", "Count.Profile.genus_exact",
        "Count.Profile.Core.decoratedIso", "Count.Profile.Core.core_cost",
        "Count.Profile.Core.paths", "Count.Profile.Core.normalize_track",
        "Count.Profile.marks_exists", "Count.Profile.Route.Eight.word_cost",
        "Count.Profile.Schedule.normalized_cost", "Count.Profile.Schedule.total_score",
        "Count.Profile.Routing.realize", "Count.Profile.Routing.Wiring.iso",
        "Count.Profile.Routing.Wiring.genus", "Count.Profile.Routing.Wiring.pad_J",
        "Count.Profile.numbered_genus", "Count.Profile.construction",
        "Count.Profile.network_realization", "Count.Profile.realization",
        "Count.Profile.Plain.realization", "Count.Profile.prescribed_parity",
        "Count.Profile.binary_polynomials", "Count.Profile.dense_realization",
        "Count.Profile.sharp_values", "Count.Profile.signed_values",
        "Count.Profile.selector_weighted_plus_one", "Count.Profile.signed_networks",
        "Count.Profile.mean_networks", "Count.Profile.extrema_network",
        *PROFILE_RESULTS,
        # Statements outside the dependency closure of the two main
        # conclusions. Without these the external checkers never see
        # them, however often the modules are compiled.
        "Lift.vmpc_iff", "Lift.vmpcIso", "Lift.image_iff", "Lift.image_member",
        "Lift.fixed_run_end", "Lift.reverse_run_start",
        "Lift.cube_on_fixed", "Lift.cube_on_fixed_target",
        "FourPositions.edge_count", "FourPositions.colour_proper",
        "FourPositions.three_needed",
        "Forcing.parts", "Forcing.onto", "Forcing.cube",
        "Lift.Chart.deviates_iff", "Lift.Chart.black_count",
        "Lift.Chart.degree_ge",
        "Reduction.scaled_correct", "Reduction.scaled_deviation",
        "Reduction.scaled_small",
        # Section 8 of the decision paper in full: the printer at a
        # computed width, the deviation of a printed table and the
        # completeness of the restricted language.
        "TreeTime.print_wide", "TreeTime.print_scaled",
        "TreeTime.Wide.target_eq",
        "Reduction.deviation_table", "Reduction.succ_compare",
        "Reduction.count_numbered", "Lift.Numbering.deviates_iff",
        "Reduction.output_deviation", "Reduction.target_deviation",
        "TreeTime.P.deviation_time", "TreeTime.P.within_time",
        "TreeTime.NP.restrict", "TreeTime.restricted_np",
        "TreeTime.widen_target_spec", "TreeTime.graph_reduction_scaled",
        "TreeTime.restricted_hard", "TreeTime.restricted_complete",
        "TreeTime.restricted_word_complete",
        "TreeTime.TapeBridge.restricted_tape_complete",
        "TreeTime.TapeBridge.restricted_np_complete",
        # Named in the paper's per-statement lists but outside the
        # closure of the two main conclusions.
        "Reduction.fromGraph_correct", "Reduction.fromFormula_correct",
        "Reduction.print_eq", "GraphSlots.selectWiring",
        "FourPositions.joined_irrefl", "FourPositions.joined_symm",
        "GraphSlots.Solves.fixedFirst", "GraphSlots.Solves.fixedMiddle",
        "GraphSlots.Solves.fixedLast",
        "Completion.factor_spare", "Completion.joinTracks", "Boundary.noJoin",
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


def native_six(build: Path, env: dict[str, str]) -> None:
    """Optional compiler-backed proof, separate from the standard axiom check."""
    print("Checking the six-profile certificate with native_decide", flush=True)
    extra = None
    for name, expected in (("SixNative", {"Six.Native.passed"}),
                           ("SixClosed", {"Six.Native.realization", "Six.Native.classification",
                                          "Six.Native.universal"})):
        result = subprocess.run(
            LEAN + ["-DwarningAsError=true", "-o", str(build / f"{name}.olean"),
                    f"{name}.lean"], cwd=HERE / "six", env=env, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        reports = REPORT.findall(result.stdout)
        if {theorem for theorem, _ in reports} != expected:
            sys.exit(f"Unexpected native reports in {name}")
        for theorem, axioms in reports:
            used = {ax.strip() for ax in axioms.split(",") if ax.strip()} - STANDARD
            if extra is None:
                if len(used) != 1 or not re.fullmatch(
                        r"(?:Six\.Native\.)?passed\._native\.native_decide\.ax_1_1", next(iter(used))):
                    sys.exit(f"Unexpected native axiom for {theorem}: {used}")
                extra = used
            if used != extra:
                sys.exit(f"Unexpected dependencies in {theorem}: {used}")
    print("Six-profile proof passed with one compiler evaluation axiom.", flush=True)


def run(build: Path, *, recheck: bool = False, kernels: bool = False,
        six_compiler: bool = False, six_kernel: bool = False) -> None:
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
    if six_kernel:
        import check_six_kernel
        prefix = subprocess.check_output(LEAN + ["--print-prefix"], encoding="utf-8").strip()
        exe = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        check_six_kernel.run(build, str(exe), 3, 128, "all")
    if six_compiler:
        native_six(build, env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="recheck all declarations in a fresh Lean kernel")
    parser.add_argument("--kernels", action="store_true",
                        help="check the exported conclusions in all six bundled checkers")
    parser.add_argument("--six-compiler", action="store_true",
                        help="also close the six-profile theorem with a compiler evaluation axiom")
    parser.add_argument("--six-kernel", action="store_true",
                        help="also close the six-profile theorem with split kernel proofs")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
        sys.stderr.reconfigure(errors="backslashreplace")
    base = HERE / ".lean-build"
    base.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        run(Path(tmp), recheck=args.replay, kernels=args.kernels,
            six_compiler=args.six_compiler, six_kernel=args.six_kernel)
