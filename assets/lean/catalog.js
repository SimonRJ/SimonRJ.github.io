// Built by research/tools/build_lean_viewer.py from research/tools/lean_projects.json. Do not edit by hand.
window.LEAN_CATALOG = [
{
"id": "OPAC-001",
"root": "research/opac-001/solution/construction/anc/signed",
"headline": "DirectMain.lean",
"check": "EntryPoints.lean",
"status": "full",
"goals": "opac-001",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-001",
"title": "Ranks and cranks: the missing bijections",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-001",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-001/solution/construction/anc/signed",
"base": "../research/opac-001/solution/construction/anc/signed/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 344,
"defs": 469
},
"toolchain": "leanprover/lean4:v4.37.1",
"mathlib": "",
"usesMathlib": false,
"mains": [
{
"name": "OPAC.Port.Direct.OPAC5",
"file": "DirectMain.lean",
"line": 48
},
{
"name": "OPAC.Port.Direct.OPAC7",
"file": "DirectMain.lean",
"line": 49
}
],
"zip": "zips/opac-001-7cca549.zip",
"zipBytes": 98674,
"fileCount": 63,
"lineCount": 5749,
"flagged": []
},
{
"id": "OPAC-005",
"root": "research/opac-005",
"headline": "Opac005/Main.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-005",
"title": "The 5-core crank and the BG-rank",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-005",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-005",
"base": "../research/opac-005/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 264,
"defs": 87
},
"toolchain": "leanprover/lean4:v4.37.1",
"mathlib": "v4.37.1",
"usesMathlib": true,
"mains": [
{
"name": "Opac005.opac005_fixed_bg_rank",
"file": "Opac005/Main.lean",
"line": 664
},
{
"name": "Opac005.opac005_unrestricted",
"file": "Opac005/Main.lean",
"line": 697
}
],
"zip": "zips/opac-005-7cca549.zip",
"zipBytes": 59739,
"fileCount": 12,
"lineCount": 6555,
"flagged": []
},
{
"id": "OPAC-006",
"root": "research/opac-006",
"headline": "ChipFiring/Opac006.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-006",
"title": "Sorting by chip-firing, three at a time",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-006",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-006",
"base": "../research/opac-006/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 235,
"defs": 38
},
"toolchain": "leanprover/lean4:v4.37.0",
"mathlib": "v4.37.0",
"usesMathlib": true,
"mains": [
{
"name": "ChipFiring.opac006",
"file": "ChipFiring/Opac006.lean",
"line": 27
},
{
"name": "ChipFiring.MoveSeq.length_le",
"file": "ChipFiring/Odometer.lean",
"line": 244
}
],
"zip": "zips/opac-006-7cca549.zip",
"zipBytes": 74591,
"fileCount": 12,
"lineCount": 7142,
"flagged": []
},
{
"id": "OPAC-007",
"root": "research/opac-007",
"headline": "ChipFiring/Main.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-007",
"title": "Four-chip firing and n ≡ 0 (mod 4)",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-007",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-007",
"base": "../research/opac-007/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 91,
"defs": 11
},
"toolchain": "leanprover/lean4:v4.37.0",
"mathlib": "v4.37.0",
"usesMathlib": true,
"mains": [
{
"name": "ChipFiring.opac007",
"file": "ChipFiring/Main.lean",
"line": 293
},
{
"name": "ChipFiring.MoveSeq.length_le",
"file": "ChipFiring/Odometer.lean",
"line": 235
}
],
"zip": "zips/opac-007-7cca549.zip",
"zipBytes": 24449,
"fileCount": 7,
"lineCount": 2092,
"flagged": []
},
{
"id": "OPAC-009",
"root": "research/opac-009",
"headline": "SchurCone/Opac009.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-009",
"title": "The Schur cone: are nested collections extreme?",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-009",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-009",
"base": "../research/opac-009/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 339,
"defs": 75
},
"toolchain": "leanprover/lean4:v4.37.1",
"mathlib": "v4.37.1",
"usesMathlib": true,
"mains": [
{
"name": "SchurCone.opac009",
"file": "SchurCone/Opac009.lean",
"line": 69
},
{
"name": "SchurCone.opac009_whiteExtreme_iff_nested",
"file": "SchurCone/Opac009.lean",
"line": 48
}
],
"zip": "zips/opac-009-7cca549.zip",
"zipBytes": 74760,
"fileCount": 12,
"lineCount": 6760,
"flagged": []
},
{
"id": "OPAC-019",
"root": "research/opac-019",
"headline": "Kappa/Index.lean",
"check": "CheckAll.lean",
"status": "full",
"dependsOn": "OPAC-018",
"dependsRoot": "research/opac-018/lean",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-019",
"title": "What is the constant κ(Φ)?",
"problemStatus": "Proposed",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-019",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/3c71e4a594ee2c3b7add488a6c55ebd68fbed50e/research/opac-019",
"base": "../research/opac-019/",
"commit": "3c71e4a594ee2c3b7add488a6c55ebd68fbed50e",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 35,
"defs": 9
},
"toolchain": "leanprover/lean4:v4.32.0-rc1",
"mathlib": "6f6d267d6dab648062ec50502204cf512cd7274f",
"usesMathlib": true,
"mains": [
{
"name": "RootPolytopeProjections.EuclideanRootSystem.kappaSlice_isGreatest",
"file": "Kappa/Slice.lean",
"line": 283
},
{
"name": "RootPolytopeProjections.EuclideanRootSystem.kappaSlice_deletedSubspace",
"file": "Kappa/Weights.lean",
"line": 346
},
{
"name": "RootPolytopeProjections.EuclideanRootSystem.kappa_isGreatest_weights",
"file": "Kappa/Weights.lean",
"line": 651
},
{
"name": "RootPolytopeProjections.EuclideanRootSystem.kappaSlice_deletedSubspace_index",
"file": "Kappa/Index.lean",
"line": 146
},
{
"name": "RootPolytopeProjections.EuclideanRootSystem.kappa_isGreatest_index",
"file": "Kappa/Index.lean",
"line": 155
}
],
"zip": "zips/opac-019-3c71e4a.zip",
"zipBytes": 74016,
"fileCount": 5,
"lineCount": 1231,
"flagged": []
},
{
"id": "OPAC-021",
"root": "research/opac-021",
"headline": "OPAC021.lean",
"check": "AxiomCheck.lean",
"status": "full",
"dependsOn": "OPAC-022",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-021",
"title": "A direct proof of the localized Greene theorem",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-021",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-021",
"base": "../research/opac-021/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 1,
"defs": 0
},
"toolchain": "leanprover/lean4:v4.37.1",
"mathlib": "v4.37.1",
"usesMathlib": false,
"mains": [
{
"name": "opac021_localized_greene",
"file": "OPAC021.lean",
"line": 24
}
],
"zip": "zips/opac-021-7cca549.zip",
"zipBytes": 98984,
"fileCount": 2,
"lineCount": 40,
"flagged": []
},
{
"id": "OPAC-022",
"root": "research/opac-022",
"headline": "GreeneKleitman/Main.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-022",
"title": "Localized Greene–Kleitman invariants for posets",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-022",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-022",
"base": "../research/opac-022/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 481,
"defs": 109
},
"toolchain": "leanprover/lean4:v4.37.1",
"mathlib": "v4.37.1",
"usesMathlib": true,
"mains": [
{
"name": "GreeneKleitman.opac022",
"file": "GreeneKleitman/Trajectory.lean",
"line": 278
},
{
"name": "GreeneKleitman.opac021",
"file": "GreeneKleitman/Main.lean",
"line": 84
},
{
"name": "GreeneKleitman.lu_theorem_2_1_general",
"file": "GreeneKleitman/General.lean",
"line": 305
}
],
"zip": "zips/opac-022-7cca549.zip",
"zipBytes": 94909,
"fileCount": 16,
"lineCount": 8026,
"flagged": []
},
{
"id": "OPAC-034",
"root": "research/opac-034",
"headline": "Banff/Main.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-034",
"title": "Do sources and sinks suffice for Banff?",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-034",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-034",
"base": "../research/opac-034/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 60,
"defs": 19
},
"toolchain": "leanprover/lean4:v4.37.0",
"mathlib": "v4.37.0",
"usesMathlib": true,
"mains": [
{
"name": "Banff.banff_eq_banff'",
"file": "Banff/Main.lean",
"line": 94
},
{
"name": "Banff.banff_subset_classP",
"file": "Banff/Main.lean",
"line": 101
}
],
"zip": "zips/opac-034-7cca549.zip",
"zipBytes": 22495,
"fileCount": 9,
"lineCount": 1344,
"flagged": []
},
{
"id": "OPAC-035",
"root": "research/opac-035",
"headline": "OPAC035.lean",
"check": "AxiomCheck.lean",
"status": "full",
"dependsOn": "OPAC-034",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-035",
"title": "Are Banff quivers in class P?",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-035",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-035",
"base": "../research/opac-035/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 1,
"defs": 0
},
"toolchain": "leanprover/lean4:v4.37.0",
"mathlib": "v4.37.0",
"usesMathlib": false,
"mains": [
{
"name": "opac035_banff_subset_classP",
"file": "OPAC035.lean",
"line": 23
}
],
"zip": "zips/opac-035-7cca549.zip",
"zipBytes": 26960,
"fileCount": 2,
"lineCount": 33,
"flagged": []
},
{
"id": "OPAC-038",
"root": "research/opac-038/lean",
"headline": "Proof/QuantRateConclusion.lean",
"check": "CheckAll.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "opac-038",
"title": "Which row of the character table is most negative?",
"problemStatus": "Disproved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-038",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/opac-038/lean",
"base": "../research/opac-038/lean/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 4485,
"defs": 1730
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "OPAC038.disproof",
"file": "Proof/QuantRateConclusion.lean",
"line": 69
},
{
"name": "OPAC038.unbounded_irreducible",
"file": "Proof/QuantRateConclusion.lean",
"line": 79
},
{
"name": "OPAC038.unbounded_margin",
"file": "Proof/QuantRateCount.lean",
"line": 31
},
{
"name": "OPAC038.not_eventual_maximum",
"file": "Proof/QuantRateConclusion.lean",
"line": 75
},
{
"name": "OPAC038.unbounded_miller",
"file": "Proof/AllMiller.lean",
"line": 52
},
{
"name": "OPAC038.unbounded_parity_standard",
"file": "Proof/AllParity.lean",
"line": 31
},
{
"name": "OPAC038.Miller.not_eventual",
"file": "Proof/AllMiller.lean",
"line": 38
},
{
"name": "OPAC038.Tilt.ExactDegree.lemma_three",
"file": "Proof/AllTypical.lean",
"line": 36
},
{
"name": "OPAC038.Tilt.ExactDegree.pair_radians",
"file": "Proof/AllProfileRadians.lean",
"line": 26
},
{
"name": "OPAC038.AllScale.node_product",
"file": "Proof/AllProfileNodeProduct.lean",
"line": 26
},
{
"name": "OPAC038.AllScale.source_decay",
"file": "Proof/AllProfileDecaySource.lean",
"line": 27
},
{
"name": "OPAC038.AllScale.deformed_power",
"file": "Proof/AllProfileDeformedPower.lean",
"line": 52
},
{
"name": "OPAC038.Gap.pair_uniform",
"file": "Proof/AllIntegralGapUniform.lean",
"line": 10
},
{
"name": "OPAC038.Gap.fitted_chord",
"file": "Proof/AllIntegralGapEdge.lean",
"line": 61
},
{
"name": "OPAC038.Gap.fitted_absorption",
"file": "Proof/AllIntegralGapEnergy.lean",
"line": 49
},
{
"name": "OPAC038.Limit.boundary_rows",
"file": "Proof/AllSequence.lean",
"line": 15
},
{
"name": "OPAC038.Limit.section_unique",
"file": "Proof/AllScaleUnique.lean",
"line": 58
},
{
"name": "OPAC038.Limit.boundary_sequence",
"file": "Proof/AllBoundary.lean",
"line": 34
},
{
"name": "OPAC038.Tilt.ExactDegree.admissible",
"file": "Proof/AllFlexColumns.lean",
"line": 75
},
{
"name": "OPAC038.Tilt.ExactDegree.excluded_rare",
"file": "Proof/AllFlexColumns.lean",
"line": 36
},
{
"name": "OPAC038.Tilt.ExactDegree.select_sampling",
"file": "Proof/AllFlexSelectSampling.lean",
"line": 37
},
{
"name": "OPAC038.Limit.transfer",
"file": "Proof/AllFlexBridge.lean",
"line": 57
},
{
"name": "OPAC038.Limit.prescribed_iff",
"file": "Proof/AllParameters.lean",
"line": 15
},
{
"name": "OPAC038.Limit.boundary_limits",
"file": "Proof/AllComparison.lean",
"line": 85
},
{
"name": "OPAC038.Limit.maxima_of_proposition_two",
"file": "Proof/AllComparison.lean",
"line": 95
},
{
"name": "OPAC038.comparison_at_scale",
"file": "Proof/AllIntegralVariableResult.lean",
"line": 10
},
{
"name": "OPAC038.Limit.every_degree_comparison",
"file": "Proof/AllDegrees.lean",
"line": 13
},
{
"name": "OPAC038.Limit.every_degree_limits",
"file": "Proof/AllDegrees.lean",
"line": 19
},
{
"name": "OPAC038.Limit.every_degree_liminfs",
"file": "Proof/AllDegrees.lean",
"line": 33
},
{
"name": "OPAC038.Limit.boundary_nonvanishing",
"file": "Proof/AllDegrees.lean",
"line": 39
},
{
"name": "OPAC038.eventual_trace_limits",
"file": "Proof/AllTraceLimits.lean",
"line": 11
},
{
"name": "OPAC038.eventual_raw_and_miller",
"file": "Proof/AllCorollaries.lean",
"line": 11
},
{
"name": "OPAC038.eventual_nonlinear_parity",
"file": "Proof/AllCorollaries.lean",
"line": 28
},
{
"name": "OPAC038.Limit.obstruction_realized",
"file": "Proof/AllParameters.lean",
"line": 38
},
{
"name": "OPAC038.Limit.proposition_two_of_sequences",
"file": "Proof/AllChartTransfer.lean",
"line": 73
},
{
"name": "OPAC038.Limit.full_consequences",
"file": "Proof/AllParameters.lean",
"line": 28
},
{
"name": "OPAC038.Limit.maxima_of_approach",
"file": "Proof/AllParameters.lean",
"line": 44
},
{
"name": "OPAC038.AllScale.tight_band",
"file": "Proof/AllLocalTrace.lean",
"line": 14
},
{
"name": "OPAC038.AllScale.tight_trace",
"file": "Proof/AllLocalTrace.lean",
"line": 46
},
{
"name": "OPAC038.AllScale.local_payment",
"file": "Proof/AllLocalReserve.lean",
"line": 13
},
{
"name": "OPAC038.AllScale.local_chord",
"file": "Proof/AllLocalChord.lean",
"line": 42
},
{
"name": "OPAC038.AllScale.local_product",
"file": "Proof/AllLocalReserve.lean",
"line": 91
},
{
"name": "OPAC038.AllScale.exterior_low",
"file": "Proof/AllLocalExterior.lean",
"line": 53
}
],
"zip": "zips/opac-038-7cca549.zip",
"zipBytes": 1496743,
"fileCount": 729,
"lineCount": 86060,
"flagged": []
},
{
"id": "Stanley-05",
"root": "research/stanley-05/project",
"headline": "Stanley05/Main.lean",
"check": "CheckAll.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "stanley-05",
"title": "Decomposing k-fold acyclic complexes",
"problemStatus": "Disproved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/stanley-05",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/f64786533fc7a24e6533d8a6aa984ec00bc95ccd/research/stanley-05/project",
"base": "../research/stanley-05/project/",
"commit": "f64786533fc7a24e6533d8a6aa984ec00bc95ccd",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 299,
"defs": 238
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "Stanley05.disproof",
"file": "Stanley05/Main.lean",
"line": 112
},
{
"name": "Stanley05.no_rank_two_partition",
"file": "Stanley05/Main.lean",
"line": 108
},
{
"name": "Stanley05.small_counterexample",
"file": "Stanley05/Smaller.lean",
"line": 23
},
{
"name": "Stanley05.ball_counterexample",
"file": "Stanley05/Smaller.lean",
"line": 36
},
{
"name": "Stanley05.ballComplex",
"file": "Stanley05/Embed.lean",
"line": 220
},
{
"name": "Stanley05.disproof_small",
"file": "Stanley05/Smaller.lean",
"line": 51
},
{
"name": "Stanley05.disproof_ball",
"file": "Stanley05/Smaller.lean",
"line": 57
}
],
"zip": "zips/stanley-05-f647865.zip",
"zipBytes": 44614,
"fileCount": 15,
"lineCount": 2910,
"flagged": []
},
{
"id": "Stanley-06",
"root": "research/stanley-06",
"headline": "Stanley06/Main.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "stanley-06",
"title": "Are Cohen–Macaulay complexes partitionable?",
"problemStatus": "Disproved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/stanley-06",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/stanley-06",
"base": "../research/stanley-06/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 92,
"defs": 49
},
"toolchain": "leanprover/lean4:v4.37.0",
"mathlib": "v4.37.0",
"usesMathlib": true,
"mains": [
{
"name": "Stanley06.stanley06",
"file": "Stanley06/Main.lean",
"line": 22
},
{
"name": "Stanley06.not_all_cohenMacaulay_partitionable",
"file": "Stanley06/Main.lean",
"line": 28
},
{
"name": "Stanley06.C3_cohenMacaulay",
"file": "Stanley06/CohenMacaulay.lean",
"line": 609
},
{
"name": "Stanley06.C3_not_partitionable",
"file": "Stanley06/NotPartitionable.lean",
"line": 309
}
],
"zip": "zips/stanley-06-7cca549.zip",
"zipBytes": 41201,
"fileCount": 10,
"lineCount": 2175,
"flagged": []
},
{
"id": "Stanley-20",
"root": "research/stanley-20/project",
"headline": "Stanley20.lean",
"check": "Stanley20.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "stanley-20",
"title": "The Neggers–Stanley conjecture",
"problemStatus": "Disproved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/stanley-20",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/stanley-20/project",
"base": "../research/stanley-20/project/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 13,
"defs": 12
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "disproof",
"file": "Stanley20.lean",
"line": 227
}
],
"zip": "zips/stanley-20-7cca549.zip",
"zipBytes": 7168,
"fileCount": 1,
"lineCount": 233,
"flagged": []
},
{
"id": "Stanley-22",
"root": "research/stanley-22/lean",
"headline": "Stable.lean",
"check": "Build.lean",
"checkCmd": "lake env lean -s131072 Build.lean",
"status": "full",
"goals": "stanley-22",
"repo": "SimonRJ/simonrj.github.io",
"slug": "stanley-22",
"title": "Are claw-free graphs Schur-positive?",
"problemStatus": "Disproved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/stanley-22",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/stanley-22/lean",
"base": "../research/stanley-22/lean/",
"notes": "../GUIDE.md",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 32,
"defs": 46
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "",
"usesMathlib": false,
"mains": [
{
"name": "line_simple",
"file": "Colourings.lean",
"line": 92
},
{
"name": "line_claw_free",
"file": "Colourings.lean",
"line": 100
},
{
"name": "mem_colourings",
"file": "Colourings.lean",
"line": 47
},
{
"name": "colourings_nodup",
"file": "Colourings.lean",
"line": 71
},
{
"name": "permutations4_complete",
"file": "Permutations.lean",
"line": 19
},
{
"name": "permutations4_once",
"file": "Permutations.lean",
"line": 26
},
{
"name": "detCoeff_eq_leibniz",
"file": "Permutations.lean",
"line": 42
},
{
"name": "extract",
"file": "Schur.lean",
"line": 73
},
{
"name": "proper_count",
"file": "Count.lean",
"line": 5
},
{
"name": "second_count",
"file": "Totals.lean",
"line": 6
},
{
"name": "negative_coefficient",
"file": "Stanley22.lean",
"line": 29
},
{
"name": "second_coefficient",
"file": "Second.lean",
"line": 16
},
{
"name": "obstruction",
"file": "Schur.lean",
"line": 83
},
{
"name": "full_implies_four",
"file": "Stable.lean",
"line": 141
},
{
"name": "first_failure",
"file": "Stable.lean",
"line": 157
},
{
"name": "second_failure",
"file": "Stable.lean",
"line": 163
},
{
"name": "stanley_22",
"file": "Stable.lean",
"line": 169
},
{
"name": "disproof",
"file": "Stable.lean",
"line": 174
}
],
"zip": "zips/stanley-22-7cca549.zip",
"zipBytes": 15002,
"fileCount": 10,
"lineCount": 613,
"flagged": []
},
{
"id": "Stanley-24",
"root": "research/stanley-24",
"headline": "Stanley24/Main.lean",
"check": "AxiomCheck.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "stanley-24",
"title": "The monotone column permanent conjecture",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/stanley-24",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/stanley-24",
"base": "../research/stanley-24/",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 65,
"defs": 12
},
"toolchain": "leanprover/lean4:v4.37.1",
"mathlib": "v4.37.1",
"usesMathlib": true,
"mains": [
{
"name": "Stanley24.stableOn_columnPoly_of_decreasing",
"file": "Stanley24/Main.lean",
"line": 467
},
{
"name": "Stanley24.stableOn_columnPoly_of_increasing",
"file": "Stanley24/Main.lean",
"line": 522
},
{
"name": "Stanley24.stanley24",
"file": "Stanley24/Main.lean",
"line": 580
}
],
"zip": "zips/stanley-24-7cca549.zip",
"zipBytes": 29391,
"fileCount": 6,
"lineCount": 2110,
"flagged": []
},
{
"id": "Other-01",
"root": "research/other-01/lean",
"headline": "Other01/Main.lean",
"check": "CheckAll.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "other-01",
"title": "How far apart can two Miura-ori folds be?",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/other-01",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/other-01/lean",
"base": "../research/other-01/lean/",
"notes": "../GUIDE.md",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 119,
"defs": 44
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "Miura.diam_flipGraph",
"file": "Other01/Main.lean",
"line": 76
},
{
"name": "Miura.diam_flipGraph_eq_Dmn",
"file": "Other01/Main.lean",
"line": 64
},
{
"name": "Miura.flipGraph_connected",
"file": "Other01/Main.lean",
"line": 68
},
{
"name": "Miura.slowest_chain",
"file": "Other01/SlowestChain.lean",
"line": 65
},
{
"name": "Miura.slowest_chain_sharp",
"file": "Other01/SlowestChain.lean",
"line": 105
},
{
"name": "Miura.disp_le_Dmn",
"file": "Other01/Chain.lean",
"line": 105
},
{
"name": "Miura.Dmn_closed_form",
"file": "Other01/ClosedForm.lean",
"line": 112
},
{
"name": "Miura.edist_flipGraph",
"file": "Other01/FlipGraph.lean",
"line": 382
},
{
"name": "Miura.iso",
"file": "Other01/Compression.lean",
"line": 353
},
{
"name": "Miura.step_price",
"file": "Other01/Weights.lean",
"line": 165
},
{
"name": "Miura.Lam_top",
"file": "Other01/Weights.lean",
"line": 143
},
{
"name": "Miura.disp_eq_levelSum",
"file": "Other01/Dispersion.lean",
"line": 160
}
],
"zip": "zips/other-01-7cca549.zip",
"zipBytes": 34762,
"fileCount": 12,
"lineCount": 2191,
"flagged": []
},
{
"id": "Other-02",
"root": "research/other-02/lean",
"headline": "Other02/Final.lean",
"check": "CheckAll.lean",
"status": "full",
"repo": "SimonRJ/simonrj.github.io",
"slug": "other-02",
"title": "How many Miura-ori patterns allow exactly 8 flips?",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/other-02",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/7cca5498d587665878d574798938cb38ee7c4550/research/other-02/lean",
"base": "../research/other-02/lean/",
"notes": "../GUIDE.md",
"commit": "7cca5498d587665878d574798938cb38ee7c4550",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 419,
"defs": 160
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "Miura8.degree_eight",
"file": "Other02/Final.lean",
"line": 155
},
{
"name": "Miura8.aggregate_eight",
"file": "Other02/Final.lean",
"line": 165
},
{
"name": "Miura8.E8_formula",
"file": "Other02/Final.lean",
"line": 52
},
{
"name": "Miura8.guptaInputs",
"file": "Other02/Final.lean",
"line": 88
},
{
"name": "Miura8.transferTables",
"file": "Other02/Final.lean",
"line": 104
},
{
"name": "Miura8.Ecount_growth",
"file": "Other02/Inputs.lean",
"line": 232
},
{
"name": "Miura8.DP.v9_8",
"file": "Other02/Tables10.lean",
"line": 26
},
{
"name": "Miura8.degree_eight_remainder_bound",
"file": "Other02/Main.lean",
"line": 466
},
{
"name": "Miura8.remainder_bound",
"file": "Other02/Main.lean",
"line": 372
},
{
"name": "Miura8.aggregate_degree_five",
"file": "Other02/Main.lean",
"line": 490
},
{
"name": "Miura8.E8_eq_p8hat",
"file": "Other02/Main.lean",
"line": 218
},
{
"name": "Miura8.six_row_unique",
"file": "Other02/Main.lean",
"line": 185
},
{
"name": "Miura8.bivariate_low_degree",
"file": "Other02/PolyLemmas.lean",
"line": 147
},
{
"name": "Miura8.univariate_low_degree",
"file": "Other02/PolyLemmas.lean",
"line": 181
},
{
"name": "Miura8.Ecount_eight",
"file": "Other02/Defs.lean",
"line": 166
},
{
"name": "Miura8.Ecount_comm",
"file": "Other02/Defs.lean",
"line": 226
}
],
"zip": "zips/other-02-7cca549.zip",
"zipBytes": 71763,
"fileCount": 19,
"lineCount": 5107,
"flagged": []
},
{
"id": "Other-03",
"root": "research/other-03",
"headline": "Hopkins/ContourPattern.lean",
"check": "CheckAll.lean",
"status": "full",
"dependsOn": "Other-04",
"repo": "SimonRJ/simonrj.github.io",
"slug": "other-03",
"title": "How negative, or how zero, can a row of the character table be?",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/other-03",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/ec34999080da6050ab59b586241887ce12d6a87a/research/other-03",
"base": "../research/other-03/",
"commit": "ec34999080da6050ab59b586241887ce12d6a87a",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 1366,
"defs": 420
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "Hopkins.Standard.negative",
"file": "Hopkins/Standard.lean",
"line": 27
},
{
"name": "Hopkins.Standard.vanishing",
"file": "Hopkins/Standard.lean",
"line": 51
},
{
"name": "Hopkins.trace_limit",
"file": "Hopkins/ContourPattern.lean",
"line": 560
},
{
"name": "Hopkins.trace_supremum",
"file": "Hopkins/ContourPattern.lean",
"line": 568
},
{
"name": "Hopkins.trace_exceeds",
"file": "Hopkins/ContourPattern.lean",
"line": 564
},
{
"name": "Hopkins.pattern_estimate",
"file": "Hopkins/ContourPattern.lean",
"line": 502
},
{
"name": "Hopkins.Zeros.maximum_limit",
"file": "ZTrace.lean",
"line": 80
}
],
"zip": "zips/other-03-ec34999.zip",
"zipBytes": 2875623,
"fileCount": 251,
"lineCount": 26221,
"flagged": []
},
{
"id": "Other-04",
"root": "research/other-04",
"headline": "Contour/Consequences.lean",
"check": "CheckAll.lean",
"status": "full",
"dependsOn": "OPAC-038",
"repo": "SimonRJ/simonrj.github.io",
"slug": "other-04",
"title": "Do Watts’ block rows reach 1 − 1/e negative?",
"problemStatus": "Solved",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/other-04",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/ec34999080da6050ab59b586241887ce12d6a87a/research/other-04",
"base": "../research/other-04/",
"commit": "ec34999080da6050ab59b586241887ce12d6a87a",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 2498,
"defs": 1035
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "Contour.AllRatios.proposition_two",
"file": "Contour/AllRatios.lean",
"line": 420
},
{
"name": "OPAC038.Limit.comparison_every_ratio",
"file": "Contour/Consequences.lean",
"line": 13
},
{
"name": "OPAC038.Limit.negative_limit",
"file": "Contour/Consequences.lean",
"line": 18
},
{
"name": "OPAC038.Limit.zero_limit",
"file": "Contour/Consequences.lean",
"line": 24
},
{
"name": "OPAC038.Limit.maximum_bound",
"file": "Contour/Consequences.lean",
"line": 30
}
],
"zip": "zips/other-04-ec34999.zip",
"zipBytes": 2384298,
"fileCount": 439,
"lineCount": 49461,
"flagged": []
},
{
"id": "Other-20",
"root": "research/other-20",
"headline": "SignLaws/Full.lean",
"check": "CheckAll.lean",
"status": "progress",
"dependsOn": "Other-03",
"repo": "SimonRJ/simonrj.github.io",
"slug": "other-20",
"title": "Which mixes of plus, zero and minus can a character table have?",
"problemStatus": "Partial",
"repoUrl": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/other-20",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/f53a8fcd0670d0b64451b8d3b85c4bce87ac4970/research/other-20",
"base": "../research/other-20/",
"commit": "f53a8fcd0670d0b64451b8d3b85c4bce87ac4970",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 1467,
"defs": 410
},
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "v4.19.0",
"usesMathlib": true,
"mains": [
{
"name": "SignLaws.odd_column",
"file": "SignLaws/Balance.lean",
"line": 82
},
{
"name": "SignLaws.alternating_negative",
"file": "SignLaws/Alternating.lean",
"line": 64
},
{
"name": "SignLaws.alternating_vanishing",
"file": "SignLaws/Alternating.lean",
"line": 107
},
{
"name": "SignLaws.edge",
"file": "SignLaws/Edge.lean",
"line": 20
},
{
"name": "SignLaws.alternating_edge",
"file": "SignLaws/AltEdge.lean",
"line": 356
},
{
"name": "SignLaws.Hook.some_zeros",
"file": "SignLaws/HookZeros.lean",
"line": 313
},
{
"name": "SignLaws.every_row_share",
"file": "SignLaws/Full.lean",
"line": 353
},
{
"name": "SignLaws.every_alternating_share",
"file": "SignLaws/Full.lean",
"line": 368
},
{
"name": "SignLaws.shape_cumulants",
"file": "SignLaws/ShapeCumulants.lean",
"line": 276
},
{
"name": "SignLaws.Shape.generating",
"file": "SignLaws/ShapeCumulants.lean",
"line": 226
},
{
"name": "SignLaws.Interior.inside",
"file": "SignLaws/Interior.lean",
"line": 468
},
{
"name": "SignLaws.wreath_zeros",
"file": "SignLaws/WreathZero.lean",
"line": 195
},
{
"name": "SignLaws.even_signed_zeros",
"file": "SignLaws/WreathZero.lean",
"line": 207
},
{
"name": "SignLaws.every_wreath_share",
"file": "SignLaws/EvenSigned.lean",
"line": 402
},
{
"name": "SignLaws.every_even_signed_share",
"file": "SignLaws/EvenSigned.lean",
"line": 422
},
{
"name": "SignLaws.odd_long_column",
"file": "SignLaws/LongColumn.lean",
"line": 230
},
{
"name": "SignLaws.even_long_column",
"file": "SignLaws/LongEven.lean",
"line": 179
},
{
"name": "SignLaws.column_segment",
"file": "SignLaws/ColumnLimits.lean",
"line": 71
},
{
"name": "SignLaws.column_zero_segment",
"file": "SignLaws/ColumnLimits.lean",
"line": 122
},
{
"name": "SignLaws.short_columns",
"file": "SignLaws/FixColumn.lean",
"line": 166
},
{
"name": "SignLaws.odd_short_columns",
"file": "SignLaws/FixColumn.lean",
"line": 192
},
{
"name": "SignLaws.two_even_columns",
"file": "SignLaws/FixArcsin.lean",
"line": 263
},
{
"name": "SignLaws.Fix.joint_exists",
"file": "SignLaws/FixGauss.lean",
"line": 132
},
{
"name": "SignLaws.Master.master_formula",
"file": "SignLaws/MasterFormula.lean",
"line": 491
},
{
"name": "SignLaws.Master.admissible_share",
"file": "SignLaws/MasterShare.lean",
"line": 85
}
],
"zip": "zips/other-20-f53a8fc.zip",
"zipBytes": 3377844,
"fileCount": 119,
"lineCount": 32697,
"flagged": []
},
{
"id": "OPAC-012",
"repo": "pseudoeffective/opac012",
"root": "",
"copy": false,
"status": "external",
"slug": "opac-012",
"title": "An alternating sum of q-factorials",
"problemStatus": "Solved",
"repoUrl": "https://github.com/pseudoeffective/opac012",
"archive": "https://github.com/pseudoeffective/opac012/archive/702761202a624c540989662524792f8663241f9e.zip",
"browse": "https://github.com/pseudoeffective/opac012/tree/702761202a624c540989662524792f8663241f9e",
"commit": "702761202a624c540989662524792f8663241f9e",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 101,
"defs": 18
},
"toolchain": "leanprover/lean4:v4.34.1",
"mathlib": "v4.34.1",
"usesMathlib": true,
"mains": [
{
"name": "opac012_coeffNonneg",
"line": 45,
"file": "lean/OPAC012/Main.lean"
},
{
"name": "S_coeffNonneg",
"line": 31,
"file": "lean/OPAC012/Main.lean"
},
{
"name": "F_coeffNonneg_of_ge",
"line": 8,
"file": "lean/OPAC012/Main.lean"
}
],
"fileCount": 8,
"lineCount": 1936,
"flagged": [],
"base": "https://raw.githubusercontent.com/pseudoeffective/opac012/702761202a624c540989662524792f8663241f9e/",
"headline": "lean/OPAC012/Main.lean"
},
{
"id": "OPAC-018",
"slug": "opac-018",
"title": "Squashed root polytopes never double",
"status": "external",
"problemStatus": "Solved",
"repo": "Alex Chengyu Li · v1.0.0",
"repoUrl": "https://doi.org/10.5281/zenodo.22313851",
"root": "",
"commit": "fdda2ac67da20bd4fd7d8e775cdd1d85185179002b316371316e8eb7d780cf38",
"release": "v1.0.0",
"browse": "https://github.com/SimonRJ/simonrj.github.io/tree/main/research/opac-018/lean",
"base": "/research/opac-018/lean/",
"archive": "/lean/zips/Li_Root_Polytope_Projection_Lean4_v1.0.0.zip",
"headline": "RootPolytopeProjections/PublicationTheorem.lean",
"mains": [
{
"name": "publication_root_polytope_projection_lt_two",
"file": "RootPolytopeProjections/PublicationTheorem.lean",
"line": 41
},
{
"name": "rootSubspace_projection_mem_smul_and_le_norm_sq_div",
"file": "RootPolytopeProjections/ArbitraryRootSubspace.lean",
"line": 29
},
{
"name": "antidominant_mem_smul_and_le_norm_sq_div",
"file": "RootPolytopeProjections/AntidominantGauge.lean",
"line": 78
},
{
"name": "fundamentalWeight_mem_rootPolytope_smul",
"file": "RootPolytopeProjections/FundamentalWeightBound.lean",
"line": 139
},
{
"name": "inner_dualBasis_nonneg_of_pairwise_inner_nonpos",
"file": "RootPolytopeProjections/DualBasisNonnegative.lean",
"line": 24
},
{
"name": "weighted_linear_le_quadratic",
"file": "RootPolytopeProjections/CoreInequality.lean",
"line": 16
},
{
"name": "mem_smul_of_mem_smul_of_nonneg_le",
"file": "RootPolytopeProjections/PublicationTheorem.lean",
"line": 19
},
{
"name": "rootSubspace_projection_gauge_lt_two",
"file": "RootPolytopeProjections/ArbitraryRootSubspace.lean",
"line": 140
}
],
"toolchain": "leanprover/lean4:v4.32.0-rc1",
"mathlib": "6f6d267d6dab",
"lead": "Alex Chengyu Li proves that one scale factor below two covers the projections of all points in the root polytope.",
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 138,
"defs": 47
},
"fileCount": 29,
"lineCount": 4298,
"flagged": []
},
{
"id": "Other-05",
"title": "The 1/3–2/3 conjecture",
"slug": "other-05",
"status": "external",
"repo": "sheilman77/one_third_two_thirds_formal",
"commit": "2653622556af6971f11ee0e3304bd5c648eef38e",
"problemStatus": "Proof proposed",
"repoUrl": "https://github.com/sheilman77/one_third_two_thirds_formal",
"toolchain": "leanprover/lean4:v4.19.0",
"mathlib": "",
"lead": "The NOTT project proves the balanced-pair conclusion assuming Kahn and Saks’s rank-difference log-concavity theorem. The finite certificate uses native_decide. This is a separate development from Aguilera’s proof.",
"headline": "native/NativeTheorem.lean",
"base": "",
"browse": "https://github.com/sheilman77/one_third_two_thirds_formal/tree/2653622556af6971f11ee0e3304bd5c648eef38e",
"archive": "https://raw.githubusercontent.com/sheilman77/one_third_two_thirds_formal/2653622556af6971f11ee0e3304bd5c648eef38e/NOTT-native-decide.zip",
"archiveOnly": true,
"archiveDigest": "f698397661362859bc7c239bc0814de949ccefdc83fa3a598e2a86d55cf66ce5",
"bundle": false,
"mains": [
{
"name": "conjecture",
"line": 26,
"file": "native/NativeTheorem.lean"
},
{
"name": "classification",
"line": 12,
"file": "native/NativeTheorem.lean"
},
{
"name": "gap",
"line": 19,
"file": "native/NativeTheorem.lean"
},
{
"name": "width_three_or_more",
"line": 32,
"file": "native/NativeTheorem.lean"
}
],
"flagged": [
{
"path": "native/NativeCertificate.lean",
"native_decide": 1
},
{
"path": "native/NativePart000.lean",
"native_decide": 1
},
{
"path": "native/NativePart001.lean",
"native_decide": 1
},
{
"path": "native/NativePart002.lean",
"native_decide": 1
},
{
"path": "native/NativePart003.lean",
"native_decide": 1
},
{
"path": "native/NativePart004.lean",
"native_decide": 1
},
{
"path": "native/NativePart005.lean",
"native_decide": 1
},
{
"path": "native/NativePart006.lean",
"native_decide": 1
},
{
"path": "native/NativePart007.lean",
"native_decide": 1
},
{
"path": "native/NativePart008.lean",
"native_decide": 1
},
{
"path": "native/NativePart009.lean",
"native_decide": 1
},
{
"path": "native/NativePart010.lean",
"native_decide": 1
},
{
"path": "native/NativePart011.lean",
"native_decide": 1
},
{
"path": "native/NativePart012.lean",
"native_decide": 1
},
{
"path": "native/NativePart013.lean",
"native_decide": 1
},
{
"path": "native/NativePart014.lean",
"native_decide": 1
},
{
"path": "native/NativePart015.lean",
"native_decide": 1
},
{
"path": "native/NativePart016.lean",
"native_decide": 1
},
{
"path": "native/NativePart017.lean",
"native_decide": 1
},
{
"path": "native/NativePart018.lean",
"native_decide": 1
},
{
"path": "native/NativePart019.lean",
"native_decide": 1
},
{
"path": "native/NativePart020.lean",
"native_decide": 1
},
{
"path": "native/NativePart021.lean",
"native_decide": 1
},
{
"path": "native/NativePart022.lean",
"native_decide": 1
},
{
"path": "native/NativePart023.lean",
"native_decide": 1
},
{
"path": "native/NativePart024.lean",
"native_decide": 1
},
{
"path": "native/NativePart025.lean",
"native_decide": 1
},
{
"path": "native/NativePart026.lean",
"native_decide": 1
},
{
"path": "native/NativePart027.lean",
"native_decide": 1
},
{
"path": "native/NativePart028.lean",
"native_decide": 1
},
{
"path": "native/NativePart029.lean",
"native_decide": 1
},
{
"path": "native/NativePart030.lean",
"native_decide": 1
},
{
"path": "native/NativePart031.lean",
"native_decide": 1
},
{
"path": "native/NativePart032.lean",
"native_decide": 1
},
{
"path": "native/NativePart033.lean",
"native_decide": 1
},
{
"path": "native/NativePart034.lean",
"native_decide": 1
},
{
"path": "native/NativePart035.lean",
"native_decide": 1
},
{
"path": "native/NativePart036.lean",
"native_decide": 1
},
{
"path": "native/NativePart037.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S00.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S01.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S02.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S03.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S04.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S05.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S06.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S07.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S08.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S09.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S10.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S11.lean",
"native_decide": 1
},
{
"path": "native/NativePart038S12.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S00.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S01.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S02.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S03.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S04.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S05.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S06.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S07.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S08.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S09.lean",
"native_decide": 1
},
{
"path": "native/NativePart039S10.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S00.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S01.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S02.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S03.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S04.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S05.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S06.lean",
"native_decide": 1
},
{
"path": "native/NativePart040S07.lean",
"native_decide": 1
},
{
"path": "native/NativePart041S00.lean",
"native_decide": 1
},
{
"path": "native/NativePart041S01.lean",
"native_decide": 1
},
{
"path": "native/NativePart041S02.lean",
"native_decide": 1
},
{
"path": "native/NativePart041S03.lean",
"native_decide": 1
},
{
"path": "native/NativePart041S04.lean",
"native_decide": 1
},
{
"path": "native/NativePart041S05.lean",
"native_decide": 1
},
{
"path": "native/NativePart041S06.lean",
"native_decide": 1
},
{
"path": "native/NativePart042.lean",
"native_decide": 1
},
{
"path": "native/NativePart043.lean",
"native_decide": 1
},
{
"path": "native/NativePart044.lean",
"native_decide": 1
},
{
"path": "native/NativePart045.lean",
"native_decide": 1
},
{
"path": "native/NativePart046.lean",
"native_decide": 1
},
{
"path": "native/NativePart047.lean",
"native_decide": 1
},
{
"path": "native/NativePart048.lean",
"native_decide": 1
},
{
"path": "native/NativePart049.lean",
"native_decide": 1
},
{
"path": "native/NativePart050.lean",
"native_decide": 1
},
{
"path": "native/NativePart051.lean",
"native_decide": 1
},
{
"path": "native/NativePart052.lean",
"native_decide": 1
},
{
"path": "native/NativePart053.lean",
"native_decide": 1
},
{
"path": "native/NativePart054.lean",
"native_decide": 1
},
{
"path": "native/NativePart055.lean",
"native_decide": 1
},
{
"path": "native/NativePart056.lean",
"native_decide": 1
},
{
"path": "native/NativePart057.lean",
"native_decide": 1
},
{
"path": "native/NativePart058.lean",
"native_decide": 1
},
{
"path": "native/NativePart059.lean",
"native_decide": 1
},
{
"path": "native/NativePart060.lean",
"native_decide": 1
},
{
"path": "native/NativePart061.lean",
"native_decide": 1
},
{
"path": "native/NativePart062.lean",
"native_decide": 1
},
{
"path": "native/NativePart063.lean",
"native_decide": 1
},
{
"path": "native/NativePart064.lean",
"native_decide": 1
},
{
"path": "native/NativePart065.lean",
"native_decide": 1
},
{
"path": "native/NativePart066.lean",
"native_decide": 1
},
{
"path": "native/NativePart067.lean",
"native_decide": 1
},
{
"path": "native/NativePart068.lean",
"native_decide": 1
},
{
"path": "native/NativePart069.lean",
"native_decide": 1
},
{
"path": "native/NativePart070.lean",
"native_decide": 1
},
{
"path": "native/NativePart071.lean",
"native_decide": 1
},
{
"path": "native/NativePart072.lean",
"native_decide": 1
},
{
"path": "native/NativePart073.lean",
"native_decide": 1
},
{
"path": "native/NativePart074.lean",
"native_decide": 1
},
{
"path": "native/NativePart075.lean",
"native_decide": 1
},
{
"path": "native/NativePart076.lean",
"native_decide": 1
},
{
"path": "native/NativePart077.lean",
"native_decide": 1
},
{
"path": "native/NativePart078.lean",
"native_decide": 1
},
{
"path": "native/NativePart079.lean",
"native_decide": 1
},
{
"path": "native/NativePart080.lean",
"native_decide": 1
},
{
"path": "native/NativePart081.lean",
"native_decide": 1
},
{
"path": "native/NativePart082.lean",
"native_decide": 1
},
{
"path": "native/NativePart083.lean",
"native_decide": 1
},
{
"path": "native/NativePart084.lean",
"native_decide": 1
},
{
"path": "native/NativePart085.lean",
"native_decide": 1
},
{
"path": "native/NativePart086.lean",
"native_decide": 1
},
{
"path": "native/NativePart087.lean",
"native_decide": 1
},
{
"path": "native/NativePart088.lean",
"native_decide": 1
},
{
"path": "native/NativePart089.lean",
"native_decide": 1
},
{
"path": "native/NativePart090.lean",
"native_decide": 1
},
{
"path": "native/NativePart091.lean",
"native_decide": 1
},
{
"path": "native/NativePart092.lean",
"native_decide": 1
},
{
"path": "native/NativePart093.lean",
"native_decide": 1
},
{
"path": "native/NativePart094.lean",
"native_decide": 1
},
{
"path": "native/NativePart095.lean",
"native_decide": 1
},
{
"path": "NativeControls.lean",
"native_decide": 7
}
],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 139,
"theorems": 26307,
"defs": 5739
},
"fileCount": 646,
"lineCount": 130123
},
{
"id": "Other-06",
"title": "The Dittert conjecture",
"status": "external",
"slug": "other-06",
"repo": "tadamcz/dittert",
"commit": "24f99443fb899c486fe3eca36c4bf2c55a93569a",
"problemStatus": "Solved",
"repoUrl": "https://github.com/tadamcz/dittert",
"toolchain": "",
"mathlib": "",
"lead": "Tom Adamczewski’s project covers the inequality and equality case in every dimension, independently of Dai and co-authors.",
"base": "https://raw.githubusercontent.com/tadamcz/dittert/24f99443fb899c486fe3eca36c4bf2c55a93569a/",
"browse": "https://github.com/tadamcz/dittert/tree/24f99443fb899c486fe3eca36c4bf2c55a93569a",
"archive": "https://github.com/tadamcz/dittert/archive/24f99443fb899c486fe3eca36c4bf2c55a93569a.zip",
"headline": "Dittert/Proof.lean",
"root": "",
"mains": [
{
"name": "dittert_conjecture",
"line": 9128,
"file": "Dittert/Proof.lean"
},
{
"name": "J",
"line": 9112,
"file": "Dittert/Proof.lean"
},
{
"name": "K",
"line": 9098,
"file": "Dittert/Proof.lean"
},
{
"name": "resolved",
"line": 9055,
"file": "Dittert/Proof.lean"
}
],
"flagged": [
{
"path": "Challenge.lean",
"sorry": 1
}
],
"scan": {
"sorry": 1,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 608,
"defs": 280
},
"fileCount": 5,
"lineCount": 9282,
"bundle": true
},
{
"id": "Other-07",
"title": "Problems in Latin squares",
"status": "external",
"slug": "other-07",
"repo": "google-deepmind/formal-conjectures",
"commit": "e688457d92e4b8e29c5b1d9929df72c01d00191a",
"problemStatus": "Partial",
"repoUrl": "https://github.com/google-deepmind/formal-conjectures",
"toolchain": "",
"mathlib": "",
"lead": "Formal Conjectures proves the even cyclic case has no transversal. The two general conjectures appear as statements with proof gaps.",
"base": "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/e688457d92e4b8e29c5b1d9929df72c01d00191a/",
"browse": "https://github.com/google-deepmind/formal-conjectures/tree/e688457d92e4b8e29c5b1d9929df72c01d00191a",
"archive": "https://github.com/google-deepmind/formal-conjectures/archive/e688457d92e4b8e29c5b1d9929df72c01d00191a.zip",
"headline": "FormalConjectures/Paper/LatinSquare.lean",
"root": "",
"mains": [
{
"name": "z_zero",
"line": 109,
"file": "FormalConjectures/Paper/LatinSquare.lean"
},
{
"name": "z_odd_values",
"line": 117,
"file": "FormalConjectures/Paper/LatinSquare.lean"
},
{
"name": "z_even",
"line": 121,
"file": "FormalConjectures/Paper/LatinSquare.lean"
},
{
"name": "z",
"line": 99,
"file": "FormalConjectures/Paper/LatinSquare.lean"
}
],
"flagged": [
{
"path": "FormalConjectures/Paper/LatinSquare.lean",
"sorry": 10,
"native_decide": 1
}
],
"scan": {
"sorry": 10,
"admit": 0,
"axiom": 0,
"native_decide": 1,
"theorems": 12,
"defs": 6
},
"fileCount": 1,
"lineCount": 264,
"bundle": true
},
{
"id": "Other-08",
"title": "The lonely runner conjecture",
"status": "external",
"slug": "other-08",
"repo": "silverdavi/lonely-runner",
"commit": "fd974da2ae3005e88234f4a756561be865078f41",
"problemStatus": "Partial",
"repoUrl": "https://github.com/silverdavi/lonely-runner",
"toolchain": "",
"mathlib": "",
"lead": "David Silver’s separate project includes Lean proofs through ten runners. Larger cases also use external computations.",
"base": "https://raw.githubusercontent.com/silverdavi/lonely-runner/fd974da2ae3005e88234f4a756561be865078f41/",
"browse": "https://github.com/silverdavi/lonely-runner/tree/fd974da2ae3005e88234f4a756561be865078f41",
"archive": "https://github.com/silverdavi/lonely-runner/archive/fd974da2ae3005e88234f4a756561be865078f41.zip",
"headline": "lrc20/Uniform.lean",
"root": "",
"mains": [
{
"name": "reuse_from_geometry",
"line": 386,
"file": "lrc20/Uniform.lean"
},
{
"name": "reuse_all",
"line": 374,
"file": "lrc20/Uniform.lean"
},
{
"name": "extend_to_nineteen",
"line": 370,
"file": "lrc20/Uniform.lean"
},
{
"name": "reuse_through_eighteen",
"line": 363,
"file": "lrc20/Uniform.lean"
}
],
"flagged": [],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 151,
"defs": 143
},
"fileCount": 3,
"lineCount": 5827,
"bundle": true
},
{
"id": "Other-09",
"title": "Shortest superpermutations",
"status": "external",
"slug": "other-09",
"repo": "jhalfar/superpermutation-almanac-lean",
"commit": "7b7b96dd3c8c9b83cb517e370deaec58cff5b6f6",
"problemStatus": "Partial",
"repoUrl": "https://github.com/jhalfar/superpermutation-almanac-lean",
"toolchain": "",
"mathlib": "",
"lead": "Jakub Halfar’s lower bound matches Houston’s construction for six symbols. Seven symbols remain open.",
"base": "https://raw.githubusercontent.com/jhalfar/superpermutation-almanac-lean/7b7b96dd3c8c9b83cb517e370deaec58cff5b6f6/",
"browse": "https://github.com/jhalfar/superpermutation-almanac-lean/tree/7b7b96dd3c8c9b83cb517e370deaec58cff5b6f6",
"archive": "https://github.com/jhalfar/superpermutation-almanac-lean/archive/7b7b96dd3c8c9b83cb517e370deaec58cff5b6f6.zip",
"headline": "AlmanacSolution.lean",
"root": "",
"mains": [
{
"name": "lower_six_kernel",
"line": 9,
"file": "AlmanacSolution.lean"
}
],
"flagged": [
{
"path": "AlmanacChallenge.lean",
"sorry": 1
}
],
"scan": {
"sorry": 1,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 3397,
"defs": 1315
},
"fileCount": 593,
"lineCount": 115849
},
{
"id": "Other-10",
"title": "Map and stamp folding",
"status": "external",
"slug": "other-10",
"repo": "daniel-munro/leaps-in-bounds",
"commit": "1e83f5e71666296e64e27e6d056de98c50cc5958",
"problemStatus": "Partial",
"repoUrl": "https://github.com/daniel-munro/leaps-in-bounds",
"toolchain": "",
"mathlib": "",
"lead": "Leaps in Bounds uses noncrossing permutations to prove upper bounds for strips of four to seven stamps.",
"base": "https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/1e83f5e71666296e64e27e6d056de98c50cc5958/",
"browse": "https://github.com/daniel-munro/leaps-in-bounds/tree/1e83f5e71666296e64e27e6d056de98c50cc5958",
"archive": "https://github.com/daniel-munro/leaps-in-bounds/archive/1e83f5e71666296e64e27e6d056de98c50cc5958.zip",
"headline": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean",
"root": "",
"mains": [
{
"name": "upper_of_count",
"line": 124,
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean"
},
{
"name": "upper_four",
"line": 143,
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean"
},
{
"name": "ok_levels",
"line": 103,
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean"
},
{
"name": "upper_five",
"line": 145,
"file": "formal/LeapsInBounds/Proofs/StampFoldingCount.lean"
}
],
"flagged": [],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 11,
"defs": 5
},
"fileCount": 1,
"lineCount": 151,
"bundle": true
},
{
"id": "Other-11",
"title": "The no-three-in-line problem",
"status": "external",
"slug": "other-11",
"repo": "google-deepmind/formal-conjectures",
"commit": "e688457d92e4b8e29c5b1d9929df72c01d00191a",
"problemStatus": "Partial",
"repoUrl": "https://github.com/google-deepmind/formal-conjectures",
"toolchain": "",
"mathlib": "",
"lead": "Formal Conjectures proves the general column bound. Setting k = 3 gives 2n. Whether every grid attains it is open.",
"base": "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/e688457d92e4b8e29c5b1d9929df72c01d00191a/",
"browse": "https://github.com/google-deepmind/formal-conjectures/tree/e688457d92e4b8e29c5b1d9929df72c01d00191a",
"archive": "https://github.com/google-deepmind/formal-conjectures/archive/e688457d92e4b8e29c5b1d9929df72c01d00191a.zip",
"headline": "FormalConjectures/GreensOpenProblems/72.lean",
"root": "",
"mains": [
{
"name": "allowedSetSize_le",
"line": 61,
"file": "FormalConjectures/GreensOpenProblems/72.lean"
},
{
"name": "NoKInLineFor",
"line": 84,
"file": "FormalConjectures/GreensOpenProblems/72.lean"
},
{
"name": "NoKInLine.answer",
"line": 87,
"file": "FormalConjectures/GreensOpenProblems/72.lean"
},
{
"name": "NoKInLine",
"line": 98,
"file": "FormalConjectures/GreensOpenProblems/72.lean"
}
],
"flagged": [
{
"path": "FormalConjectures/GreensOpenProblems/72.lean",
"sorry": 6
}
],
"scan": {
"sorry": 6,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 6,
"defs": 4
},
"fileCount": 1,
"lineCount": 134,
"bundle": true
},
{
"id": "Other-12",
"title": "Rudin’s conjecture on squares in arithmetic progressions",
"status": "external",
"slug": "other-12",
"repo": "alexlegeartis/RudinConjecture",
"commit": "4c3aa6ce801a5231ba69d5d736a063bc595c3a76",
"problemStatus": "Solved",
"repoUrl": "https://github.com/alexlegeartis/RudinConjecture",
"toolchain": "",
"mathlib": "",
"lead": "Kravatskiy’s integration applies the formal abc theorem to the paper’s reduction. It does not identify the exact maximiser.",
"base": "https://raw.githubusercontent.com/alexlegeartis/RudinConjecture/4c3aa6ce801a5231ba69d5d736a063bc595c3a76/",
"browse": "https://github.com/alexlegeartis/RudinConjecture/tree/4c3aa6ce801a5231ba69d5d736a063bc595c3a76",
"archive": "https://github.com/alexlegeartis/RudinConjecture/archive/4c3aa6ce801a5231ba69d5d736a063bc595c3a76.zip",
"headline": "lean/integration/Unconditional.lean",
"root": "",
"mains": [
{
"name": "uniformIntegerRudin",
"line": 19,
"file": "lean/integration/Unconditional.lean"
},
{
"name": "formalConjectures_rudin",
"line": 23,
"file": "lean/integration/Unconditional.lean"
}
],
"flagged": [],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 201,
"defs": 69
},
"fileCount": 28,
"lineCount": 3674
},
{
"id": "Other-13",
"title": "The Erdős–Rado sunflower conjecture",
"status": "external",
"slug": "other-13",
"repo": "openai/math",
"commit": "25d68c071b4859f800ddbe07a3d51f37830104d2",
"problemStatus": "Solved",
"repoUrl": "https://github.com/openai/math",
"toolchain": "",
"mathlib": "",
"lead": "OpenAI’s Lean proof gives an exponential bound for equal-size sets. The paper also estimates how the base depends on the petal count.",
"base": "https://raw.githubusercontent.com/openai/math/25d68c071b4859f800ddbe07a3d51f37830104d2/",
"browse": "https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2",
"archive": "https://github.com/openai/math/archive/25d68c071b4859f800ddbe07a3d51f37830104d2.zip",
"headline": "lean/OAI/Combinatorics/Sunflower/FixedBase.lean",
"root": "",
"mains": [
{
"name": "erdosRadoSunflower",
"line": 41,
"file": "lean/OAI/Combinatorics/Sunflower/FixedBase.lean"
},
{
"name": "fixedBase_words",
"line": 15,
"file": "lean/OAI/Combinatorics/Sunflower/FixedBase.lean"
}
],
"flagged": [],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 186,
"defs": 77
},
"fileCount": 28,
"lineCount": 3418,
"bundle": true
},
{
"id": "Other-14",
"title": "Frankl’s union-closed sets conjecture",
"status": "external",
"slug": "other-14",
"repo": "lukeivers/frankl-union-closed-4002-lean4",
"commit": "5a66e6cc573ce790ac6819fd6c2e13584d952714",
"problemStatus": "Partial",
"repoUrl": "https://github.com/lukeivers/frankl-union-closed-4002-lean4",
"toolchain": "",
"mathlib": "",
"lead": "This separate project proves a stronger lower bound than the paper below. The conjecture asks for at least 50%.",
"base": "https://raw.githubusercontent.com/lukeivers/frankl-union-closed-4002-lean4/5a66e6cc573ce790ac6819fd6c2e13584d952714/",
"browse": "https://github.com/lukeivers/frankl-union-closed-4002-lean4/tree/5a66e6cc573ce790ac6819fd6c2e13584d952714",
"archive": "https://github.com/lukeivers/frankl-union-closed-4002-lean4/archive/5a66e6cc573ce790ac6819fd6c2e13584d952714.zip",
"headline": "Solution.lean",
"root": "",
"mains": [
{
"name": "frankl_union_closed_4002",
"line": 25,
"file": "Solution.lean"
},
{
"name": "frankl_union_closed_nat_4002",
"line": 33,
"file": "Solution.lean"
},
{
"name": "frankl_inclusion_monotone_4002",
"line": 42,
"file": "Solution.lean"
}
],
"flagged": [
{
"path": "Challenge.lean",
"sorry": 3
}
],
"scan": {
"sorry": 3,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 3498,
"defs": 2032
},
"fileCount": 37,
"lineCount": 49423,
"bundle": true
},
{
"id": "Other-15",
"title": "Property B and the smallest non-colourable families",
"status": "external",
"slug": "other-15",
"repo": "google-deepmind/formal-conjectures",
"commit": "e688457d92e4b8e29c5b1d9929df72c01d00191a",
"problemStatus": "Open",
"repoUrl": "https://github.com/google-deepmind/formal-conjectures",
"toolchain": "",
"mathlib": "",
"lead": "Formal Conjectures proves m(1) = 1 and m(2) = 3. Its later statements have proof gaps, including the bounds for five-element sets.",
"base": "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/e688457d92e4b8e29c5b1d9929df72c01d00191a/",
"browse": "https://github.com/google-deepmind/formal-conjectures/tree/e688457d92e4b8e29c5b1d9929df72c01d00191a",
"archive": "https://github.com/google-deepmind/formal-conjectures/archive/e688457d92e4b8e29c5b1d9929df72c01d00191a.zip",
"headline": "FormalConjectures/Wikipedia/PropertyB.lean",
"root": "",
"mains": [
{
"name": "counterexampleSizes",
"line": 49,
"file": "FormalConjectures/Wikipedia/PropertyB.lean"
},
{
"name": "ne_zero_of_mem_counterexampleSizes",
"line": 59,
"file": "FormalConjectures/Wikipedia/PropertyB.lean"
},
{
"name": "IsCounterexample",
"line": 45,
"file": "FormalConjectures/Wikipedia/PropertyB.lean"
},
{
"name": "propertyBNumber_one",
"line": 67,
"file": "FormalConjectures/Wikipedia/PropertyB.lean"
}
],
"flagged": [
{
"path": "FormalConjectures/Wikipedia/PropertyB.lean",
"sorry": 4
}
],
"scan": {
"sorry": 4,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 8,
"defs": 3
},
"fileCount": 1,
"lineCount": 145,
"bundle": true
},
{
"id": "Other-16",
"title": "Dedekind numbers",
"status": "external",
"slug": "other-16",
"repo": "google-deepmind/formal-conjectures",
"commit": "e688457d92e4b8e29c5b1d9929df72c01d00191a",
"problemStatus": "Open",
"repoUrl": "https://github.com/google-deepmind/formal-conjectures",
"toolchain": "",
"mathlib": "",
"lead": "Formal Conjectures proves the equivalence of monotone functions and antichains for counting. It does not compute M(10).",
"base": "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/e688457d92e4b8e29c5b1d9929df72c01d00191a/",
"browse": "https://github.com/google-deepmind/formal-conjectures/tree/e688457d92e4b8e29c5b1d9929df72c01d00191a",
"archive": "https://github.com/google-deepmind/formal-conjectures/archive/e688457d92e4b8e29c5b1d9929df72c01d00191a.zip",
"headline": "FormalConjectures/Wikipedia/DedekindNumber.lean",
"root": "",
"mains": [
{
"name": "M_eq_M'",
"line": 228,
"file": "FormalConjectures/Wikipedia/DedekindNumber.lean"
},
{
"name": "equivMonotoneSperner",
"line": 219,
"file": "FormalConjectures/Wikipedia/DedekindNumber.lean"
},
{
"name": "kisielewiczFormula",
"line": 238,
"file": "FormalConjectures/Wikipedia/DedekindNumber.lean"
},
{
"name": "kisielewiczFormula_zero",
"line": 243,
"file": "FormalConjectures/Wikipedia/DedekindNumber.lean"
}
],
"flagged": [
{
"path": "FormalConjectures/Wikipedia/DedekindNumber.lean",
"sorry": 5,
"native_decide": 9
}
],
"scan": {
"sorry": 5,
"admit": 0,
"axiom": 0,
"native_decide": 9,
"theorems": 25,
"defs": 13
},
"fileCount": 1,
"lineCount": 281,
"bundle": true
},
{
"id": "Other-17",
"title": "Ramsey numbers and their growth",
"status": "external",
"slug": "other-17",
"repo": "mayankkejriwal/small-ramsey-lean",
"commit": "8b95565298eb8dc503310ae7ba4ee92bc1373f85",
"problemStatus": "Open",
"repoUrl": "https://github.com/mayankkejriwal/small-ramsey-lean",
"toolchain": "",
"mathlib": "",
"lead": "Mayank Kejriwal proves R(3,3) = 6, the example in the film. The paper’s upper bound of 46 concerns R(5,5).",
"base": "https://raw.githubusercontent.com/mayankkejriwal/small-ramsey-lean/8b95565298eb8dc503310ae7ba4ee92bc1373f85/",
"browse": "https://github.com/mayankkejriwal/small-ramsey-lean/tree/8b95565298eb8dc503310ae7ba4ee92bc1373f85",
"archive": "https://github.com/mayankkejriwal/small-ramsey-lean/archive/8b95565298eb8dc503310ae7ba4ee92bc1373f85.zip",
"headline": "SmallRamsey/Ramsey.lean",
"root": "",
"mains": [
{
"name": "ramsey_3_3",
"line": 125,
"file": "SmallRamsey/Ramsey.lean"
},
{
"name": "not_ramseyProp_3_3_5",
"line": 113,
"file": "SmallRamsey/Ramsey.lean"
},
{
"name": "pentagon",
"line": 105,
"file": "SmallRamsey/Ramsey.lean"
},
{
"name": "ramseyProp_3_3_6",
"line": 82,
"file": "SmallRamsey/Ramsey.lean"
}
],
"flagged": [
{
"path": "SmallRamsey/WitnessesNative/AE_R3_12.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R3_13.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R3_15.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R3_17.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R3_18.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_13.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_14.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_15.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_16.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_18.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_19.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_20.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/AE_R4_21.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/Exoo_R3_16.lean",
"native_decide": 2
},
{
"path": "SmallRamsey/WitnessesNative/Exoo_R4_9_native.lean",
"native_decide": 2
}
],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 30,
"theorems": 413,
"defs": 62
},
"fileCount": 36,
"lineCount": 5866,
"bundle": true
},
{
"id": "Other-18",
"title": "Van der Waerden numbers",
"status": "external",
"slug": "other-18",
"repo": "openai/math",
"commit": "25d68c071b4859f800ddbe07a3d51f37830104d2",
"problemStatus": "Open",
"repoUrl": "https://github.com/openai/math",
"toolchain": "",
"mathlib": "",
"lead": "OpenAI proves a lower bound for sufficiently long progressions. This is separate from the six-term calculation in the article.",
"base": "https://raw.githubusercontent.com/openai/math/25d68c071b4859f800ddbe07a3d51f37830104d2/",
"browse": "https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2",
"archive": "https://github.com/openai/math/archive/25d68c071b4859f800ddbe07a3d51f37830104d2.zip",
"headline": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean",
"root": "",
"mains": [
{
"name": "uniform_lower_bound",
"line": 12,
"file": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean"
},
{
"name": "uniform_lower_bound_floor",
"line": 18,
"file": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean"
},
{
"name": "exists_uniform_lower_bound",
"line": 29,
"file": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean"
},
{
"name": "kthRoot_tendsto",
"line": 35,
"file": "lean/OAI/Combinatorics/ProgressionColoring/Main.lean"
}
],
"flagged": [],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 811,
"defs": 218
},
"fileCount": 115,
"lineCount": 14837,
"bundle": true
},
{
"id": "Other-19",
"title": "Counting self-avoiding walks",
"status": "external",
"slug": "other-19",
"repo": "tejasvi/connective-constant-bound",
"commit": "9a451bfefdf405ff3dcaefdfbd98262ce3ae540e",
"problemStatus": "Open",
"repoUrl": "https://github.com/tejasvi/connective-constant-bound",
"toolchain": "",
"mathlib": "",
"lead": "Tomar’s project bounds the growth constant. Its axiom report includes 181 native computation checks. Jensen’s paper counts walks of fixed lengths.",
"base": "https://raw.githubusercontent.com/tejasvi/connective-constant-bound/9a451bfefdf405ff3dcaefdfbd98262ce3ae540e/",
"browse": "https://github.com/tejasvi/connective-constant-bound/tree/9a451bfefdf405ff3dcaefdfbd98262ce3ae540e",
"archive": "https://github.com/tejasvi/connective-constant-bound/archive/9a451bfefdf405ff3dcaefdfbd98262ce3ae540e.zip",
"headline": "lean/Saw38a/CheckMain.lean",
"root": "",
"mains": [
{
"name": "checkState_of_shards",
"line": 205,
"file": "lean/Saw38a/CheckMain.lean"
},
{
"name": "checkRangePar_sound",
"line": 194,
"file": "lean/Saw38a/CheckMain.lean"
},
{
"name": "pieces_cover",
"line": 180,
"file": "lean/Saw38a/CheckMain.lean"
},
{
"name": "checkRange_sound",
"line": 175,
"file": "lean/Saw38a/CheckMain.lean"
}
],
"flagged": [
{
"path": "lean/Saw38a/Statements.lean",
"sorry": 9
},
{
"path": "lean/Saw38a/Statements30e.lean",
"sorry": 9
},
{
"path": "lean/controls/CtlCheck/GapK12.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/GapK14.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/GapK16.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK12M1.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK12M2.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK12M3.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK14M1.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK14M2.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK14M3.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK16M1.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK16M2.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/MutK16M3.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/OkK12.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/OkK12LamM1.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/OkK14.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/OkK14LamM1.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/OkK16.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheck/OkK16LamM1.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/GapK16Par.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/GapK16Seq.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/MutK16M1Par.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/MutK16M1Seq.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/MutK16M2Par.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/MutK16M2Seq.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/MutK16M3Par.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/MutK16M3Seq.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/OkK16LamM1Par.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/OkK16LamM1Seq.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/OkK16Par.lean",
"native_decide": 1
},
{
"path": "lean/controls/CtlCheckPar/OkK16Seq.lean",
"native_decide": 1
},
{
"path": "lean/controls/native/Ctl35.lean",
"native_decide": 15
},
{
"path": "lean/controls/native/CtlWorst.lean",
"native_decide": 3
},
{
"path": "lean/controls/native/CtlWorst2.lean",
"native_decide": 3
}
],
"scan": {
"sorry": 18,
"admit": 0,
"axiom": 0,
"native_decide": 51,
"theorems": 259,
"defs": 137
},
"fileCount": 126,
"lineCount": 15708,
"bundle": true
},
{
"id": "Stanley-11",
"title": "Schubert structure constants",
"status": "external",
"slug": "stanley-11",
"repo": "Thomas Lam · University of Michigan",
"commit": "64c7ecc9a4569fb4ec43514652fd3178e8bede2865ea5cc7f90cf6b07c20bec0",
"problemStatus": "Solved",
"repoUrl": "https://websites.umich.edu/~tfylam/SchubertLean.zip",
"toolchain": "leanprover/lean4:v4.7.0-rc2",
"mathlib": "",
"lead": "Thomas Lam’s inversion rule computes the coefficient of each Schubert polynomial in a product. The proof pads both inputs with fixed points to work in one common rank.",
"headline": "Schubert/Product.lean",
"base": "",
"browse": "https://websites.umich.edu/~tfylam/SchubertLean.zip",
"archive": "https://websites.umich.edu/~tfylam/SchubertLean.zip",
"archiveOnly": true,
"bundle": false,
"mains": [
{
"name": "schubert_product",
"line": 63,
"file": "Schubert/Product.lean"
},
{
"name": "admissible_product",
"line": 55,
"file": "Schubert/Product.lean"
},
{
"name": "admissible_count",
"line": 40,
"file": "Schubert/Product.lean"
},
{
"name": "incidence_rank",
"line": 46,
"file": "Schubert/Product.lean"
}
],
"flagged": [],
"scan": {
"sorry": 0,
"admit": 0,
"axiom": 0,
"native_decide": 0,
"theorems": 713,
"defs": 244
},
"fileCount": 93,
"lineCount": 11734
},
{
"id": "Stanley-12",
"title": "Row sums of the character table",
"status": "external",
"slug": "stanley-12",
"repo": "Verbs2004/positive-counting-lean",
"commit": "",
"problemStatus": "Proof proposed",
"repoUrl": "https://github.com/Verbs2004/positive-counting-lean",
"toolchain": "",
"mathlib": "",
"lead": "Verity Nwabuisi’s Lean project covers the paper’s theorem on row sums for all large n. It takes one published bound on characters as a hypothesis.",
"release": "GitHub",
"browse": "https://github.com/Verbs2004/positive-counting-lean",
"archive": "",
"described": {
"text": "This summary follows §1.5 of the paper. The library has not opened or built the project.",
"title": "Nwabuisi’s paper",
"href": "https://hexagonmath.org/2612.02414v2"
},
"mains": [],
"flagged": []
},
{
"id": "Stanley-21",
"title": "The Stanley–Stembridge conjecture",
"status": "external",
"slug": "stanley-21",
"repo": "goombamaui/ProperCircularArcGraphs",
"commit": "9c0f9ab3b479150f811577d9d851c03d122e938f",
"problemStatus": "Solved",
"repoUrl": "https://github.com/goombamaui/ProperCircularArcGraphs",
"toolchain": "leanprover/lean4:v4.34.0",
"mathlib": "5ed2965",
"lead": "Aarush Vailaya’s Lean project proves that every proper circular arc graph is e-positive. That includes the unit interval graphs at the heart of the Stanley–Stembridge conjecture.",
"browse": "https://github.com/goombamaui/ProperCircularArcGraphs/tree/9c0f9ab3b479150f811577d9d851c03d122e938f",
"archive": "https://github.com/goombamaui/ProperCircularArcGraphs/archive/9c0f9ab3b479150f811577d9d851c03d122e938f.zip",
"described": {
"text": "These figures come from a December 2026 preprint by Adithya Prabha and Yash Pattekar, who compiled the project themselves, used its main theorem and report only Lean’s three standard axioms. This library has not opened or built it.",
"title": "Prabha and Pattekar, §19",
"href": "https://arxiv.org/abs/2612.37998"
},
"mains": [
{
"name": "pca_epositive",
"file": "comparator/Challenge.lean"
}
],
"flagged": [],
"fileCount": 36,
"lineCount": 10479
}
];
