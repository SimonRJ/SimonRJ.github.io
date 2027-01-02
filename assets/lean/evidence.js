// The data block is refreshed by research/tools/verify_lean.py. Code after it is hand-written.
(function () {
  'use strict';
  const evidence = /* verification-data */
{
  "run": 53260141110,
  "commit": "9ace86d321627c04355e29edc7758dd98f94cf57",
  "projects": {
    "opac-005": {
      "job": 164937069562,
      "completed": "2027-01-02T06:29:49Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-005",
      "tree": "634f857e6a9bf4d5b92a26e2947fcd2ef4e63ca5",
      "count": 2,
      "output": [
        "'Opac005.opac005_fixed_bg_rank' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Opac005.opac005_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-006": {
      "job": 164937069556,
      "completed": "2027-01-02T06:29:53Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-006",
      "tree": "f5d2ab362c0cce2d1a0291f644e2ad402c4dbea2",
      "count": 2,
      "output": [
        "'ChipFiring.opac006' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'ChipFiring.MoveSeq.length_le' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-007": {
      "job": 164937069558,
      "completed": "2027-01-02T06:29:33Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-007",
      "tree": "8ece503ce8d75dee9d47755c9047cdd3bd9de31b",
      "count": 2,
      "output": [
        "'ChipFiring.opac007' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'ChipFiring.MoveSeq.length_le' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-009": {
      "job": 164937069588,
      "completed": "2027-01-02T06:29:37Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-009",
      "tree": "0b87f614e0a7c9ffe97e7d1f3acfed634ed79bab",
      "count": 2,
      "output": [
        "'SchurCone.opac009' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SchurCone.opac009_whiteExtreme_iff_nested' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-019": {
      "job": 164937069569,
      "completed": "2027-01-02T06:30:41Z",
      "viewer": "3c71e4a594ee2c3b7add488a6c55ebd68fbed50e",
      "root": "research/opac-019",
      "tree": "d48be925542d376351613a7dc8434e21d699eb30",
      "dependsOn": "OPAC-018",
      "dependsTree": "9bde411659575fe09229b1b2a665265c400c648f",
      "count": 5,
      "output": [
        "'RootPolytopeProjections.EuclideanRootSystem.kappaSlice_isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'RootPolytopeProjections.EuclideanRootSystem.kappaSlice_deletedSubspace' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'RootPolytopeProjections.EuclideanRootSystem.kappa_isGreatest_weights' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'RootPolytopeProjections.EuclideanRootSystem.kappaSlice_deletedSubspace_index' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'RootPolytopeProjections.EuclideanRootSystem.kappa_isGreatest_index' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-021": {
      "job": 164937069504,
      "completed": "2027-01-02T06:29:26Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-021",
      "tree": "640f61f10caee45eaeed9e365c63fa5d07033b2a",
      "dependsOn": "OPAC-022",
      "count": 1,
      "output": [
        "'opac021_localized_greene' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-022": {
      "job": 164937069567,
      "completed": "2027-01-02T06:29:32Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-022",
      "tree": "08c0a5428c664707220ebdc50c8dc12f1390f84b",
      "count": 3,
      "output": [
        "'GreeneKleitman.opac022' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'GreeneKleitman.opac021' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'GreeneKleitman.lu_theorem_2_1_general' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-034": {
      "job": 164937069338,
      "completed": "2027-01-02T06:29:33Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-034",
      "tree": "4a88b9b87512fc92e8f3ccb1f4766e884f2bc30e",
      "count": 2,
      "output": [
        "'Banff.banff_eq_banff'' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Banff.banff_subset_classP' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-035": {
      "job": 164937069675,
      "completed": "2027-01-02T06:29:17Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-035",
      "tree": "8a78f9980e898dca965648a70055a4910525fc86",
      "dependsOn": "OPAC-034",
      "count": 1,
      "output": [
        "'opac035_banff_subset_classP' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-038": {
      "job": 164937069576,
      "completed": "2027-01-02T07:02:21Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/opac-038/lean",
      "tree": "761263a37734b309318ca2b2a4ae048b13e199a6",
      "count": 43,
      "output": [
        "'OPAC038.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.unbounded_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.unbounded_margin' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.not_eventual_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.unbounded_miller' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.unbounded_parity_standard' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Miller.not_eventual' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Tilt.ExactDegree.lemma_three' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Tilt.ExactDegree.pair_radians' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.node_product' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.source_decay' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.deformed_power' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Gap.pair_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Gap.fitted_chord' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Gap.fitted_absorption' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.boundary_rows' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.section_unique' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.boundary_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Tilt.ExactDegree.admissible' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Tilt.ExactDegree.excluded_rare' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Tilt.ExactDegree.select_sampling' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.prescribed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.boundary_limits' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.maxima_of_proposition_two' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.comparison_at_scale' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.every_degree_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.every_degree_limits' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.every_degree_liminfs' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.boundary_nonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.eventual_trace_limits' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.eventual_raw_and_miller' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.eventual_nonlinear_parity' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.obstruction_realized' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.proposition_two_of_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.full_consequences' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.maxima_of_approach' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.tight_band' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.tight_trace' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.local_payment' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.local_chord' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.local_product' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.AllScale.exterior_low' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ],
      "replay": "Project modules 726, safe constants 17574, theorem entries 13664, skipped partial or unsafe declarations 2226\nStatement of OPAC038.unbounded_irreducible uses only upstream symbols.\nStatement of OPAC038.unbounded_margin uses only upstream symbols.\nStatement of OPAC038.unbounded_miller uses only upstream symbols.\nStatement of OPAC038.unbounded_parity_standard uses only upstream symbols.\nStatement of OPAC038.eventual_raw_and_miller uses only upstream symbols.\nStatement of OPAC038.eventual_nonlinear_parity uses only upstream symbols.\nStatement of OPAC038.eventual_trace_limits uses only upstream symbols.\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    },
    "stanley-05": {
      "job": 164937069564,
      "completed": "2027-01-02T06:36:03Z",
      "viewer": "f64786533fc7a24e6533d8a6aa984ec00bc95ccd",
      "root": "research/stanley-05/project",
      "tree": "c8b940c9d3f23f5bf3d6ef0260042e053e3c58a6",
      "count": 7,
      "output": [
        "'Stanley05.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley05.no_rank_two_partition' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley05.small_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley05.ball_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley05.ballComplex' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley05.disproof_small' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley05.disproof_ball' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "stanley-06": {
      "job": 164937069608,
      "completed": "2027-01-02T06:32:18Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/stanley-06",
      "tree": "51794174a0d5ed80e992bb03114c70fab78b1dad",
      "count": 4,
      "output": [
        "'Stanley06.stanley06' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley06.not_all_cohenMacaulay_partitionable' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley06.C3_cohenMacaulay' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley06.C3_not_partitionable' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "stanley-20": {
      "job": 164937069501,
      "completed": "2027-01-02T06:32:47Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/stanley-20/project",
      "tree": "3ad55443ac4cf94ebf194a08ba35e87a3635daf8",
      "count": 1,
      "output": [
        "'Stanley20.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "stanley-22": {
      "job": 164937069660,
      "completed": "2027-01-02T06:32:05Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/stanley-22/lean",
      "tree": "3a6624dffa42b8d9ad454d95de7f58052f5dc166",
      "count": 18,
      "output": [
        "'Stanley22.line_simple' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.line_claw_free' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.mem_colourings' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.colourings_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.permutations4_complete' depends on axioms: [propext]",
        "'Stanley22.permutations4_once' does not depend on any axioms",
        "'Stanley22.detCoeff_eq_leibniz' depends on axioms: [propext]",
        "'Stanley22.extract' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.proper_count' depends on axioms: [propext]",
        "'Stanley22.second_count' depends on axioms: [propext]",
        "'Stanley22.negative_coefficient' depends on axioms: [propext]",
        "'Stanley22.second_coefficient' depends on axioms: [propext]",
        "'Stanley22.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.full_implies_four' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.first_failure' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.second_failure' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.stanley_22' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley22.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ],
      "replay": "Project modules 9, safe constants 164, theorem entries 103, skipped partial or unsafe declarations 212\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    },
    "stanley-24": {
      "job": 164937069620,
      "completed": "2027-01-02T06:33:28Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/stanley-24",
      "tree": "b7fedd460b1b04d4e2cba429e7786c03f0c11d12",
      "count": 3,
      "output": [
        "'Stanley24.stableOn_columnPoly_of_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley24.stableOn_columnPoly_of_increasing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley24.stanley24' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "other-01": {
      "job": 164937069528,
      "completed": "2027-01-02T06:31:26Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/other-01/lean",
      "tree": "4846ad0e9c0a77ae6747f4b92fe60c3b66108490",
      "count": 12,
      "output": [
        "'Miura.diam_flipGraph' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.diam_flipGraph_eq_Dmn' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.flipGraph_connected' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.slowest_chain' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.slowest_chain_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.disp_le_Dmn' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.Dmn_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.edist_flipGraph' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.iso' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.step_price' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.Lam_top' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura.disp_eq_levelSum' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "other-02": {
      "job": 164937069574,
      "completed": "2027-01-02T06:38:32Z",
      "viewer": "7cca5498d587665878d574798938cb38ee7c4550",
      "root": "research/other-02/lean",
      "tree": "35fb9b84b49b46ea9b85bdeeae2473dd69e206a9",
      "count": 16,
      "output": [
        "'Miura8.degree_eight' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.aggregate_eight' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.E8_formula' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.guptaInputs' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.transferTables' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.Ecount_growth' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.DP.v9_8' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.degree_eight_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.aggregate_degree_five' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.E8_eq_p8hat' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.six_row_unique' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.bivariate_low_degree' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.univariate_low_degree' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.Ecount_eight' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Miura8.Ecount_comm' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "other-03": {
      "job": 164937069509,
      "completed": "2027-01-02T07:09:42Z",
      "viewer": "ec34999080da6050ab59b586241887ce12d6a87a",
      "root": "research/other-03",
      "tree": "ec4f473d179415610cfeed1173b69f712253b71a",
      "dependsOn": "Other-04",
      "count": 7,
      "output": [
        "'Hopkins.Standard.negative' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Hopkins.Standard.vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Hopkins.trace_limit' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Hopkins.trace_supremum' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Hopkins.trace_exceeds' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Hopkins.pattern_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Hopkins.Zeros.maximum_limit' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ],
      "replay": "Project modules 1313, safe constants 20958, theorem entries 16119, skipped partial or unsafe declarations 3346\nStatement of Hopkins.Standard.negative uses only upstream symbols.\nStatement of Hopkins.Standard.vanishing uses only upstream symbols.\nFinal theorem Hopkins.Standard.negative is part of the replay.\nFinal theorem Hopkins.Standard.vanishing is part of the replay.\nFinal theorem Hopkins.trace_limit is part of the replay.\nFinal theorem Hopkins.trace_supremum is part of the replay.\nFinal theorem Hopkins.trace_exceeds is part of the replay.\nFinal theorem Hopkins.pattern_estimate is part of the replay.\nFinal theorem Hopkins.Zeros.maximum_limit is part of the replay.\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    },
    "other-04": {
      "job": 164937069490,
      "completed": "2027-01-02T06:59:13Z",
      "viewer": "ec34999080da6050ab59b586241887ce12d6a87a",
      "root": "research/other-04",
      "tree": "ba3611e4f2359d1e7f315b7bc7c58b237c8cb80f",
      "dependsOn": "OPAC-038",
      "count": 5,
      "output": [
        "'Contour.AllRatios.proposition_two' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.comparison_every_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.negative_limit' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.zero_limit' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.maximum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ],
      "replay": "Project modules 1076, safe constants 18263, theorem entries 13944, skipped partial or unsafe declarations 2926\nFinal theorem Contour.AllRatios.proposition_two is part of the replay.\nFinal theorem OPAC038.Limit.comparison_every_ratio is part of the replay.\nFinal theorem OPAC038.Limit.negative_limit is part of the replay.\nFinal theorem OPAC038.Limit.zero_limit is part of the replay.\nFinal theorem OPAC038.Limit.maximum_bound is part of the replay.\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    },
    "other-20": {
      "job": 164937069517,
      "completed": "2027-01-02T07:19:48Z",
      "viewer": "f53a8fcd0670d0b64451b8d3b85c4bce87ac4970",
      "root": "research/other-20",
      "tree": "c8782afa2264f85f5d13e9cafd7a867eb4866230",
      "dependsOn": "Other-03",
      "count": 25,
      "output": [
        "'SignLaws.odd_column' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.alternating_negative' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.alternating_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.edge' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.alternating_edge' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.Hook.some_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.every_row_share' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.every_alternating_share' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.shape_cumulants' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.Shape.generating' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.Interior.inside' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.wreath_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.even_signed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.every_wreath_share' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.every_even_signed_share' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.odd_long_column' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.even_long_column' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.column_segment' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.column_zero_segment' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.short_columns' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.odd_short_columns' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.two_even_columns' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.Fix.joint_exists' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.Master.master_formula' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.Master.admissible_share' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ],
      "replay": "Project modules 1443, safe constants 24743, theorem entries 19328, skipped partial or unsafe declarations 4083\nStatement of SignLaws.alternating_negative uses only upstream symbols.\nStatement of SignLaws.alternating_vanishing uses only upstream symbols.\nStatement of SignLaws.edge uses only upstream symbols.\nStatement of SignLaws.alternating_edge uses only upstream symbols.\nStatement of SignLaws.Hook.some_zeros uses only upstream symbols.\nStatement of SignLaws.Interior.inside uses only upstream symbols.\nStatement of SignLaws.wreath_zeros uses only upstream symbols.\nStatement of SignLaws.even_signed_zeros uses only upstream symbols.\nStatement of SignLaws.every_wreath_share uses only upstream symbols.\nStatement of SignLaws.every_even_signed_share uses only upstream symbols.\nStatement of SignLaws.every_row_share uses only upstream symbols.\nStatement of SignLaws.every_alternating_share uses only upstream symbols.\nFinal theorem SignLaws.Master.master_formula is part of the replay.\nFinal theorem SignLaws.Master.admissible_share is part of the replay.\nFinal theorem SignLaws.odd_column is part of the replay.\nFinal theorem SignLaws.shape_cumulants is part of the replay.\nFinal theorem SignLaws.Shape.generating is part of the replay.\nFinal theorem SignLaws.short_columns is part of the replay.\nFinal theorem SignLaws.odd_short_columns is part of the replay.\nFinal theorem SignLaws.two_even_columns is part of the replay.\nFinal theorem SignLaws.Fix.joint_exists is part of the replay.\nFinal theorem SignLaws.odd_long_column is part of the replay.\nFinal theorem SignLaws.even_long_column is part of the replay.\nFinal theorem SignLaws.column_segment is part of the replay.\nFinal theorem SignLaws.column_zero_segment is part of the replay.\nFinal theorem SignLaws.alternating_negative is part of the replay.\nFinal theorem SignLaws.alternating_vanishing is part of the replay.\nFinal theorem SignLaws.edge is part of the replay.\nFinal theorem SignLaws.alternating_edge is part of the replay.\nFinal theorem SignLaws.Hook.some_zeros is part of the replay.\nFinal theorem SignLaws.Interior.inside is part of the replay.\nFinal theorem SignLaws.wreath_zeros is part of the replay.\nFinal theorem SignLaws.even_signed_zeros is part of the replay.\nFinal theorem SignLaws.every_wreath_share is part of the replay.\nFinal theorem SignLaws.every_even_signed_share is part of the replay.\nFinal theorem SignLaws.every_row_share is part of the replay.\nFinal theorem SignLaws.every_alternating_share is part of the replay.\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    }
  }
}
/* end-verification-data */;
  const REPO = 'SimonRJ/simonrj.github.io', repo = 'https://github.com/' + REPO;
  function tag(type, content, cls) {
    const el = document.createElement(type);
    if (cls) el.className = cls;
    if (content) el.textContent = content;
    return el;
  }
  function link(text, href) {
    const a = tag('a', text);
    a.href = href;
    a.rel = 'noopener';
    a.target = '_blank';
    return a;
  }
  function details(label, body) {
    const box = tag('details');
    box.append(tag('summary', label), body);
    return box;
  }
  function date(utc) {
    return new Date(utc).toLocaleDateString('en-GB', {timeZone:'UTC', day:'numeric', month:'short', year:'numeric'});
  }
  // The library's own checks of projects that are outside the build series.
  const LOCAL = {
    'opac-018': ['fdda2ac67da20bd4fd7d8e775cdd1d85185179002b316371316e8eb7d780cf38', '21 Dec 2026'],
    'opac-001': ['7cca5498d587665878d574798938cb38ee7c4550', '23 Dec 2026']
  };
  function recorded(p) {
    const q = evidence.projects[p.slug];
    return p.repo === REPO && q && q.viewer === p.commit && q.root === p.root && q.dependsOn === p.dependsOn ? q : null;
  }
  // The date of the record shown for exactly this version of a project, or null.
  window.leanChecked = function (p) {
    const own = LOCAL[p.slug], q = recorded(p);
    return own && own[0] === p.commit ? own[1] : q ? date(q.completed) : null;
  };
  window.renderLeanEvidence = function (container, p) {
    if (!p) {
      p = container;
      container = document.getElementById('verification-evidence');
    }
    if (!container || !p) return;
    container.replaceChildren();
    container.classList.add('le-record');
    if (p.slug === 'opac-018' && p.commit === LOCAL['opac-018'][0]) {
      container.append(tag('p', '21 December 2026 · Local build passed using Lean 4.32.0-rc1 and Mathlib 6f6d267d6dab. Only the two Windows build paths changed in the working copy.'),
        tag('p', 'The audit printed dependencies for 117 declarations. The publication theorem uses only propext, Classical.choice and Quot.sound. Lean’s bundled leanchecker replayed all 28 project modules against their imports.'),
        link('Build log, axiom audit and kernel replay', '../assets/lean/projects/opac-018-verification.txt'));
      return;
    }
    if (p.slug === 'opac-001' && p.commit === LOCAL['opac-001'][0]) {
      container.append(tag('p', '23 December 2026 · Local build and kernel replay passed using Lean 4.37.1. The project does not use Mathlib.'),
        tag('p', 'OPAC5 and OPAC7 use only propext, Classical.choice and Quot.sound. Lean’s bundled leanchecker replayed the modules. The recorded goals in DirectMain, DirectRank, Direct, Unlabel and Main come from the same files.'),
        link('Build log, axiom reports and kernel replay', p.browse.replace('/tree/', '/blob/').replace('/construction/anc/signed', '/run-records/signed.log')));
      return;
    }
    const q = recorded(p);
    if (p.status === 'external' || p.repo !== REPO) {
      container.append(tag('p', 'This external project maintains its own verification records. The local build series excludes it.'),
        link('Inspect source · ' + (p.release || p.commit.slice(0, 9)), p.browse));
      return;
    }
    if (!q) {
      container.append(tag('p', 'No matching build record has been archived here for this revision.'));
      return;
    }
    const row = tag('div', null, 'le-attribution');
    const result = tag('strong', 'Build and axiom checks passed');
    const time = tag('time', date(q.completed) + ' UTC');
    time.dateTime = q.completed;
    time.title = q.completed;
    row.append(result, time, link('Check build log', repo + '/actions/runs/' + evidence.run + '/job/' + q.job));
    container.append(row);
    const scope = tag('p');
    const built = evidence.commit;
    scope.append('The build used the source at ', link(built.slice(0, 10), repo + '/commit/' + built),
      '. Its Lean files and build settings', q.dependsOn ? ', and those of the projects it uses,' : '', ' are the same as in ',
      link('the viewer source at ' + q.viewer.slice(0, 10), p.browse), '. Git hashes were compared.');
    container.append(scope);
    if (p.status === 'progress' || p.status === 'conditional') {
      container.append(tag('p', 'The unresolved hypotheses remain assumptions even when the build passes.', 'le-caution'));
    }
    const body = tag('div');
    body.append(tag('p', q.summary ? 'The workflow prints a summary. The project also supplies its original reference log.' :
      'These lines come from the archived axiom check dated above. GitHub timestamps have been removed.'));
    body.append(tag('pre', q.summary || q.output.join('\n')));
    if (q.summary) body.append(link('Open reference log', repo + '/blob/' + built + '/' + q.root + '/lean.log'));
    body.append(tag('p', 'An axiom check lists logical dependencies. Read the theorem’s type to inspect its hypotheses and compare it with the paper.'));
    container.append(details((q.summary ? 'Axiom check summary' : 'Axiom output') + ' · ' + q.count +
      (q.count === 1 ? ' report' : ' reports'), body));
    if (q.replay) {
      const replay = tag('div');
      replay.append(tag('p', 'The authors recorded this separate replay through Lean’s kernel. The linked build checks the build and axiom report.'),
        tag('pre', q.replay), link('Source transcript', repo + '/blob/' + built + '/' + q.root + '/kernel-replay.txt'));
      container.append(details('Recorded kernel replay · passed for listed safe declarations', replay));
    } else {
      container.append(tag('p', 'No separate kernel replay transcript is attached.', 'le-muted'));
    }
    const meta = tag('div');
    const lines = [
      'Source snapshot ' + built,
      'Viewer commit   ' + q.viewer,
      'Lean files of ' + p.slug + '   ' + q.tree
    ];
    if (q.dependsOn) lines.push('Lean files of ' + q.dependsOn.toLowerCase() + '   ' + (q.dependsTree || evidence.projects[q.dependsOn.toLowerCase()].tree));
    lines.push('Job completed   ' + q.completed);
    meta.append(tag('pre', lines.join('\n')), link('The workflow', repo + '/blob/' + built + '/.github/workflows/lean.yml'),
      ' · ', link('How records are collected', 'https://github.com/SimonRJ/SimonRJ.github.io/blob/main/research/tools/verify_lean.py'));
    container.append(details('Source hashes and workflow', meta));
  };
})();
