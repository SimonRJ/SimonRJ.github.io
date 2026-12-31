// The data block is refreshed by research/tools/verify_lean.py. Code after it is hand-written.
(function () {
  'use strict';
  const evidence = /* verification-data */
{
  "commit": "62e2683d7517cef15dda3003cea635534ccd4fc5",
  "projects": {
    "opac-005": {
      "completed": "2026-12-20T02:47:27Z",
      "viewer": "77daa703825ec9fd41316283e2bdf7387158e022",
      "root": "opac-005",
      "tree": "aedf5b52ec53eb97d0a2067ef29c680dd9dea2f3",
      "count": 2,
      "output": [
        "'Opac005.opac005_fixed_bg_rank' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Opac005.opac005_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-006": {
      "completed": "2026-12-20T02:46:55Z",
      "viewer": "25a5d9595ae1d2b7fcd430bea167d3c4af4592ae",
      "root": "opac-006",
      "tree": "d674a0bf0f1b13214efc6e5ef46e0f61eb52919c",
      "count": 2,
      "output": [
        "'ChipFiring.opac006' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'ChipFiring.MoveSeq.length_le' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-007": {
      "completed": "2026-12-20T02:46:17Z",
      "viewer": "677f8036b953042d848d342a24dc589c292e18c5",
      "root": "opac-007",
      "tree": "b124c773b8abb8194967fa5d5ce9fbff5bc59e84",
      "count": 2,
      "output": [
        "'ChipFiring.opac007' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'ChipFiring.MoveSeq.length_le' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-009": {
      "completed": "2026-12-20T02:46:41Z",
      "viewer": "a567eb66c8bd37bdc0638f8b085c1a39935466af",
      "root": "opac-009",
      "tree": "fc5506e8245308642dd106672b7efd98de59a4e1",
      "count": 2,
      "output": [
        "'SchurCone.opac009' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SchurCone.opac009_whiteExtreme_iff_nested' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-021": {
      "completed": "2026-12-23T23:56:52Z",
      "viewer": "9720727bdec9300e8b10dc3da68acc434be9a0ca",
      "root": "opac-021",
      "tree": "a4af6fe0b90e98051278664dca2738f1f6c8b284",
      "dependsOn": "OPAC-022",
      "run": 51467916217,
      "job": 159049429326,
      "commit": "9720727bdec9300e8b10dc3da68acc434be9a0ca",
      "count": 1,
      "output": [
        "'opac021_localized_greene' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-022": {
      "completed": "2026-12-20T02:46:36Z",
      "viewer": "44ffc97babacf77b3827ab1995ebd2e1e41756ee",
      "root": "opac-022",
      "tree": "14d2ed1eebfa1b1bf6307981bd82d60f0086dc85",
      "count": 3,
      "output": [
        "'GreeneKleitman.opac022' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'GreeneKleitman.opac021' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'GreeneKleitman.lu_theorem_2_1_general' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-034": {
      "completed": "2026-12-20T02:47:04Z",
      "viewer": "44ffc97babacf77b3827ab1995ebd2e1e41756ee",
      "root": "opac-034",
      "tree": "cbc088ee827b95350c6e7220e10a0b55917a50f0",
      "count": 2,
      "output": [
        "'Banff.banff_eq_banff'' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Banff.banff_subset_classP' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-035": {
      "completed": "2026-12-23T23:56:35Z",
      "viewer": "9720727bdec9300e8b10dc3da68acc434be9a0ca",
      "root": "opac-035",
      "tree": "10423a974985e55738bc8e56b40834098a8f514b",
      "dependsOn": "OPAC-034",
      "run": 51467916217,
      "job": 159049429176,
      "commit": "9720727bdec9300e8b10dc3da68acc434be9a0ca",
      "count": 1,
      "output": [
        "'opac035_banff_subset_classP' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "opac-038": {
      "completed": "2026-12-20T03:11:54Z",
      "viewer": "0280928e8dd6e94cc49794157d8a4ac0c5061610",
      "root": "opac-038/lean",
      "tree": "0e9d379b8bc710e785e09afc6f4eb804593a711d",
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
      "completed": "2026-12-20T02:54:42Z",
      "viewer": "44ffc97babacf77b3827ab1995ebd2e1e41756ee",
      "root": "stanley-05/project",
      "tree": "2d4f1c09961126dc079ed334ed927c7931644e2f",
      "count": 1,
      "output": [
        "'Stanley05.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "stanley-06": {
      "completed": "2026-12-20T02:49:35Z",
      "viewer": "9fee8259b346e217e450aeed337204815e97b9d4",
      "root": "stanley-06",
      "tree": "8a6d260349790c79823b3a1341be2dc96553f0fe",
      "count": 4,
      "output": [
        "'Stanley06.stanley06' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley06.not_all_cohenMacaulay_partitionable' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley06.C3_cohenMacaulay' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley06.C3_not_partitionable' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "stanley-20": {
      "completed": "2026-12-20T02:47:25Z",
      "viewer": "44ffc97babacf77b3827ab1995ebd2e1e41756ee",
      "root": "stanley-20/project",
      "tree": "97d05f90f90fcd378cd301c7abf1706de6edcfa7",
      "count": 1,
      "output": [
        "'Stanley20.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "stanley-22": {
      "completed": "2026-12-20T02:46:05Z",
      "viewer": "44ffc97babacf77b3827ab1995ebd2e1e41756ee",
      "root": "stanley-22/lean",
      "tree": "25d9e21ca47533a2dd18d1a8891fd871350dad8c",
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
      "completed": "2026-12-20T02:48:23Z",
      "viewer": "b3f32f37d6d9c642b4768502a5db3cf4b24e6961",
      "root": "stanley-24",
      "tree": "f76f7035b78a025b674e073d7f7c6e9472ff4638",
      "count": 3,
      "output": [
        "'Stanley24.stableOn_columnPoly_of_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley24.stableOn_columnPoly_of_increasing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'Stanley24.stanley24' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ]
    },
    "other-01": {
      "completed": "2026-12-20T02:48:34Z",
      "viewer": "44ffc97babacf77b3827ab1995ebd2e1e41756ee",
      "root": "other-01/lean",
      "tree": "d66315d2f18624db8f1f03bc493740c4fc7dcde3",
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
      "completed": "2026-12-30T12:00:40Z",
      "viewer": "21111b76e0bdea6a86f7ff6a81c2b8e998c055cf",
      "root": "other-02/lean",
      "tree": "f2b09108fdf52cd76b1114e84012d993b36634f9",
      "run": 52744250190,
      "job": 163244886336,
      "commit": "21111b76e0bdea6a86f7ff6a81c2b8e998c055cf",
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
      "job": 163656964492,
      "run": 52865323432,
      "commit": "2e50acd0dc29b3677b42c7088ff870e866aceaf6",
      "completed": "2026-12-31T00:19:33Z",
      "viewer": "2e50acd0dc29b3677b42c7088ff870e866aceaf6",
      "root": "other-03",
      "tree": "576fbf6be4c280a055197d95cfee40040034ba98",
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
      "replay": "Project modules 1312, safe constants 20837, theorem entries 16030, skipped partial or unsafe declarations 3336\nStatement of Hopkins.Standard.negative uses only upstream symbols.\nStatement of Hopkins.Standard.vanishing uses only upstream symbols.\nFinal theorem Hopkins.Standard.negative is part of the replay.\nFinal theorem Hopkins.Standard.vanishing is part of the replay.\nFinal theorem Hopkins.trace_limit is part of the replay.\nFinal theorem Hopkins.trace_supremum is part of the replay.\nFinal theorem Hopkins.trace_exceeds is part of the replay.\nFinal theorem Hopkins.pattern_estimate is part of the replay.\nFinal theorem Hopkins.Zeros.maximum_limit is part of the replay.\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    },
    "other-04": {
      "job": 163656964928,
      "run": 52865323432,
      "commit": "2e50acd0dc29b3677b42c7088ff870e866aceaf6",
      "completed": "2026-12-31T00:18:26Z",
      "viewer": "2e50acd0dc29b3677b42c7088ff870e866aceaf6",
      "root": "other-04",
      "tree": "ffc396b5cfb4dbb2bb27b3735cbaac8dc47c5b05",
      "dependsOn": "OPAC-038",
      "count": 5,
      "output": [
        "'Contour.AllRatios.proposition_two' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.comparison_every_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.negative_limit' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.zero_limit' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OPAC038.Limit.maximum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ],
      "replay": "Project modules 1076, safe constants 18198, theorem entries 13888, skipped partial or unsafe declarations 2921\nFinal theorem Contour.AllRatios.proposition_two is part of the replay.\nFinal theorem OPAC038.Limit.comparison_every_ratio is part of the replay.\nFinal theorem OPAC038.Limit.negative_limit is part of the replay.\nFinal theorem OPAC038.Limit.zero_limit is part of the replay.\nFinal theorem OPAC038.Limit.maximum_bound is part of the replay.\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    },
    "other-20": {
      "job": 163804466269,
      "run": 52909872246,
      "commit": "cc8384679a7517ceec5505f6903599525211f237",
      "completed": "2026-12-31T06:23:18Z",
      "viewer": "cc8384679a7517ceec5505f6903599525211f237",
      "root": "other-20",
      "tree": "59a4adbfdc7d95fc8c387277bdbff92f353171f6",
      "dependsOn": "Other-03",
      "dependsTree": "35dcfeae37aa311fe1fd5851c2d9d1d33e67714a",
      "count": 4,
      "output": [
        "'SignLaws.odd_column' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.alternating_negative' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.alternating_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'SignLaws.edge' depends on axioms: [propext, Classical.choice, Quot.sound]"
      ],
      "replay": "Project modules 1331, safe constants 21015, theorem entries 16186, skipped partial or unsafe declarations 3462\nStatement of SignLaws.alternating_negative uses only upstream symbols.\nStatement of SignLaws.alternating_vanishing uses only upstream symbols.\nStatement of SignLaws.edge uses only upstream symbols.\nFinal theorem SignLaws.odd_column is part of the replay.\nFinal theorem SignLaws.alternating_negative is part of the replay.\nFinal theorem SignLaws.alternating_vanishing is part of the replay.\nFinal theorem SignLaws.edge is part of the replay.\nReplaying all safe declarations through the Lean kernel.\nPASS. All listed safe declarations replayed. No project axiom or sorryAx."
    }
  }
}
/* end-verification-data */;
  const REPO = 'SimonRJ/simonrj.github.io', repo = 'https://github.com/' + REPO, logs = 'https://github.com/SimonRJ/lean-proofs';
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
    'opac-001': ['16fec9500da97ca6621d7e4f16109059cefb4896', '23 Dec 2026']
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
    const history = link('Build after cleanup', logs + '/actions/runs/51301112983');
    if (!q) {
      container.append(tag('p', 'No matching build record has been archived here for this revision.'), history);
      return;
    }
    const row = tag('div', null, 'le-attribution');
    const result = tag('strong', 'Build and axiom checks passed');
    const time = tag('time', date(q.completed) + ' UTC');
    time.dateTime = q.completed;
    time.title = q.completed;
    const cleanJobs = {"opac-022":158476144326,"opac-007":158476144610,"opac-034":158476144671,"opac-038":158476144810,"stanley-22":158476144827,"opac-006":158476144840,"other-02":158476144884,"opac-005":158476144915,"opac-009":158476144932,"stanley-05":158476144997,"opac-035":158476145058,"opac-021":158476145068,"other-01":158476145085,"stanley-06":158476145125,"stanley-20":158476145181,"stanley-24":158476145184};
    const jobUrl = q.job ? logs + '/actions/runs/' + q.run + '/job/' + q.job : logs + '/actions/runs/51301112983/job/' + cleanJobs[p.slug];
    row.append(result, time, q.job ? link('Check build log', jobUrl) : cleanJobs[p.slug] ? link('Check rebuild log', jobUrl) : history);
    container.append(row);
    const scope = tag('p');
    const built = q.commit || evidence.commit;
    scope.append((q.commit ? '' : 'The recorded build predates the history cleanup. ') + 'The corresponding source is at ', link(built.slice(0, 10), repo + '/commit/' + built),
      '. The project directory', q.dependsOn ? ' and its dependency ' + q.dependsOn + ' match ' : ' matches ',
      link('the viewer source at ' + q.viewer.slice(0, 10), p.browse), ' by Git tree hash.');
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
      replay.append(tag('p', 'The authors recorded this separate replay through Lean’s kernel. The linked rebuild checks the build and axiom report.'),
        tag('pre', q.replay), link('Source transcript', repo + '/blob/' + built + '/' + q.root + '/kernel-replay.txt'));
      container.append(details('Recorded kernel replay · passed for listed safe declarations', replay));
    } else {
      container.append(tag('p', 'No separate kernel replay transcript is attached.', 'le-muted'));
    }
    const meta = tag('div');
    const lines = [
      'Source snapshot ' + built,
      'Viewer commit   ' + q.viewer,
      'Tree ' + p.slug + '   ' + q.tree
    ];
    if (q.dependsOn) lines.push('Tree ' + q.dependsOn.toLowerCase() + '   ' + (q.dependsTree || evidence.projects[q.dependsOn.toLowerCase()].tree));
    lines.push('Job completed   ' + q.completed);
    meta.append(tag('pre', lines.join('\n')), link('Workflow after cleanup', repo + '/blob/' + built + '/.github/workflows/lean.yml'),
      ' · ', link('How records are collected', 'https://github.com/SimonRJ/SimonRJ.github.io/blob/main/research/tools/verify_lean.py'));
    container.append(details('Source hashes and workflow', meta));
  };
})();
