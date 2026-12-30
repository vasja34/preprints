"""Source index, proof audits and independent fresh replays of both import roots."""
from __future__ import annotations

import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

CHECKS = Path(__file__).resolve().parent
sys.path.insert(0, str(CHECKS))
from progress import measure, preflight
PAPER = CHECKS.parents[1]
PROJECT = PAPER / "src" / "lean"
CORE = "Splitting"
FULL = CORE + ".All"
EXPECTED = set(['Splitting.Actions.ActionLaw.Body', 'Splitting.Actions.ActionLaw.Every', 'Splitting.Actions.ActionLaw.Expr', 'Splitting.Actions.ActionLaw.Realizes', 'Splitting.Actions.ActionLaw.cancel', 'Splitting.Actions.ActionLaw.cube', 'Splitting.Actions.ActionLaw.dual', 'Splitting.Actions.ActionLaw.eval', 'Splitting.Actions.ActionLaw.eval_conj', 'Splitting.Actions.ActionLaw.exact_boundary', 'Splitting.Actions.ActionLaw.no_constant', 'Splitting.Actions.ActionLaw.root', 'Splitting.Actions.ActionLaw.root_iff', 'Splitting.Actions.ActionLaw.sat', 'Splitting.Actions.ActionLaw.sat_conj', 'Splitting.Actions.ActionLaw.scale', 'Splitting.Actions.ActionLaw.separate', 'Splitting.Actions.ActionLaw.separate_iff', 'Splitting.Actions.ActionLaw.single', 'Splitting.Actions.ActionLaw.single_universal', 'Splitting.Actions.ActionLaw.singular', 'Splitting.Actions.ActionLaw.two', 'Splitting.Actions.ActionLaw.two_universal', 'Splitting.Actions.Cutoffs.Bounds', 'Splitting.Actions.Cutoffs.Coverage', 'Splitting.Actions.Cutoffs.Downward', 'Splitting.Actions.Cutoffs.Menu', 'Splitting.Actions.Cutoffs.Pair', 'Splitting.Actions.Cutoffs.Profile', 'Splitting.Actions.Cutoffs.Single', 'Splitting.Actions.Cutoffs.allLabels', 'Splitting.Actions.Cutoffs.all_count', 'Splitting.Actions.Cutoffs.all_len', 'Splitting.Actions.Cutoffs.all_mem', 'Splitting.Actions.Cutoffs.all_nodup', 'Splitting.Actions.Cutoffs.count_gap', 'Splitting.Actions.Cutoffs.coverage_iff', 'Splitting.Actions.Cutoffs.cut', 'Splitting.Actions.Cutoffs.cut_down', 'Splitting.Actions.Cutoffs.cut_injective', 'Splitting.Actions.Cutoffs.diag', 'Splitting.Actions.Cutoffs.diag_mem', 'Splitting.Actions.Cutoffs.down_iff', 'Splitting.Actions.Cutoffs.first_gap', 'Splitting.Actions.Cutoffs.interval', 'Splitting.Actions.Cutoffs.keep_nodup', 'Splitting.Actions.Cutoffs.left', 'Splitting.Actions.Cutoffs.left_mem', 'Splitting.Actions.Cutoffs.meet', 'Splitting.Actions.Cutoffs.meet_down', 'Splitting.Actions.Cutoffs.menu_iff', 'Splitting.Actions.Cutoffs.right', 'Splitting.Actions.Cutoffs.right_mem', 'Splitting.Actions.Cutoffs.rim', 'Splitting.Actions.Cutoffs.rim_len', 'Splitting.Actions.Cutoffs.rim_mem', 'Splitting.Actions.Cutoffs.rim_nodup', 'Splitting.Actions.Cutoffs.singleLabels', 'Splitting.Actions.Cutoffs.single_count', 'Splitting.Actions.Cutoffs.single_cut', 'Splitting.Actions.Cutoffs.single_iff', 'Splitting.Actions.Cutoffs.single_len', 'Splitting.Actions.Cutoffs.single_mem', 'Splitting.Actions.Cutoffs.single_nodup', 'Splitting.Actions.Cutoffs.transfer', 'Splitting.Actions.Cutoffs.two_tests', 'Splitting.Actions.Cutoffs.unique_cut', 'Splitting.Actions.ForkHas', 'Splitting.Actions.ForkSquare', 'Splitting.Actions.ForkWorld', 'Splitting.Actions.Record.Preserves', 'Splitting.Actions.Record.Reaches', 'Splitting.Actions.Record.ReachesAt', 'Splitting.Actions.Record.SameRecord', 'Splitting.Actions.Record.Stable', 'Splitting.Actions.Record.StableAt', 'Splitting.Actions.Record.actAt', 'Splitting.Actions.Record.act_linear', 'Splitting.Actions.Record.correct', 'Splitting.Actions.Record.correction_member', 'Splitting.Actions.Record.digit', 'Splitting.Actions.Record.fork_record', 'Splitting.Actions.Record.full_coordinates', 'Splitting.Actions.Record.full_unit', 'Splitting.Actions.Record.pencil', 'Splitting.Actions.Record.preserves', 'Splitting.Actions.Record.primitive_response', 'Splitting.Actions.Record.reaches_at_iff', 'Splitting.Actions.Record.reducePair', 'Splitting.Actions.Record.reduced_coordinates', 'Splitting.Actions.Record.reduced_unit', 'Splitting.Actions.Record.representative', 'Splitting.Actions.Record.response', 'Splitting.Actions.Record.response_iff', 'Splitting.Actions.Record.same_record', 'Splitting.Actions.Record.same_responses', 'Splitting.Actions.Record.same_responses_at', 'Splitting.Actions.Record.same_stable', 'Splitting.Actions.Record.same_stable_at', 'Splitting.Actions.Record.scale_input', 'Splitting.Actions.Record.stable_at_iff', 'Splitting.Actions.Record.stable_iff', 'Splitting.Actions.Record.unit_power', 'Splitting.Actions.SixAllowed', 'Splitting.Actions.SixCase', 'Splitting.Actions.SixCongruent', 'Splitting.Actions.SixDepthRow', 'Splitting.Actions.SixMatrix', 'Splitting.Actions.SixPhiThree', 'Splitting.Actions.SixQ', 'Splitting.Actions.SixQuarter', 'Splitting.Actions.SixSpan', 'Splitting.Actions.SixU', 'Splitting.Actions.Witness.AnyArity', 'Splitting.Actions.Witness.Cert', 'Splitting.Actions.Witness.Directions', 'Splitting.Actions.Witness.Exact', 'Splitting.Actions.Witness.Has', 'Splitting.Actions.Witness.Holds', 'Splitting.Actions.Witness.PrimeBlock', 'Splitting.Actions.Witness.PrimeBlock.inv', 'Splitting.Actions.Witness.PrimeBlock.mul', 'Splitting.Actions.Witness.PrimeBlock.not_one', 'Splitting.Actions.Witness.PrimeBlock.nz', 'Splitting.Actions.Witness.PrimeBlock.solve', 'Splitting.Actions.Witness.PrimeBlock.strip', 'Splitting.Actions.Witness.PrimeBlock.two', 'Splitting.Actions.Witness.Spectrum', 'Splitting.Actions.Witness.World', 'Splitting.Actions.Witness.align', 'Splitting.Actions.Witness.all_heights_at_three', 'Splitting.Actions.Witness.arithmetic_transfer', 'Splitting.Actions.Witness.block_boundary', 'Splitting.Actions.Witness.branch', 'Splitting.Actions.Witness.cert', 'Splitting.Actions.Witness.congr_trans', 'Splitting.Actions.Witness.cover', 'Splitting.Actions.Witness.diagonal', 'Splitting.Actions.Witness.directions3', 'Splitting.Actions.Witness.down', 'Splitting.Actions.Witness.evenM', 'Splitting.Actions.Witness.even_miss', 'Splitting.Actions.Witness.even_pos', 'Splitting.Actions.Witness.first_digit', 'Splitting.Actions.Witness.fourth', 'Splitting.Actions.Witness.independent', 'Splitting.Actions.Witness.lead_one', 'Splitting.Actions.Witness.lead_zero', 'Splitting.Actions.Witness.liftB', 'Splitting.Actions.Witness.liftE', 'Splitting.Actions.Witness.lift_diagonal', 'Splitting.Actions.Witness.lift_eval', 'Splitting.Actions.Witness.lift_sat', 'Splitting.Actions.Witness.move_one', 'Splitting.Actions.Witness.no_joint_operation_needed', 'Splitting.Actions.Witness.oddM', 'Splitting.Actions.Witness.odd_hit', 'Splitting.Actions.Witness.odd_miss', 'Splitting.Actions.Witness.odd_pos', 'Splitting.Actions.Witness.off_diagonal', 'Splitting.Actions.Witness.one_root', 'Splitting.Actions.Witness.one_transfer', 'Splitting.Actions.Witness.ordinary_record_and_spectrum', 'Splitting.Actions.Witness.peel', 'Splitting.Actions.Witness.power_le', 'Splitting.Actions.Witness.preserve_mod', 'Splitting.Actions.Witness.product', 'Splitting.Actions.Witness.prof', 'Splitting.Actions.Witness.realize_menu', 'Splitting.Actions.Witness.realize_side', 'Splitting.Actions.Witness.scalar_step', 'Splitting.Actions.Witness.shallow', 'Splitting.Actions.Witness.spectrum', 'Splitting.Actions.Witness.three', 'Splitting.Actions.Witness.two_closed_tests', 'Splitting.Actions.Witness.weaker', 'Splitting.Actions.forkAdj', 'Splitting.Actions.forkConj', 'Splitting.Actions.forkDet', 'Splitting.Actions.forkDiag', 'Splitting.Actions.forkEightyOne', 'Splitting.Actions.forkLift', 'Splitting.Actions.forkLinear', 'Splitting.Actions.forkScalar', 'Splitting.Actions.forkShear', 'Splitting.Actions.forkThree', 'Splitting.Actions.fork_congr_adj', 'Splitting.Actions.fork_congr_left', 'Splitting.Actions.fork_congr_right', 'Splitting.Actions.fork_conj_injective', 'Splitting.Actions.fork_conj_linear', 'Splitting.Actions.fork_conj_mul', 'Splitting.Actions.fork_conj_product', 'Splitting.Actions.fork_conj_scalar', 'Splitting.Actions.fork_det_mul', 'Splitting.Actions.fork_diagonal_stage', 'Splitting.Actions.fork_divisible_square', 'Splitting.Actions.fork_inverse', 'Splitting.Actions.fork_lift_det', 'Splitting.Actions.fork_lift_mod', 'Splitting.Actions.fork_lift_world', 'Splitting.Actions.fork_mul_assoc', 'Splitting.Actions.fork_multiple_branch', 'Splitting.Actions.fork_no_eighty_one', 'Splitting.Actions.fork_no_three', 'Splitting.Actions.fork_shear_stage', 'Splitting.Actions.fork_single_coverage', 'Splitting.Actions.fork_square_on_pairs', 'Splitting.Actions.fork_square_trace', 'Splitting.Actions.fork_square_transport', 'Splitting.Actions.fork_two_laws', 'Splitting.Actions.fork_unit_conjugate', 'Splitting.Actions.fork_unit_square', 'Splitting.Actions.fork_witness_eighty_one', 'Splitting.Actions.fork_witness_three', 'Splitting.Actions.sixAct', 'Splitting.Actions.sixC', 'Splitting.Actions.sixId', 'Splitting.Actions.sixJ', 'Splitting.Actions.sixMul', 'Splitting.Actions.sixN', 'Splitting.Actions.sixPoly', 'Splitting.Actions.sixZero', 'Splitting.Actions.six_action_faithful', 'Splitting.Actions.six_action_product', 'Splitting.Actions.six_allowed_iff', 'Splitting.Actions.six_allowed_on_pairs', 'Splitting.Actions.six_case_iff', 'Splitting.Actions.six_congruent_actions', 'Splitting.Actions.six_congruent_down', 'Splitting.Actions.six_congruent_of_eq', 'Splitting.Actions.six_depth_cases', 'Splitting.Actions.six_depth_commutant', 'Splitting.Actions.six_first_column', 'Splitting.Actions.six_four_answers', 'Splitting.Actions.six_no_phi_three_mod_nine', 'Splitting.Actions.six_no_quarter_mod_four', 'Splitting.Actions.six_phi_three_criterion', 'Splitting.Actions.six_phi_three_iff', 'Splitting.Actions.six_phi_three_mod_three', 'Splitting.Actions.six_phi_three_witness', 'Splitting.Actions.six_poly_action', 'Splitting.Actions.six_prime_tests', 'Splitting.Actions.six_quarter_criterion', 'Splitting.Actions.six_quarter_iff', 'Splitting.Actions.six_quarter_mod_two', 'Splitting.Actions.six_quarter_witness', 'Splitting.Actions.six_reduce_polynomial', 'Splitting.Actions.six_scalar_obstruction', 'Splitting.Actions.six_span_iff'])
READER = set(['Splitting.Actions.Compression.Collector', 'Splitting.Actions.Compression.J', 'Splitting.Actions.Compression.Joint', 'Splitting.Actions.Compression.JointEq', 'Splitting.Actions.Compression.PointJoin', 'Splitting.Actions.Compression.S', 'Splitting.Actions.Compression.axes', 'Splitting.Actions.Compression.collision', 'Splitting.Actions.Compression.cross', 'Splitting.Actions.Compression.distinct_orders', 'Splitting.Actions.Compression.expression', 'Splitting.Actions.Compression.no_single_turn', 'Splitting.Actions.Compression.no_spanning', 'Splitting.Actions.Compression.pair_third', 'Splitting.Actions.Compression.pair_turn', 'Splitting.Actions.Compression.roots_lawful', 'Splitting.Actions.Compression.single_square', 'Splitting.Actions.DeviceEq', 'Splitting.Actions.InstructionEq', 'Splitting.Actions.Instructions', 'Splitting.Actions.Interpret.AllOn', 'Splitting.Actions.Interpret.InImage', 'Splitting.Actions.Interpret.Operator', 'Splitting.Actions.Interpret.SomeOn', 'Splitting.Actions.Interpret.TrueOn', 'Splitting.Actions.Interpret.all_transport', 'Splitting.Actions.Interpret.code_reflection', 'Splitting.Actions.Interpret.diagonal', 'Splitting.Actions.Interpret.diagonal_iff', 'Splitting.Actions.Interpret.diagonal_joint', 'Splitting.Actions.Interpret.diagonal_table', 'Splitting.Actions.Interpret.encode', 'Splitting.Actions.Interpret.encode_congr', 'Splitting.Actions.Interpret.encode_eq_iff', 'Splitting.Actions.Interpret.encode_join', 'Splitting.Actions.Interpret.encode_joint', 'Splitting.Actions.Interpret.encode_mem', 'Splitting.Actions.Interpret.encode_product', 'Splitting.Actions.Interpret.encode_reverse', 'Splitting.Actions.Interpret.encode_zero', 'Splitting.Actions.Interpret.equation_transport', 'Splitting.Actions.Interpret.eval', 'Splitting.Actions.Interpret.feed_through', 'Splitting.Actions.Interpret.image_closed', 'Splitting.Actions.Interpret.image_iff', 'Splitting.Actions.Interpret.image_joint', 'Splitting.Actions.Interpret.lift_assignment', 'Splitting.Actions.Interpret.matrix_transport', 'Splitting.Actions.Interpret.nest_recipe', 'Splitting.Actions.Interpret.neutral_form_product', 'Splitting.Actions.Interpret.product_recipe', 'Splitting.Actions.Interpret.reflection_iff', 'Splitting.Actions.Interpret.reflects_zero', 'Splitting.Actions.Interpret.some_transport', 'Splitting.Actions.Interpret.term_transport', 'Splitting.Actions.Interpret.trade_feed', 'Splitting.Actions.JointAdd', 'Splitting.Actions.Orbit.Allowed', 'Splitting.Actions.Orbit.Congruent', 'Splitting.Actions.Orbit.I', 'Splitting.Actions.Orbit.Matrix', 'Splitting.Actions.Orbit.N', 'Splitting.Actions.Orbit.Reaches', 'Splitting.Actions.Orbit.Stable', 'Splitting.Actions.Orbit.StableAll', 'Splitting.Actions.Orbit.StableAt', 'Splitting.Actions.Orbit.act', 'Splitting.Actions.Orbit.actAt', 'Splitting.Actions.Orbit.act_scale', 'Splitting.Actions.Orbit.add', 'Splitting.Actions.Orbit.adjugate_action', 'Splitting.Actions.Orbit.allowed_form', 'Splitting.Actions.Orbit.commutation_test', 'Splitting.Actions.Orbit.det', 'Splitting.Actions.Orbit.det_reduce', 'Splitting.Actions.Orbit.first', 'Splitting.Actions.Orbit.mix', 'Splitting.Actions.Orbit.mul', 'Splitting.Actions.Orbit.orbit_divisor', 'Splitting.Actions.Orbit.orbit_six', 'Splitting.Actions.Orbit.primitive_det', 'Splitting.Actions.Orbit.primitive_orbit', 'Splitting.Actions.Orbit.primitive_unit', 'Splitting.Actions.Orbit.residue', 'Splitting.Actions.Orbit.residue_six', 'Splitting.Actions.Orbit.same_orbit', 'Splitting.Actions.Orbit.same_stable', 'Splitting.Actions.Orbit.same_stable_at', 'Splitting.Actions.Orbit.scale', 'Splitting.Actions.Orbit.second', 'Splitting.Actions.Orbit.stable_iff_all', 'Splitting.Actions.PlaceEq', 'Splitting.Actions.Places', 'Splitting.Actions.Scale.Aligned', 'Splitting.Actions.Scale.Axis', 'Splitting.Actions.Scale.Family', 'Splitting.Actions.Scale.FixedTest', 'Splitting.Actions.Scale.Matrix', 'Splitting.Actions.Scale.Test', 'Splitting.Actions.Scale.Witness', 'Splitting.Actions.Scale.add', 'Splitting.Actions.Scale.bracket', 'Splitting.Actions.Scale.bracket_factor', 'Splitting.Actions.Scale.bracket_multiple', 'Splitting.Actions.Scale.bracket_zero', 'Splitting.Actions.Scale.common_nonzero', 'Splitting.Actions.Scale.commuting_iff', 'Splitting.Actions.Scale.coord', 'Splitting.Actions.Scale.corner', 'Splitting.Actions.Scale.corner_bracket', 'Splitting.Actions.Scale.corner_member', 'Splitting.Actions.Scale.corner_witness', 'Splitting.Actions.Scale.fixed_sufficient', 'Splitting.Actions.Scale.fixed_to_test', 'Splitting.Actions.Scale.forced_scalar', 'Splitting.Actions.Scale.generator_member', 'Splitting.Actions.Scale.internal_test_iff', 'Splitting.Actions.Scale.linear', 'Splitting.Actions.Scale.mix', 'Splitting.Actions.Scale.mul', 'Splitting.Actions.Scale.normal', 'Splitting.Actions.Scale.positive_instance', 'Splitting.Actions.Scale.scalar', 'Splitting.Actions.Scale.scalar_commutes', 'Splitting.Actions.Scale.scalar_member', 'Splitting.Actions.Scale.scale', 'Splitting.Actions.Scale.scale_test_iff', 'Splitting.Actions.Scale.square_divides', 'Splitting.Actions.Scale.sub', 'Splitting.Actions.Scale.test_necessary', 'Splitting.Actions.Scale.uniform_first', 'Splitting.Actions.Scale.zero', 'Splitting.Actions.Witness.Access', 'Splitting.Actions.Witness.FourthCover', 'Splitting.Actions.Witness.SameSide', 'Splitting.Actions.Witness.Translated', 'Splitting.Actions.Witness.all_iff', 'Splitting.Actions.Witness.asOrbit', 'Splitting.Actions.Witness.at_twenty_seven', 'Splitting.Actions.Witness.cannot_drop_apart', 'Splitting.Actions.Witness.checkAll', 'Splitting.Actions.Witness.closedUnder', 'Splitting.Actions.Witness.commuting_impossible', 'Splitting.Actions.Witness.commuting_two', 'Splitting.Actions.Witness.cover_seven', 'Splitting.Actions.Witness.cover_three', 'Splitting.Actions.Witness.depth_only', 'Splitting.Actions.Witness.depth_test', 'Splitting.Actions.Witness.detect_center', 'Splitting.Actions.Witness.directions7', 'Splitting.Actions.Witness.domain', 'Splitting.Actions.Witness.extraSlot', 'Splitting.Actions.Witness.firstSlot', 'Splitting.Actions.Witness.gate', 'Splitting.Actions.Witness.gate_iff', 'Splitting.Actions.Witness.guarded', 'Splitting.Actions.Witness.identity_needed', 'Splitting.Actions.Witness.information_loss', 'Splitting.Actions.Witness.invariant', 'Splitting.Actions.Witness.linked_answers', 'Splitting.Actions.Witness.no_square_three', 'Splitting.Actions.Witness.no_uniform_replacement', 'Splitting.Actions.Witness.obstruction_at_four', 'Splitting.Actions.Witness.ofOrbit', 'Splitting.Actions.Witness.one_input', 'Splitting.Actions.Witness.other', 'Splitting.Actions.Witness.other_heights', 'Splitting.Actions.Witness.outcome', 'Splitting.Actions.Witness.pack', 'Splitting.Actions.Witness.pack_extra', 'Splitting.Actions.Witness.pack_first', 'Splitting.Actions.Witness.pack_shared', 'Splitting.Actions.Witness.phi_two', 'Splitting.Actions.Witness.reads', 'Splitting.Actions.Witness.reads_depth', 'Splitting.Actions.Witness.recover_input', 'Splitting.Actions.Witness.recover_stability', 'Splitting.Actions.Witness.remove_pairs', 'Splitting.Actions.Witness.repeated_direction', 'Splitting.Actions.Witness.same_root', 'Splitting.Actions.Witness.scalarHolds', 'Splitting.Actions.Witness.scalarQuestion', 'Splitting.Actions.Witness.scaleBack', 'Splitting.Actions.Witness.scaleView', 'Splitting.Actions.Witness.seven', 'Splitting.Actions.Witness.shared', 'Splitting.Actions.Witness.shiftB', 'Splitting.Actions.Witness.shiftE', 'Splitting.Actions.Witness.shift_eval', 'Splitting.Actions.Witness.shift_sat', 'Splitting.Actions.Witness.side_test', 'Splitting.Actions.Witness.six_orbit', 'Splitting.Actions.Witness.translated_count', 'Splitting.Actions.Witness.translation', 'Splitting.Actions.Witness.world_domain', 'Splitting.Actions.applyInstructions', 'Splitting.Actions.applyRow', 'Splitting.Actions.apply_compose', 'Splitting.Actions.apply_congr', 'Splitting.Actions.apply_constants', 'Splitting.Actions.apply_join', 'Splitting.Actions.apply_joint', 'Splitting.Actions.apply_read', 'Splitting.Actions.apply_reverse', 'Splitting.Actions.composeInstructions', 'Splitting.Actions.device_equivalence', 'Splitting.Actions.devices_add_laws', 'Splitting.Actions.devices_closed', 'Splitting.Actions.devices_compatible', 'Splitting.Actions.devices_compose_laws', 'Splitting.Actions.instruction_equivalence', 'Splitting.Actions.instruction_marks', 'Splitting.Actions.instruction_swap', 'Splitting.Actions.instruction_term_congr', 'Splitting.Actions.instructions_compatible', 'Splitting.Actions.instructions_iff', 'Splitting.Actions.joinDevices', 'Splitting.Actions.joinInstructions', 'Splitting.Actions.joint_iff_unique', 'Splitting.Actions.joint_transport', 'Splitting.Actions.mirror_instruction', 'Splitting.Actions.neutralInstructions', 'Splitting.Actions.placeJoin', 'Splitting.Actions.placeReverse', 'Splitting.Actions.place_equivalence', 'Splitting.Actions.places_join_congr', 'Splitting.Actions.places_reverse_congr', 'Splitting.Actions.places_shuffle', 'Splitting.Actions.prescribed_instructions_iff', 'Splitting.Actions.readInstructions', 'Splitting.Actions.read_apply', 'Splitting.Actions.read_congr', 'Splitting.Actions.reverseDevice', 'Splitting.Actions.reverseInstructions', 'Splitting.Actions.row_add', 'Splitting.Actions.row_marks', 'Splitting.Actions.row_represent', 'Splitting.Actions.two_tests_iff', 'Splitting.Actions.unitInstructions', 'Splitting.AddMap', 'Splitting.Adjacent', 'Splitting.Bi', 'Splitting.Blind', 'Splitting.Eqv', 'Splitting.Form', 'Splitting.Hole', 'Splitting.Identities.DegreeAtMost', 'Splitting.Identities.IdentityAt', 'Splitting.Identities.NamedIdentity', 'Splitting.Identities.ScalarWitness', 'Splitting.Identities.SheetExpr', 'Splitting.Identities.actionExpr', 'Splitting.Identities.changed_idempotents', 'Splitting.Identities.coefficient_degree', 'Splitting.Identities.collapsed_square', 'Splitting.Identities.degreeBound', 'Splitting.Identities.degree_congr', 'Splitting.Identities.degree_constant', 'Splitting.Identities.degree_join', 'Splitting.Identities.degree_mirror', 'Splitting.Identities.degree_product', 'Splitting.Identities.degree_raise', 'Splitting.Identities.degree_scale', 'Splitting.Identities.degree_variable', 'Splitting.Identities.degree_weaken', 'Splitting.Identities.difference_degree', 'Splitting.Identities.enough_roots', 'Splitting.Identities.gap_action', 'Splitting.Identities.gap_product', 'Splitting.Identities.identity_on_image', 'Splitting.Identities.identity_reference', 'Splitting.Identities.image_isomorphism', 'Splitting.Identities.image_points', 'Splitting.Identities.interpret', 'Splitting.Identities.interpret_action', 'Splitting.Identities.interpret_congr', 'Splitting.Identities.interpret_scale', 'Splitting.Identities.mutual_scalars', 'Splitting.Identities.named_identity_bound', 'Splitting.Identities.named_mark', 'Splitting.Identities.no_neutral_witness', 'Splitting.Identities.nonzero_idempotent_iff_unit', 'Splitting.Identities.productCount', 'Splitting.Identities.run_profiles_iff', 'Splitting.Identities.same_identities', 'Splitting.Identities.scalar_cancel', 'Splitting.Identities.scalar_language', 'Splitting.Identities.scalar_profiles_iff', 'Splitting.Identities.scalar_reflect', 'Splitting.Identities.scalar_self', 'Splitting.Identities.scalar_target', 'Splitting.Identities.scalar_transport', 'Splitting.Identities.scalar_witness_iff', 'Splitting.Identities.scale_product', 'Splitting.Identities.scaled_degree', 'Splitting.Identities.zero_on_image', 'Splitting.Inside', 'Splitting.Like', 'Splitting.Logic.AllAt', 'Splitting.Logic.Barrier', 'Splitting.Logic.EmbedsBy', 'Splitting.Logic.Fits', 'Splitting.Logic.Holds', 'Splitting.Logic.Matrix', 'Splitting.Logic.SomeAt', 'Splitting.Logic.all_up', 'Splitting.Logic.embedding_code', 'Splitting.Logic.embedding_iff', 'Splitting.Logic.embedding_unique', 'Splitting.Logic.fits_both', 'Splitting.Logic.fits_congr', 'Splitting.Logic.fits_nonzero', 'Splitting.Logic.fits_refl', 'Splitting.Logic.fits_trans', 'Splitting.Logic.holds_congr', 'Splitting.Logic.holds_embedding', 'Splitting.Logic.interpret_embedding', 'Splitting.Logic.point_agreement', 'Splitting.Logic.point_order', 'Splitting.Logic.principal_test', 'Splitting.Logic.reference_spectrum', 'Splitting.Logic.reference_tuple', 'Splitting.Logic.scalarMatrix', 'Splitting.Logic.scalar_fits', 'Splitting.Logic.scalar_matrix', 'Splitting.Logic.some_down', 'Splitting.Logic.substitution_embedding', 'Splitting.Marks', 'Splitting.Marks.Advance', 'Splitting.Marks.Aligned', 'Splitting.Marks.Allows', 'Splitting.Marks.AtLeastThree', 'Splitting.Marks.Available', 'Splitting.Marks.Distinct', 'Splitting.Marks.Edge', 'Splitting.Marks.Entry', 'Splitting.Marks.EvenTrial', 'Splitting.Marks.Formula', 'Splitting.Marks.HasUnit', 'Splitting.Marks.Incident', 'Splitting.Marks.Inputs', 'Splitting.Marks.Intact', 'Splitting.Marks.Lane', 'Splitting.Marks.LastStep', 'Splitting.Marks.Letter', 'Splitting.Marks.Mask', 'Splitting.Marks.MatchesReference', 'Splitting.Marks.Nonloops', 'Splitting.Marks.Pattern', 'Splitting.Marks.Possible', 'Splitting.Marks.Progression', 'Splitting.Marks.Protects', 'Splitting.Marks.Reader', 'Splitting.Marks.Recovers', 'Splitting.Marks.ReducedWalk', 'Splitting.Marks.Restores', 'Splitting.Marks.SameEntry', 'Splitting.Marks.SameLaws', 'Splitting.Marks.SameRecords', 'Splitting.Marks.SameTest', 'Splitting.Marks.Schedule', 'Splitting.Marks.Separate', 'Splitting.Marks.Singles', 'Splitting.Marks.Slot', 'Splitting.Marks.Step', 'Splitting.Marks.Survives', 'Splitting.Marks.Three', 'Splitting.Marks.Travel', 'Splitting.Marks.Triangle', 'Splitting.Marks.Universal', 'Splitting.Marks.Unsigned', 'Splitting.Marks.Valid', 'Splitting.Marks.ValidRow', 'Splitting.Marks.Visible', 'Splitting.Marks.Zig', 'Splitting.Marks.adjacency_constraints', 'Splitting.Marks.adjacent_reverse', 'Splitting.Marks.advance_chain', 'Splitting.Marks.advance_open', 'Splitting.Marks.advance_sign', 'Splitting.Marks.agrees_law', 'Splitting.Marks.aligned_records', 'Splitting.Marks.aligned_reverse', 'Splitting.Marks.aligned_unsigned', 'Splitting.Marks.anchored_threshold', 'Splitting.Marks.any_step', 'Splitting.Marks.basepoint', 'Splitting.Marks.bit', 'Splitting.Marks.bit_congr', 'Splitting.Marks.bit_exchange', 'Splitting.Marks.bit_same', 'Splitting.Marks.bit_trivial', 'Splitting.Marks.bright', 'Splitting.Marks.bright_valid', 'Splitting.Marks.budget_suffices', 'Splitting.Marks.changed_coefficient', 'Splitting.Marks.check_ends', 'Splitting.Marks.chosen_nonneutral', 'Splitting.Marks.clean_one', 'Splitting.Marks.clean_two', 'Splitting.Marks.common_base', 'Splitting.Marks.complete_boundary', 'Splitting.Marks.complete_criterion', 'Splitting.Marks.component', 'Splitting.Marks.corner', 'Splitting.Marks.corner_bit', 'Splitting.Marks.cost', 'Splitting.Marks.cross_eq', 'Splitting.Marks.cyclic_xor', 'Splitting.Marks.decide_token', 'Splitting.Marks.delta', 'Splitting.Marks.delta_respects', 'Splitting.Marks.deviceBit', 'Splitting.Marks.device_bit', 'Splitting.Marks.device_iff', 'Splitting.Marks.device_input', 'Splitting.Marks.device_mirror', 'Splitting.Marks.device_neutral', 'Splitting.Marks.directed_anchor', 'Splitting.Marks.distantB', 'Splitting.Marks.distinct_visits', 'Splitting.Marks.distinguish_at', 'Splitting.Marks.double_not_letter', 'Splitting.Marks.edge_first', 'Splitting.Marks.edge_mid', 'Splitting.Marks.edge_ne', 'Splitting.Marks.edge_second', 'Splitting.Marks.embedAt', 'Splitting.Marks.embed_faithful', 'Splitting.Marks.embed_ok', 'Splitting.Marks.endpoint', 'Splitting.Marks.ends', 'Splitting.Marks.entry_iff', 'Splitting.Marks.equal_bit', 'Splitting.Marks.escape', 'Splitting.Marks.evaluate', 'Splitting.Marks.everywhere_iff', 'Splitting.Marks.extend', 'Splitting.Marks.finish_triangle', 'Splitting.Marks.flipForm', 'Splitting.Marks.flip_normal', 'Splitting.Marks.formula_congr', 'Splitting.Marks.formula_edge', 'Splitting.Marks.formula_iff', 'Splitting.Marks.formula_required', 'Splitting.Marks.formula_self', 'Splitting.Marks.full_needed', 'Splitting.Marks.gap', 'Splitting.Marks.gap_chain', 'Splitting.Marks.gap_nonloops', 'Splitting.Marks.gap_reverse', 'Splitting.Marks.gap_test', 'Splitting.Marks.hidden_unit', 'Splitting.Marks.image_input', 'Splitting.Marks.indispensable', 'Splitting.Marks.input_bit', 'Splitting.Marks.inputs_iff', 'Splitting.Marks.inputs_universal', 'Splitting.Marks.intact_iff', 'Splitting.Marks.jump', 'Splitting.Marks.jump_nontrivial', 'Splitting.Marks.jump_period', 'Splitting.Marks.label_from', 'Splitting.Marks.laws_complete', 'Splitting.Marks.laws_iff_aligned', 'Splitting.Marks.laws_unsigned', 'Splitting.Marks.layout', 'Splitting.Marks.layout_image', 'Splitting.Marks.letter_chosen', 'Splitting.Marks.letter_equiv', 'Splitting.Marks.letter_mirror', 'Splitting.Marks.level', 'Splitting.Marks.liftReader', 'Splitting.Marks.lift_embedded', 'Splitting.Marks.lift_lit', 'Splitting.Marks.lift_ok', 'Splitting.Marks.moved', 'Splitting.Marks.necessary_trial', 'Splitting.Marks.neighbouring_step', 'Splitting.Marks.neighbouring_units', 'Splitting.Marks.neighboursA', 'Splitting.Marks.no_loss_necessary', 'Splitting.Marks.no_neutral_step', 'Splitting.Marks.no_small_triple', 'Splitting.Marks.offset_zero', 'Splitting.Marks.omit_trivial', 'Splitting.Marks.one_other', 'Splitting.Marks.outside_dark', 'Splitting.Marks.paint', 'Splitting.Marks.paint_difference', 'Splitting.Marks.paint_path', 'Splitting.Marks.paint_respects', 'Splitting.Marks.pair_mask', 'Splitting.Marks.pair_threshold', 'Splitting.Marks.parity', 'Splitting.Marks.point', 'Splitting.Marks.point_at', 'Splitting.Marks.point_exact', 'Splitting.Marks.point_failure', 'Splitting.Marks.point_input', 'Splitting.Marks.point_intact', 'Splitting.Marks.point_missing', 'Splitting.Marks.point_ok', 'Splitting.Marks.point_survives', 'Splitting.Marks.prepend_last', 'Splitting.Marks.prepend_walk', 'Splitting.Marks.probe', 'Splitting.Marks.probe_exact', 'Splitting.Marks.probe_intact', 'Splitting.Marks.probe_ok', 'Splitting.Marks.product_bit', 'Splitting.Marks.progression_suffices', 'Splitting.Marks.pullReader', 'Splitting.Marks.pull_ok', 'Splitting.Marks.pulse', 'Splitting.Marks.pulse_down', 'Splitting.Marks.pulse_up', 'Splitting.Marks.reaches_base', 'Splitting.Marks.realize_lanes', 'Splitting.Marks.reconstruct', 'Splitting.Marks.recorded', 'Splitting.Marks.records_iff_aligned', 'Splitting.Marks.records_laws', 'Splitting.Marks.recover_reader', 'Splitting.Marks.recovers_iff', 'Splitting.Marks.reduce_travel', 'Splitting.Marks.reference_allows', 'Splitting.Marks.reference_identity', 'Splitting.Marks.repair', 'Splitting.Marks.repair_all', 'Splitting.Marks.repair_reflections', 'Splitting.Marks.reverse_lanes', 'Splitting.Marks.reverse_step', 'Splitting.Marks.shade', 'Splitting.Marks.sharp_pair', 'Splitting.Marks.shifted', 'Splitting.Marks.shifted_injective', 'Splitting.Marks.shifted_record', 'Splitting.Marks.single_hit', 'Splitting.Marks.single_pulse', 'Splitting.Marks.singles_triangle', 'Splitting.Marks.singleton_iff', 'Splitting.Marks.small_assignment_records', 'Splitting.Marks.small_patterns', 'Splitting.Marks.spikes', 'Splitting.Marks.spikes_cost', 'Splitting.Marks.spikes_fail', 'Splitting.Marks.spikes_valid', 'Splitting.Marks.step_end', 'Splitting.Marks.step_input', 'Splitting.Marks.step_loop', 'Splitting.Marks.step_start', 'Splitting.Marks.step_unique', 'Splitting.Marks.substituted_trial', 'Splitting.Marks.take_hit', 'Splitting.Marks.tally', 'Splitting.Marks.third_slot', 'Splitting.Marks.three_slots', 'Splitting.Marks.threshold', 'Splitting.Marks.transferred_bit', 'Splitting.Marks.translate_from', 'Splitting.Marks.translated_gap', 'Splitting.Marks.transport_record', 'Splitting.Marks.travel_closed', 'Splitting.Marks.travel_join', 'Splitting.Marks.travel_one', 'Splitting.Marks.travel_reverse', 'Splitting.Marks.travel_start', 'Splitting.Marks.travel_unique', 'Splitting.Marks.trial_iff', 'Splitting.Marks.trial_progression', 'Splitting.Marks.trials', 'Splitting.Marks.trials_spec', 'Splitting.Marks.triangle_iff', 'Splitting.Marks.triangle_inputs', 'Splitting.Marks.two_hits', 'Splitting.Marks.two_moves', 'Splitting.Marks.two_realize', 'Splitting.Marks.unit_letter', 'Splitting.Marks.unsigned_aligned', 'Splitting.Marks.valid_of_allows', 'Splitting.Marks.visit', 'Splitting.Marks.visit_injective', 'Splitting.Marks.xor_step', 'Splitting.Marks.zig_closed', 'Splitting.Marks.zig_closed_bound', 'Splitting.Marks.zig_shape', 'Splitting.Marks.zig_start', 'Splitting.PairOf', 'Splitting.Panels.Chart', 'Splitting.Panels.InFibre', 'Splitting.Panels.Panel', 'Splitting.Panels.PanelEq', 'Splitting.Panels.Region', 'Splitting.Panels.Restricted', 'Splitting.Panels.Rule', 'Splitting.Panels.SameRules', 'Splitting.Panels.act_nonzero', 'Splitting.Panels.aligned_on_charts', 'Splitting.Panels.chart_exists', 'Splitting.Panels.chart_panel', 'Splitting.Panels.chart_rule', 'Splitting.Panels.chart_separate', 'Splitting.Panels.chart_unique', 'Splitting.Panels.fibre_congr', 'Splitting.Panels.fibre_eq', 'Splitting.Panels.fibre_factorization', 'Splitting.Panels.fibre_intersect', 'Splitting.Panels.fibre_refl', 'Splitting.Panels.fibre_symm', 'Splitting.Panels.fibre_trans', 'Splitting.Panels.glue_panels', 'Splitting.Panels.large_fibre', 'Splitting.Panels.laws_on_charts', 'Splitting.Panels.panel_iff_rules', 'Splitting.Panels.panel_row_valid', 'Splitting.Panels.panel_rules', 'Splitting.Panels.restrict_panel', 'Splitting.Panels.rule_act', 'Splitting.Panels.rule_fibre', 'Splitting.Panels.rule_transfer', 'Splitting.Panels.rules_subpanel', 'Splitting.Panels.rules_suffice', 'Splitting.Panels.rules_swap', 'Splitting.Panels.send_to_fibre', 'Splitting.Panels.separate_subpanel', 'Splitting.Panels.split_panels', 'Splitting.Plain', 'Splitting.PlainEq', 'Splitting.Respects', 'Splitting.Run', 'Splitting.SameIn', 'Splitting.Small', 'Splitting.Span', 'Splitting.Stable', 'Splitting.Tells', 'Splitting.Term', 'Splitting.ThreeSides', 'Splitting.TwoAnswers', 'Splitting.UnitAt', 'Splitting.act', 'Splitting.act_mark', 'Splitting.act_neutral', 'Splitting.act_reverse', 'Splitting.acted_mirror', 'Splitting.add_a', 'Splitting.add_b', 'Splitting.allPrefixes', 'Splitting.all_prefixes_iff', 'Splitting.append_form', 'Splitting.at_next', 'Splitting.bare', 'Splitting.bilinear', 'Splitting.blank', 'Splitting.blind_iff', 'Splitting.blind_readers', 'Splitting.bounded_code', 'Splitting.build_mark', 'Splitting.cancel', 'Splitting.cancel_down', 'Splitting.cancel_up', 'Splitting.candidates', 'Splitting.cc', 'Splitting.ceiling', 'Splitting.change_code', 'Splitting.change_data', 'Splitting.chosen', 'Splitting.classify', 'Splitting.coarsest', 'Splitting.code_add', 'Splitting.code_iff', 'Splitting.coefficient_iff', 'Splitting.compose_add', 'Splitting.contexts_agree', 'Splitting.contexts_closed', 'Splitting.contexts_equivalence', 'Splitting.contexts_object', 'Splitting.copiesOf', 'Splitting.copies_tip', 'Splitting.descends', 'Splitting.difference', 'Splitting.differs', 'Splitting.distinct_letters', 'Splitting.double_cancel', 'Splitting.down', 'Splitting.empty_fails', 'Splitting.eqvTrans', 'Splitting.faithful', 'Splitting.feed', 'Splitting.feed_down', 'Splitting.feed_swap', 'Splitting.feed_up', 'Splitting.first_neutral', 'Splitting.five', 'Splitting.fixed', 'Splitting.fixed_table', 'Splitting.from_mark', 'Splitting.generated_pair', 'Splitting.good_shift', 'Splitting.indicator', 'Splitting.indicator_iff', 'Splitting.indicator_object', 'Splitting.indicator_on', 'Splitting.inside_anchor', 'Splitting.inside_congr', 'Splitting.inside_reverse', 'Splitting.inside_slide', 'Splitting.inside_step', 'Splitting.interchange', 'Splitting.invariant', 'Splitting.inverse_unique', 'Splitting.join_code', 'Splitting.join_data', 'Splitting.joining_runs', 'Splitting.lamp', 'Splitting.lamp_complete', 'Splitting.lamp_iff', 'Splitting.lamp_mirror', 'Splitting.lamp_object', 'Splitting.lamp_unstable', 'Splitting.law', 'Splitting.lawful', 'Splitting.like_equiv', 'Splitting.matching_candidate', 'Splitting.mirror', 'Splitting.mirror_congr', 'Splitting.mirror_run', 'Splitting.must_fix', 'Splitting.must_reverse', 'Splitting.near', 'Splitting.neighbours', 'Splitting.nest', 'Splitting.nesting', 'Splitting.nesting_action', 'Splitting.neutral', 'Splitting.no_fixed_unit', 'Splitting.no_zero', 'Splitting.normal', 'Splitting.normal_iff', 'Splitting.normal_show', 'Splitting.observe_mark', 'Splitting.one_answer', 'Splitting.one_class', 'Splitting.one_never', 'Splitting.one_side', 'Splitting.opposite', 'Splitting.own_prefix', 'Splitting.pair_span', 'Splitting.pair_witness', 'Splitting.periodic', 'Splitting.place', 'Splitting.plug', 'Splitting.plug_eqv', 'Splitting.prefixes', 'Splitting.reachable', 'Splitting.reachable_iff', 'Splitting.readings', 'Splitting.reassociate', 'Splitting.record', 'Splitting.record_act', 'Splitting.record_cancel', 'Splitting.record_iff', 'Splitting.record_map', 'Splitting.record_mirror', 'Splitting.record_pair', 'Splitting.record_respects', 'Splitting.record_stable', 'Splitting.reduced_read', 'Splitting.reduces', 'Splitting.reflect_law', 'Splitting.reflected_inputs', 'Splitting.reflection', 'Splitting.represent', 'Splitting.reverse_twice', 'Splitting.runOf', 'Splitting.same_order', 'Splitting.same_triple', 'Splitting.screen', 'Splitting.screen_exact', 'Splitting.selection', 'Splitting.settings_iff', 'Splitting.showForm', 'Splitting.shuffle', 'Splitting.small_records', 'Splitting.span_implies', 'Splitting.spelling', 'Splitting.stable_iff', 'Splitting.stays_prefix', 'Splitting.stitch', 'Splitting.substitute_run', 'Splitting.sufficient', 'Splitting.symmetric', 'Splitting.syntax_trap', 'Splitting.test_unit', 'Splitting.toggle', 'Splitting.toggle_object', 'Splitting.toggle_stable', 'Splitting.toggle_two', 'Splitting.traceShape', 'Splitting.trace_correct', 'Splitting.trace_show', 'Splitting.triple_settings', 'Splitting.two', 'Splitting.two_flips', 'Splitting.two_iff', 'Splitting.two_settings', 'Splitting.two_units', 'Splitting.undo_common', 'Splitting.unique_form', 'Splitting.unit_choices', 'Splitting.unital', 'Splitting.up'])
SIZES = {'Splitting': [13, 168, 250], 'Splitting.All': [43, 564, 812]}
PINS = {'lean-toolchain': '8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205', 'lakefile.toml': 'e110d43edb91633f6597298634a5da1ab20d0fad02f540b203416bd470feae01', 'lake-manifest.json': '30aca36d792538dc4d6d439bdd844b78306e86aa0e4248551c885ebeef55651c', 'results.csv': '64a3b0814588e78b6608d631adb9b6b1588be6962faafb391b31b0975fbea243'}
TOOLS = {'Audit.lean': 'a6e014748d997af26f02928a5e475e9ab197ef2742ddd16c91ec9cef9987fdc4', 'Inspect.lean': 'b085ec00da9f6862def8039945eeee7f6ced0fb52cd58fa0c8739b4557652e83', 'InspectReader.lean': '11ee79809c4088e7ac6db4c61319daff6f361777d9eb08f756f0c6a322644de8', 'sources.tsv': '39eb7b40d38064121e9c5fe26e4a5d708a9c0f96cbf592c6a4c9e31bba1bd222', 'negative_tests.py': 'd8cf934e5170d4f0d22d1bc7fec5d930798b7e0a61b5047c9139749c232d9e43', 'check.py': '73250dd8f08368161cc776759f050830c0567f5079605e0a8793d502c2935e96', 'progress.py': '7a67867a01385c5349e7dd19d9b61cac9493398bf8792c43e391f74a3bc55016'}
DIAGNOSTICS = '6a71ac4412a945fc3d51bdf2694aba7c23789acb3cf9e087f3f1e9eb4d76c771'
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|admitAx|axiom|constant|opaque|unsafe|partial|"
    r"native_decide|ofReduceBool|ofReduceNat|trustCompiler|run_tac|run_cmd|"
    r"run_meta|extern|implemented_by|implementedBy|unreachable|allow_sorry|"
    r"debug|sorry_if_sorry)\b"
    r"|\bset_option\s+(?:linter\.\S+|warn\.\S+|autoImplicit)\s+false"
    r"|(?:exact|apply)\?|decide\s*\+\s*native\b|#(?:eval|exit|guard_msgs)\b|by_elab\b|eval%"
    r"|\bset_option\s+(?:pp\.proofs|warningAsError|trustLevel|compiler\.)"
)
IMPORT = re.compile(r"^(?:public )?import\s+(?:all )?([A-Za-z0-9_.]+)", re.M)
AXIOMS = re.compile(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]$", re.M)
LAKE_INFO = re.compile(r"^info: [^\r\n]+?\.lean:\d+:\d+: (?=')", re.M)


def require(condition: bool, error: str) -> None:
    if not condition:
        raise ValueError(error)


def source_check(name: str, text: str) -> None:
    # A conservative first pass. A successful scan never replaces elaboration.
    if match := BANNED.search(text):
        line = 1 + text[:match.start()].count("\n")
        raise ValueError(f"Forbidden source construct in {name} on line {line}")
    require("\0" not in text, f"Invalid character in {name}")


DECL = re.compile(r"^(?:@\[[^]]+\]\s*)?(?:noncomputable )?"
                  r"(abbrev|def|structure|inductive|theorem|lemma|instance) ([\w.']+)", re.M)


def naming_check(name: str, content: str) -> None:
    require(name == CORE or re.fullmatch(r"Splitting\.[A-Z][a-zA-Z]*", name),
            f"Unknown library or module name {name}")
    require(not re.search(r"\bM\d{5}\b|\b[vwfoVWFO]\d{6}\b", content), f"Encoded label in {name}")
    for role, label in DECL.findall(content):
        leaf = label.split(".")[-1]
        require(not re.search(r"_\d+$", leaf), f"Numeric suffix in {name} ({leaf})")
        if role in {"lemma", "theorem"}:
            # Theorems have descriptive lower-case components.
            require(re.fullmatch(r"[a-z][a-zA-Z0-9]*(?:_[a-zA-Z0-9]+)*", leaf)
                    and (not re.search("[a-z][A-Z]", leaf) or "_" in leaf), f"Proof name {leaf}")
    for option in re.findall(r"\bset_option\s+(\S+)", content):
        require(option in {"maxHeartbeats", "maxRecDepth"}, f"Unexpected option in {name}")


def axiom_reports(text: str) -> list[tuple[str, str]]:
    """Normalize two universe annotations. Distinguish an empty report from no report."""
    require("declaration uses 'sorry'" not in text, "Admission reported during elaboration")
    require("declaration uses 'admit'" not in text, "Admission reported during elaboration")
    universe_names = {"Classical.choice.{u}": "Classical.choice", "Quot.sound.{u}": "Quot.sound"}
    rows = []
    # Lake adds source positions to both kinds of report. Direct Lean does not.
    text = LAKE_INFO.sub("", text)
    for name, raw in AXIOMS.findall(text):
        axioms = {universe_names.get(v.strip(), v.strip()) for v in raw.split(",")}
        require(not axioms - APPROVED, f"Unapproved axiom in {name} {axioms - APPROVED}")
        rows.append((name, ", ".join(sorted(axioms))))
    rows.extend((name, "none") for name in
                re.findall(r"^'([^'\n]+)' does not depend on any axioms$", text, re.M))
    return sorted(rows)


def axiom_check(text: str) -> None:
    entries = axiom_reports(text)
    reports = {name for name, _ in entries}
    required = EXPECTED | READER
    require(len(entries) == len(reports), "Duplicate build-time axiom report")
    require(required <= reports, f"Missing reports {sorted(required - reports)}")
    require(reports <= required, f"Unexpected reports {sorted(reports - required)}")


def sha(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as data:
        for block in iter(lambda: data.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def closure(files: dict[str, Path], root: str) -> set[str]:
    seen, stack = set(), [root]
    while stack:
        name = stack.pop()
        if name in seen or name == "Std":
            continue
        require(name in files, f"Unresolved project import {name}")
        seen.add(name)
        stack.extend(IMPORT.findall(files[name].read_text()))
    return seen


def index_check(files, tree):
    with (tree / "results.csv").open() as data:
        rows = list(csv.DictReader(data))
    by_line = {(r["source"], int(r["line"])): r for r in rows}
    require(len({r["lean_declaration"] for r in rows}) == len(by_line) == len(rows),
            "Duplicate declaration or source address")
    uses = {CORE: set(), FULL: set()}
    core = closure(files, CORE)
    for module, file in files.items():
        if module.split(".")[0] != CORE:
            continue
        target = CORE if module in core else FULL
        content = file.read_text()
        relative = "src/lean/" + file.relative_to(tree).as_posix()
        for match in DECL.finditer(content):
            line = content.count("\n", 0, match.start()) + 1
            r = by_line.pop((relative, line), None)
            require(r is not None, f"Unindexed term in {module} line {line}")
            kind = ("inductive" if match[1] in {"structure", "inductive"} else
                    "theorem" if match[1] in {"theorem", "lemma"} else "definition")
            name = r["lean_declaration"]
            require(name.startswith(CORE + ".") and name.endswith("." + match[2]) and
                    r["kind"] == kind and r["audit_target"] == target, f"Wrong address for {name}")
            require(r["role"] and r["research_label"] and int(r["page"]) > 0, f"Unmapped {name}")
            uses[target].add(name)
    require(not by_line, f"Missing declaration {next(iter(by_line), '')}")
    for root, filename, main in [(CORE, "Inspect.lean", EXPECTED), (FULL, "InspectReader.lean", READER)]:
        nmodules, proofs, all_terms = SIZES[root]
        require(len(closure(files, root)) == nmodules, f"Wrong import count for {root}")
        require(len(uses[root]) == all_terms and main <= uses[root], f"Missing targets for {root}")
        require(sum(r["kind"] == "theorem" and r["audit_target"] == root for r in rows) == proofs,
                f"Wrong theorem count for {root}")
        check = (CHECKS / filename).read_text()
        source_check(filename, check)
        require(IMPORT.findall(check) == [root], filename)
        for cmd in ["#check @", "#print axioms "]:
            names = re.findall("^" + cmd + r"(\S+)$", check, re.M)
            require(names == sorted(uses[root]), f"Inspection list drift in {filename}")


def source_inventory(tree: Path = PROJECT) -> dict[str, Path]:
    tree = tree.resolve()
    for name, value in PINS.items():
        require(sha(tree / name) == value, f"Changed Lean input {name}")
    for name, value in TOOLS.items():
        require(sha(CHECKS / name) == value, f"Changed proof check {name}")
    require({p.name for p in CHECKS.rglob("*.lean")} == {n for n in TOOLS if n.endswith(".lean")}
            and len(list(CHECKS.rglob("*.lean"))) == 3, "Unexpected Lean test file")
    with (CHECKS / "sources.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    require(json.loads((tree / "lake-manifest.json").read_text())["packages"] == [],
            "A dependency outside the pinned Lean distribution is not part of this project")
    inventory = {}
    for row in rows:
        name = row["module"]
        require(name not in inventory, f"Duplicate module {name}")
        path = tree / row["path"]
        require(path.resolve() == path and path.is_relative_to(tree), f"Outside source {name}")
        require(sha(path) == row["sha256"], f"Source drift in {name}")
        require(path == tree / (name.replace(".", "/") + ".lean"), name)
        content = path.read_text()
        source_check(name, content)
        naming_check(name, content)
        inventory[name] = path
    files = set()
    for folder, dirs, names in os.walk(tree):
        dirs[:] = [d for d in dirs if d != ".lake"]
        require(not any((Path(folder) / d).is_symlink() for d in dirs), f"Linked source in {folder}")
        files.update(Path(folder) / name for name in names if name.endswith(".lean"))
    require(files == set(inventory.values()) and set(inventory) == closure(inventory, FULL),
            "Unindexed or unreachable Lean source")
    index_check(inventory, tree)
    print(f"Checked {len(files)} proof sources, both import graphs and all indexed terms.", flush=True)
    return inventory


def run(command: list[str], directory: Path, log: Path, env: dict[str, str]) -> str:
    print(" ".join(command), flush=True)
    with log.open("w") as output:
        job = subprocess.run(command, cwd=directory, env=env, stdout=output,
                             stderr=subprocess.STDOUT, check=False)
    # A replay log alone only proves the checker started. Record the
    # actual process exit and the digest of the corresponding output.
    with (log.parent / "exits.tsv").open("a") as record:
        record.write(f"{log.name}\t{job.returncode}\t{sha(log)}\n")
    if job.returncode:
        lines = [line.strip() for line in log.read_text(errors="replace").splitlines() if line.strip()]
        cause = next((s for s in lines if "error:" in s.lower() or "unexpected axiom" in s.lower()),
                     lines[-1] if lines else "no diagnostic output")
        raise ValueError(f"{log.parent.name}/{log.name} exit {job.returncode}: {cause}")
    return log.read_text()


def validate_report(text: str, inventory: Path, modules: set[str]) -> None:
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    require(f"Project modules {len(modules)}\n" in text, "Incomplete project inventory")
    require(f"Project declarations {len(records)}\n" in text, "Incomplete declaration inventory")
    require(all(row["kind"] != "axiom" for row in records), "Project axiom")
    require({r["module"] for r in records} <= modules, "Wrong declaration owner")
    claims = EXPECTED | (READER if FULL in modules else set())
    # Check both names and kinds for every indexed declaration in the closure.
    # The inspector reports constructors and compiler-generated declarations too.
    with (PAPER / "src/lean/results.csv").open() as src:
        required = {(r["lean_declaration"], r["kind"]) for r in csv.DictReader(src)
                    if r["audit_target"] in modules}
    require({name for name, _ in required} == claims, "Closure does not match the index")
    actual = {(r["declaration"], r["kind"]) for r in records}
    require(required <= actual, f"Missing or mistyped declarations: {sorted(required - actual)[:4]}")
    require(set(re.findall("^Foundation (.*)$", text, re.M)) == APPROVED,
            "Unexpected or missing foundation in this project")
    require(set(re.findall(r"^Matched Init type and origin for (\S+)$", text, re.M)) == APPROVED,
            "Did not compare all three foundations with Init")


def diagnostics(text: str) -> str:
    """This project accepts no warnings or admissions."""
    for row in text.splitlines():
        require(not re.search(r"(?:\b(?:warning|error|panic|fatal)\b:|⚠|✖|declaration uses ')", row, re.I),
                "Unexpected diagnostic " + row)
    return "source\tline\tcolumn\tcategory\n"


def build(work, dest, files, env):
    require(not (work / ".lake/build").exists(), "Project build directory must start empty")
    with measure(dest.parent, 'version') as note:
        version = run(["lean", "--version"], work, dest / "version.log", env)
        pin = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
        require(f"version {pin}," in version, "Compiler differs from the pinned toolchain")
        note.append(pin)
    with measure(dest.parent, 'build') as note:
        log = run(["lake", "build", "+Splitting.All"], work, dest / "build.log", env)
        built = set(re.findall(r"\] Built (\S+) \(", log))
        require(set(files) <= built, f"Missing clean builds: {sorted(set(files) - built)[:5]}")
        note.append(f"{len(files)} modules")
    with measure(dest.parent, 'build_axioms') as note:
        axiom_check(log)
        entries = axiom_reports(log)
        note.append(f"{len(entries)} reports, {sum(a == 'none' for _, a in entries)} axiom-free")
    with measure(dest.parent, 'diagnostics') as note:
        (dest / "diagnostics.tsv").write_text(diagnostics(log))
        require(sha(dest / "diagnostics.tsv") == DIAGNOSTICS,
                "Unexpected build diagnostic")
    with measure(dest.parent, 'objects') as note:
        validate_build(work, dest, files)
    with measure(dest.parent, 'controls') as note:
        controls = run(["lake", "env", sys.executable, "-B", str(CHECKS / "negative_tests.py")],
            work, dest / "controls.log", env)
        require("Positive control passed. All bad cases were rejected." in controls, "Missing control completion record")


def validate_build(work, dest, files):
    for filename in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        require(sha(work / filename) == sha(PROJECT / filename), f"Configuration drift in {filename}")
    source_inventory(work)
    for name in files:
        obj = work / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
        require(obj.is_file(), f"Missing object for {name}")
    lock = json.loads((work / "lake-manifest.json").read_text())
    with (dest / "revisions.tsv").open("w") as record:
        record.write("package\trevision\n")
        require(lock["packages"] == [], "External dependency in the build")


def replay(work, dest, files, env, root):
    folder, source, expected = {
        "Splitting": ("core", "Inspect.lean", EXPECTED),
        "Splitting.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected == set(indexed), f"Wrong declaration set in the manuscript index for {root}")
        require((len(names), len(indexed)) == tuple(SIZES[root][1:]),
                f"Wrong proof count for {root}")
        note.append(f"{len(indexed)} targets")
    log = dest / folder
    log.mkdir()
    path, table = log / "modules.txt", log / "declarations.tsv"
    path.write_text("\n".join(sorted(modules)) + "\n")
    with measure(dest.parent, folder + "_audit") as note:
        report = run(["lake", "env", "lean", "--run", str(CHECKS / "Audit.lean"),
                      root, str(path), str(table)], work, log / "audit.log", env)
        validate_report(report, table, modules)
        note.append(f"{len(modules)} modules")
    with measure(dest.parent, folder + "_coverage") as note:
        with table.open() as data:
            terms = {(row["declaration"], row["kind"]) for row in csv.DictReader(data, delimiter="\t")}
        require(indexed.items() <= terms, f"Missing declarations in {root} including {list(indexed.items() - terms)[:3]}")
        note.append(f"{len(indexed)} declarations")
    with measure(dest.parent, folder + "_axioms") as note:
        types = run(["lake", "env", "lean", str(CHECKS / source)], work, log / "statements.log", env)
        require(not re.search(r"(?:warning|error):", types), f"Inspection diagnostic in {root}")
        reports = axiom_reports(types)
        require([n for n, _ in reports] == sorted(indexed), f"Wrong axiom reports for {root}")
        (log / "axioms.tsv").write_text("declaration\tkind\taxioms\n" + "".join(
            f"{name}\t{indexed[name]}\t{axioms}\n" for name, axioms in reports))
        note.append(f"{len(reports)} reports")
    with measure(dest.parent, folder + "_replay") as note:
        result = run(["lake", "env", "leanchecker", "--fresh", "-v", root],
                     work, log / "replay.log", env)
        require(len(diagnostics(result).splitlines()) == 1 and "⚠" not in result, "Replay diagnostic")
        require(f"replaying {root} with --fresh" in result, f"Missing fresh replay of {root}")
        note.append(root)
    print(f"{root} · {len(modules)} modules · {len(reports)} targets · fresh kernel exit 0", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] != ["--sources"] or len(sys.argv) > 3:
        raise SystemExit("Use --sources here or the article driver under src for the full run.")
    preflight(Path(sys.argv[2]), sys.modules[__name__]) if len(sys.argv) == 3 else source_inventory()
