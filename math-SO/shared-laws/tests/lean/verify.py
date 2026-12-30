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
EXPECTED = set(['Splitting.AddMap', 'Splitting.Adjacent', 'Splitting.Bi', 'Splitting.Blind', 'Splitting.Eqv', 'Splitting.Form', 'Splitting.Hole', 'Splitting.Identities.DegreeAtMost', 'Splitting.Identities.IdentityAt', 'Splitting.Identities.NamedIdentity', 'Splitting.Identities.ScalarWitness', 'Splitting.Identities.SheetExpr', 'Splitting.Identities.actionExpr', 'Splitting.Identities.changed_idempotents', 'Splitting.Identities.coefficient_degree', 'Splitting.Identities.collapsed_square', 'Splitting.Identities.degreeBound', 'Splitting.Identities.degree_congr', 'Splitting.Identities.degree_constant', 'Splitting.Identities.degree_join', 'Splitting.Identities.degree_mirror', 'Splitting.Identities.degree_product', 'Splitting.Identities.degree_raise', 'Splitting.Identities.degree_scale', 'Splitting.Identities.degree_variable', 'Splitting.Identities.degree_weaken', 'Splitting.Identities.difference_degree', 'Splitting.Identities.enough_roots', 'Splitting.Identities.gap_action', 'Splitting.Identities.gap_product', 'Splitting.Identities.identity_on_image', 'Splitting.Identities.identity_reference', 'Splitting.Identities.image_isomorphism', 'Splitting.Identities.image_points', 'Splitting.Identities.interpret', 'Splitting.Identities.interpret_action', 'Splitting.Identities.interpret_congr', 'Splitting.Identities.interpret_scale', 'Splitting.Identities.mutual_scalars', 'Splitting.Identities.named_identity_bound', 'Splitting.Identities.named_mark', 'Splitting.Identities.no_neutral_witness', 'Splitting.Identities.nonzero_idempotent_iff_unit', 'Splitting.Identities.productCount', 'Splitting.Identities.run_profiles_iff', 'Splitting.Identities.same_identities', 'Splitting.Identities.scalar_cancel', 'Splitting.Identities.scalar_language', 'Splitting.Identities.scalar_profiles_iff', 'Splitting.Identities.scalar_reflect', 'Splitting.Identities.scalar_self', 'Splitting.Identities.scalar_target', 'Splitting.Identities.scalar_transport', 'Splitting.Identities.scalar_witness_iff', 'Splitting.Identities.scale_product', 'Splitting.Identities.scaled_degree', 'Splitting.Identities.zero_on_image', 'Splitting.Inside', 'Splitting.Like', 'Splitting.Logic.Admissible', 'Splitting.Logic.AllAt', 'Splitting.Logic.Barrier', 'Splitting.Logic.BinaryExpr', 'Splitting.Logic.BlockPrime', 'Splitting.Logic.DownCover', 'Splitting.Logic.EmbedsBy', 'Splitting.Logic.Fits', 'Splitting.Logic.ForcedIn', 'Splitting.Logic.HasSquare', 'Splitting.Logic.Holds', 'Splitting.Logic.Live', 'Splitting.Logic.Matrix', 'Splitting.Logic.MayAll', 'Splitting.Logic.MaySome', 'Splitting.Logic.MustAll', 'Splitting.Logic.MustSome', 'Splitting.Logic.PossibleIn', 'Splitting.Logic.SomeAt', 'Splitting.Logic.UpCover', 'Splitting.Logic.Upper', 'Splitting.Logic.adjacent_conflict', 'Splitting.Logic.adjacent_unit', 'Splitting.Logic.admissible_inhabited', 'Splitting.Logic.admissible_upper', 'Splitting.Logic.all_not', 'Splitting.Logic.all_up', 'Splitting.Logic.avoidsSquares', 'Splitting.Logic.avoids_zero', 'Splitting.Logic.barrierCap', 'Splitting.Logic.barrierForm', 'Splitting.Logic.barrierMatrix', 'Splitting.Logic.barrierRoots', 'Splitting.Logic.barrierTest', 'Splitting.Logic.barrierValue', 'Splitting.Logic.barrier_build', 'Splitting.Logic.barrier_cap_nonsquare', 'Splitting.Logic.barrier_excess', 'Splitting.Logic.barrier_excludes', 'Splitting.Logic.barrier_factor', 'Splitting.Logic.barrier_holds', 'Splitting.Logic.barrier_integral', 'Splitting.Logic.barrier_local_iff', 'Splitting.Logic.barrier_mod', 'Splitting.Logic.barrier_multiple', 'Splitting.Logic.barrier_prime_two', 'Splitting.Logic.barrier_ray', 'Splitting.Logic.barrier_reduced', 'Splitting.Logic.barrier_replace', 'Splitting.Logic.barrier_residue', 'Splitting.Logic.barrier_scale', 'Splitting.Logic.barrier_slope', 'Splitting.Logic.barrier_syntax', 'Splitting.Logic.barrier_tail', 'Splitting.Logic.barrier_two_cap', 'Splitting.Logic.barrier_two_iff', 'Splitting.Logic.binary_lift', 'Splitting.Logic.binary_power', 'Splitting.Logic.class_orders', 'Splitting.Logic.combine_powers', 'Splitting.Logic.complete_blocks', 'Splitting.Logic.complete_roots', 'Splitting.Logic.congruence_odd_step', 'Splitting.Logic.constructed_barrier', 'Splitting.Logic.copiesExpr', 'Splitting.Logic.coprime_linear', 'Splitting.Logic.coprime_merge', 'Splitting.Logic.coprime_supply', 'Splitting.Logic.embedding_code', 'Splitting.Logic.embedding_iff', 'Splitting.Logic.embedding_unique', 'Splitting.Logic.factorsExpr', 'Splitting.Logic.finite_barrier', 'Splitting.Logic.finite_cover_iff', 'Splitting.Logic.fits_both', 'Splitting.Logic.fits_congr', 'Splitting.Logic.fits_nonzero', 'Splitting.Logic.fits_refl', 'Splitting.Logic.fits_trans', 'Splitting.Logic.fits_weight', 'Splitting.Logic.formExpr', 'Splitting.Logic.halfSize', 'Splitting.Logic.half_member', 'Splitting.Logic.holds_congr', 'Splitting.Logic.holds_embedding', 'Splitting.Logic.interpret_embedding', 'Splitting.Logic.lift_odd_square', 'Splitting.Logic.listMatrix', 'Splitting.Logic.list_test', 'Splitting.Logic.live_weight', 'Splitting.Logic.may_all_iff', 'Splitting.Logic.may_all_of_cover', 'Splitting.Logic.may_all_two', 'Splitting.Logic.may_some_iff', 'Splitting.Logic.may_some_one', 'Splitting.Logic.missing_square', 'Splitting.Logic.move_nonsquare', 'Splitting.Logic.must_all_iff', 'Splitting.Logic.must_all_one', 'Splitting.Logic.must_some_iff', 'Splitting.Logic.must_some_of_cover', 'Splitting.Logic.must_some_two', 'Splitting.Logic.odd_parameters', 'Splitting.Logic.odd_prime', 'Splitting.Logic.odd_roots', 'Splitting.Logic.odd_triple_power', 'Splitting.Logic.outsidePowers', 'Splitting.Logic.outside_odd', 'Splitting.Logic.panel_admission', 'Splitting.Logic.panel_exclusion', 'Splitting.Logic.panel_may_all', 'Splitting.Logic.panel_must_some', 'Splitting.Logic.point_agreement', 'Splitting.Logic.point_order', 'Splitting.Logic.positive_blocks', 'Splitting.Logic.primeProduct', 'Splitting.Logic.prime_avoids', 'Splitting.Logic.prime_coprime', 'Splitting.Logic.prime_difference', 'Splitting.Logic.prime_distinct', 'Splitting.Logic.prime_in_run', 'Splitting.Logic.prime_other_difference', 'Splitting.Logic.prime_power_base', 'Splitting.Logic.prime_power_coprime', 'Splitting.Logic.prime_power_tests', 'Splitting.Logic.prime_two_block', 'Splitting.Logic.principal_test', 'Splitting.Logic.quadExpr', 'Splitting.Logic.quadratic_residue', 'Splitting.Logic.reduce_congruence', 'Splitting.Logic.reference_spectrum', 'Splitting.Logic.reference_tuple', 'Splitting.Logic.residueList', 'Splitting.Logic.residue_distinct', 'Splitting.Logic.residue_member', 'Splitting.Logic.residue_product', 'Splitting.Logic.same_residue', 'Splitting.Logic.scalarMatrix', 'Splitting.Logic.scalar_fits', 'Splitting.Logic.scalar_matrix', 'Splitting.Logic.scale_panel', 'Splitting.Logic.scaled_entry', 'Splitting.Logic.separate_power', 'Splitting.Logic.small_not_divided', 'Splitting.Logic.some_down', 'Splitting.Logic.some_either', 'Splitting.Logic.squareList', 'Splitting.Logic.square_distinct', 'Splitting.Logic.square_divide', 'Splitting.Logic.square_exhaustion', 'Splitting.Logic.square_injects', 'Splitting.Logic.square_length', 'Splitting.Logic.square_member', 'Splitting.Logic.square_nonzero', 'Splitting.Logic.square_residue', 'Splitting.Logic.square_separate', 'Splitting.Logic.square_small', 'Splitting.Logic.square_triple', 'Splitting.Logic.substitution_embedding', 'Splitting.Logic.tally', 'Splitting.Logic.tally_copies', 'Splitting.Logic.tally_factors', 'Splitting.Logic.tally_form', 'Splitting.Logic.tally_prod', 'Splitting.Logic.tally_quad', 'Splitting.Logic.two_roots', 'Splitting.Logic.upper_cover', 'Splitting.Logic.upper_exclusion', 'Splitting.Logic.upper_may_all', 'Splitting.Logic.upper_may_some', 'Splitting.Logic.upper_must_all', 'Splitting.Logic.upper_must_some', 'Splitting.Logic.upper_principal', 'Splitting.Marks', 'Splitting.Marks.Advance', 'Splitting.Marks.Aligned', 'Splitting.Marks.Allows', 'Splitting.Marks.AtLeastThree', 'Splitting.Marks.Available', 'Splitting.Marks.Distinct', 'Splitting.Marks.Edge', 'Splitting.Marks.Entry', 'Splitting.Marks.EvenTrial', 'Splitting.Marks.Formula', 'Splitting.Marks.HasUnit', 'Splitting.Marks.Incident', 'Splitting.Marks.Inputs', 'Splitting.Marks.Intact', 'Splitting.Marks.Lane', 'Splitting.Marks.LastStep', 'Splitting.Marks.Letter', 'Splitting.Marks.Mask', 'Splitting.Marks.MatchesReference', 'Splitting.Marks.Nonloops', 'Splitting.Marks.Pattern', 'Splitting.Marks.Possible', 'Splitting.Marks.Progression', 'Splitting.Marks.Protects', 'Splitting.Marks.Reader', 'Splitting.Marks.Recovers', 'Splitting.Marks.ReducedWalk', 'Splitting.Marks.Restores', 'Splitting.Marks.SameEntry', 'Splitting.Marks.SameLaws', 'Splitting.Marks.SameRecords', 'Splitting.Marks.SameTest', 'Splitting.Marks.Schedule', 'Splitting.Marks.Separate', 'Splitting.Marks.Singles', 'Splitting.Marks.Slot', 'Splitting.Marks.Step', 'Splitting.Marks.Survives', 'Splitting.Marks.Three', 'Splitting.Marks.Travel', 'Splitting.Marks.Triangle', 'Splitting.Marks.Universal', 'Splitting.Marks.Unsigned', 'Splitting.Marks.Valid', 'Splitting.Marks.ValidRow', 'Splitting.Marks.Visible', 'Splitting.Marks.Zig', 'Splitting.Marks.adjacency_constraints', 'Splitting.Marks.adjacent_reverse', 'Splitting.Marks.advance_chain', 'Splitting.Marks.advance_open', 'Splitting.Marks.advance_sign', 'Splitting.Marks.agrees_law', 'Splitting.Marks.aligned_records', 'Splitting.Marks.aligned_reverse', 'Splitting.Marks.aligned_unsigned', 'Splitting.Marks.anchored_threshold', 'Splitting.Marks.any_step', 'Splitting.Marks.basepoint', 'Splitting.Marks.bit', 'Splitting.Marks.bit_congr', 'Splitting.Marks.bit_exchange', 'Splitting.Marks.bit_same', 'Splitting.Marks.bit_trivial', 'Splitting.Marks.bright', 'Splitting.Marks.bright_valid', 'Splitting.Marks.budget_suffices', 'Splitting.Marks.changed_coefficient', 'Splitting.Marks.check_ends', 'Splitting.Marks.chosen_nonneutral', 'Splitting.Marks.clean_one', 'Splitting.Marks.clean_two', 'Splitting.Marks.common_base', 'Splitting.Marks.complete_boundary', 'Splitting.Marks.complete_criterion', 'Splitting.Marks.component', 'Splitting.Marks.corner', 'Splitting.Marks.corner_bit', 'Splitting.Marks.cost', 'Splitting.Marks.cross_eq', 'Splitting.Marks.cyclic_xor', 'Splitting.Marks.decide_token', 'Splitting.Marks.delta', 'Splitting.Marks.delta_respects', 'Splitting.Marks.deviceBit', 'Splitting.Marks.device_bit', 'Splitting.Marks.device_iff', 'Splitting.Marks.device_input', 'Splitting.Marks.device_mirror', 'Splitting.Marks.device_neutral', 'Splitting.Marks.directed_anchor', 'Splitting.Marks.distantB', 'Splitting.Marks.distinct_visits', 'Splitting.Marks.distinguish_at', 'Splitting.Marks.double_not_letter', 'Splitting.Marks.edge_first', 'Splitting.Marks.edge_mid', 'Splitting.Marks.edge_ne', 'Splitting.Marks.edge_second', 'Splitting.Marks.embedAt', 'Splitting.Marks.embed_faithful', 'Splitting.Marks.embed_ok', 'Splitting.Marks.endpoint', 'Splitting.Marks.ends', 'Splitting.Marks.entry_iff', 'Splitting.Marks.equal_bit', 'Splitting.Marks.escape', 'Splitting.Marks.evaluate', 'Splitting.Marks.everywhere_iff', 'Splitting.Marks.extend', 'Splitting.Marks.finish_triangle', 'Splitting.Marks.flipForm', 'Splitting.Marks.flip_normal', 'Splitting.Marks.formula_congr', 'Splitting.Marks.formula_edge', 'Splitting.Marks.formula_iff', 'Splitting.Marks.formula_required', 'Splitting.Marks.formula_self', 'Splitting.Marks.full_needed', 'Splitting.Marks.gap', 'Splitting.Marks.gap_chain', 'Splitting.Marks.gap_nonloops', 'Splitting.Marks.gap_reverse', 'Splitting.Marks.gap_test', 'Splitting.Marks.hidden_unit', 'Splitting.Marks.image_input', 'Splitting.Marks.indispensable', 'Splitting.Marks.input_bit', 'Splitting.Marks.inputs_iff', 'Splitting.Marks.inputs_universal', 'Splitting.Marks.intact_iff', 'Splitting.Marks.jump', 'Splitting.Marks.jump_nontrivial', 'Splitting.Marks.jump_period', 'Splitting.Marks.label_from', 'Splitting.Marks.laws_complete', 'Splitting.Marks.laws_iff_aligned', 'Splitting.Marks.laws_unsigned', 'Splitting.Marks.layout', 'Splitting.Marks.layout_image', 'Splitting.Marks.letter_chosen', 'Splitting.Marks.letter_equiv', 'Splitting.Marks.letter_mirror', 'Splitting.Marks.level', 'Splitting.Marks.liftReader', 'Splitting.Marks.lift_embedded', 'Splitting.Marks.lift_lit', 'Splitting.Marks.lift_ok', 'Splitting.Marks.moved', 'Splitting.Marks.necessary_trial', 'Splitting.Marks.neighbouring_step', 'Splitting.Marks.neighbouring_units', 'Splitting.Marks.neighboursA', 'Splitting.Marks.no_loss_necessary', 'Splitting.Marks.no_neutral_step', 'Splitting.Marks.no_small_triple', 'Splitting.Marks.offset_zero', 'Splitting.Marks.omit_trivial', 'Splitting.Marks.one_other', 'Splitting.Marks.outside_dark', 'Splitting.Marks.paint', 'Splitting.Marks.paint_difference', 'Splitting.Marks.paint_path', 'Splitting.Marks.paint_respects', 'Splitting.Marks.pair_mask', 'Splitting.Marks.pair_threshold', 'Splitting.Marks.parity', 'Splitting.Marks.point', 'Splitting.Marks.point_at', 'Splitting.Marks.point_exact', 'Splitting.Marks.point_failure', 'Splitting.Marks.point_input', 'Splitting.Marks.point_intact', 'Splitting.Marks.point_missing', 'Splitting.Marks.point_ok', 'Splitting.Marks.point_survives', 'Splitting.Marks.prepend_last', 'Splitting.Marks.prepend_walk', 'Splitting.Marks.probe', 'Splitting.Marks.probe_exact', 'Splitting.Marks.probe_intact', 'Splitting.Marks.probe_ok', 'Splitting.Marks.product_bit', 'Splitting.Marks.progression_suffices', 'Splitting.Marks.pullReader', 'Splitting.Marks.pull_ok', 'Splitting.Marks.pulse', 'Splitting.Marks.pulse_down', 'Splitting.Marks.pulse_up', 'Splitting.Marks.reaches_base', 'Splitting.Marks.realize_lanes', 'Splitting.Marks.reconstruct', 'Splitting.Marks.recorded', 'Splitting.Marks.records_iff_aligned', 'Splitting.Marks.records_laws', 'Splitting.Marks.recover_reader', 'Splitting.Marks.recovers_iff', 'Splitting.Marks.reduce_travel', 'Splitting.Marks.reference_allows', 'Splitting.Marks.reference_identity', 'Splitting.Marks.repair', 'Splitting.Marks.repair_all', 'Splitting.Marks.repair_reflections', 'Splitting.Marks.reverse_lanes', 'Splitting.Marks.reverse_step', 'Splitting.Marks.shade', 'Splitting.Marks.sharp_pair', 'Splitting.Marks.shifted', 'Splitting.Marks.shifted_injective', 'Splitting.Marks.shifted_record', 'Splitting.Marks.single_hit', 'Splitting.Marks.single_pulse', 'Splitting.Marks.singles_triangle', 'Splitting.Marks.singleton_iff', 'Splitting.Marks.small_assignment_records', 'Splitting.Marks.small_patterns', 'Splitting.Marks.spikes', 'Splitting.Marks.spikes_cost', 'Splitting.Marks.spikes_fail', 'Splitting.Marks.spikes_valid', 'Splitting.Marks.step_end', 'Splitting.Marks.step_input', 'Splitting.Marks.step_loop', 'Splitting.Marks.step_start', 'Splitting.Marks.step_unique', 'Splitting.Marks.substituted_trial', 'Splitting.Marks.take_hit', 'Splitting.Marks.tally', 'Splitting.Marks.third_slot', 'Splitting.Marks.three_slots', 'Splitting.Marks.threshold', 'Splitting.Marks.transferred_bit', 'Splitting.Marks.translate_from', 'Splitting.Marks.translated_gap', 'Splitting.Marks.transport_record', 'Splitting.Marks.travel_closed', 'Splitting.Marks.travel_join', 'Splitting.Marks.travel_one', 'Splitting.Marks.travel_reverse', 'Splitting.Marks.travel_start', 'Splitting.Marks.travel_unique', 'Splitting.Marks.trial_iff', 'Splitting.Marks.trial_progression', 'Splitting.Marks.trials', 'Splitting.Marks.trials_spec', 'Splitting.Marks.triangle_iff', 'Splitting.Marks.triangle_inputs', 'Splitting.Marks.two_hits', 'Splitting.Marks.two_moves', 'Splitting.Marks.two_realize', 'Splitting.Marks.unit_letter', 'Splitting.Marks.unsigned_aligned', 'Splitting.Marks.valid_of_allows', 'Splitting.Marks.visit', 'Splitting.Marks.visit_injective', 'Splitting.Marks.xor_step', 'Splitting.Marks.zig_closed', 'Splitting.Marks.zig_closed_bound', 'Splitting.Marks.zig_shape', 'Splitting.Marks.zig_start', 'Splitting.PairOf', 'Splitting.Panels.Chart', 'Splitting.Panels.InFibre', 'Splitting.Panels.Panel', 'Splitting.Panels.PanelEq', 'Splitting.Panels.Region', 'Splitting.Panels.Restricted', 'Splitting.Panels.Rule', 'Splitting.Panels.SameRules', 'Splitting.Panels.act_nonzero', 'Splitting.Panels.aligned_on_charts', 'Splitting.Panels.chart_exists', 'Splitting.Panels.chart_panel', 'Splitting.Panels.chart_rule', 'Splitting.Panels.chart_separate', 'Splitting.Panels.chart_unique', 'Splitting.Panels.fibre_congr', 'Splitting.Panels.fibre_eq', 'Splitting.Panels.fibre_factorization', 'Splitting.Panels.fibre_intersect', 'Splitting.Panels.fibre_refl', 'Splitting.Panels.fibre_symm', 'Splitting.Panels.fibre_trans', 'Splitting.Panels.glue_panels', 'Splitting.Panels.large_fibre', 'Splitting.Panels.laws_on_charts', 'Splitting.Panels.panel_iff_rules', 'Splitting.Panels.panel_row_valid', 'Splitting.Panels.panel_rules', 'Splitting.Panels.restrict_panel', 'Splitting.Panels.rule_act', 'Splitting.Panels.rule_fibre', 'Splitting.Panels.rule_transfer', 'Splitting.Panels.rules_subpanel', 'Splitting.Panels.rules_suffice', 'Splitting.Panels.rules_swap', 'Splitting.Panels.send_to_fibre', 'Splitting.Panels.separate_subpanel', 'Splitting.Panels.split_panels', 'Splitting.Plain', 'Splitting.PlainEq', 'Splitting.Respects', 'Splitting.Run', 'Splitting.SameIn', 'Splitting.Small', 'Splitting.Span', 'Splitting.Stable', 'Splitting.Tells', 'Splitting.Term', 'Splitting.ThreeSides', 'Splitting.Tie', 'Splitting.TwoAnswers', 'Splitting.UnitAt', 'Splitting.act', 'Splitting.act_mark', 'Splitting.act_neutral', 'Splitting.act_reverse', 'Splitting.acted_mirror', 'Splitting.add_a', 'Splitting.add_b', 'Splitting.agreement', 'Splitting.alignment', 'Splitting.allPrefixes', 'Splitting.all_prefixes_iff', 'Splitting.append_form', 'Splitting.at_next', 'Splitting.bare', 'Splitting.bilinear', 'Splitting.blank', 'Splitting.blind_iff', 'Splitting.blind_readers', 'Splitting.bounded_code', 'Splitting.build_mark', 'Splitting.cancel', 'Splitting.cancel_down', 'Splitting.cancel_up', 'Splitting.candidates', 'Splitting.cc', 'Splitting.ceiling', 'Splitting.change_code', 'Splitting.change_data', 'Splitting.chart', 'Splitting.chosen', 'Splitting.classify', 'Splitting.coarsest', 'Splitting.code_add', 'Splitting.code_iff', 'Splitting.coefficient_iff', 'Splitting.compare_shifts', 'Splitting.compose_add', 'Splitting.contexts_agree', 'Splitting.contexts_closed', 'Splitting.contexts_equivalence', 'Splitting.contexts_object', 'Splitting.copiesOf', 'Splitting.copies_tip', 'Splitting.cross_detector', 'Splitting.descends', 'Splitting.difference', 'Splitting.differs', 'Splitting.distinct_letters', 'Splitting.double_cancel', 'Splitting.down', 'Splitting.edge_chart', 'Splitting.empty_fails', 'Splitting.eqvTrans', 'Splitting.faithful', 'Splitting.feed', 'Splitting.feed_down', 'Splitting.feed_swap', 'Splitting.feed_up', 'Splitting.first_neutral', 'Splitting.five', 'Splitting.fixed', 'Splitting.fixed_table', 'Splitting.from_mark', 'Splitting.generated_pair', 'Splitting.good_shift', 'Splitting.grow', 'Splitting.grow_length', 'Splitting.indicator', 'Splitting.indicator_iff', 'Splitting.indicator_object', 'Splitting.indicator_on', 'Splitting.inside_anchor', 'Splitting.inside_congr', 'Splitting.inside_reverse', 'Splitting.inside_slide', 'Splitting.inside_step', 'Splitting.interchange', 'Splitting.invariant', 'Splitting.inverse_unique', 'Splitting.join_code', 'Splitting.join_data', 'Splitting.joining_runs', 'Splitting.lamp', 'Splitting.lamp_complete', 'Splitting.lamp_iff', 'Splitting.lamp_mirror', 'Splitting.lamp_object', 'Splitting.lamp_unstable', 'Splitting.law', 'Splitting.lawful', 'Splitting.length_grow', 'Splitting.like_equiv', 'Splitting.matching_candidate', 'Splitting.mirror', 'Splitting.mirror_congr', 'Splitting.mirror_run', 'Splitting.must_fix', 'Splitting.must_reverse', 'Splitting.near', 'Splitting.neighbours', 'Splitting.nest', 'Splitting.nesting', 'Splitting.nesting_action', 'Splitting.neutral', 'Splitting.no_fixed_unit', 'Splitting.no_orientation', 'Splitting.no_zero', 'Splitting.normal', 'Splitting.normal_iff', 'Splitting.normal_show', 'Splitting.observe_mark', 'Splitting.one_answer', 'Splitting.one_class', 'Splitting.one_never', 'Splitting.one_side', 'Splitting.opposite', 'Splitting.own_prefix', 'Splitting.pair_span', 'Splitting.pair_witness', 'Splitting.periodic', 'Splitting.place', 'Splitting.plug', 'Splitting.plug_eqv', 'Splitting.prefixes', 'Splitting.reachable', 'Splitting.reachable_iff', 'Splitting.readInt', 'Splitting.read_value', 'Splitting.readings', 'Splitting.reassociate', 'Splitting.record', 'Splitting.record_act', 'Splitting.record_cancel', 'Splitting.record_iff', 'Splitting.record_map', 'Splitting.record_mirror', 'Splitting.record_pair', 'Splitting.record_respects', 'Splitting.record_stable', 'Splitting.reduced_read', 'Splitting.reduces', 'Splitting.reflect_law', 'Splitting.reflected', 'Splitting.reflected_inputs', 'Splitting.reflection', 'Splitting.represent', 'Splitting.representatives', 'Splitting.reverse_twice', 'Splitting.row', 'Splitting.row_a', 'Splitting.row_b', 'Splitting.runOf', 'Splitting.same_detector', 'Splitting.same_order', 'Splitting.same_triple', 'Splitting.screen', 'Splitting.screen_exact', 'Splitting.selection', 'Splitting.settings_iff', 'Splitting.shift_a', 'Splitting.shift_b', 'Splitting.showForm', 'Splitting.shuffle', 'Splitting.slide', 'Splitting.small_records', 'Splitting.span_implies', 'Splitting.spelling', 'Splitting.stable_iff', 'Splitting.stays_prefix', 'Splitting.stitch', 'Splitting.strokes', 'Splitting.substitute_run', 'Splitting.sufficient', 'Splitting.symmetric', 'Splitting.syntax_trap', 'Splitting.test_unit', 'Splitting.tie_iff', 'Splitting.toggle', 'Splitting.toggle_object', 'Splitting.toggle_stable', 'Splitting.toggle_two', 'Splitting.traceShape', 'Splitting.trace_correct', 'Splitting.trace_show', 'Splitting.translate_action', 'Splitting.translate_law', 'Splitting.triple_settings', 'Splitting.two', 'Splitting.two_flips', 'Splitting.two_iff', 'Splitting.two_settings', 'Splitting.two_units', 'Splitting.undo_common', 'Splitting.unique_form', 'Splitting.unit_choices', 'Splitting.unital', 'Splitting.up', 'Splitting.value', 'Splitting.value_down', 'Splitting.value_read', 'Splitting.value_up', 'Splitting.weight', 'Splitting.weight_iff', 'Splitting.weight_onto'])
READER = set(['Splitting.Logic.CodeTable', 'Splitting.Logic.Digit', 'Splitting.Logic.Far', 'Splitting.Logic.GreatestProfile', 'Splitting.Logic.Labelled', 'Splitting.Logic.LargeClass', 'Splitting.Logic.LeastProfile', 'Splitting.Logic.Listed', 'Splitting.Logic.Maxima', 'Splitting.Logic.Profile', 'Splitting.Logic.ProfilesOf', 'Splitting.Logic.Questions', 'Splitting.Logic.Steady', 'Splitting.Logic.Threshold', 'Splitting.Logic.allowance', 'Splitting.Logic.allowance_price', 'Splitting.Logic.anonymous_extrema', 'Splitting.Logic.anonymous_profiles_iff', 'Splitting.Logic.answers', 'Splitting.Logic.atOne', 'Splitting.Logic.atOne_equiv', 'Splitting.Logic.atom_steady', 'Splitting.Logic.build_codes', 'Splitting.Logic.ceiling', 'Splitting.Logic.ceiling_bounds', 'Splitting.Logic.collect_roots', 'Splitting.Logic.degree_price', 'Splitting.Logic.digit_at_label', 'Splitting.Logic.digit_at_one', 'Splitting.Logic.digit_formula', 'Splitting.Logic.digit_unassigned', 'Splitting.Logic.double_misses', 'Splitting.Logic.extent', 'Splitting.Logic.far_point', 'Splitting.Logic.finite_imitation', 'Splitting.Logic.force_intersection', 'Splitting.Logic.greatest_realized', 'Splitting.Logic.inject_below', 'Splitting.Logic.least_realized', 'Splitting.Logic.list_price', 'Splitting.Logic.matrix_steady', 'Splitting.Logic.missing_both', 'Splitting.Logic.multiplications', 'Splitting.Logic.neutral_input', 'Splitting.Logic.next_separate', 'Splitting.Logic.no_finite_cover', 'Splitting.Logic.no_product_code', 'Splitting.Logic.one_dichotomy', 'Splitting.Logic.one_event', 'Splitting.Logic.one_spectrum', 'Splitting.Logic.optimal_price', 'Splitting.Logic.positiveTag', 'Splitting.Logic.price', 'Splitting.Logic.price_lower', 'Splitting.Logic.profiles_iff', 'Splitting.Logic.realize_profiles', 'Splitting.Logic.relative_price', 'Splitting.Logic.strict_classes', 'Splitting.Logic.tag_admitted', 'Splitting.Logic.tag_count', 'Splitting.Logic.tag_test', 'Splitting.Logic.threshold_extrema', 'Splitting.Logic.threshold_live', 'Splitting.Logic.threshold_upper', 'Splitting.Logic.unary', 'Splitting.Logic.unary_profiles_iff', 'Splitting.Logic.unbounded_one', 'Splitting.Logic.witness_gap', 'Splitting.Logic.wrote', 'Splitting.Logic.wrote_extent', 'Splitting.Logic.wrote_fits', 'Splitting.Logic.wrote_live'])
SIZES = {'Splitting': [25, 557, 750], 'Splitting.All': [29, 48, 72]}
PINS = {'lean-toolchain': '8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205', 'lakefile.toml': 'e110d43edb91633f6597298634a5da1ab20d0fad02f540b203416bd470feae01', 'lake-manifest.json': '30aca36d792538dc4d6d439bdd844b78306e86aa0e4248551c885ebeef55651c', 'results.csv': 'f17f3ed62cc9055ef2a352a82aad439e734e4e87faec4611bf4c8a7ea5b71631'}
TOOLS = {'Audit.lean': 'a6e014748d997af26f02928a5e475e9ab197ef2742ddd16c91ec9cef9987fdc4', 'Inspect.lean': 'e667605e83bdb5a4cb8a289de62d9b4bd34513c8224f765f36bf656245f5d16e', 'InspectReader.lean': '66ee7f3fcd3d3e6ed3feb2eff0f8ecd89f04f9a953120a0c73a552751d4dddb1', 'sources.tsv': 'e933a81419cc6d9e73e2eb324cf3605e61508b35622c5e6155c3e344999903c4', 'negative_tests.py': 'dca3886b787a02e7685e6957421e8cd22bf59f4e9080c51b67c4a4825459b199', 'check.py': '73250dd8f08368161cc776759f050830c0567f5079605e0a8793d502c2935e96', 'progress.py': '7a67867a01385c5349e7dd19d9b61cac9493398bf8792c43e391f74a3bc55016'}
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
