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
EXPECTED = set(['Splitting.AddMap', 'Splitting.Adjacent', 'Splitting.Bi', 'Splitting.Blind', 'Splitting.Eqv', 'Splitting.Form', 'Splitting.Gluing.AtHome', 'Splitting.Gluing.Built', 'Splitting.Gluing.Covers', 'Splitting.Gluing.Follows', 'Splitting.Gluing.JointMoves', 'Splitting.Gluing.Keeps', 'Splitting.Gluing.Marked', 'Splitting.Gluing.Motion', 'Splitting.Gluing.MotionFamily', 'Splitting.Gluing.Powers', 'Splitting.Gluing.RangeAnchors', 'Splitting.Gluing.Samples', 'Splitting.Gluing.Woven', 'Splitting.Gluing.across', 'Splitting.Gluing.across_keeps', 'Splitting.Gluing.across_pair', 'Splitting.Gluing.allows_anchor', 'Splitting.Gluing.any_two_rows', 'Splitting.Gluing.atMark', 'Splitting.Gluing.at_ext', 'Splitting.Gluing.at_same', 'Splitting.Gluing.bit_from_turn', 'Splitting.Gluing.bit_rebase', 'Splitting.Gluing.build_flip', 'Splitting.Gluing.build_idle', 'Splitting.Gluing.build_pair', 'Splitting.Gluing.build_replace', 'Splitting.Gluing.center_ext', 'Splitting.Gluing.complete_distinct', 'Splitting.Gluing.complete_rows', 'Splitting.Gluing.covers_across', 'Splitting.Gluing.covers_comp', 'Splitting.Gluing.covers_congr', 'Splitting.Gluing.doubles_cases', 'Splitting.Gluing.doubles_closed', 'Splitting.Gluing.external_range', 'Splitting.Gluing.generator_covers', 'Splitting.Gluing.generator_fixed', 'Splitting.Gluing.generator_square', 'Splitting.Gluing.glue_at_home', 'Splitting.Gluing.home_and_generator', 'Splitting.Gluing.home_reflection', 'Splitting.Gluing.initial_turn', 'Splitting.Gluing.insideThree', 'Splitting.Gluing.least_strokes', 'Splitting.Gluing.lift_expression', 'Splitting.Gluing.localBit', 'Splitting.Gluing.local_apply', 'Splitting.Gluing.local_congr', 'Splitting.Gluing.local_reverse', 'Splitting.Gluing.local_turn', 'Splitting.Gluing.local_valid', 'Splitting.Gluing.matched_names', 'Splitting.Gluing.motion_follows', 'Splitting.Gluing.motion_shuffle', 'Splitting.Gluing.moves_commute', 'Splitting.Gluing.no_generating_pair', 'Splitting.Gluing.odd_conjugacy', 'Splitting.Gluing.odd_destination', 'Splitting.Gluing.odd_move', 'Splitting.Gluing.odd_name', 'Splitting.Gluing.oneSwitch', 'Splitting.Gluing.one_switch_input', 'Splitting.Gluing.one_switch_valid', 'Splitting.Gluing.outside_anchor_dark', 'Splitting.Gluing.outside_anchor_fails', 'Splitting.Gluing.packets', 'Splitting.Gluing.panel_anchored', 'Splitting.Gluing.panel_of_triples', 'Splitting.Gluing.partner_keeps', 'Splitting.Gluing.powers_from_a', 'Splitting.Gluing.powers_injective', 'Splitting.Gluing.powers_restore', 'Splitting.Gluing.powers_swap', 'Splitting.Gluing.powers_undo', 'Splitting.Gluing.primitive_codes', 'Splitting.Gluing.recover_powers', 'Splitting.Gluing.reflected_input', 'Splitting.Gluing.repeat_single', 'Splitting.Gluing.repeated', 'Splitting.Gluing.repeated_powers', 'Splitting.Gluing.repeated_reverse', 'Splitting.Gluing.repeated_same', 'Splitting.Gluing.reverse_match', 'Splitting.Gluing.sample_glue', 'Splitting.Gluing.sample_initial', 'Splitting.Gluing.sample_shared', 'Splitting.Gluing.sharp_rows', 'Splitting.Gluing.slide', 'Splitting.Gluing.slide_idle', 'Splitting.Gluing.slide_join', 'Splitting.Gluing.slide_same', 'Splitting.Gluing.slide_turn', 'Splitting.Gluing.slidesBy', 'Splitting.Gluing.spacedFour', 'Splitting.Gluing.strokes', 'Splitting.Gluing.strokes_cover', 'Splitting.Gluing.strokes_join', 'Splitting.Gluing.strokes_run', 'Splitting.Gluing.turn', 'Splitting.Gluing.turn_agreement', 'Splitting.Gluing.turn_input', 'Splitting.Gluing.turn_slide', 'Splitting.Gluing.turn_start', 'Splitting.Gluing.turn_twice', 'Splitting.Gluing.turn_unique', 'Splitting.Gluing.two_triples_four', 'Splitting.Gluing.two_turns', 'Splitting.Gluing.viewBy', 'Splitting.Gluing.view_apply', 'Splitting.Gluing.view_chain', 'Splitting.Gluing.view_covers', 'Splitting.Gluing.view_idle', 'Splitting.Gluing.view_same', 'Splitting.Gluing.woven_generator', 'Splitting.Gluing.woven_lift', 'Splitting.Gluing.woven_strokes', 'Splitting.Hole', 'Splitting.Inside', 'Splitting.Like', 'Splitting.Marks', 'Splitting.Marks.Advance', 'Splitting.Marks.Aligned', 'Splitting.Marks.Allows', 'Splitting.Marks.AtLeastThree', 'Splitting.Marks.Available', 'Splitting.Marks.Distinct', 'Splitting.Marks.Edge', 'Splitting.Marks.Entry', 'Splitting.Marks.EvenTrial', 'Splitting.Marks.Formula', 'Splitting.Marks.HasUnit', 'Splitting.Marks.Incident', 'Splitting.Marks.Inputs', 'Splitting.Marks.Intact', 'Splitting.Marks.Lane', 'Splitting.Marks.LastStep', 'Splitting.Marks.Letter', 'Splitting.Marks.Mask', 'Splitting.Marks.MatchesReference', 'Splitting.Marks.Nonloops', 'Splitting.Marks.Pattern', 'Splitting.Marks.Possible', 'Splitting.Marks.Progression', 'Splitting.Marks.Protects', 'Splitting.Marks.Reader', 'Splitting.Marks.Recovers', 'Splitting.Marks.ReducedWalk', 'Splitting.Marks.Restores', 'Splitting.Marks.SameEntry', 'Splitting.Marks.SameLaws', 'Splitting.Marks.SameRecords', 'Splitting.Marks.SameTest', 'Splitting.Marks.Schedule', 'Splitting.Marks.Separate', 'Splitting.Marks.Singles', 'Splitting.Marks.Slot', 'Splitting.Marks.Step', 'Splitting.Marks.Survives', 'Splitting.Marks.Three', 'Splitting.Marks.Travel', 'Splitting.Marks.Triangle', 'Splitting.Marks.Universal', 'Splitting.Marks.Unsigned', 'Splitting.Marks.Valid', 'Splitting.Marks.ValidRow', 'Splitting.Marks.Visible', 'Splitting.Marks.Zig', 'Splitting.Marks.adjacency_constraints', 'Splitting.Marks.adjacent_reverse', 'Splitting.Marks.advance_chain', 'Splitting.Marks.advance_open', 'Splitting.Marks.advance_sign', 'Splitting.Marks.agrees_law', 'Splitting.Marks.aligned_records', 'Splitting.Marks.aligned_reverse', 'Splitting.Marks.aligned_unsigned', 'Splitting.Marks.anchored_threshold', 'Splitting.Marks.any_step', 'Splitting.Marks.basepoint', 'Splitting.Marks.bit', 'Splitting.Marks.bit_congr', 'Splitting.Marks.bit_exchange', 'Splitting.Marks.bit_same', 'Splitting.Marks.bit_trivial', 'Splitting.Marks.bright', 'Splitting.Marks.bright_valid', 'Splitting.Marks.budget_suffices', 'Splitting.Marks.changed_coefficient', 'Splitting.Marks.check_ends', 'Splitting.Marks.chosen_nonneutral', 'Splitting.Marks.clean_one', 'Splitting.Marks.clean_two', 'Splitting.Marks.common_base', 'Splitting.Marks.complete_boundary', 'Splitting.Marks.complete_criterion', 'Splitting.Marks.component', 'Splitting.Marks.corner', 'Splitting.Marks.corner_bit', 'Splitting.Marks.cost', 'Splitting.Marks.cross_eq', 'Splitting.Marks.cyclic_xor', 'Splitting.Marks.decide_token', 'Splitting.Marks.delta', 'Splitting.Marks.delta_respects', 'Splitting.Marks.deviceBit', 'Splitting.Marks.device_bit', 'Splitting.Marks.device_iff', 'Splitting.Marks.device_input', 'Splitting.Marks.device_mirror', 'Splitting.Marks.device_neutral', 'Splitting.Marks.directed_anchor', 'Splitting.Marks.distantB', 'Splitting.Marks.distinct_visits', 'Splitting.Marks.distinguish_at', 'Splitting.Marks.double_not_letter', 'Splitting.Marks.edge_first', 'Splitting.Marks.edge_mid', 'Splitting.Marks.edge_ne', 'Splitting.Marks.edge_second', 'Splitting.Marks.embedAt', 'Splitting.Marks.embed_faithful', 'Splitting.Marks.embed_ok', 'Splitting.Marks.endpoint', 'Splitting.Marks.ends', 'Splitting.Marks.entry_iff', 'Splitting.Marks.equal_bit', 'Splitting.Marks.escape', 'Splitting.Marks.evaluate', 'Splitting.Marks.everywhere_iff', 'Splitting.Marks.extend', 'Splitting.Marks.finish_triangle', 'Splitting.Marks.flipForm', 'Splitting.Marks.flip_normal', 'Splitting.Marks.formula_congr', 'Splitting.Marks.formula_edge', 'Splitting.Marks.formula_iff', 'Splitting.Marks.formula_required', 'Splitting.Marks.formula_self', 'Splitting.Marks.full_needed', 'Splitting.Marks.gap', 'Splitting.Marks.gap_chain', 'Splitting.Marks.gap_nonloops', 'Splitting.Marks.gap_reverse', 'Splitting.Marks.gap_test', 'Splitting.Marks.hidden_unit', 'Splitting.Marks.image_input', 'Splitting.Marks.indispensable', 'Splitting.Marks.input_bit', 'Splitting.Marks.inputs_iff', 'Splitting.Marks.inputs_universal', 'Splitting.Marks.intact_iff', 'Splitting.Marks.jump', 'Splitting.Marks.jump_nontrivial', 'Splitting.Marks.jump_period', 'Splitting.Marks.label_from', 'Splitting.Marks.laws_complete', 'Splitting.Marks.laws_iff_aligned', 'Splitting.Marks.laws_unsigned', 'Splitting.Marks.layout', 'Splitting.Marks.layout_image', 'Splitting.Marks.letter_chosen', 'Splitting.Marks.letter_equiv', 'Splitting.Marks.letter_mirror', 'Splitting.Marks.level', 'Splitting.Marks.liftReader', 'Splitting.Marks.lift_embedded', 'Splitting.Marks.lift_lit', 'Splitting.Marks.lift_ok', 'Splitting.Marks.moved', 'Splitting.Marks.necessary_trial', 'Splitting.Marks.neighbouring_step', 'Splitting.Marks.neighbouring_units', 'Splitting.Marks.neighboursA', 'Splitting.Marks.no_loss_necessary', 'Splitting.Marks.no_neutral_step', 'Splitting.Marks.no_small_triple', 'Splitting.Marks.offset_zero', 'Splitting.Marks.omit_trivial', 'Splitting.Marks.one_other', 'Splitting.Marks.outside_dark', 'Splitting.Marks.paint', 'Splitting.Marks.paint_difference', 'Splitting.Marks.paint_path', 'Splitting.Marks.paint_respects', 'Splitting.Marks.pair_mask', 'Splitting.Marks.pair_threshold', 'Splitting.Marks.parity', 'Splitting.Marks.point', 'Splitting.Marks.point_at', 'Splitting.Marks.point_exact', 'Splitting.Marks.point_failure', 'Splitting.Marks.point_input', 'Splitting.Marks.point_intact', 'Splitting.Marks.point_missing', 'Splitting.Marks.point_ok', 'Splitting.Marks.point_survives', 'Splitting.Marks.prepend_last', 'Splitting.Marks.prepend_walk', 'Splitting.Marks.probe', 'Splitting.Marks.probe_exact', 'Splitting.Marks.probe_intact', 'Splitting.Marks.probe_ok', 'Splitting.Marks.product_bit', 'Splitting.Marks.progression_suffices', 'Splitting.Marks.pullReader', 'Splitting.Marks.pull_ok', 'Splitting.Marks.pulse', 'Splitting.Marks.pulse_down', 'Splitting.Marks.pulse_up', 'Splitting.Marks.reaches_base', 'Splitting.Marks.realize_lanes', 'Splitting.Marks.reconstruct', 'Splitting.Marks.recorded', 'Splitting.Marks.records_iff_aligned', 'Splitting.Marks.records_laws', 'Splitting.Marks.recover_reader', 'Splitting.Marks.recovers_iff', 'Splitting.Marks.reduce_travel', 'Splitting.Marks.reference_allows', 'Splitting.Marks.reference_identity', 'Splitting.Marks.repair', 'Splitting.Marks.repair_all', 'Splitting.Marks.repair_reflections', 'Splitting.Marks.reverse_lanes', 'Splitting.Marks.reverse_step', 'Splitting.Marks.shade', 'Splitting.Marks.sharp_pair', 'Splitting.Marks.shifted', 'Splitting.Marks.shifted_injective', 'Splitting.Marks.shifted_record', 'Splitting.Marks.single_hit', 'Splitting.Marks.single_pulse', 'Splitting.Marks.singles_triangle', 'Splitting.Marks.singleton_iff', 'Splitting.Marks.small_assignment_records', 'Splitting.Marks.small_patterns', 'Splitting.Marks.spikes', 'Splitting.Marks.spikes_cost', 'Splitting.Marks.spikes_fail', 'Splitting.Marks.spikes_valid', 'Splitting.Marks.step_end', 'Splitting.Marks.step_input', 'Splitting.Marks.step_loop', 'Splitting.Marks.step_start', 'Splitting.Marks.step_unique', 'Splitting.Marks.substituted_trial', 'Splitting.Marks.take_hit', 'Splitting.Marks.tally', 'Splitting.Marks.third_slot', 'Splitting.Marks.three_slots', 'Splitting.Marks.threshold', 'Splitting.Marks.transferred_bit', 'Splitting.Marks.translate_from', 'Splitting.Marks.translated_gap', 'Splitting.Marks.transport_record', 'Splitting.Marks.travel_closed', 'Splitting.Marks.travel_join', 'Splitting.Marks.travel_one', 'Splitting.Marks.travel_reverse', 'Splitting.Marks.travel_start', 'Splitting.Marks.travel_unique', 'Splitting.Marks.trial_iff', 'Splitting.Marks.trial_progression', 'Splitting.Marks.trials', 'Splitting.Marks.trials_spec', 'Splitting.Marks.triangle_iff', 'Splitting.Marks.triangle_inputs', 'Splitting.Marks.two_hits', 'Splitting.Marks.two_moves', 'Splitting.Marks.two_realize', 'Splitting.Marks.unit_letter', 'Splitting.Marks.unsigned_aligned', 'Splitting.Marks.valid_of_allows', 'Splitting.Marks.visit', 'Splitting.Marks.visit_injective', 'Splitting.Marks.xor_step', 'Splitting.Marks.zig_closed', 'Splitting.Marks.zig_closed_bound', 'Splitting.Marks.zig_shape', 'Splitting.Marks.zig_start', 'Splitting.PairOf', 'Splitting.Panels.ArithmeticIso', 'Splitting.Panels.CarriesProduct', 'Splitting.Panels.Cell', 'Splitting.Panels.Chart', 'Splitting.Panels.FitsCell', 'Splitting.Panels.InFibre', 'Splitting.Panels.JoinBijection', 'Splitting.Panels.Joint', 'Splitting.Panels.Local', 'Splitting.Panels.Panel', 'Splitting.Panels.PanelEq', 'Splitting.Panels.Region', 'Splitting.Panels.Restricted', 'Splitting.Panels.Rule', 'Splitting.Panels.SameRules', 'Splitting.Panels.Squares', 'Splitting.Panels.SufficientSize', 'Splitting.Panels.WellFormed', 'Splitting.Panels.act_nonzero', 'Splitting.Panels.aligned_on_charts', 'Splitting.Panels.arithmetic_iso_iff', 'Splitting.Panels.blank_valid', 'Splitting.Panels.cancel_square', 'Splitting.Panels.chart_exists', 'Splitting.Panels.chart_panel', 'Splitting.Panels.chart_rule', 'Splitting.Panels.chart_separate', 'Splitting.Panels.chart_unique', 'Splitting.Panels.complete_squares', 'Splitting.Panels.concrete_return', 'Splitting.Panels.exact_width', 'Splitting.Panels.fibre_congr', 'Splitting.Panels.fibre_eq', 'Splitting.Panels.fibre_factorization', 'Splitting.Panels.fibre_intersect', 'Splitting.Panels.fibre_refl', 'Splitting.Panels.fibre_symm', 'Splitting.Panels.fibre_trans', 'Splitting.Panels.fourA', 'Splitting.Panels.four_fail', 'Splitting.Panels.four_local', 'Splitting.Panels.fromReader', 'Splitting.Panels.gate', 'Splitting.Panels.gate_ok', 'Splitting.Panels.gated_bit', 'Splitting.Panels.glue_panels', 'Splitting.Panels.identity_bijection', 'Splitting.Panels.iso_necessary', 'Splitting.Panels.isolated', 'Splitting.Panels.isolated_impossible', 'Splitting.Panels.isolated_on', 'Splitting.Panels.isolated_pair', 'Splitting.Panels.isolated_sorted', 'Splitting.Panels.isolated_three', 'Splitting.Panels.isolated_three_cells', 'Splitting.Panels.isolated_valid', 'Splitting.Panels.join_directions', 'Splitting.Panels.joint_square', 'Splitting.Panels.large_fibre', 'Splitting.Panels.laws_on_charts', 'Splitting.Panels.mirror_bijection', 'Splitting.Panels.mirror_carries', 'Splitting.Panels.missing_pattern', 'Splitting.Panels.pair_realization', 'Splitting.Panels.panel', 'Splitting.Panels.panel_iff_rules', 'Splitting.Panels.panel_row_valid', 'Splitting.Panels.panel_rules', 'Splitting.Panels.partner', 'Splitting.Panels.partner_bit', 'Splitting.Panels.partner_input', 'Splitting.Panels.partner_involution', 'Splitting.Panels.product_congr', 'Splitting.Panels.reader_squares', 'Splitting.Panels.recover_third', 'Splitting.Panels.reference_squares', 'Splitting.Panels.restrict_panel', 'Splitting.Panels.rule_act', 'Splitting.Panels.rule_fibre', 'Splitting.Panels.rule_transfer', 'Splitting.Panels.rules_subpanel', 'Splitting.Panels.rules_suffice', 'Splitting.Panels.rules_swap', 'Splitting.Panels.same_remaining', 'Splitting.Panels.send_to_fibre', 'Splitting.Panels.separate_subpanel', 'Splitting.Panels.sixA', 'Splitting.Panels.split_panels', 'Splitting.Panels.square', 'Splitting.Panels.squareCells', 'Splitting.Panels.square_returns', 'Splitting.Panels.three_turns', 'Splitting.Panels.two_bits', 'Splitting.Panels.violated_square', 'Splitting.Panels.xor_reader', 'Splitting.Plain', 'Splitting.PlainEq', 'Splitting.Respects', 'Splitting.Run', 'Splitting.SameIn', 'Splitting.Small', 'Splitting.Span', 'Splitting.Stable', 'Splitting.Tells', 'Splitting.Term', 'Splitting.ThreeSides', 'Splitting.TwoAnswers', 'Splitting.UnitAt', 'Splitting.act', 'Splitting.act_mark', 'Splitting.act_neutral', 'Splitting.act_reverse', 'Splitting.acted_mirror', 'Splitting.add_a', 'Splitting.add_b', 'Splitting.allPrefixes', 'Splitting.all_prefixes_iff', 'Splitting.append_form', 'Splitting.at_next', 'Splitting.bare', 'Splitting.bilinear', 'Splitting.blank', 'Splitting.blind_iff', 'Splitting.blind_readers', 'Splitting.bounded_code', 'Splitting.build_mark', 'Splitting.cancel', 'Splitting.cancel_down', 'Splitting.cancel_up', 'Splitting.candidates', 'Splitting.cc', 'Splitting.ceiling', 'Splitting.change_code', 'Splitting.change_data', 'Splitting.chosen', 'Splitting.classify', 'Splitting.coarsest', 'Splitting.code_add', 'Splitting.code_iff', 'Splitting.coefficient_iff', 'Splitting.compose_add', 'Splitting.contexts_agree', 'Splitting.contexts_closed', 'Splitting.contexts_equivalence', 'Splitting.contexts_object', 'Splitting.copiesOf', 'Splitting.copies_tip', 'Splitting.descends', 'Splitting.difference', 'Splitting.differs', 'Splitting.distinct_letters', 'Splitting.double_cancel', 'Splitting.down', 'Splitting.empty_fails', 'Splitting.eqvTrans', 'Splitting.faithful', 'Splitting.feed', 'Splitting.feed_down', 'Splitting.feed_swap', 'Splitting.feed_up', 'Splitting.first_neutral', 'Splitting.five', 'Splitting.fixed', 'Splitting.fixed_table', 'Splitting.from_mark', 'Splitting.generated_pair', 'Splitting.good_shift', 'Splitting.indicator', 'Splitting.indicator_iff', 'Splitting.indicator_object', 'Splitting.indicator_on', 'Splitting.inside_anchor', 'Splitting.inside_congr', 'Splitting.inside_reverse', 'Splitting.inside_slide', 'Splitting.inside_step', 'Splitting.interchange', 'Splitting.invariant', 'Splitting.inverse_unique', 'Splitting.join_code', 'Splitting.join_data', 'Splitting.joining_runs', 'Splitting.lamp', 'Splitting.lamp_complete', 'Splitting.lamp_iff', 'Splitting.lamp_mirror', 'Splitting.lamp_object', 'Splitting.lamp_unstable', 'Splitting.law', 'Splitting.lawful', 'Splitting.like_equiv', 'Splitting.matching_candidate', 'Splitting.mirror', 'Splitting.mirror_congr', 'Splitting.mirror_run', 'Splitting.must_fix', 'Splitting.must_reverse', 'Splitting.near', 'Splitting.neighbours', 'Splitting.nest', 'Splitting.nesting', 'Splitting.nesting_action', 'Splitting.neutral', 'Splitting.no_fixed_unit', 'Splitting.no_zero', 'Splitting.normal', 'Splitting.normal_iff', 'Splitting.normal_show', 'Splitting.observe_mark', 'Splitting.one_answer', 'Splitting.one_class', 'Splitting.one_never', 'Splitting.one_side', 'Splitting.opposite', 'Splitting.own_prefix', 'Splitting.pair_span', 'Splitting.pair_witness', 'Splitting.periodic', 'Splitting.place', 'Splitting.plug', 'Splitting.plug_eqv', 'Splitting.prefixes', 'Splitting.reachable', 'Splitting.reachable_iff', 'Splitting.readings', 'Splitting.reassociate', 'Splitting.record', 'Splitting.record_act', 'Splitting.record_cancel', 'Splitting.record_iff', 'Splitting.record_map', 'Splitting.record_mirror', 'Splitting.record_pair', 'Splitting.record_respects', 'Splitting.record_stable', 'Splitting.reduced_read', 'Splitting.reduces', 'Splitting.reflect_law', 'Splitting.reflected_inputs', 'Splitting.reflection', 'Splitting.represent', 'Splitting.reverse_twice', 'Splitting.runOf', 'Splitting.same_order', 'Splitting.same_triple', 'Splitting.screen', 'Splitting.screen_exact', 'Splitting.selection', 'Splitting.settings_iff', 'Splitting.showForm', 'Splitting.shuffle', 'Splitting.small_records', 'Splitting.span_implies', 'Splitting.spelling', 'Splitting.stable_iff', 'Splitting.stays_prefix', 'Splitting.stitch', 'Splitting.substitute_run', 'Splitting.sufficient', 'Splitting.symmetric', 'Splitting.syntax_trap', 'Splitting.test_unit', 'Splitting.toggle', 'Splitting.toggle_object', 'Splitting.toggle_stable', 'Splitting.toggle_two', 'Splitting.traceShape', 'Splitting.trace_correct', 'Splitting.trace_show', 'Splitting.triple_settings', 'Splitting.two', 'Splitting.two_flips', 'Splitting.two_iff', 'Splitting.two_settings', 'Splitting.two_units', 'Splitting.undo_common', 'Splitting.unique_form', 'Splitting.unit_choices', 'Splitting.unital', 'Splitting.up'])
READER = set(['Splitting.Marks.Answers', 'Splitting.Marks.ClosedDark', 'Splitting.Marks.Fits', 'Splitting.Marks.Forced', 'Splitting.Marks.GlobalRecovery', 'Splitting.Marks.Kept', 'Splitting.Marks.Linked', 'Splitting.Marks.Mark3', 'Splitting.Marks.Realized', 'Splitting.Marks.Walk', 'Splitting.Marks.contrast', 'Splitting.Marks.contrast_reverse', 'Splitting.Marks.contrast_same', 'Splitting.Marks.firstEnd', 'Splitting.Marks.flip_changes', 'Splitting.Marks.flip_preserves', 'Splitting.Marks.forced_iff', 'Splitting.Marks.global_iff_walk', 'Splitting.Marks.incident_contrast', 'Splitting.Marks.lastEnd', 'Splitting.Marks.linked_along', 'Splitting.Marks.linked_forces', 'Splitting.Marks.linked_join', 'Splitting.Marks.linked_reverse', 'Splitting.Marks.linked_self', 'Splitting.Marks.origin', 'Splitting.Marks.origin_same', 'Splitting.Marks.other_world', 'Splitting.Marks.propagated', 'Splitting.Marks.propagated_fits', 'Splitting.Marks.propagated_walk', 'Splitting.Marks.reaches_origin', 'Splitting.Marks.read_walk', 'Splitting.Marks.realization_iff', 'Splitting.Marks.realized_closed', 'Splitting.Marks.route', 'Splitting.Marks.route_walk', 'Splitting.Marks.same_switches', 'Splitting.Marks.schedule_walk', 'Splitting.Marks.side', 'Splitting.Marks.side_along', 'Splitting.Marks.side_at', 'Splitting.Marks.side_invariant', 'Splitting.Marks.switches', 'Splitting.Marks.switches_back', 'Splitting.Marks.switches_join', 'Splitting.Marks.target_walk', 'Splitting.Marks.three_mark_walk', 'Splitting.Marks.three_marks', 'Splitting.Marks.tint', 'Splitting.Marks.tint_BB', 'Splitting.Marks.tint_changes_only', 'Splitting.Marks.tint_partner', 'Splitting.Marks.tint_respects', 'Splitting.Panels.Balanced', 'Splitting.Panels.CopiesOfEntries', 'Splitting.Panels.Crossing', 'Splitting.Panels.Journey', 'Splitting.Panels.ThreeRows', 'Splitting.Panels.all_short_fit', 'Splitting.Panels.alternating_balance', 'Splitting.Panels.alternating_counts', 'Splitting.Panels.arrive', 'Splitting.Panels.blink', 'Splitting.Panels.block_add', 'Splitting.Panels.block_injective', 'Splitting.Panels.closed_nodup', 'Splitting.Panels.closing_leg', 'Splitting.Panels.complete_dark', 'Splitting.Panels.complete_failure', 'Splitting.Panels.copies_iff', 'Splitting.Panels.count_step', 'Splitting.Panels.crossing_first', 'Splitting.Panels.crossing_mark', 'Splitting.Panels.crossing_strip', 'Splitting.Panels.crossing_sum', 'Splitting.Panels.crossing_symm', 'Splitting.Panels.doubledStrip', 'Splitting.Panels.end_sum', 'Splitting.Panels.even_run', 'Splitting.Panels.exact_failure', 'Splitting.Panels.exact_return', 'Splitting.Panels.finalCorner', 'Splitting.Panels.journey_back', 'Splitting.Panels.journey_end', 'Splitting.Panels.journey_enlarge', 'Splitting.Panels.journey_join', 'Splitting.Panels.journey_of_walk', 'Splitting.Panels.journey_split', 'Splitting.Panels.journey_start', 'Splitting.Panels.journey_subset', 'Splitting.Panels.landing', 'Splitting.Panels.landing_next', 'Splitting.Panels.landing_on', 'Splitting.Panels.launch', 'Splitting.Panels.longOnly', 'Splitting.Panels.longOnly_same', 'Splitting.Panels.longOnly_spec', 'Splitting.Panels.long_leg', 'Splitting.Panels.match_crossings', 'Splitting.Panels.odd_return_off', 'Splitting.Panels.outward', 'Splitting.Panels.repeated_entry', 'Splitting.Panels.restrict_walk', 'Splitting.Panels.row_step', 'Splitting.Panels.settings_distinct', 'Splitting.Panels.short_return', 'Splitting.Panels.split_run', 'Splitting.Panels.strip', 'Splitting.Panels.strip_add', 'Splitting.Panels.strip_injective', 'Splitting.Panels.strip_off', 'Splitting.Panels.strip_one', 'Splitting.Panels.strip_pos', 'Splitting.Panels.strip_run', 'Splitting.Panels.subrecord_threshold', 'Splitting.Panels.toggle_double', 'Splitting.Panels.toggle_off_iff', 'Splitting.Panels.toggle_pair', 'Splitting.Panels.unbounded_obstruction', 'Splitting.Panels.unordered_threshold'])
SIZES = {'Splitting': [22, 487, 668], 'Splitting.All': [25, 91, 121]}
PINS = {'lean-toolchain': '8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205', 'lakefile.toml': 'e110d43edb91633f6597298634a5da1ab20d0fad02f540b203416bd470feae01', 'lake-manifest.json': '30aca36d792538dc4d6d439bdd844b78306e86aa0e4248551c885ebeef55651c', 'results.csv': 'dd6e84b75d5f305ff44cbc85dafaf05b073a3c7102aaa0024f8863203fbfc646'}
TOOLS = {'Audit.lean': 'a6e014748d997af26f02928a5e475e9ab197ef2742ddd16c91ec9cef9987fdc4', 'Inspect.lean': '8e810926cebebe125c90da8a1517b2dd3d7d23a12486be2188a91f306d55b98f', 'InspectReader.lean': '16b7f8b0da27ffe0d2611cc3986188f3ea931f15dffb3bf878e26c9b4cca69d3', 'sources.tsv': '73004945cf017c1828d692cc762b30e16232bde7d3b33d3f6070886036a947c8', 'negative_tests.py': '23facc14f9ca05d939726afc863e64a78e29d8b1a6e76ff342b094227e155ce7', 'check.py': '73250dd8f08368161cc776759f050830c0567f5079605e0a8793d502c2935e96', 'progress.py': '7a67867a01385c5349e7dd19d9b61cac9493398bf8792c43e391f74a3bc55016'}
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
