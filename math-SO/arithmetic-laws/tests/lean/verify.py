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
CORE = "SplitArithmetic"
FULL = CORE + ".All"
EXPECTED = set(['SplitArithmetic.ArrayZ', 'SplitArithmetic.Ask', 'SplitArithmetic.Bag', 'SplitArithmetic.Binary', 'SplitArithmetic.Build.Arity', 'SplitArithmetic.Build.Distinct', 'SplitArithmetic.Build.Generates', 'SplitArithmetic.Build.Length', 'SplitArithmetic.Build.OnPiles', 'SplitArithmetic.Build.OneClass', 'SplitArithmetic.Build.Performed', 'SplitArithmetic.Build.Presents', 'SplitArithmetic.Build.Preserves', 'SplitArithmetic.Build.RankSlots', 'SplitArithmetic.Build.Realizes', 'SplitArithmetic.Build.additive_on_classes', 'SplitArithmetic.Build.all_bags', 'SplitArithmetic.Build.basis_budget', 'SplitArithmetic.Build.cyclic_functions', 'SplitArithmetic.Build.cyclic_image', 'SplitArithmetic.Build.descend', 'SplitArithmetic.Build.exact_columns', 'SplitArithmetic.Build.forced', 'SplitArithmetic.Build.lengthMap', 'SplitArithmetic.Build.length_at', 'SplitArithmetic.Build.length_change', 'SplitArithmetic.Build.rank_balance', 'SplitArithmetic.Build.rank_count', 'SplitArithmetic.Build.required', 'SplitArithmetic.Build.respects_split', 'SplitArithmetic.Build.reversible', 'SplitArithmetic.Build.stationary_bags', 'SplitArithmetic.Build.stationary_lift', 'SplitArithmetic.Build.take_scalar', 'SplitArithmetic.Build.two_spares', 'SplitArithmetic.Change', 'SplitArithmetic.Change.reverse', 'SplitArithmetic.Change.unimodular', 'SplitArithmetic.Chart', 'SplitArithmetic.Chart.represent', 'SplitArithmetic.Chart.respects', 'SplitArithmetic.Chart.trades', 'SplitArithmetic.ClosedUnder', 'SplitArithmetic.Col', 'SplitArithmetic.Cost.Correct', 'SplitArithmetic.Cost.Data', 'SplitArithmetic.Cost.Index', 'SplitArithmetic.Cost.Key', 'SplitArithmetic.Cost.Run', 'SplitArithmetic.Cost.active', 'SplitArithmetic.Cost.admits', 'SplitArithmetic.Cost.alternative', 'SplitArithmetic.Cost.ask_own', 'SplitArithmetic.Cost.atRoot', 'SplitArithmetic.Cost.at_d', 'SplitArithmetic.Cost.avoid', 'SplitArithmetic.Cost.base', 'SplitArithmetic.Cost.belongs', 'SplitArithmetic.Cost.both_miss', 'SplitArithmetic.Cost.broad', 'SplitArithmetic.Cost.budget', 'SplitArithmetic.Cost.candidate', 'SplitArithmetic.Cost.candidate_valid', 'SplitArithmetic.Cost.charge', 'SplitArithmetic.Cost.charged', 'SplitArithmetic.Cost.color', 'SplitArithmetic.Cost.common', 'SplitArithmetic.Cost.common_multiple', 'SplitArithmetic.Cost.cost_lower', 'SplitArithmetic.Cost.cost_upper', 'SplitArithmetic.Cost.covers', 'SplitArithmetic.Cost.decides', 'SplitArithmetic.Cost.declines', 'SplitArithmetic.Cost.distant', 'SplitArithmetic.Cost.early_payment', 'SplitArithmetic.Cost.enough', 'SplitArithmetic.Cost.example_four', 'SplitArithmetic.Cost.example_three', 'SplitArithmetic.Cost.far', 'SplitArithmetic.Cost.find_prime', 'SplitArithmetic.Cost.first_tests', 'SplitArithmetic.Cost.fixed', 'SplitArithmetic.Cost.fixed_run', 'SplitArithmetic.Cost.for_all', 'SplitArithmetic.Cost.fork', 'SplitArithmetic.Cost.fork_eq', 'SplitArithmetic.Cost.four_questions', 'SplitArithmetic.Cost.heavy', 'SplitArithmetic.Cost.hidden_lower', 'SplitArithmetic.Cost.hidden_optimum', 'SplitArithmetic.Cost.hit', 'SplitArithmetic.Cost.hit_key', 'SplitArithmetic.Cost.hue', 'SplitArithmetic.Cost.imitate', 'SplitArithmetic.Cost.inactive', 'SplitArithmetic.Cost.inside', 'SplitArithmetic.Cost.is_root', 'SplitArithmetic.Cost.key', 'SplitArithmetic.Cost.list_decides', 'SplitArithmetic.Cost.listed', 'SplitArithmetic.Cost.missed', 'SplitArithmetic.Cost.more', 'SplitArithmetic.Cost.must_test', 'SplitArithmetic.Cost.nested', 'SplitArithmetic.Cost.next_bound', 'SplitArithmetic.Cost.no_cap', 'SplitArithmetic.Cost.no_success', 'SplitArithmetic.Cost.nodiv', 'SplitArithmetic.Cost.normalized', 'SplitArithmetic.Cost.one', 'SplitArithmetic.Cost.optimum', 'SplitArithmetic.Cost.other_test', 'SplitArithmetic.Cost.outside', 'SplitArithmetic.Cost.paid', 'SplitArithmetic.Cost.plan', 'SplitArithmetic.Cost.pool', 'SplitArithmetic.Cost.price', 'SplitArithmetic.Cost.price_questions', 'SplitArithmetic.Cost.prime_decision', 'SplitArithmetic.Cost.principal', 'SplitArithmetic.Cost.prior', 'SplitArithmetic.Cost.promise', 'SplitArithmetic.Cost.public_root', 'SplitArithmetic.Cost.question', 'SplitArithmetic.Cost.questions', 'SplitArithmetic.Cost.read_keys', 'SplitArithmetic.Cost.read_pair', 'SplitArithmetic.Cost.recovers', 'SplitArithmetic.Cost.recovery_lower', 'SplitArithmetic.Cost.residual', 'SplitArithmetic.Cost.root_answer', 'SplitArithmetic.Cost.roots', 'SplitArithmetic.Cost.same_pair', 'SplitArithmetic.Cost.short_classification', 'SplitArithmetic.Cost.short_price', 'SplitArithmetic.Cost.short_upper', 'SplitArithmetic.Cost.silent', 'SplitArithmetic.Cost.skip', 'SplitArithmetic.Cost.solves', 'SplitArithmetic.Cost.starting', 'SplitArithmetic.Cost.tag', 'SplitArithmetic.Cost.test_cost', 'SplitArithmetic.Cost.tested', 'SplitArithmetic.Cost.then_solve', 'SplitArithmetic.Cost.toll', 'SplitArithmetic.Cost.transcript', 'SplitArithmetic.Cost.union_promise', 'SplitArithmetic.Cost.unique', 'SplitArithmetic.Cost.unique_reply', 'SplitArithmetic.Cost.unit_pair', 'SplitArithmetic.Cost.yes_pair', 'SplitArithmetic.Decides', 'SplitArithmetic.Distributes', 'SplitArithmetic.Five.all_strict', 'SplitArithmetic.Five.area_third', 'SplitArithmetic.Five.blue', 'SplitArithmetic.Five.blue_min', 'SplitArithmetic.Five.checked_move', 'SplitArithmetic.Five.child', 'SplitArithmetic.Five.coordinates', 'SplitArithmetic.Five.copies_five', 'SplitArithmetic.Five.cornerBag', 'SplitArithmetic.Five.doublePile', 'SplitArithmetic.Five.double_move', 'SplitArithmetic.Five.five_laws', 'SplitArithmetic.Five.frame', 'SplitArithmetic.Five.incompatible', 'SplitArithmetic.Five.joint_reading', 'SplitArithmetic.Five.labels', 'SplitArithmetic.Five.mark_tie', 'SplitArithmetic.Five.marked_class', 'SplitArithmetic.Five.move', 'SplitArithmetic.Five.output_tie', 'SplitArithmetic.Five.plum', 'SplitArithmetic.Five.price', 'SplitArithmetic.Five.q', 'SplitArithmetic.Five.reach', 'SplitArithmetic.Five.rules', 'SplitArithmetic.Five.shift', 'SplitArithmetic.Five.signed', 'SplitArithmetic.Five.table', 'SplitArithmetic.Five.third', 'SplitArithmetic.Five.third_min', 'SplitArithmetic.Five.three_readings', 'SplitArithmetic.Five.triple', 'SplitArithmetic.Five.two_grids', 'SplitArithmetic.Five.undo', 'SplitArithmetic.Frame', 'SplitArithmetic.Generated', 'SplitArithmetic.Growing', 'SplitArithmetic.Joined', 'SplitArithmetic.Label', 'SplitArithmetic.Ladder.Name', 'SplitArithmetic.Ladder.base', 'SplitArithmetic.Ladder.beam', 'SplitArithmetic.Ladder.beam_value', 'SplitArithmetic.Ladder.chart', 'SplitArithmetic.Ladder.child', 'SplitArithmetic.Ladder.delay', 'SplitArithmetic.Ladder.down', 'SplitArithmetic.Ladder.first', 'SplitArithmetic.Ladder.frame', 'SplitArithmetic.Ladder.price', 'SplitArithmetic.Ladder.q', 'SplitArithmetic.Ladder.readName', 'SplitArithmetic.Ladder.realize', 'SplitArithmetic.Ladder.row_test', 'SplitArithmetic.Ladder.rule', 'SplitArithmetic.Ladder.rules_hold', 'SplitArithmetic.Ladder.sheet', 'SplitArithmetic.Ladder.tip', 'SplitArithmetic.Ladder.value', 'SplitArithmetic.Law', 'SplitArithmetic.Legal', 'SplitArithmetic.Op', 'SplitArithmetic.Plane', 'SplitArithmetic.ProductLaw', 'SplitArithmetic.Program', 'SplitArithmetic.Reduction.Triple', 'SplitArithmetic.Reduction.as_area', 'SplitArithmetic.Reduction.both_signs', 'SplitArithmetic.Reduction.center', 'SplitArithmetic.Reduction.dataOf', 'SplitArithmetic.Reduction.descend', 'SplitArithmetic.Reduction.exchange', 'SplitArithmetic.Reduction.leading', 'SplitArithmetic.Reduction.least', 'SplitArithmetic.Reduction.minimum', 'SplitArithmetic.Reduction.move', 'SplitArithmetic.Reduction.orient', 'SplitArithmetic.Reduction.pos_area', 'SplitArithmetic.Reduction.positive', 'SplitArithmetic.Reduction.reduction_minimum', 'SplitArithmetic.Reduction.same_delta', 'SplitArithmetic.Reduction.same_fee', 'SplitArithmetic.Reduction.shear', 'SplitArithmetic.Reduction.shift', 'SplitArithmetic.Reduction.short', 'SplitArithmetic.Reduction.small', 'SplitArithmetic.Reduction.swap', 'SplitArithmetic.Reduction.uncenter', 'SplitArithmetic.Reduction.unswap', 'SplitArithmetic.Reduction.val', 'SplitArithmetic.Seven.P', 'SplitArithmetic.Seven.Q', 'SplitArithmetic.Seven.a', 'SplitArithmetic.Seven.b', 'SplitArithmetic.Seven.d', 'SplitArithmetic.Seven.dual_nil', 'SplitArithmetic.Seven.gaussian_domain', 'SplitArithmetic.Seven.gaussian_product', 'SplitArithmetic.Seven.inverse_test', 'SplitArithmetic.Seven.multipliers', 'SplitArithmetic.Seven.names', 'SplitArithmetic.Seven.need_two', 'SplitArithmetic.Seven.neutral', 'SplitArithmetic.Seven.outcomes', 'SplitArithmetic.Seven.pair', 'SplitArithmetic.Seven.pair_faithful', 'SplitArithmetic.Seven.parity_image', 'SplitArithmetic.Seven.plus_readings', 'SplitArithmetic.Seven.split_compare', 'SplitArithmetic.Seven.split_factors', 'SplitArithmetic.Seven.split_reduced', 'SplitArithmetic.Seven.sum_zero', 'SplitArithmetic.Seven.three_laws', 'SplitArithmetic.Seven.two_questions', 'SplitArithmetic.Sheet', 'SplitArithmetic.Sheet.grows', 'SplitArithmetic.Stops', 'SplitArithmetic.Strict', 'SplitArithmetic.Strict.additive', 'SplitArithmetic.Trade', 'SplitArithmetic.Transport', 'SplitArithmetic.abs_kernel', 'SplitArithmetic.absorb', 'SplitArithmetic.act', 'SplitArithmetic.act_add', 'SplitArithmetic.act_compose', 'SplitArithmetic.act_mix', 'SplitArithmetic.act_on_line', 'SplitArithmetic.act_right', 'SplitArithmetic.act_scalar', 'SplitArithmetic.act_scale', 'SplitArithmetic.act_surfaces', 'SplitArithmetic.act_up', 'SplitArithmetic.act_west', 'SplitArithmetic.action_inverse', 'SplitArithmetic.action_test', 'SplitArithmetic.additive_matrix', 'SplitArithmetic.admissibleLevel', 'SplitArithmetic.admissible_cell', 'SplitArithmetic.admissible_down', 'SplitArithmetic.all_columns', 'SplitArithmetic.along_first', 'SplitArithmetic.along_second', 'SplitArithmetic.answer_on_bags', 'SplitArithmetic.any_shift', 'SplitArithmetic.area_formula', 'SplitArithmetic.as_root', 'SplitArithmetic.asked', 'SplitArithmetic.at_unit', 'SplitArithmetic.axes', 'SplitArithmetic.bag_more', 'SplitArithmetic.best_start', 'SplitArithmetic.boundaries', 'SplitArithmetic.boundary', 'SplitArithmetic.boundsImage', 'SplitArithmetic.budget', 'SplitArithmetic.byClass', 'SplitArithmetic.cancel_trades', 'SplitArithmetic.candidates', 'SplitArithmetic.cayley', 'SplitArithmetic.cell', 'SplitArithmetic.cell_discriminant', 'SplitArithmetic.certify', 'SplitArithmetic.charge', 'SplitArithmetic.chart_by_columns', 'SplitArithmetic.check_labels', 'SplitArithmetic.check_on_bags', 'SplitArithmetic.choose_whole', 'SplitArithmetic.chosen', 'SplitArithmetic.chosen_product', 'SplitArithmetic.chosen_reaches', 'SplitArithmetic.chosen_request', 'SplitArithmetic.closure', 'SplitArithmetic.coefficients', 'SplitArithmetic.combination', 'SplitArithmetic.combine_mark', 'SplitArithmetic.commute_order', 'SplitArithmetic.commutes_at_once', 'SplitArithmetic.commuting_map', 'SplitArithmetic.comp_one', 'SplitArithmetic.comp_three', 'SplitArithmetic.compare_growing', 'SplitArithmetic.comparison', 'SplitArithmetic.compose', 'SplitArithmetic.compose_closed', 'SplitArithmetic.compressed_classification', 'SplitArithmetic.conjugate', 'SplitArithmetic.conjugate_allowed', 'SplitArithmetic.conjugate_form', 'SplitArithmetic.copies', 'SplitArithmetic.corner_associative', 'SplitArithmetic.corner_exchange', 'SplitArithmetic.corner_identity', 'SplitArithmetic.corner_multiplier', 'SplitArithmetic.corner_value', 'SplitArithmetic.correction', 'SplitArithmetic.correction_at', 'SplitArithmetic.cover', 'SplitArithmetic.covers_grid', 'SplitArithmetic.definite', 'SplitArithmetic.delta', 'SplitArithmetic.det', 'SplitArithmetic.det_compose', 'SplitArithmetic.det_identity', 'SplitArithmetic.dictated', 'SplitArithmetic.discriminant_at_trace', 'SplitArithmetic.discriminant_test', 'SplitArithmetic.distinguish', 'SplitArithmetic.distribution', 'SplitArithmetic.each_start', 'SplitArithmetic.eval_apply', 'SplitArithmetic.eval_det', 'SplitArithmetic.eval_test', 'SplitArithmetic.evaluate', 'SplitArithmetic.evaluation_index', 'SplitArithmetic.exact_copies', 'SplitArithmetic.exact_search', 'SplitArithmetic.exhaustive', 'SplitArithmetic.extend_vector', 'SplitArithmetic.extends_signed', 'SplitArithmetic.fails_four', 'SplitArithmetic.fee', 'SplitArithmetic.fee_agrees', 'SplitArithmetic.fee_bounds', 'SplitArithmetic.fee_index', 'SplitArithmetic.finite_recovery', 'SplitArithmetic.first_controls', 'SplitArithmetic.first_try', 'SplitArithmetic.five_change', 'SplitArithmetic.forced_laws', 'SplitArithmetic.fork', 'SplitArithmetic.fork_pair', 'SplitArithmetic.fork_relation', 'SplitArithmetic.fork_respects', 'SplitArithmetic.fork_step', 'SplitArithmetic.form', 'SplitArithmetic.from_images', 'SplitArithmetic.from_west', 'SplitArithmetic.full_supply', 'SplitArithmetic.generated_permitted', 'SplitArithmetic.generating_class', 'SplitArithmetic.grid_member', 'SplitArithmetic.hidden', 'SplitArithmetic.hidden_data', 'SplitArithmetic.hidden_reply', 'SplitArithmetic.hidden_sign', 'SplitArithmetic.hidden_unit', 'SplitArithmetic.high_enough', 'SplitArithmetic.image_index', 'SplitArithmetic.indexOf', 'SplitArithmetic.injective_act', 'SplitArithmetic.integer_axis', 'SplitArithmetic.invariant', 'SplitArithmetic.is_basis', 'SplitArithmetic.join_roots', 'SplitArithmetic.jump', 'SplitArithmetic.jump_allowed', 'SplitArithmetic.jump_data', 'SplitArithmetic.jump_norm', 'SplitArithmetic.jump_test', 'SplitArithmetic.jump_tile', 'SplitArithmetic.lastRow', 'SplitArithmetic.last_cell', 'SplitArithmetic.law_description', 'SplitArithmetic.least_copies', 'SplitArithmetic.level', 'SplitArithmetic.level_unique', 'SplitArithmetic.line_at_zero', 'SplitArithmetic.linear', 'SplitArithmetic.linear_columns', 'SplitArithmetic.linear_det', 'SplitArithmetic.locate', 'SplitArithmetic.mark', 'SplitArithmetic.mark_needed', 'SplitArithmetic.marked_map', 'SplitArithmetic.matrix_shear', 'SplitArithmetic.mix', 'SplitArithmetic.mix_closed', 'SplitArithmetic.mod_four', 'SplitArithmetic.modulus', 'SplitArithmetic.necessary', 'SplitArithmetic.negation_fails', 'SplitArithmetic.negative_product', 'SplitArithmetic.negative_square_iff', 'SplitArithmetic.neutral_column', 'SplitArithmetic.neutral_pad', 'SplitArithmetic.no_decider', 'SplitArithmetic.noncanonical', 'SplitArithmetic.nonzero_corners', 'SplitArithmetic.normal_form', 'SplitArithmetic.normalized', 'SplitArithmetic.occurs', 'SplitArithmetic.odd_step', 'SplitArithmetic.on_side', 'SplitArithmetic.op_ext', 'SplitArithmetic.order_on_sheet', 'SplitArithmetic.ordinary', 'SplitArithmetic.ordinary_case', 'SplitArithmetic.ordinary_classification', 'SplitArithmetic.origin', 'SplitArithmetic.pad', 'SplitArithmetic.pad_action', 'SplitArithmetic.pad_commutes', 'SplitArithmetic.parity_square', 'SplitArithmetic.parts', 'SplitArithmetic.path', 'SplitArithmetic.peel', 'SplitArithmetic.permitted', 'SplitArithmetic.piece', 'SplitArithmetic.piece_at', 'SplitArithmetic.piece_bag', 'SplitArithmetic.piles', 'SplitArithmetic.poly', 'SplitArithmetic.polynomial', 'SplitArithmetic.polynomial_shift', 'SplitArithmetic.positive_column', 'SplitArithmetic.positive_legal', 'SplitArithmetic.positive_orientation', 'SplitArithmetic.positive_residual', 'SplitArithmetic.potential', 'SplitArithmetic.preserve_bags', 'SplitArithmetic.preserves_mark', 'SplitArithmetic.prime_tower', 'SplitArithmetic.project', 'SplitArithmetic.q_project', 'SplitArithmetic.quarter_turn', 'SplitArithmetic.rationalCombination', 'SplitArithmetic.rational_supply', 'SplitArithmetic.rational_test', 'SplitArithmetic.reachAll', 'SplitArithmetic.read_invariants', 'SplitArithmetic.readings', 'SplitArithmetic.rebuild', 'SplitArithmetic.recorded', 'SplitArithmetic.recorded_request', 'SplitArithmetic.recover_columns', 'SplitArithmetic.rel_zero', 'SplitArithmetic.related_readings', 'SplitArithmetic.relations', 'SplitArithmetic.relations_at', 'SplitArithmetic.relations_test', 'SplitArithmetic.repair', 'SplitArithmetic.replay', 'SplitArithmetic.reply', 'SplitArithmetic.request', 'SplitArithmetic.residue', 'SplitArithmetic.returned', 'SplitArithmetic.right', 'SplitArithmetic.root', 'SplitArithmetic.root_field', 'SplitArithmetic.roots_down', 'SplitArithmetic.rowFloor', 'SplitArithmetic.sameReplies', 'SplitArithmetic.sameTag', 'SplitArithmetic.same_readings', 'SplitArithmetic.scalar', 'SplitArithmetic.scale_mark', 'SplitArithmetic.scaled', 'SplitArithmetic.scan', 'SplitArithmetic.seed', 'SplitArithmetic.shear', 'SplitArithmetic.shear_moves', 'SplitArithmetic.shift_arithmetic', 'SplitArithmetic.shift_classification', 'SplitArithmetic.shifted', 'SplitArithmetic.shifted_class', 'SplitArithmetic.shifted_through', 'SplitArithmetic.side', 'SplitArithmetic.simultaneous', 'SplitArithmetic.size', 'SplitArithmetic.size_split', 'SplitArithmetic.split_entry', 'SplitArithmetic.split_kernel', 'SplitArithmetic.split_legal', 'SplitArithmetic.split_relations', 'SplitArithmetic.split_size', 'SplitArithmetic.spread', 'SplitArithmetic.squareCell', 'SplitArithmetic.square_identity', 'SplitArithmetic.square_test', 'SplitArithmetic.stable_reply', 'SplitArithmetic.startBound', 'SplitArithmetic.strict_classification', 'SplitArithmetic.strict_lift', 'SplitArithmetic.strict_transport', 'SplitArithmetic.sufficient', 'SplitArithmetic.sum_mix', 'SplitArithmetic.supplies_discriminant', 'SplitArithmetic.sym_intertwine', 'SplitArithmetic.tag_change', 'SplitArithmetic.tag_limit', 'SplitArithmetic.tag_of_replies', 'SplitArithmetic.tag_seen', 'SplitArithmetic.tag_sufficient', 'SplitArithmetic.tile_min', 'SplitArithmetic.top_answer', 'SplitArithmetic.trace', 'SplitArithmetic.trace_exchange', 'SplitArithmetic.trace_norm_unique', 'SplitArithmetic.transport', 'SplitArithmetic.transport_laws', 'SplitArithmetic.tray_test', 'SplitArithmetic.trays', 'SplitArithmetic.twins', 'SplitArithmetic.two_paths', 'SplitArithmetic.two_targets', 'SplitArithmetic.up', 'SplitArithmetic.vertical', 'SplitArithmetic.vertical_test', 'SplitArithmetic.wedge', 'SplitArithmetic.weights', 'SplitArithmetic.weights_single', 'SplitArithmetic.west', 'SplitArithmetic.zero_empty', 'SplitArithmetic.zero_obstruction'])
READER = set(['SplitArithmetic.Build.Covers', 'SplitArithmetic.Build.Letters', 'SplitArithmetic.Build.Plan', 'SplitArithmetic.Build.Plan.Names', 'SplitArithmetic.Build.Plan.Reading', 'SplitArithmetic.Build.Plan.all_letters', 'SplitArithmetic.Build.Plan.assemble', 'SplitArithmetic.Build.Plan.back', 'SplitArithmetic.Build.Plan.back_sep', 'SplitArithmetic.Build.Plan.block_insert', 'SplitArithmetic.Build.Plan.branch', 'SplitArithmetic.Build.Plan.branch_sep', 'SplitArithmetic.Build.Plan.branch_values', 'SplitArithmetic.Build.Plan.children', 'SplitArithmetic.Build.Plan.closed', 'SplitArithmetic.Build.Plan.closed_form', 'SplitArithmetic.Build.Plan.column', 'SplitArithmetic.Build.Plan.column_at', 'SplitArithmetic.Build.Plan.compare', 'SplitArithmetic.Build.Plan.connected', 'SplitArithmetic.Build.Plan.converts', 'SplitArithmetic.Build.Plan.coords', 'SplitArithmetic.Build.Plan.count', 'SplitArithmetic.Build.Plan.diffs', 'SplitArithmetic.Build.Plan.eliminate', 'SplitArithmetic.Build.Plan.extend', 'SplitArithmetic.Build.Plan.follow', 'SplitArithmetic.Build.Plan.head', 'SplitArithmetic.Build.Plan.head_value', 'SplitArithmetic.Build.Plan.identical', 'SplitArithmetic.Build.Plan.inject', 'SplitArithmetic.Build.Plan.legal', 'SplitArithmetic.Build.Plan.letter', 'SplitArithmetic.Build.Plan.letter_sep', 'SplitArithmetic.Build.Plan.matrix', 'SplitArithmetic.Build.Plan.node', 'SplitArithmetic.Build.Plan.obeys', 'SplitArithmetic.Build.Plan.path', 'SplitArithmetic.Build.Plan.path_away', 'SplitArithmetic.Build.Plan.path_stop', 'SplitArithmetic.Build.Plan.quotient_reading', 'SplitArithmetic.Build.Plan.readQ', 'SplitArithmetic.Build.Plan.readR', 'SplitArithmetic.Build.Plan.read_block', 'SplitArithmetic.Build.Plan.reading_onto', 'SplitArithmetic.Build.Plan.reads_diffs', 'SplitArithmetic.Build.Plan.realizes_group', 'SplitArithmetic.Build.Plan.realizes_mark', 'SplitArithmetic.Build.Plan.start', 'SplitArithmetic.Build.Plan.stationary', 'SplitArithmetic.Build.Plan.stationary_basis', 'SplitArithmetic.Build.Plan.step_value', 'SplitArithmetic.Build.Plan.strand', 'SplitArithmetic.Build.Plan.suffix', 'SplitArithmetic.Build.Plan.suffix_rule', 'SplitArithmetic.Build.Plan.suffix_step', 'SplitArithmetic.Build.Plan.total', 'SplitArithmetic.Build.Plan.walk', 'SplitArithmetic.Build.Reserve', 'SplitArithmetic.Build.Row', 'SplitArithmetic.Build.Rows', 'SplitArithmetic.Build.Scheme', 'SplitArithmetic.Build.arity_control', 'SplitArithmetic.Build.avoid_two', 'SplitArithmetic.Build.binary', 'SplitArithmetic.Build.block', 'SplitArithmetic.Build.build', 'SplitArithmetic.Build.by_labels', 'SplitArithmetic.Build.common_word', 'SplitArithmetic.Build.covering', 'SplitArithmetic.Build.covers_nonempty', 'SplitArithmetic.Build.design', 'SplitArithmetic.Build.dest', 'SplitArithmetic.Build.difference_criterion', 'SplitArithmetic.Build.differences', 'SplitArithmetic.Build.exchange', 'SplitArithmetic.Build.identify', 'SplitArithmetic.Build.installs', 'SplitArithmetic.Build.labels', 'SplitArithmetic.Build.length_block', 'SplitArithmetic.Build.offset', 'SplitArithmetic.Build.one_row', 'SplitArithmetic.Build.pad', 'SplitArithmetic.Build.pile', 'SplitArithmetic.Build.pile_append', 'SplitArithmetic.Build.pile_cons', 'SplitArithmetic.Build.positions', 'SplitArithmetic.Build.possible', 'SplitArithmetic.Build.prescribed_pair', 'SplitArithmetic.Build.relations_list', 'SplitArithmetic.Build.remember', 'SplitArithmetic.Build.retract', 'SplitArithmetic.Build.shift', 'SplitArithmetic.Build.terminal', 'SplitArithmetic.Build.ternary', 'SplitArithmetic.Build.through', 'SplitArithmetic.Build.unpack', 'SplitArithmetic.Chart.presents', 'SplitArithmetic.Compass.J', 'SplitArithmetic.Compass.P', 'SplitArithmetic.Compass.actions', 'SplitArithmetic.Compass.all_d', 'SplitArithmetic.Compass.all_strict', 'SplitArithmetic.Compass.chart', 'SplitArithmetic.Compass.children', 'SplitArithmetic.Compass.constraint', 'SplitArithmetic.Compass.cross_values', 'SplitArithmetic.Compass.crossed', 'SplitArithmetic.Compass.even_actions', 'SplitArithmetic.Compass.even_trace', 'SplitArithmetic.Compass.exact_mark', 'SplitArithmetic.Compass.first_jump', 'SplitArithmetic.Compass.gaussian', 'SplitArithmetic.Compass.jump', 'SplitArithmetic.Compass.labels', 'SplitArithmetic.Compass.lx', 'SplitArithmetic.Compass.ly', 'SplitArithmetic.Compass.only_two', 'SplitArithmetic.Compass.pattern', 'SplitArithmetic.Compass.q', 'SplitArithmetic.Compass.rotation', 'SplitArithmetic.Compass.rule', 'SplitArithmetic.Compass.sheet', 'SplitArithmetic.Compass.square_order', 'SplitArithmetic.Compass.strict_add', 'SplitArithmetic.Compass.turn', 'SplitArithmetic.Compass.value', 'SplitArithmetic.Discovery.Tree', 'SplitArithmetic.Discovery.Tree.cardinality', 'SplitArithmetic.Discovery.Tree.origin', 'SplitArithmetic.Discovery.Tree.used', 'SplitArithmetic.Discovery.addTwo', 'SplitArithmetic.Discovery.apart', 'SplitArithmetic.Discovery.as_weights', 'SplitArithmetic.Discovery.at_most_one', 'SplitArithmetic.Discovery.balanced', 'SplitArithmetic.Discovery.blank', 'SplitArithmetic.Discovery.budget', 'SplitArithmetic.Discovery.complete_tree', 'SplitArithmetic.Discovery.dark', 'SplitArithmetic.Discovery.daylight', 'SplitArithmetic.Discovery.discover', 'SplitArithmetic.Discovery.done', 'SplitArithmetic.Discovery.equality_tree', 'SplitArithmetic.Discovery.fixed_children', 'SplitArithmetic.Discovery.forward', 'SplitArithmetic.Discovery.free', 'SplitArithmetic.Discovery.fresh', 'SplitArithmetic.Discovery.gain', 'SplitArithmetic.Discovery.grows', 'SplitArithmetic.Discovery.last_gain', 'SplitArithmetic.Discovery.last_light', 'SplitArithmetic.Discovery.lone', 'SplitArithmetic.Discovery.loop', 'SplitArithmetic.Discovery.minimum', 'SplitArithmetic.Discovery.monotone', 'SplitArithmetic.Discovery.needs_root', 'SplitArithmetic.Discovery.new_rule', 'SplitArithmetic.Discovery.next_seen', 'SplitArithmetic.Discovery.no_blank', 'SplitArithmetic.Discovery.one_condition', 'SplitArithmetic.Discovery.pair_values', 'SplitArithmetic.Discovery.peak_gain', 'SplitArithmetic.Discovery.peak_one', 'SplitArithmetic.Discovery.peaks', 'SplitArithmetic.Discovery.rank_cost', 'SplitArithmetic.Discovery.reaches', 'SplitArithmetic.Discovery.relationQ', 'SplitArithmetic.Discovery.relation_matrix', 'SplitArithmetic.Discovery.returnTree', 'SplitArithmetic.Discovery.returns', 'SplitArithmetic.Discovery.rises', 'SplitArithmetic.Discovery.settled', 'SplitArithmetic.Discovery.sharp', 'SplitArithmetic.Discovery.silent', 'SplitArithmetic.Discovery.slack', 'SplitArithmetic.Discovery.spent', 'SplitArithmetic.Discovery.stay_apart', 'SplitArithmetic.Discovery.stay_settled', 'SplitArithmetic.Discovery.step', 'SplitArithmetic.Discovery.sunny', 'SplitArithmetic.Discovery.sunny_gain', 'SplitArithmetic.Discovery.tree_equality', 'SplitArithmetic.Discovery.tune', 'SplitArithmetic.Discovery.two_new', 'SplitArithmetic.Discovery.weight_rank', 'SplitArithmetic.Discovery.zero_start', 'SplitArithmetic.Flag.QuotientData', 'SplitArithmetic.Flag.Space', 'SplitArithmetic.Flag.add_block', 'SplitArithmetic.Flag.along_flag', 'SplitArithmetic.Flag.canonical', 'SplitArithmetic.Flag.clear', 'SplitArithmetic.Flag.clear_denominators', 'SplitArithmetic.Flag.clear_vector', 'SplitArithmetic.Flag.column_relation', 'SplitArithmetic.Flag.complement', 'SplitArithmetic.Flag.evenJumps', 'SplitArithmetic.Flag.even_part', 'SplitArithmetic.Flag.even_space', 'SplitArithmetic.Flag.extend_block', 'SplitArithmetic.Flag.factor', 'SplitArithmetic.Flag.fills', 'SplitArithmetic.Flag.first', 'SplitArithmetic.Flag.grows', 'SplitArithmetic.Flag.includeZ', 'SplitArithmetic.Flag.induced', 'SplitArithmetic.Flag.integer_column', 'SplitArithmetic.Flag.integral', 'SplitArithmetic.Flag.kernel_torsion', 'SplitArithmetic.Flag.killed', 'SplitArithmetic.Flag.ladder', 'SplitArithmetic.Flag.ladder_action', 'SplitArithmetic.Flag.layer', 'SplitArithmetic.Flag.lifting', 'SplitArithmetic.Flag.literal', 'SplitArithmetic.Flag.literal_preserves', 'SplitArithmetic.Flag.localized', 'SplitArithmetic.Flag.moves', 'SplitArithmetic.Flag.necessary', 'SplitArithmetic.Flag.negative', 'SplitArithmetic.Flag.negative_criterion', 'SplitArithmetic.Flag.noninvariant', 'SplitArithmetic.Flag.pair', 'SplitArithmetic.Flag.partial_lift', 'SplitArithmetic.Flag.paste', 'SplitArithmetic.Flag.patch', 'SplitArithmetic.Flag.quotient_order', 'SplitArithmetic.Flag.rational', 'SplitArithmetic.Flag.rationalB', 'SplitArithmetic.Flag.rational_action', 'SplitArithmetic.Flag.rational_add', 'SplitArithmetic.Flag.rational_faithful', 'SplitArithmetic.Flag.rational_mul', 'SplitArithmetic.Flag.rational_neg', 'SplitArithmetic.Flag.rational_one', 'SplitArithmetic.Flag.rational_test', 'SplitArithmetic.Flag.rationals_commute', 'SplitArithmetic.Flag.respects', 'SplitArithmetic.Flag.respects_split', 'SplitArithmetic.Flag.same_rank', 'SplitArithmetic.Flag.scalar_only', 'SplitArithmetic.Flag.section_at', 'SplitArithmetic.Flag.separate', 'SplitArithmetic.Flag.signed_action', 'SplitArithmetic.Flag.square_test', 'SplitArithmetic.Flag.squaresOn', 'SplitArithmetic.Flag.telescope', 'SplitArithmetic.Flag.two_copies', 'SplitArithmetic.Flag.unit_pair', 'SplitArithmetic.Flag.unscale', 'SplitArithmetic.Flag.view', 'SplitArithmetic.Flag.zero', 'SplitArithmetic.Four.P', 'SplitArithmetic.Four.chart', 'SplitArithmetic.Four.distinct', 'SplitArithmetic.Four.full_mark', 'SplitArithmetic.Four.label', 'SplitArithmetic.Four.q', 'SplitArithmetic.Four.rule', 'SplitArithmetic.Four.sheet', 'SplitArithmetic.FromTurns', 'SplitArithmetic.Hexagon.D', 'SplitArithmetic.Hexagon.S', 'SplitArithmetic.Hexagon.all_strict', 'SplitArithmetic.Hexagon.chart', 'SplitArithmetic.Hexagon.eisenstein', 'SplitArithmetic.Hexagon.hex_order', 'SplitArithmetic.Hexagon.no_quarter', 'SplitArithmetic.Hexagon.rotation', 'SplitArithmetic.Hexagon.rotation_test', 'SplitArithmetic.Hexagon.rule', 'SplitArithmetic.Hexagon.sheet', 'SplitArithmetic.Hexagon.turn', 'SplitArithmetic.Hexagon.value', 'SplitArithmetic.Survey.Ended', 'SplitArithmetic.Survey.Observer', 'SplitArithmetic.Survey.Report', 'SplitArithmetic.Survey.history', 'SplitArithmetic.Survey.joint', 'SplitArithmetic.Survey.larger', 'SplitArithmetic.Survey.observe', 'SplitArithmetic.Survey.reducedSet', 'SplitArithmetic.Survey.transport_set', 'SplitArithmetic.adjust', 'SplitArithmetic.answers', 'SplitArithmetic.axis', 'SplitArithmetic.axis_none', 'SplitArithmetic.axis_pair', 'SplitArithmetic.axis_zero', 'SplitArithmetic.band', 'SplitArithmetic.bar', 'SplitArithmetic.bracket', 'SplitArithmetic.bracket_det', 'SplitArithmetic.bracket_question', 'SplitArithmetic.bracket_trace', 'SplitArithmetic.budgets_fail', 'SplitArithmetic.central_row', 'SplitArithmetic.choices', 'SplitArithmetic.clear_norm', 'SplitArithmetic.columns', 'SplitArithmetic.complex_chart', 'SplitArithmetic.count_rows', 'SplitArithmetic.decodeRows', 'SplitArithmetic.decode_odd', 'SplitArithmetic.decrease', 'SplitArithmetic.delta_mix', 'SplitArithmetic.difference_at_three', 'SplitArithmetic.distinct_rows', 'SplitArithmetic.distinguishes', 'SplitArithmetic.drawRow', 'SplitArithmetic.drawn', 'SplitArithmetic.even_points', 'SplitArithmetic.excludes_square', 'SplitArithmetic.faithful', 'SplitArithmetic.finite_answers', 'SplitArithmetic.finite_candidates', 'SplitArithmetic.finite_list', 'SplitArithmetic.first_excess', 'SplitArithmetic.first_missing', 'SplitArithmetic.first_row', 'SplitArithmetic.fits', 'SplitArithmetic.follows', 'SplitArithmetic.generator_test', 'SplitArithmetic.horizontal', 'SplitArithmetic.image', 'SplitArithmetic.inherited', 'SplitArithmetic.interval', 'SplitArithmetic.join_occurs', 'SplitArithmetic.locate_shell', 'SplitArithmetic.missing', 'SplitArithmetic.missing_power', 'SplitArithmetic.named_columns', 'SplitArithmetic.narrow', 'SplitArithmetic.new_prime', 'SplitArithmetic.norm_index', 'SplitArithmetic.norm_positive', 'SplitArithmetic.norm_product', 'SplitArithmetic.normal_generator', 'SplitArithmetic.odd_missing', 'SplitArithmetic.odd_points', 'SplitArithmetic.offAxis', 'SplitArithmetic.opening_minimum', 'SplitArithmetic.pairing', 'SplitArithmetic.plane_rank', 'SplitArithmetic.polarize', 'SplitArithmetic.prime_match', 'SplitArithmetic.raw_shuffle', 'SplitArithmetic.readShell', 'SplitArithmetic.read_window', 'SplitArithmetic.reduced', 'SplitArithmetic.reduced_positive', 'SplitArithmetic.relabel', 'SplitArithmetic.rep', 'SplitArithmetic.represents', 'SplitArithmetic.residue_one', 'SplitArithmetic.row_gap', 'SplitArithmetic.row_interval', 'SplitArithmetic.row_size', 'SplitArithmetic.row_unique', 'SplitArithmetic.same_even_squares', 'SplitArithmetic.same_order_many_levels', 'SplitArithmetic.second_missing', 'SplitArithmetic.select_prime', 'SplitArithmetic.separate_axis', 'SplitArithmetic.shell', 'SplitArithmetic.shell_finite', 'SplitArithmetic.shell_stop', 'SplitArithmetic.shift_mix', 'SplitArithmetic.shuffle', 'SplitArithmetic.simulates', 'SplitArithmetic.spectrum', 'SplitArithmetic.spectrum_inclusion', 'SplitArithmetic.squareCount', 'SplitArithmetic.square_factor', 'SplitArithmetic.square_inverse', 'SplitArithmetic.stable', 'SplitArithmetic.stable_match', 'SplitArithmetic.stable_pull', 'SplitArithmetic.strict_combinations', 'SplitArithmetic.strip_square', 'SplitArithmetic.subtract_axis', 'SplitArithmetic.times', 'SplitArithmetic.top_exists', 'SplitArithmetic.top_large', 'SplitArithmetic.trace_zero', 'SplitArithmetic.turn_order', 'SplitArithmetic.turns', 'SplitArithmetic.two_missing', 'SplitArithmetic.valueAt', 'SplitArithmetic.window', 'SplitArithmetic.zero_match'])
SIZES = {'SplitArithmetic': [50, 378, 568], 'SplitArithmetic.All': [105, 278, 392]}
PINS = {'lean-toolchain': '8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205', 'lakefile.toml': 'be1e15e6542d3f4fe989c1f74360ad6b88270a4fb8d04039aca816e2d8e5beb1', 'lake-manifest.json': 'aa79ff5fc03900c3242e54784ede0197953c5bde7d3fbcbd8bb265eda9e1ee66', 'results.csv': '2f16bc1dd6a0ede14520c89643dcaa7de65f93cfaa27f642d7e4c4e20c8abc46'}
TOOLS = {'Audit.lean': 'a6e014748d997af26f02928a5e475e9ab197ef2742ddd16c91ec9cef9987fdc4', 'Inspect.lean': 'a3028e0ca2317aa56c87ace2f6238eb587f92989394035abb5ff4ee32920cece', 'InspectReader.lean': 'fc67cfd09c847a2ff2bafda32a3bc8cf8006bb52773d1b5c24ea2818b6636dd7', 'sources.tsv': '396ed7983a8c36fc555596dde6cb79d42a6a74d1897bf552f8a35f8d29721367', 'negative_tests.py': '872bbe77f631f2de5aab17d04d205577dffb3737df2569c1a20ce06c777ef836', 'check.py': '11d31319a6fc69bf2ec143e9fdb806d0e64ad4fd19c94e350d221f2382540c86', 'progress.py': '2978bcdacd8d41ef4401bf2396a6342d95c8bdfa6f5d417e6df52fb24abd6316'}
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
    require(name == CORE or re.fullmatch(r"SplitArithmetic\.[A-Z][a-zA-Z]*", name),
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
        if name in seen or name.startswith("Mathlib."):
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
        require(len(uses[root]) == all_terms and main == uses[root], f"Missing targets for {root}")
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
    packages = json.loads((tree / "lake-manifest.json").read_text())["packages"]
    require(len(packages)==9 and all(p["type"]=="git" and re.fullmatch(r"[0-9a-f]{40}",p["rev"])
                                  for p in packages), "Unpinned dependencies in lake-manifest.json")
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


MAX_OUTPUT = 32 * 1024 * 1024


def run(command: list[str], directory: Path, log: Path, env: dict[str, str]) -> str:
    """Fail explicitly on runaway output. Never accept checks of a partial log."""
    print(" ".join(command), flush=True)
    remaining = MAX_OUTPUT
    truncated = False
    with log.open("wb") as output, subprocess.Popen(
        command, cwd=directory, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    ) as job:
        try:
            while chunk := job.stdout.read1(65536):
                output.write(chunk[:remaining])
                remaining -= len(chunk)
                if remaining < 0:
                    truncated = True
                    output.write(b"\nVerification stopped. Output limit exceeded.\n")
                    job.kill()
                    break
        except BaseException:
            job.kill()
            raise
    # A replay log alone only proves the checker started. Record the
    # actual process exit and the digest of the corresponding output.
    with (log.parent / "exits.tsv").open("a") as record:
        record.write(f"{log.name}\t{job.returncode}\t{sha(log)}\n")
    where = f"{log.parent.name}/{log.name} exit {job.returncode}"
    require(not truncated, f"{where}: output exceeds {MAX_OUTPUT} bytes, incomplete log")
    if job.returncode:
        cause = "no diagnostic output"
        with log.open(errors="replace") as lines:
            for line in lines:
                if line.strip():
                    cause = line.strip()[:800]
                    if "error:" in cause.lower() or "unexpected axiom" in cause.lower():
                        break
        raise ValueError(f"{where}: {cause}")
    return log.read_text()


def validate_report(text: str, inventory: Path, modules: set[str]) -> None:
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    require(f"Project modules {len(modules)}\n" in text, "Incomplete project inventory")
    require(f"Project declarations {len(records)}\n" in text, "Incomplete declaration inventory")
    require(all(row["kind"] != "axiom" for row in records), "Project axiom")
    require({r["module"] for r in records} <= modules, "Wrong declaration owner")
    claims = EXPECTED | (READER if FULL in modules else set())
    # Build-time and reader lists also contain structures and definitions.
    # The second closure includes *both* sets, even when its axiom file only
    # repeats the extra names. Preserve ownership and kind in the join.
    with (PROJECT / "results.csv").open() as f:
        required = {(Path(r["source"]).relative_to("src/lean").with_suffix("").as_posix().replace("/", "."),
                     r["kind"], r["lean_declaration"]) for r in csv.DictReader(f)
                    if r["lean_declaration"] in claims}
    require({n for _, _, n in required} == claims and len(required) == len(claims),
            "Incomplete indexed declarations")
    actual = {(r["module"], r["kind"], r["declaration"]) for r in records}
    missing = sorted(required - actual)
    require(not missing, f"Missing or misclassified paper declaration {missing[:3]}")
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
        log = run(["lake", "build", "+SplitArithmetic.All"], work, dest / "build.log", env)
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
        for dep in lock["packages"]:
            name = dep["name"]
            git = ["git", "-C", str(work / lock["packagesDir"] / name)]
            rev = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
            require(rev == dep["rev"], f"Different revision for {name}")
            require(not subprocess.check_output(git + ["status", "--porcelain"]), f"Changed {name}")
            record.write(f"{name}\t{rev}\n")


def replay(work, dest, files, env, root):
    folder, source, expected = {
        "SplitArithmetic": ("core", "Inspect.lean", EXPECTED),
        "SplitArithmetic.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected == set(indexed), f"Different build-time and manuscript lists for {root}")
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
