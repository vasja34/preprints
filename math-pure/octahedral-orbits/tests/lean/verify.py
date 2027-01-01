"""Source inventory, proof audits and independent fresh replays for the two import roots."""
from __future__ import annotations

import csv
import hashlib
import json
import sys
import os
import re
import subprocess
from pathlib import Path

CHECKS = Path(__file__).resolve().parent
sys.path.insert(0, str(CHECKS))
from progress import measure, preflight
PAPER = CHECKS.parents[1]
PROJECT = PAPER / "src" / "lean"
EXPECTED = {
    'Klein.ActionIso',
    'Klein.ActionIso.exact',
    'Klein.ActionIso.faithful',
    'Klein.ActionIso.pair',
    'Klein.ActionIso.primitive',
    'Klein.ActionIso.rc',
    'Klein.ActionIso.symm',
    'Klein.Circuit.miss',
    'Klein.Circuit.star',
    'Klein.Circuit.two_outside',
    'Klein.Circuit.x_inj',
    'Klein.Conjugates',
    'Klein.Conjugates.coset_equivalent',
    'Klein.Conjugates.origin',
    'Klein.Conjugates.stabilizer_origin',
    'Klein.Conjugates.stated_action',
    'Klein.DoubleFactor',
    'Klein.ExactFour',
    'Klein.ExactThree',
    'Klein.Factors',
    'Klein.Family.A',
    'Klein.Family.Axis',
    'Klein.Family.Axis.of_info',
    'Klein.Family.B',
    'Klein.Family.D',
    'Klein.Family.Direction.distinct',
    'Klein.Family.Direction.fixed',
    'Klein.Family.Direction.move',
    'Klein.Family.Direction.move_spec',
    'Klein.Family.Direction.ne',
    'Klein.Family.Direction.opposite',
    'Klein.Family.Direction.rotate',
    'Klein.Family.Direction.rotate_spec',
    'Klein.Family.Direction.unique',
    'Klein.Family.F',
    'Klein.Family.FaceOK',
    'Klein.Family.G',
    'Klein.Family.H',
    'Klein.Family.L',
    'Klein.Family.M',
    'Klein.Family.Meet',
    'Klein.Family.Meet.last',
    'Klein.Family.Meet.shift',
    'Klein.Family.Meet.swap',
    'Klein.Family.Q.E',
    'Klein.Family.Q.N',
    'Klein.Family.Q.N_E',
    'Klein.Family.Q.N_cj',
    'Klein.Family.Q.N_prod',
    'Klein.Family.Q.N_sc',
    'Klein.Family.Q.anticommute',
    'Klein.Family.Q.cj',
    'Klein.Family.Q.cj_prod',
    'Klein.Family.Q.det',
    'Klein.Family.Q.dot',
    'Klein.Family.Q.dot_comm',
    'Klein.Family.Q.dot_prod_l',
    'Klein.Family.Q.dot_prod_r',
    'Klein.Family.Q.dot_sc',
    'Klein.Family.Q.e',
    'Klein.Family.Q.e_prod',
    'Klein.Family.Q.mat',
    'Klein.Family.Q.mat_e',
    'Klein.Family.Q.mat_inj',
    'Klein.Family.Q.mat_prod',
    'Klein.Family.Q.mat_sc',
    'Klein.Family.Q.mat_vec',
    'Klein.Family.Q.parallelogram',
    'Klein.Family.Q.plus',
    'Klein.Family.Q.plus_comm',
    'Klein.Family.Q.plus_prod',
    'Klein.Family.Q.prod',
    'Klein.Family.Q.prod_assoc',
    'Klein.Family.Q.prod_cj',
    'Klein.Family.Q.prod_e',
    'Klein.Family.Q.prod_plus',
    'Klein.Family.Q.prod_sc',
    'Klein.Family.Q.pure_square',
    'Klein.Family.Q.red',
    'Klein.Family.Q.red_E',
    'Klein.Family.Q.red_N',
    'Klein.Family.Q.red_cj',
    'Klein.Family.Q.red_dot',
    'Klein.Family.Q.red_e',
    'Klein.Family.Q.red_prod',
    'Klein.Family.Q.red_sc',
    'Klein.Family.Q.sc',
    'Klein.Family.Q.sc_mul',
    'Klein.Family.Q.sc_one',
    'Klein.Family.Q.sc_prod',
    'Klein.Family.Q.tail',
    'Klein.Family.Q.tail_norm',
    'Klein.Family.Q.tail_sc',
    'Klein.Family.Q.tail_self',
    'Klein.Family.Q.trace_swap',
    'Klein.Family.Q.vec',
    'Klein.Family.Q.vec_mat',
    'Klein.Family.Quad.geometry',
    'Klein.Family.Quad.move_a',
    'Klein.Family.Quad.move_b',
    'Klein.Family.Quad.normal',
    'Klein.Family.Quad.pair',
    'Klein.Family.Quad.shift',
    'Klein.Family.Quad.swap_last',
    'Klein.Family.Record.admiss',
    'Klein.Family.Record.maybe',
    'Klein.Family.Record.maybe_six',
    'Klein.Family.Rep',
    'Klein.Family.Rep.change',
    'Klein.Family.Rep.inv',
    'Klein.Family.Rep.mul',
    'Klein.Family.Rep.ne',
    'Klein.Family.Rep.prop',
    'Klein.Family.Rep.rescale',
    'Klein.Family.Rep.scale',
    'Klein.Family.Rep.unique',
    'Klein.Family.Rep.unscale',
    'Klein.Family.Six',
    'Klein.Family.SquareCase',
    'Klein.Family.T',
    'Klein.Family.U',
    'Klein.Family.UnitAxis',
    'Klein.Family.UnitAxis.conj',
    'Klein.Family.V',
    'Klein.Family.W',
    'Klein.Family.X',
    'Klein.Family.Z',
    'Klein.Family.act',
    'Klein.Family.act_axis',
    'Klein.Family.act_ok',
    'Klein.Family.admissible',
    'Klein.Family.agree_at',
    'Klein.Family.align',
    'Klein.Family.align_embedding',
    'Klein.Family.allow',
    'Klein.Family.alt',
    'Klein.Family.apart',
    'Klein.Family.atPoint',
    'Klein.Family.away',
    'Klein.Family.axes_normalizer',
    'Klein.Family.axis_info',
    'Klein.Family.axis_nontrivial',
    'Klein.Family.axis_of_product',
    'Klein.Family.axis_square',
    'Klein.Family.base',
    'Klein.Family.basis_sq',
    'Klein.Family.batch',
    'Klein.Family.candidate',
    'Klein.Family.card_H',
    'Klein.Family.card_group',
    'Klein.Family.cast_D',
    'Klein.Family.cast_edge',
    'Klein.Family.cast_gcd_zero',
    'Klein.Family.cast_minor',
    'Klein.Family.cast_plane',
    'Klein.Family.cast_recover',
    'Klein.Family.central',
    'Klein.Family.central_exponent',
    'Klein.Family.cert',
    'Klein.Family.char_free',
    'Klein.Family.checked',
    'Klein.Family.choose_reflection',
    'Klein.Family.classes',
    'Klein.Family.comm1',
    'Klein.Family.comm2',
    'Klein.Family.config_circuit',
    'Klein.Family.congruence',
    'Klein.Family.conjugacy',
    'Klein.Family.consequence',
    'Klein.Family.count_two',
    'Klein.Family.cov_lo',
    'Klein.Family.cov_open',
    'Klein.Family.cov_sl',
    'Klein.Family.cov_square',
    'Klein.Family.cov_up',
    'Klein.Family.covered',
    'Klein.Family.covered.mul',
    'Klein.Family.covered_of_pow',
    'Klein.Family.criterion',
    'Klein.Family.criterion_four',
    'Klein.Family.decomposition',
    'Klein.Family.different',
    'Klein.Family.discriminant',
    'Klein.Family.edge',
    'Klein.Family.edge_covariant',
    'Klein.Family.eight',
    'Klein.Family.eight_not_square',
    'Klein.Family.el',
    'Klein.Family.el_inj',
    'Klein.Family.el_zero',
    'Klein.Family.eligible',
    'Klein.Family.entries',
    'Klein.Family.entry_table',
    'Klein.Family.ev',
    'Klein.Family.ev_N',
    'Klein.Family.ev_cj',
    'Klein.Family.ev_prod',
    'Klein.Family.ev_root',
    'Klein.Family.ev_sc',
    'Klein.Family.eval_nonzero',
    'Klein.Family.exact_three_of_no_roots',
    'Klein.Family.excluded',
    'Klein.Family.face_table',
    'Klein.Family.factor_step',
    'Klein.Family.faithful',
    'Klein.Family.family_bounds',
    'Klein.Family.first_possible',
    'Klein.Family.five',
    'Klein.Family.five_ok',
    'Klein.Family.fix_at',
    'Klein.Family.fix_base',
    'Klein.Family.forbidden_common',
    'Klein.Family.forbidden_in_H',
    'Klein.Family.four',
    'Klein.Family.gcdList',
    'Klein.Family.gl_mat',
    'Klein.Family.hole_quad',
    'Klein.Family.illegal_choice',
    'Klein.Family.image_axis',
    'Klein.Family.intEdge',
    'Klein.Family.intMinor',
    'Klein.Family.intStamp',
    'Klein.Family.int_eq',
    'Klein.Family.integer_table',
    'Klein.Family.inv_ok',
    'Klein.Family.isotropic_order',
    'Klein.Family.label',
    'Klein.Family.label_bij',
    'Klein.Family.lift',
    'Klein.Family.lift_N',
    'Klein.Family.lift_configuration',
    'Klein.Family.lift_dot',
    'Klein.Family.line_mul',
    'Klein.Family.lo',
    'Klein.Family.lo_add',
    'Klein.Family.lo_zero',
    'Klein.Family.local_table',
    'Klein.Family.lower',
    'Klein.Family.mask',
    'Klein.Family.matchLine',
    'Klein.Family.matched',
    'Klein.Family.maximal',
    'Klein.Family.maybeEq',
    'Klein.Family.maybeSix',
    'Klein.Family.maybe_of_eq',
    'Klein.Family.mem_base',
    'Klein.Family.minor',
    'Klein.Family.minorList',
    'Klein.Family.minor_covariant',
    'Klein.Family.minus_seven',
    'Klein.Family.minus_seven_ok',
    'Klein.Family.move_axes',
    'Klein.Family.moves',
    'Klein.Family.must_be_six',
    'Klein.Family.neg_eq_imp',
    'Klein.Family.neq48',
    'Klein.Family.no_excluded',
    'Klein.Family.no_large_normal',
    'Klein.Family.no_quad',
    'Klein.Family.no_small_orbit',
    'Klein.Family.no_two',
    'Klein.Family.nonsquare_two',
    'Klein.Family.nontrivialX',
    'Klein.Family.norm_conj',
    'Klein.Family.norm_sign',
    'Klein.Family.norm_zero_eval',
    'Klein.Family.normalize_tail',
    'Klein.Family.normalized_embedding',
    'Klein.Family.normalizer_s4',
    'Klein.Family.not_three_if_square',
    'Klein.Family.obstruction',
    'Klein.Family.octahedral',
    'Klein.Family.onList',
    'Klein.Family.outside',
    'Klein.Family.overlap',
    'Klein.Family.pair_table',
    'Klein.Family.parallel',
    'Klein.Family.passes',
    'Klein.Family.perp',
    'Klein.Family.pick',
    'Klein.Family.plane',
    'Klein.Family.possible_dot',
    'Klein.Family.possible_pair',
    'Klein.Family.preserve',
    'Klein.Family.prime_classes',
    'Klein.Family.primitive',
    'Klein.Family.primitivity',
    'Klein.Family.project',
    'Klein.Family.pure_lift',
    'Klein.Family.qi',
    'Klein.Family.qj',
    'Klein.Family.qk',
    'Klein.Family.reachable',
    'Klein.Family.reachable_fixes',
    'Klein.Family.recover',
    'Klein.Family.recovers',
    'Klein.Family.reflect',
    'Klein.Family.rep_E',
    'Klein.Family.rep_all',
    'Klein.Family.rep_at',
    'Klein.Family.rep_el',
    'Klein.Family.rep_exists',
    'Klein.Family.rep_from_norm',
    'Klein.Family.rep_one',
    'Klein.Family.rep_project',
    'Klein.Family.rep_zroot',
    'Klein.Family.residue_five',
    'Klein.Family.residue_minus_seven',
    'Klein.Family.residue_table',
    'Klein.Family.residue_three',
    'Klein.Family.ri',
    'Klein.Family.rigid',
    'Klein.Family.rj',
    'Klein.Family.rk',
    'Klein.Family.root',
    'Klein.Family.rootPair',
    'Klein.Family.root_from_multiple',
    'Klein.Family.root_ne',
    'Klein.Family.root_norm',
    'Klein.Family.rt',
    'Klein.Family.ru',
    'Klein.Family.same_cosets',
    'Klein.Family.scalar_mul',
    'Klein.Family.self_normalizing',
    'Klein.Family.shortEdge',
    'Klein.Family.sign_of_commute',
    'Klein.Family.six_rep',
    'Klein.Family.six_shift',
    'Klein.Family.small',
    'Klein.Family.small_index',
    'Klein.Family.small_mem',
    'Klein.Family.smooth',
    'Klein.Family.smooth_mul',
    'Klein.Family.smooth_ne',
    'Klein.Family.special',
    'Klein.Family.special_size',
    'Klein.Family.square_obstruction',
    'Klein.Family.stamp',
    'Klein.Family.stamp.lift_ok',
    'Klein.Family.standard_ne',
    'Klein.Family.standard_of_quad',
    'Klein.Family.std',
    'Klein.Family.sum_sizes',
    'Klein.Family.t',
    'Klein.Family.table',
    'Klein.Family.tail_comm',
    'Klein.Family.three',
    'Klein.Family.three_ok',
    'Klein.Family.three_sizes',
    'Klein.Family.times_ok',
    'Klein.Family.tiny',
    'Klein.Family.tiny_down',
    'Klein.Family.top_of_char',
    'Klein.Family.torsion_in',
    'Klein.Family.tri',
    'Klein.Family.two',
    'Klein.Family.two_fixed',
    'Klein.Family.two_fixed_directions',
    'Klein.Family.two_nonsquares',
    'Klein.Family.two_not_square',
    'Klein.Family.two_sizes',
    'Klein.Family.u',
    'Klein.Family.unequal_norm',
    'Klein.Family.unip',
    'Klein.Family.unique_axes',
    'Klein.Family.up',
    'Klein.Family.up_add',
    'Klein.Family.up_zero',
    'Klein.Family.upper',
    'Klein.Family.upper_four',
    'Klein.Family.valid',
    'Klein.Family.values',
    'Klein.Family.vecDot',
    'Klein.Family.verify',
    'Klein.Family.vol',
    'Klein.Family.zapart',
    'Klein.Family.zdifferent',
    'Klein.Family.zin',
    'Klein.Family.zin_mem',
    'Klein.Family.zmatch',
    'Klein.Family.zmatched',
    'Klein.Family.zminors',
    'Klein.Family.zout',
    'Klein.Family.zout_not',
    'Klein.Family.zpick',
    'Klein.Family.zroot',
    'Klein.Hole.g_inj',
    'Klein.Hole.outside',
    'Klein.Hole.spare',
    'Klein.Hole.two_matches',
    'Klein.Hole.x_inj',
    'Klein.Hole.y_inj',
    'Klein.Hudson742',
    'Klein.Inside',
    'Klein.Interpolates',
    'Klein.Interpolates.sufficient',
    'Klein.Local',
    'Klein.Local.smaller',
    'Klein.Oct.D',
    'Klein.Oct.F',
    'Klein.Oct.FaceOK',
    'Klein.Oct.G',
    'Klein.Oct.H',
    'Klein.Oct.I',
    'Klein.Oct.L',
    'Klein.Oct.M',
    'Klein.Oct.Meet',
    'Klein.Oct.Meet.last',
    'Klein.Oct.Meet.shift',
    'Klein.Oct.Meet.swap',
    'Klein.Oct.P',
    'Klein.Oct.P_bij',
    'Klein.Oct.P_mul',
    'Klein.Oct.Quad.geometry',
    'Klein.Oct.Quad.move_a',
    'Klein.Oct.Quad.move_b',
    'Klein.Oct.Quad.normal',
    'Klein.Oct.Quad.pair',
    'Klein.Oct.Quad.shift',
    'Klein.Oct.Quad.swap_last',
    'Klein.Oct.Rep',
    'Klein.Oct.Rep.change',
    'Klein.Oct.Rep.inv',
    'Klein.Oct.Rep.mul',
    'Klein.Oct.Rep.ne',
    'Klein.Oct.Rep.rescale',
    'Klein.Oct.Rep.scale',
    'Klein.Oct.Rep.unique',
    'Klein.Oct.Rep.unscale',
    'Klein.Oct.S',
    'Klein.Oct.Six',
    'Klein.Oct.T',
    'Klein.Oct.U',
    'Klein.Oct.V.E',
    'Klein.Oct.V.N',
    'Klein.Oct.V.N_prod',
    'Klein.Oct.V.N_sc',
    'Klein.Oct.V.add',
    'Klein.Oct.V.cj',
    'Klein.Oct.V.cj_prod',
    'Klein.Oct.V.det',
    'Klein.Oct.V.dot',
    'Klein.Oct.V.dot_comm',
    'Klein.Oct.V.dot_prod_l',
    'Klein.Oct.V.dot_prod_r',
    'Klein.Oct.V.dot_sc',
    'Klein.Oct.V.e',
    'Klein.Oct.V.e_prod',
    'Klein.Oct.V.eighty',
    'Klein.Oct.V.mat',
    'Klein.Oct.V.mat_e',
    'Klein.Oct.V.mat_inj',
    'Klein.Oct.V.mat_prod',
    'Klein.Oct.V.mat_sc',
    'Klein.Oct.V.mat_vec',
    'Klein.Oct.V.omega_sq',
    'Klein.Oct.V.prod',
    'Klein.Oct.V.prod_e',
    'Klein.Oct.V.sc',
    'Klein.Oct.V.sc_mul',
    'Klein.Oct.V.sc_one',
    'Klein.Oct.V.two',
    'Klein.Oct.V.vec',
    'Klein.Oct.V.vec_mat',
    'Klein.Oct.X',
    'Klein.Oct.admissible',
    'Klein.Oct.admissible_of_face',
    'Klein.Oct.allI',
    'Klein.Oct.all_iff',
    'Klein.Oct.alt',
    'Klein.Oct.base',
    'Klein.Oct.batch',
    'Klein.Oct.candidate',
    'Klein.Oct.card_H',
    'Klein.Oct.card_group',
    'Klein.Oct.central_square',
    'Klein.Oct.cert',
    'Klein.Oct.checked',
    'Klein.Oct.comm1',
    'Klein.Oct.comm2',
    'Klein.Oct.comm_cyclic',
    'Klein.Oct.conjugacy_bridge',
    'Klein.Oct.conjugate_exact',
    'Klein.Oct.degree',
    'Klein.Oct.discriminant',
    'Klein.Oct.edge',
    'Klein.Oct.edge_covariant',
    'Klein.Oct.el',
    'Klein.Oct.el_inj',
    'Klein.Oct.el_zero',
    'Klein.Oct.eligible',
    'Klein.Oct.entries',
    'Klein.Oct.exact_three',
    'Klein.Oct.exclude',
    'Klein.Oct.excluded',
    'Klein.Oct.faithful',
    'Klein.Oct.fix_base',
    'Klein.Oct.full_statement',
    'Klein.Oct.gl_mat',
    'Klein.Oct.hole_quad',
    'Klein.Oct.illegal_choice',
    'Klein.Oct.invI',
    'Klein.Oct.inv_ok',
    'Klein.Oct.label',
    'Klein.Oct.label_bij',
    'Klein.Oct.left_inv',
    'Klein.Oct.lift',
    'Klein.Oct.lift_N',
    'Klein.Oct.lift_dot',
    'Klein.Oct.local_table',
    'Klein.Oct.lower',
    'Klein.Oct.maximal',
    'Klein.Oct.mem_base',
    'Klein.Oct.minor',
    'Klein.Oct.minor_covariant',
    'Klein.Oct.moves',
    'Klein.Oct.must_be_six',
    'Klein.Oct.neg_eq_imp',
    'Klein.Oct.no_excluded',
    'Klein.Oct.no_large_normal',
    'Klein.Oct.no_quad',
    'Klein.Oct.nonsquare_two',
    'Klein.Oct.octahedral',
    'Klein.Oct.onList',
    'Klein.Oct.onList_iff',
    'Klein.Oct.overlap',
    'Klein.Oct.perm',
    'Klein.Oct.perp',
    'Klein.Oct.pick',
    'Klein.Oct.pick_nonzero',
    'Klein.Oct.plane',
    'Klein.Oct.possible',
    'Klein.Oct.primitive',
    'Klein.Oct.project',
    'Klein.Oct.recover',
    'Klein.Oct.recovers',
    'Klein.Oct.rep_E',
    'Klein.Oct.rep_all',
    'Klein.Oct.rep_el',
    'Klein.Oct.rep_one',
    'Klein.Oct.rep_project',
    'Klein.Oct.root',
    'Klein.Oct.rootPair',
    'Klein.Oct.root_ne',
    'Klein.Oct.root_norm',
    'Klein.Oct.rt',
    'Klein.Oct.ru',
    'Klein.Oct.same',
    'Klein.Oct.same_iff',
    'Klein.Oct.scalar_mul',
    'Klein.Oct.self_normalizing',
    'Klein.Oct.shortEdge',
    'Klein.Oct.shortEdge.values_exist',
    'Klein.Oct.sign_of_commute',
    'Klein.Oct.six_iff',
    'Klein.Oct.six_rep',
    'Klein.Oct.six_shift',
    'Klein.Oct.small',
    'Klein.Oct.small_mem',
    'Klein.Oct.sound',
    'Klein.Oct.special',
    'Klein.Oct.split_factor',
    'Klein.Oct.stamp',
    'Klein.Oct.stamp.lift_ok',
    'Klein.Oct.standard',
    'Klein.Oct.standard_of_quad',
    'Klein.Oct.t',
    'Klein.Oct.table',
    'Klein.Oct.times',
    'Klein.Oct.times_ok',
    'Klein.Oct.tiny',
    'Klein.Oct.tiny_down',
    'Klein.Oct.tri',
    'Klein.Oct.two_fixed',
    'Klein.Oct.u',
    'Klein.Oct.unequal_norm',
    'Klein.Oct.uniqueCount',
    'Klein.Oct.upper',
    'Klein.Oct.value_list',
    'Klein.Oct.values',
    'Klein.Oct.vecDot',
    'Klein.Oct.verify',
    'Klein.Oct.vol',
    'Klein.PairIso',
    'Klein.PairIso.action',
    'Klein.PairRule',
    'Klein.Parameter',
    'Klein.Popular',
    'Klein.RCLe',
    'Klein.Realized',
    'Klein.Realizes',
    'Klein.Star.circuit',
    'Klein.Step',
    'Klein.Sufficient',
    'Klein.Sufficient.interpolate',
    'Klein.Sufficient.mono',
    'Klein.TripleFactor',
    'Klein.TripleRule',
    'Klein.TwoRigid',
    'Klein.TwoRigid.upper',
    'Klein.conjugate',
    'Klein.conjugate_mul',
    'Klein.conjugate_one',
    'Klein.core_iff_faithful',
    'Klein.coset_test',
    'Klein.cosets_iso',
    'Klein.diff_fix',
    'Klein.double_iff_pair',
    'Klein.exact_three_iff',
    'Klein.factors_iff_product',
    'Klein.failure_iff_circuit',
    'Klein.failure_iff_star',
    'Klein.hole_of_failure',
    'Klein.hull',
    'Klein.inside_stab',
    'Klein.least_exception',
    'Klein.mem_conjugate',
    'Klein.mem_hull',
    'Klein.not_hudson742',
    'Klein.octahedral_exists',
    'Klein.pair_rule',
    'Klein.parametrization',
    'Klein.pgl_s4',
    'Klein.primitive_test',
    'Klein.rc_iff_sufficient',
    'Klein.small_popular',
    'Klein.standard_cosets',
    'Klein.sufficient_iff_interpolates',
    'Klein.triple_iff_rule',
    'Klein.triple_rule',
    'Klein.unbounded_exceptions',
    'Klein.unbounded_four',
    'Klein.upper_of_layers',
}
READER = {
    'Klein.Conjugates.coset_map',
    'Klein.Family.explicit_config',
    'Klein.Reader.another',
    'Klein.Reader.changed',
    'Klein.Reader.composite',
    'Klein.Reader.filters',
    'Klein.Reader.first',
    'Klein.Reader.flags',
    'Klein.Reader.isolated',
    'Klein.Reader.masks',
    'Klein.Reader.next',
    'Klein.Reader.onLine',
    'Klein.Reader.powers',
    'Klein.Reader.remainder',
    'Klein.Reader.root_three',
    'Klein.Reader.sign_matters',
    'Klein.Reader.stream',
    'Klein.Reader.survivors',
    'Klein.Reader.testAt',
    'Klein.Reader.two_records',
}
INDEX_TOTALS = {'core': (428, 633), 'reader': (16, 20)}
CONSTRUCTIONS = {
    'Klein.ActionIso',
    'Klein.Circuit.star',
    'Klein.Conjugates',
    'Klein.Conjugates.origin',
    'Klein.DoubleFactor',
    'Klein.ExactFour',
    'Klein.ExactThree',
    'Klein.Factors',
    'Klein.Family.A',
    'Klein.Family.Axis',
    'Klein.Family.B',
    'Klein.Family.D',
    'Klein.Family.Direction.move',
    'Klein.Family.Direction.opposite',
    'Klein.Family.Direction.rotate',
    'Klein.Family.F',
    'Klein.Family.FaceOK',
    'Klein.Family.G',
    'Klein.Family.H',
    'Klein.Family.L',
    'Klein.Family.M',
    'Klein.Family.Meet',
    'Klein.Family.Q.E',
    'Klein.Family.Q.N',
    'Klein.Family.Q.cj',
    'Klein.Family.Q.dot',
    'Klein.Family.Q.e',
    'Klein.Family.Q.mat',
    'Klein.Family.Q.plus',
    'Klein.Family.Q.prod',
    'Klein.Family.Q.red',
    'Klein.Family.Q.sc',
    'Klein.Family.Q.tail',
    'Klein.Family.Q.vec',
    'Klein.Family.Rep',
    'Klein.Family.Six',
    'Klein.Family.SquareCase',
    'Klein.Family.T',
    'Klein.Family.U',
    'Klein.Family.UnitAxis',
    'Klein.Family.V',
    'Klein.Family.W',
    'Klein.Family.X',
    'Klein.Family.Z',
    'Klein.Family.act',
    'Klein.Family.admissible',
    'Klein.Family.allow',
    'Klein.Family.alt',
    'Klein.Family.apart',
    'Klein.Family.atPoint',
    'Klein.Family.away',
    'Klein.Family.base',
    'Klein.Family.batch',
    'Klein.Family.candidate',
    'Klein.Family.cert',
    'Klein.Family.classes',
    'Klein.Family.covered',
    'Klein.Family.edge',
    'Klein.Family.el',
    'Klein.Family.eligible',
    'Klein.Family.entries',
    'Klein.Family.ev',
    'Klein.Family.excluded',
    'Klein.Family.five',
    'Klein.Family.gcdList',
    'Klein.Family.intEdge',
    'Klein.Family.intMinor',
    'Klein.Family.intStamp',
    'Klein.Family.label',
    'Klein.Family.lift',
    'Klein.Family.lo',
    'Klein.Family.mask',
    'Klein.Family.matchLine',
    'Klein.Family.maybeEq',
    'Klein.Family.maybeSix',
    'Klein.Family.minor',
    'Klein.Family.minorList',
    'Klein.Family.minus_seven',
    'Klein.Family.obstruction',
    'Klein.Family.octahedral',
    'Klein.Family.onList',
    'Klein.Family.passes',
    'Klein.Family.perp',
    'Klein.Family.pick',
    'Klein.Family.plane',
    'Klein.Family.project',
    'Klein.Family.qi',
    'Klein.Family.qj',
    'Klein.Family.qk',
    'Klein.Family.reachable',
    'Klein.Family.recover',
    'Klein.Family.root',
    'Klein.Family.rootPair',
    'Klein.Family.shortEdge',
    'Klein.Family.small',
    'Klein.Family.smooth',
    'Klein.Family.special',
    'Klein.Family.stamp',
    'Klein.Family.std',
    'Klein.Family.t',
    'Klein.Family.three',
    'Klein.Family.tiny',
    'Klein.Family.tri',
    'Klein.Family.u',
    'Klein.Family.unip',
    'Klein.Family.up',
    'Klein.Family.valid',
    'Klein.Family.values',
    'Klein.Family.vecDot',
    'Klein.Family.verify',
    'Klein.Family.vol',
    'Klein.Family.zapart',
    'Klein.Family.zin',
    'Klein.Family.zmatch',
    'Klein.Family.zminors',
    'Klein.Family.zout',
    'Klein.Family.zpick',
    'Klein.Family.zroot',
    'Klein.Hudson742',
    'Klein.Inside',
    'Klein.Interpolates',
    'Klein.Local',
    'Klein.Oct.D',
    'Klein.Oct.F',
    'Klein.Oct.FaceOK',
    'Klein.Oct.G',
    'Klein.Oct.H',
    'Klein.Oct.I',
    'Klein.Oct.L',
    'Klein.Oct.M',
    'Klein.Oct.Meet',
    'Klein.Oct.P',
    'Klein.Oct.Rep',
    'Klein.Oct.S',
    'Klein.Oct.Six',
    'Klein.Oct.T',
    'Klein.Oct.U',
    'Klein.Oct.V.E',
    'Klein.Oct.V.N',
    'Klein.Oct.V.add',
    'Klein.Oct.V.cj',
    'Klein.Oct.V.dot',
    'Klein.Oct.V.e',
    'Klein.Oct.V.mat',
    'Klein.Oct.V.prod',
    'Klein.Oct.V.sc',
    'Klein.Oct.V.vec',
    'Klein.Oct.X',
    'Klein.Oct.admissible',
    'Klein.Oct.allI',
    'Klein.Oct.alt',
    'Klein.Oct.base',
    'Klein.Oct.batch',
    'Klein.Oct.candidate',
    'Klein.Oct.cert',
    'Klein.Oct.edge',
    'Klein.Oct.el',
    'Klein.Oct.eligible',
    'Klein.Oct.entries',
    'Klein.Oct.excluded',
    'Klein.Oct.invI',
    'Klein.Oct.label',
    'Klein.Oct.lift',
    'Klein.Oct.minor',
    'Klein.Oct.octahedral',
    'Klein.Oct.onList',
    'Klein.Oct.perm',
    'Klein.Oct.perp',
    'Klein.Oct.pick',
    'Klein.Oct.plane',
    'Klein.Oct.project',
    'Klein.Oct.recover',
    'Klein.Oct.root',
    'Klein.Oct.rootPair',
    'Klein.Oct.same',
    'Klein.Oct.shortEdge',
    'Klein.Oct.small',
    'Klein.Oct.special',
    'Klein.Oct.stamp',
    'Klein.Oct.standard',
    'Klein.Oct.t',
    'Klein.Oct.times',
    'Klein.Oct.tiny',
    'Klein.Oct.tri',
    'Klein.Oct.u',
    'Klein.Oct.uniqueCount',
    'Klein.Oct.values',
    'Klein.Oct.vecDot',
    'Klein.Oct.verify',
    'Klein.Oct.vol',
    'Klein.PairIso',
    'Klein.PairRule',
    'Klein.Parameter',
    'Klein.Popular',
    'Klein.RCLe',
    'Klein.Reader.flags',
    'Klein.Reader.onLine',
    'Klein.Reader.survivors',
    'Klein.Reader.testAt',
    'Klein.Realized',
    'Klein.Realizes',
    'Klein.Star.circuit',
    'Klein.Step',
    'Klein.Sufficient',
    'Klein.TripleFactor',
    'Klein.TripleRule',
    'Klein.TwoRigid',
    'Klein.conjugate',
    'Klein.hull',
}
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
IMPORT = re.compile(r"^(?:public |private |meta )*import (?:all )?([A-Za-z0-9_.]+)", re.M)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def require(condition: bool, error: str) -> None:
    if not condition:
        raise ValueError(error)


def source_check(name: str, text: str) -> None:
    # A conservative first pass. A successful scan never replaces elaboration.
    if match := BANNED.search(text):
        line = 1 + text[:match.start()].count("\n")
        raise ValueError(f"Forbidden source construct in {name} on line {line}")
    require("\0" not in text, f"Invalid character in {name}")


def naming_check(name: str, content: str) -> None:
    """Reject working labels, encoded identifiers and stale imports."""
    require(all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", part) for part in name.split(".")),
            f"Module names must use UpperCamelCase in {name}")
    require(name.split(".")[0] == "Klein", f"Unknown module {name}")
    require(not re.search(r"\bM[0-9]{5}\b", content), f"Encoded label in {name}")


def axiom_reports(text: str) -> list[tuple[str, str]]:
    """Normalize two universe annotations. Distinguish an empty report from no report."""
    require("declaration uses 'sorry'" not in text, "Admission reported during elaboration")
    require("declaration uses 'admit'" not in text, "Admission reported during elaboration")
    universe_names = {"Classical.choice.{u}": "Classical.choice", "Quot.sound.{u}": "Quot.sound"}
    rows = []
    for name, raw in AXIOMS.findall(text):
        axioms = {universe_names.get(v.strip(), v.strip()) for v in raw.split(",")}
        require(not axioms - APPROVED, f"Unapproved axiom in {name} {axioms - APPROVED}")
        rows.append((name, ", ".join(sorted(axioms))))
    rows.extend((name, "none") for name in
                re.findall(r"^(?:info: (?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean:\d+:\d+: )?'([^'\n]+)' does not depend on any axioms$", text, re.M))
    return sorted(rows)


def axiom_check(text: str) -> None:
    reports = {name for name, _ in axiom_reports(text)}
    require(EXPECTED <= reports, f"Missing reports {sorted(EXPECTED - reports)}")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def closure(files: dict[str, Path], root: str) -> set[str]:
    seen, stack = set(), [root]
    while stack:
        name = stack.pop()
        if name in seen or name.split(".")[0] == "Mathlib":
            continue
        require(name in files, f"Unresolved project import {name}")
        seen.add(name)
        stack.extend(IMPORT.findall(files[name].read_text()))
    return seen


def source_inventory(tree: Path = PROJECT) -> dict[str, Path]:
    with (PAPER / "tests/lean/sources.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    tree = tree.resolve()
    inventory, used = {}, set()
    for row in rows:
        name = row["module"]
        require(name not in inventory, f"Duplicate module {name}")
        path = tree / row["path"]
        require(path.resolve() == path and path.is_relative_to(tree), f"Outside source {name}")
        require(sha(path) == row["sha256"], f"Source drift in {name}")
        require(path.as_posix().endswith("/" + name.replace(".", "/") + ".lean"), name)
        require(row["source"] == "Octahedral actions" and row["change"] == "article", name)
        content = path.read_text()
        source_check(name, content)
        naming_check(name, content)
        inventory[name] = path
    files = set()
    for folder, dirs, names in os.walk(tree):
        dirs[:] = [d for d in dirs if d != ".lake"]
        require(not any((Path(folder) / d).is_symlink() for d in dirs), f"Linked source in {folder}")
        files.update(Path(folder) / name for name in names if name.endswith(".lean"))
    require(files == set(inventory.values()) and len(files) == len(inventory) == 53,
            "Unindexed or missing Lean source")
    for root, expected in (("Klein", 51), ("Klein.All", 53)):
        graph = closure(inventory, root)
        require(len(graph) == expected, f"Wrong import count for {root}")
    print("Checked all 53 proof sources and both import closures.", flush=True)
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


def check_primary(expected, found):
    """All mandatory results in this edition return proofs."""
    need = {(name, "definition" if name in CONSTRUCTIONS else "theorem") for name in expected}
    missing = need - found
    require(not missing, f"Missing declaration or wrong kind: {sorted(missing)}")


def check_index(folder, expected, indexed):
    check_primary(expected, set(indexed.items()))
    totals = sum(k == "theorem" for k in indexed.values()), len(indexed)
    require(totals == INDEX_TOTALS[folder], f"Wrong proof count for {folder}: {totals}")


def validate_report(text: str, inventory: Path, modules: set[str]) -> None:
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    require(f"Project modules {len(modules)}\n" in text, "Incomplete project inventory")
    require(f"Project declarations {len(records)}\n" in text, "Incomplete declaration inventory")
    require(all(row["kind"] != "axiom" for row in records), "Project axiom")
    require({r["module"] for r in records} <= modules, "Wrong declaration owner")
    check_primary(EXPECTED, {(r["declaration"], r["kind"]) for r in records})
    require(set(re.findall("^Foundation (.*)$", text, re.M)) == APPROVED,
            "Unexpected or missing foundation in this project")
    require(set(re.findall(r"^Matched Init type and origin for (\S+)$", text, re.M)) == APPROVED,
            "Did not compare all three foundations with Init")


def diagnostics(text: str) -> str:
    """Record every accepted diagnostic at its source position, independent of job order."""
    require(not re.search(r"(?m)^(?:warning:|error:|.*: (?:error|warning):)|declaration uses '(?:sorry|admit)'", text),
            "Unexpected diagnostic or admission")
    return "source\tline\tcolumn\tcategory\n"


def build(work, dest, files, env):
    require(not (work / ".lake/build").exists(), "Project build directory must start empty")
    with measure(dest.parent, 'version') as note:
        version = run(["lean", "--version"], work, dest / "version.log", env)
        pin = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
        require(f"version {pin}," in version, "Compiler differs from the pinned toolchain")
        note.append(pin)
    with measure(dest.parent, 'build') as note:
        log = run(["lake", "build", "+Klein.All"], work, dest / "build.log", env)
        built = set(re.findall(r"\] Built (\S+) \(", log))
        require(set(files) <= built, f"Missing clean builds: {sorted(set(files) - built)[:5]}")
        note.append(f"{len(files)} modules")
    with measure(dest.parent, 'build_axioms') as note:
        axiom_check(log)
        require(READER <= {n for n, _ in axiom_reports(log)}, "Missing reader reports")
    with measure(dest.parent, 'diagnostics') as note:
        (dest / "diagnostics.tsv").write_text(diagnostics(log))
    with measure(dest.parent, 'objects') as note:
        validate_build(work, dest, files)
    with measure(dest.parent, 'controls') as note:
        controls = run(["lake", "env", sys.executable, "-B", str(CHECKS / "negative_tests.py")],
            work, dest / "controls.log", env)
        check_controls(controls)


def check_controls(controls):
    require("Rejected an unknown warning, an article warning and a proof admission." in controls and
            "Rejected 25 source patterns, four incorrect axiom lists and a malformed entry." in controls and
            "Positive control passed. All bad cases were rejected." in controls and
            "Rejected six altered mathematical statements." in controls and
            all(f"Rejected {case} for the intended type mismatch." in controls
                for case in ('Triple', 'Four', 'Six', 'Overlap', 'Lower', 'Upper')) and
            all(f"Rejected {case} for the intended reason" in controls
                for case in ("Clean", "Dependent", "Unused", "Admitted", "Native", "Runtime", "Part")),
            "Missing control completion record")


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
        "Klein": ("core", "Inspect.lean", EXPECTED),
        "Klein.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        check_index(folder, expected, indexed)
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
        require(indexed.items() <= terms, f"Missing declarations in {root}: {indexed.items() - terms}")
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
        require(f"replaying {root} with --fresh" in result, f"Missing fresh replay of {root}")
        note.append(root)
    print(f"{root} · {len(modules)} modules · {len(reports)} targets · fresh kernel exit 0", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] != ["--sources"] or len(sys.argv) > 3:
        raise SystemExit("Use --sources here or the article driver under src for the full run.")
    preflight(Path(sys.argv[2]), sys.modules[__name__]) if len(sys.argv) == 3 else source_inventory()
