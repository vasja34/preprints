import Klein
set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 180

#print Klein.ActionIso
#print axioms Klein.ActionIso
#check Klein.ActionIso.exact
#print axioms Klein.ActionIso.exact
#check Klein.ActionIso.faithful
#print axioms Klein.ActionIso.faithful
#check Klein.ActionIso.pair
#print axioms Klein.ActionIso.pair
#check Klein.ActionIso.primitive
#print axioms Klein.ActionIso.primitive
#check Klein.ActionIso.rc
#print axioms Klein.ActionIso.rc
#check Klein.ActionIso.symm
#print axioms Klein.ActionIso.symm
#check Klein.Circuit.miss
#print axioms Klein.Circuit.miss
#print Klein.Circuit.star
#print axioms Klein.Circuit.star
#check Klein.Circuit.two_outside
#print axioms Klein.Circuit.two_outside
#check Klein.Circuit.x_inj
#print axioms Klein.Circuit.x_inj
#print Klein.Conjugates
#print axioms Klein.Conjugates
#check Klein.Conjugates.coset_equivalent
#print axioms Klein.Conjugates.coset_equivalent
#print Klein.Conjugates.origin
#print axioms Klein.Conjugates.origin
#check Klein.Conjugates.stabilizer_origin
#print axioms Klein.Conjugates.stabilizer_origin
#check Klein.Conjugates.stated_action
#print axioms Klein.Conjugates.stated_action
#print Klein.DoubleFactor
#print axioms Klein.DoubleFactor
#print Klein.ExactFour
#print axioms Klein.ExactFour
#print Klein.ExactThree
#print axioms Klein.ExactThree
#print Klein.Factors
#print axioms Klein.Factors
#print Klein.Family.A
#print axioms Klein.Family.A
#print Klein.Family.Axis
#print axioms Klein.Family.Axis
#check Klein.Family.Axis.of_info
#print axioms Klein.Family.Axis.of_info
#print Klein.Family.B
#print axioms Klein.Family.B
#print Klein.Family.D
#print axioms Klein.Family.D
#check Klein.Family.Direction.distinct
#print axioms Klein.Family.Direction.distinct
#check Klein.Family.Direction.fixed
#print axioms Klein.Family.Direction.fixed
#print Klein.Family.Direction.move
#print axioms Klein.Family.Direction.move
#check Klein.Family.Direction.move_spec
#print axioms Klein.Family.Direction.move_spec
#check Klein.Family.Direction.ne
#print axioms Klein.Family.Direction.ne
#print Klein.Family.Direction.opposite
#print axioms Klein.Family.Direction.opposite
#print Klein.Family.Direction.rotate
#print axioms Klein.Family.Direction.rotate
#check Klein.Family.Direction.rotate_spec
#print axioms Klein.Family.Direction.rotate_spec
#check Klein.Family.Direction.unique
#print axioms Klein.Family.Direction.unique
#print Klein.Family.F
#print axioms Klein.Family.F
#print Klein.Family.FaceOK
#print axioms Klein.Family.FaceOK
#print Klein.Family.G
#print axioms Klein.Family.G
#print Klein.Family.H
#print axioms Klein.Family.H
#print Klein.Family.L
#print axioms Klein.Family.L
#print Klein.Family.M
#print axioms Klein.Family.M
#print Klein.Family.Meet
#print axioms Klein.Family.Meet
#check Klein.Family.Meet.last
#print axioms Klein.Family.Meet.last
#check Klein.Family.Meet.shift
#print axioms Klein.Family.Meet.shift
#check Klein.Family.Meet.swap
#print axioms Klein.Family.Meet.swap
#print Klein.Family.Q.E
#print axioms Klein.Family.Q.E
#print Klein.Family.Q.N
#print axioms Klein.Family.Q.N
#check Klein.Family.Q.N_E
#print axioms Klein.Family.Q.N_E
#check Klein.Family.Q.N_cj
#print axioms Klein.Family.Q.N_cj
#check Klein.Family.Q.N_prod
#print axioms Klein.Family.Q.N_prod
#check Klein.Family.Q.N_sc
#print axioms Klein.Family.Q.N_sc
#check Klein.Family.Q.anticommute
#print axioms Klein.Family.Q.anticommute
#print Klein.Family.Q.cj
#print axioms Klein.Family.Q.cj
#check Klein.Family.Q.cj_prod
#print axioms Klein.Family.Q.cj_prod
#check Klein.Family.Q.det
#print axioms Klein.Family.Q.det
#print Klein.Family.Q.dot
#print axioms Klein.Family.Q.dot
#check Klein.Family.Q.dot_comm
#print axioms Klein.Family.Q.dot_comm
#check Klein.Family.Q.dot_prod_l
#print axioms Klein.Family.Q.dot_prod_l
#check Klein.Family.Q.dot_prod_r
#print axioms Klein.Family.Q.dot_prod_r
#check Klein.Family.Q.dot_sc
#print axioms Klein.Family.Q.dot_sc
#print Klein.Family.Q.e
#print axioms Klein.Family.Q.e
#check Klein.Family.Q.e_prod
#print axioms Klein.Family.Q.e_prod
#print Klein.Family.Q.mat
#print axioms Klein.Family.Q.mat
#check Klein.Family.Q.mat_e
#print axioms Klein.Family.Q.mat_e
#check Klein.Family.Q.mat_inj
#print axioms Klein.Family.Q.mat_inj
#check Klein.Family.Q.mat_prod
#print axioms Klein.Family.Q.mat_prod
#check Klein.Family.Q.mat_sc
#print axioms Klein.Family.Q.mat_sc
#check Klein.Family.Q.mat_vec
#print axioms Klein.Family.Q.mat_vec
#check Klein.Family.Q.parallelogram
#print axioms Klein.Family.Q.parallelogram
#print Klein.Family.Q.plus
#print axioms Klein.Family.Q.plus
#check Klein.Family.Q.plus_comm
#print axioms Klein.Family.Q.plus_comm
#check Klein.Family.Q.plus_prod
#print axioms Klein.Family.Q.plus_prod
#print Klein.Family.Q.prod
#print axioms Klein.Family.Q.prod
#check Klein.Family.Q.prod_assoc
#print axioms Klein.Family.Q.prod_assoc
#check Klein.Family.Q.prod_cj
#print axioms Klein.Family.Q.prod_cj
#check Klein.Family.Q.prod_e
#print axioms Klein.Family.Q.prod_e
#check Klein.Family.Q.prod_plus
#print axioms Klein.Family.Q.prod_plus
#check Klein.Family.Q.prod_sc
#print axioms Klein.Family.Q.prod_sc
#check Klein.Family.Q.pure_square
#print axioms Klein.Family.Q.pure_square
#print Klein.Family.Q.red
#print axioms Klein.Family.Q.red
#check Klein.Family.Q.red_E
#print axioms Klein.Family.Q.red_E
#check Klein.Family.Q.red_N
#print axioms Klein.Family.Q.red_N
#check Klein.Family.Q.red_cj
#print axioms Klein.Family.Q.red_cj
#check Klein.Family.Q.red_dot
#print axioms Klein.Family.Q.red_dot
#check Klein.Family.Q.red_e
#print axioms Klein.Family.Q.red_e
#check Klein.Family.Q.red_prod
#print axioms Klein.Family.Q.red_prod
#check Klein.Family.Q.red_sc
#print axioms Klein.Family.Q.red_sc
#print Klein.Family.Q.sc
#print axioms Klein.Family.Q.sc
#check Klein.Family.Q.sc_mul
#print axioms Klein.Family.Q.sc_mul
#check Klein.Family.Q.sc_one
#print axioms Klein.Family.Q.sc_one
#check Klein.Family.Q.sc_prod
#print axioms Klein.Family.Q.sc_prod
#print Klein.Family.Q.tail
#print axioms Klein.Family.Q.tail
#check Klein.Family.Q.tail_norm
#print axioms Klein.Family.Q.tail_norm
#check Klein.Family.Q.tail_sc
#print axioms Klein.Family.Q.tail_sc
#check Klein.Family.Q.tail_self
#print axioms Klein.Family.Q.tail_self
#check Klein.Family.Q.trace_swap
#print axioms Klein.Family.Q.trace_swap
#print Klein.Family.Q.vec
#print axioms Klein.Family.Q.vec
#check Klein.Family.Q.vec_mat
#print axioms Klein.Family.Q.vec_mat
#check Klein.Family.Quad.geometry
#print axioms Klein.Family.Quad.geometry
#check Klein.Family.Quad.move_a
#print axioms Klein.Family.Quad.move_a
#check Klein.Family.Quad.move_b
#print axioms Klein.Family.Quad.move_b
#check Klein.Family.Quad.normal
#print axioms Klein.Family.Quad.normal
#check Klein.Family.Quad.pair
#print axioms Klein.Family.Quad.pair
#check Klein.Family.Quad.shift
#print axioms Klein.Family.Quad.shift
#check Klein.Family.Quad.swap_last
#print axioms Klein.Family.Quad.swap_last
#check Klein.Family.Record.admiss
#print axioms Klein.Family.Record.admiss
#check Klein.Family.Record.maybe
#print axioms Klein.Family.Record.maybe
#check Klein.Family.Record.maybe_six
#print axioms Klein.Family.Record.maybe_six
#print Klein.Family.Rep
#print axioms Klein.Family.Rep
#check Klein.Family.Rep.change
#print axioms Klein.Family.Rep.change
#check Klein.Family.Rep.inv
#print axioms Klein.Family.Rep.inv
#check Klein.Family.Rep.mul
#print axioms Klein.Family.Rep.mul
#check Klein.Family.Rep.ne
#print axioms Klein.Family.Rep.ne
#check Klein.Family.Rep.prop
#print axioms Klein.Family.Rep.prop
#check Klein.Family.Rep.rescale
#print axioms Klein.Family.Rep.rescale
#check Klein.Family.Rep.scale
#print axioms Klein.Family.Rep.scale
#check Klein.Family.Rep.unique
#print axioms Klein.Family.Rep.unique
#check Klein.Family.Rep.unscale
#print axioms Klein.Family.Rep.unscale
#print Klein.Family.Six
#print axioms Klein.Family.Six
#print Klein.Family.SquareCase
#print axioms Klein.Family.SquareCase
#print Klein.Family.T
#print axioms Klein.Family.T
#print Klein.Family.U
#print axioms Klein.Family.U
#print Klein.Family.UnitAxis
#print axioms Klein.Family.UnitAxis
#check Klein.Family.UnitAxis.conj
#print axioms Klein.Family.UnitAxis.conj
#print Klein.Family.V
#print axioms Klein.Family.V
#print Klein.Family.W
#print axioms Klein.Family.W
#print Klein.Family.X
#print axioms Klein.Family.X
#print Klein.Family.Z
#print axioms Klein.Family.Z
#print Klein.Family.act
#print axioms Klein.Family.act
#check Klein.Family.act_axis
#print axioms Klein.Family.act_axis
#check Klein.Family.act_ok
#print axioms Klein.Family.act_ok
#print Klein.Family.admissible
#print axioms Klein.Family.admissible
#check Klein.Family.agree_at
#print axioms Klein.Family.agree_at
#check Klein.Family.align
#print axioms Klein.Family.align
#check Klein.Family.align_embedding
#print axioms Klein.Family.align_embedding
#print Klein.Family.allow
#print axioms Klein.Family.allow
#print Klein.Family.alt
#print axioms Klein.Family.alt
#print Klein.Family.apart
#print axioms Klein.Family.apart
#print Klein.Family.atPoint
#print axioms Klein.Family.atPoint
#print Klein.Family.away
#print axioms Klein.Family.away
#check Klein.Family.axes_normalizer
#print axioms Klein.Family.axes_normalizer
#check Klein.Family.axis_info
#print axioms Klein.Family.axis_info
#check Klein.Family.axis_nontrivial
#print axioms Klein.Family.axis_nontrivial
#check Klein.Family.axis_of_product
#print axioms Klein.Family.axis_of_product
#check Klein.Family.axis_square
#print axioms Klein.Family.axis_square
#print Klein.Family.base
#print axioms Klein.Family.base
#check Klein.Family.basis_sq
#print axioms Klein.Family.basis_sq
#print Klein.Family.batch
#print axioms Klein.Family.batch
#print Klein.Family.candidate
#print axioms Klein.Family.candidate
#check Klein.Family.card_H
#print axioms Klein.Family.card_H
#check Klein.Family.card_group
#print axioms Klein.Family.card_group
#check Klein.Family.cast_D
#print axioms Klein.Family.cast_D
#check Klein.Family.cast_edge
#print axioms Klein.Family.cast_edge
#check Klein.Family.cast_gcd_zero
#print axioms Klein.Family.cast_gcd_zero
#check Klein.Family.cast_minor
#print axioms Klein.Family.cast_minor
#check Klein.Family.cast_plane
#print axioms Klein.Family.cast_plane
#check Klein.Family.cast_recover
#print axioms Klein.Family.cast_recover
#check Klein.Family.central
#print axioms Klein.Family.central
#check Klein.Family.central_exponent
#print axioms Klein.Family.central_exponent
#print Klein.Family.cert
#print axioms Klein.Family.cert
#check Klein.Family.char_free
#print axioms Klein.Family.char_free
#check Klein.Family.checked
#print axioms Klein.Family.checked
#check Klein.Family.choose_reflection
#print axioms Klein.Family.choose_reflection
#print Klein.Family.classes
#print axioms Klein.Family.classes
#check Klein.Family.comm1
#print axioms Klein.Family.comm1
#check Klein.Family.comm2
#print axioms Klein.Family.comm2
#check Klein.Family.config_circuit
#print axioms Klein.Family.config_circuit
#check Klein.Family.congruence
#print axioms Klein.Family.congruence
#check Klein.Family.conjugacy
#print axioms Klein.Family.conjugacy
#check Klein.Family.consequence
#print axioms Klein.Family.consequence
#check Klein.Family.count_two
#print axioms Klein.Family.count_two
#check Klein.Family.cov_lo
#print axioms Klein.Family.cov_lo
#check Klein.Family.cov_open
#print axioms Klein.Family.cov_open
#check Klein.Family.cov_sl
#print axioms Klein.Family.cov_sl
#check Klein.Family.cov_square
#print axioms Klein.Family.cov_square
#check Klein.Family.cov_up
#print axioms Klein.Family.cov_up
#print Klein.Family.covered
#print axioms Klein.Family.covered
#check Klein.Family.covered.mul
#print axioms Klein.Family.covered.mul
#check Klein.Family.covered_of_pow
#print axioms Klein.Family.covered_of_pow
#check Klein.Family.criterion
#print axioms Klein.Family.criterion
#check Klein.Family.criterion_four
#print axioms Klein.Family.criterion_four
#check Klein.Family.decomposition
#print axioms Klein.Family.decomposition
#check Klein.Family.different
#print axioms Klein.Family.different
#check Klein.Family.discriminant
#print axioms Klein.Family.discriminant
#print Klein.Family.edge
#print axioms Klein.Family.edge
#check Klein.Family.edge_covariant
#print axioms Klein.Family.edge_covariant
#check Klein.Family.eight
#print axioms Klein.Family.eight
#check Klein.Family.eight_not_square
#print axioms Klein.Family.eight_not_square
#print Klein.Family.el
#print axioms Klein.Family.el
#check Klein.Family.el_inj
#print axioms Klein.Family.el_inj
#check Klein.Family.el_zero
#print axioms Klein.Family.el_zero
#print Klein.Family.eligible
#print axioms Klein.Family.eligible
#print Klein.Family.entries
#print axioms Klein.Family.entries
#check Klein.Family.entry_table
#print axioms Klein.Family.entry_table
#print Klein.Family.ev
#print axioms Klein.Family.ev
#check Klein.Family.ev_N
#print axioms Klein.Family.ev_N
#check Klein.Family.ev_cj
#print axioms Klein.Family.ev_cj
#check Klein.Family.ev_prod
#print axioms Klein.Family.ev_prod
#check Klein.Family.ev_root
#print axioms Klein.Family.ev_root
#check Klein.Family.ev_sc
#print axioms Klein.Family.ev_sc
#check Klein.Family.eval_nonzero
#print axioms Klein.Family.eval_nonzero
#check Klein.Family.exact_three_of_no_roots
#print axioms Klein.Family.exact_three_of_no_roots
#print Klein.Family.excluded
#print axioms Klein.Family.excluded
#check Klein.Family.face_table
#print axioms Klein.Family.face_table
#check Klein.Family.factor_step
#print axioms Klein.Family.factor_step
#check Klein.Family.faithful
#print axioms Klein.Family.faithful
#check Klein.Family.family_bounds
#print axioms Klein.Family.family_bounds
#check Klein.Family.first_possible
#print axioms Klein.Family.first_possible
#print Klein.Family.five
#print axioms Klein.Family.five
#check Klein.Family.five_ok
#print axioms Klein.Family.five_ok
#check Klein.Family.fix_at
#print axioms Klein.Family.fix_at
#check Klein.Family.fix_base
#print axioms Klein.Family.fix_base
#check Klein.Family.forbidden_common
#print axioms Klein.Family.forbidden_common
#check Klein.Family.forbidden_in_H
#print axioms Klein.Family.forbidden_in_H
#check Klein.Family.four
#print axioms Klein.Family.four
#print Klein.Family.gcdList
#print axioms Klein.Family.gcdList
#check Klein.Family.gl_mat
#print axioms Klein.Family.gl_mat
#check Klein.Family.hole_quad
#print axioms Klein.Family.hole_quad
#check Klein.Family.illegal_choice
#print axioms Klein.Family.illegal_choice
#check Klein.Family.image_axis
#print axioms Klein.Family.image_axis
#print Klein.Family.intEdge
#print axioms Klein.Family.intEdge
#print Klein.Family.intMinor
#print axioms Klein.Family.intMinor
#print Klein.Family.intStamp
#print axioms Klein.Family.intStamp
#check Klein.Family.int_eq
#print axioms Klein.Family.int_eq
#check Klein.Family.integer_table
#print axioms Klein.Family.integer_table
#check Klein.Family.inv_ok
#print axioms Klein.Family.inv_ok
#check Klein.Family.isotropic_order
#print axioms Klein.Family.isotropic_order
#print Klein.Family.label
#print axioms Klein.Family.label
#check Klein.Family.label_bij
#print axioms Klein.Family.label_bij
#print Klein.Family.lift
#print axioms Klein.Family.lift
#check Klein.Family.lift_N
#print axioms Klein.Family.lift_N
#check Klein.Family.lift_configuration
#print axioms Klein.Family.lift_configuration
#check Klein.Family.lift_dot
#print axioms Klein.Family.lift_dot
#check Klein.Family.line_mul
#print axioms Klein.Family.line_mul
#print Klein.Family.lo
#print axioms Klein.Family.lo
#check Klein.Family.lo_add
#print axioms Klein.Family.lo_add
#check Klein.Family.lo_zero
#print axioms Klein.Family.lo_zero
#check Klein.Family.local_table
#print axioms Klein.Family.local_table
#check Klein.Family.lower
#print axioms Klein.Family.lower
#print Klein.Family.mask
#print axioms Klein.Family.mask
#print Klein.Family.matchLine
#print axioms Klein.Family.matchLine
#check Klein.Family.matched
#print axioms Klein.Family.matched
#check Klein.Family.maximal
#print axioms Klein.Family.maximal
#print Klein.Family.maybeEq
#print axioms Klein.Family.maybeEq
#print Klein.Family.maybeSix
#print axioms Klein.Family.maybeSix
#check Klein.Family.maybe_of_eq
#print axioms Klein.Family.maybe_of_eq
#check Klein.Family.mem_base
#print axioms Klein.Family.mem_base
#print Klein.Family.minor
#print axioms Klein.Family.minor
#print Klein.Family.minorList
#print axioms Klein.Family.minorList
#check Klein.Family.minor_covariant
#print axioms Klein.Family.minor_covariant
#print Klein.Family.minus_seven
#print axioms Klein.Family.minus_seven
#check Klein.Family.minus_seven_ok
#print axioms Klein.Family.minus_seven_ok
#check Klein.Family.move_axes
#print axioms Klein.Family.move_axes
#check Klein.Family.moves
#print axioms Klein.Family.moves
#check Klein.Family.must_be_six
#print axioms Klein.Family.must_be_six
#check Klein.Family.neg_eq_imp
#print axioms Klein.Family.neg_eq_imp
#check Klein.Family.neq48
#print axioms Klein.Family.neq48
#check Klein.Family.no_excluded
#print axioms Klein.Family.no_excluded
#check Klein.Family.no_large_normal
#print axioms Klein.Family.no_large_normal
#check Klein.Family.no_quad
#print axioms Klein.Family.no_quad
#check Klein.Family.no_small_orbit
#print axioms Klein.Family.no_small_orbit
#check Klein.Family.no_two
#print axioms Klein.Family.no_two
#check Klein.Family.nonsquare_two
#print axioms Klein.Family.nonsquare_two
#check Klein.Family.nontrivialX
#print axioms Klein.Family.nontrivialX
#check Klein.Family.norm_conj
#print axioms Klein.Family.norm_conj
#check Klein.Family.norm_sign
#print axioms Klein.Family.norm_sign
#check Klein.Family.norm_zero_eval
#print axioms Klein.Family.norm_zero_eval
#check Klein.Family.normalize_tail
#print axioms Klein.Family.normalize_tail
#check Klein.Family.normalized_embedding
#print axioms Klein.Family.normalized_embedding
#check Klein.Family.normalizer_s4
#print axioms Klein.Family.normalizer_s4
#check Klein.Family.not_three_if_square
#print axioms Klein.Family.not_three_if_square
#print Klein.Family.obstruction
#print axioms Klein.Family.obstruction
#print Klein.Family.octahedral
#print axioms Klein.Family.octahedral
#print Klein.Family.onList
#print axioms Klein.Family.onList
#check Klein.Family.outside
#print axioms Klein.Family.outside
#check Klein.Family.overlap
#print axioms Klein.Family.overlap
#check Klein.Family.pair_table
#print axioms Klein.Family.pair_table
#check Klein.Family.parallel
#print axioms Klein.Family.parallel
#print Klein.Family.passes
#print axioms Klein.Family.passes
#print Klein.Family.perp
#print axioms Klein.Family.perp
#print Klein.Family.pick
#print axioms Klein.Family.pick
#print Klein.Family.plane
#print axioms Klein.Family.plane
#check Klein.Family.possible_dot
#print axioms Klein.Family.possible_dot
#check Klein.Family.possible_pair
#print axioms Klein.Family.possible_pair
#check Klein.Family.preserve
#print axioms Klein.Family.preserve
#check Klein.Family.prime_classes
#print axioms Klein.Family.prime_classes
#check Klein.Family.primitive
#print axioms Klein.Family.primitive
#check Klein.Family.primitivity
#print axioms Klein.Family.primitivity
#print Klein.Family.project
#print axioms Klein.Family.project
#check Klein.Family.pure_lift
#print axioms Klein.Family.pure_lift
#print Klein.Family.qi
#print axioms Klein.Family.qi
#print Klein.Family.qj
#print axioms Klein.Family.qj
#print Klein.Family.qk
#print axioms Klein.Family.qk
#print Klein.Family.reachable
#print axioms Klein.Family.reachable
#check Klein.Family.reachable_fixes
#print axioms Klein.Family.reachable_fixes
#print Klein.Family.recover
#print axioms Klein.Family.recover
#check Klein.Family.recovers
#print axioms Klein.Family.recovers
#check Klein.Family.reflect
#print axioms Klein.Family.reflect
#check Klein.Family.rep_E
#print axioms Klein.Family.rep_E
#check Klein.Family.rep_all
#print axioms Klein.Family.rep_all
#check Klein.Family.rep_at
#print axioms Klein.Family.rep_at
#check Klein.Family.rep_el
#print axioms Klein.Family.rep_el
#check Klein.Family.rep_exists
#print axioms Klein.Family.rep_exists
#check Klein.Family.rep_from_norm
#print axioms Klein.Family.rep_from_norm
#check Klein.Family.rep_one
#print axioms Klein.Family.rep_one
#check Klein.Family.rep_project
#print axioms Klein.Family.rep_project
#check Klein.Family.rep_zroot
#print axioms Klein.Family.rep_zroot
#check Klein.Family.residue_five
#print axioms Klein.Family.residue_five
#check Klein.Family.residue_minus_seven
#print axioms Klein.Family.residue_minus_seven
#check Klein.Family.residue_table
#print axioms Klein.Family.residue_table
#check Klein.Family.residue_three
#print axioms Klein.Family.residue_three
#check Klein.Family.ri
#print axioms Klein.Family.ri
#check Klein.Family.rigid
#print axioms Klein.Family.rigid
#check Klein.Family.rj
#print axioms Klein.Family.rj
#check Klein.Family.rk
#print axioms Klein.Family.rk
#print Klein.Family.root
#print axioms Klein.Family.root
#print Klein.Family.rootPair
#print axioms Klein.Family.rootPair
#check Klein.Family.root_from_multiple
#print axioms Klein.Family.root_from_multiple
#check Klein.Family.root_ne
#print axioms Klein.Family.root_ne
#check Klein.Family.root_norm
#print axioms Klein.Family.root_norm
#check Klein.Family.rt
#print axioms Klein.Family.rt
#check Klein.Family.ru
#print axioms Klein.Family.ru
#check Klein.Family.same_cosets
#print axioms Klein.Family.same_cosets
#check Klein.Family.scalar_mul
#print axioms Klein.Family.scalar_mul
#check Klein.Family.self_normalizing
#print axioms Klein.Family.self_normalizing
#print Klein.Family.shortEdge
#print axioms Klein.Family.shortEdge
#check Klein.Family.sign_of_commute
#print axioms Klein.Family.sign_of_commute
#check Klein.Family.six_rep
#print axioms Klein.Family.six_rep
#check Klein.Family.six_shift
#print axioms Klein.Family.six_shift
#print Klein.Family.small
#print axioms Klein.Family.small
#check Klein.Family.small_index
#print axioms Klein.Family.small_index
#check Klein.Family.small_mem
#print axioms Klein.Family.small_mem
#print Klein.Family.smooth
#print axioms Klein.Family.smooth
#check Klein.Family.smooth_mul
#print axioms Klein.Family.smooth_mul
#check Klein.Family.smooth_ne
#print axioms Klein.Family.smooth_ne
#print Klein.Family.special
#print axioms Klein.Family.special
#check Klein.Family.special_size
#print axioms Klein.Family.special_size
#check Klein.Family.square_obstruction
#print axioms Klein.Family.square_obstruction
#print Klein.Family.stamp
#print axioms Klein.Family.stamp
#check Klein.Family.stamp.lift_ok
#print axioms Klein.Family.stamp.lift_ok
#check Klein.Family.standard_ne
#print axioms Klein.Family.standard_ne
#check Klein.Family.standard_of_quad
#print axioms Klein.Family.standard_of_quad
#print Klein.Family.std
#print axioms Klein.Family.std
#check Klein.Family.sum_sizes
#print axioms Klein.Family.sum_sizes
#print Klein.Family.t
#print axioms Klein.Family.t
#check Klein.Family.table
#print axioms Klein.Family.table
#check Klein.Family.tail_comm
#print axioms Klein.Family.tail_comm
#print Klein.Family.three
#print axioms Klein.Family.three
#check Klein.Family.three_ok
#print axioms Klein.Family.three_ok
#check Klein.Family.three_sizes
#print axioms Klein.Family.three_sizes
#check Klein.Family.times_ok
#print axioms Klein.Family.times_ok
#print Klein.Family.tiny
#print axioms Klein.Family.tiny
#check Klein.Family.tiny_down
#print axioms Klein.Family.tiny_down
#check Klein.Family.top_of_char
#print axioms Klein.Family.top_of_char
#check Klein.Family.torsion_in
#print axioms Klein.Family.torsion_in
#print Klein.Family.tri
#print axioms Klein.Family.tri
#check Klein.Family.two
#print axioms Klein.Family.two
#check Klein.Family.two_fixed
#print axioms Klein.Family.two_fixed
#check Klein.Family.two_fixed_directions
#print axioms Klein.Family.two_fixed_directions
#check Klein.Family.two_nonsquares
#print axioms Klein.Family.two_nonsquares
#check Klein.Family.two_not_square
#print axioms Klein.Family.two_not_square
#check Klein.Family.two_sizes
#print axioms Klein.Family.two_sizes
#print Klein.Family.u
#print axioms Klein.Family.u
#check Klein.Family.unequal_norm
#print axioms Klein.Family.unequal_norm
#print Klein.Family.unip
#print axioms Klein.Family.unip
#check Klein.Family.unique_axes
#print axioms Klein.Family.unique_axes
#print Klein.Family.up
#print axioms Klein.Family.up
#check Klein.Family.up_add
#print axioms Klein.Family.up_add
#check Klein.Family.up_zero
#print axioms Klein.Family.up_zero
#check Klein.Family.upper
#print axioms Klein.Family.upper
#check Klein.Family.upper_four
#print axioms Klein.Family.upper_four
#print Klein.Family.valid
#print axioms Klein.Family.valid
#print Klein.Family.values
#print axioms Klein.Family.values
#print Klein.Family.vecDot
#print axioms Klein.Family.vecDot
#print Klein.Family.verify
#print axioms Klein.Family.verify
#print Klein.Family.vol
#print axioms Klein.Family.vol
#print Klein.Family.zapart
#print axioms Klein.Family.zapart
#check Klein.Family.zdifferent
#print axioms Klein.Family.zdifferent
#print Klein.Family.zin
#print axioms Klein.Family.zin
#check Klein.Family.zin_mem
#print axioms Klein.Family.zin_mem
#print Klein.Family.zmatch
#print axioms Klein.Family.zmatch
#check Klein.Family.zmatched
#print axioms Klein.Family.zmatched
#print Klein.Family.zminors
#print axioms Klein.Family.zminors
#print Klein.Family.zout
#print axioms Klein.Family.zout
#check Klein.Family.zout_not
#print axioms Klein.Family.zout_not
#print Klein.Family.zpick
#print axioms Klein.Family.zpick
#print Klein.Family.zroot
#print axioms Klein.Family.zroot
#check Klein.Hole.g_inj
#print axioms Klein.Hole.g_inj
#check Klein.Hole.outside
#print axioms Klein.Hole.outside
#check Klein.Hole.spare
#print axioms Klein.Hole.spare
#check Klein.Hole.two_matches
#print axioms Klein.Hole.two_matches
#check Klein.Hole.x_inj
#print axioms Klein.Hole.x_inj
#check Klein.Hole.y_inj
#print axioms Klein.Hole.y_inj
#print Klein.Hudson742
#print axioms Klein.Hudson742
#print Klein.Inside
#print axioms Klein.Inside
#print Klein.Interpolates
#print axioms Klein.Interpolates
#check Klein.Interpolates.sufficient
#print axioms Klein.Interpolates.sufficient
#print Klein.Local
#print axioms Klein.Local
#check Klein.Local.smaller
#print axioms Klein.Local.smaller
#print Klein.Oct.D
#print axioms Klein.Oct.D
#print Klein.Oct.F
#print axioms Klein.Oct.F
#print Klein.Oct.FaceOK
#print axioms Klein.Oct.FaceOK
#print Klein.Oct.G
#print axioms Klein.Oct.G
#print Klein.Oct.H
#print axioms Klein.Oct.H
#print Klein.Oct.I
#print axioms Klein.Oct.I
#print Klein.Oct.L
#print axioms Klein.Oct.L
#print Klein.Oct.M
#print axioms Klein.Oct.M
#print Klein.Oct.Meet
#print axioms Klein.Oct.Meet
#check Klein.Oct.Meet.last
#print axioms Klein.Oct.Meet.last
#check Klein.Oct.Meet.shift
#print axioms Klein.Oct.Meet.shift
#check Klein.Oct.Meet.swap
#print axioms Klein.Oct.Meet.swap
#print Klein.Oct.P
#print axioms Klein.Oct.P
#check Klein.Oct.P_bij
#print axioms Klein.Oct.P_bij
#check Klein.Oct.P_mul
#print axioms Klein.Oct.P_mul
#check Klein.Oct.Quad.geometry
#print axioms Klein.Oct.Quad.geometry
#check Klein.Oct.Quad.move_a
#print axioms Klein.Oct.Quad.move_a
#check Klein.Oct.Quad.move_b
#print axioms Klein.Oct.Quad.move_b
#check Klein.Oct.Quad.normal
#print axioms Klein.Oct.Quad.normal
#check Klein.Oct.Quad.pair
#print axioms Klein.Oct.Quad.pair
#check Klein.Oct.Quad.shift
#print axioms Klein.Oct.Quad.shift
#check Klein.Oct.Quad.swap_last
#print axioms Klein.Oct.Quad.swap_last
#print Klein.Oct.Rep
#print axioms Klein.Oct.Rep
#check Klein.Oct.Rep.change
#print axioms Klein.Oct.Rep.change
#check Klein.Oct.Rep.inv
#print axioms Klein.Oct.Rep.inv
#check Klein.Oct.Rep.mul
#print axioms Klein.Oct.Rep.mul
#check Klein.Oct.Rep.ne
#print axioms Klein.Oct.Rep.ne
#check Klein.Oct.Rep.rescale
#print axioms Klein.Oct.Rep.rescale
#check Klein.Oct.Rep.scale
#print axioms Klein.Oct.Rep.scale
#check Klein.Oct.Rep.unique
#print axioms Klein.Oct.Rep.unique
#check Klein.Oct.Rep.unscale
#print axioms Klein.Oct.Rep.unscale
#print Klein.Oct.S
#print axioms Klein.Oct.S
#print Klein.Oct.Six
#print axioms Klein.Oct.Six
#print Klein.Oct.T
#print axioms Klein.Oct.T
#print Klein.Oct.U
#print axioms Klein.Oct.U
#print Klein.Oct.V.E
#print axioms Klein.Oct.V.E
#print Klein.Oct.V.N
#print axioms Klein.Oct.V.N
#check Klein.Oct.V.N_prod
#print axioms Klein.Oct.V.N_prod
#check Klein.Oct.V.N_sc
#print axioms Klein.Oct.V.N_sc
#print Klein.Oct.V.add
#print axioms Klein.Oct.V.add
#print Klein.Oct.V.cj
#print axioms Klein.Oct.V.cj
#check Klein.Oct.V.cj_prod
#print axioms Klein.Oct.V.cj_prod
#check Klein.Oct.V.det
#print axioms Klein.Oct.V.det
#print Klein.Oct.V.dot
#print axioms Klein.Oct.V.dot
#check Klein.Oct.V.dot_comm
#print axioms Klein.Oct.V.dot_comm
#check Klein.Oct.V.dot_prod_l
#print axioms Klein.Oct.V.dot_prod_l
#check Klein.Oct.V.dot_prod_r
#print axioms Klein.Oct.V.dot_prod_r
#check Klein.Oct.V.dot_sc
#print axioms Klein.Oct.V.dot_sc
#print Klein.Oct.V.e
#print axioms Klein.Oct.V.e
#check Klein.Oct.V.e_prod
#print axioms Klein.Oct.V.e_prod
#check Klein.Oct.V.eighty
#print axioms Klein.Oct.V.eighty
#print Klein.Oct.V.mat
#print axioms Klein.Oct.V.mat
#check Klein.Oct.V.mat_e
#print axioms Klein.Oct.V.mat_e
#check Klein.Oct.V.mat_inj
#print axioms Klein.Oct.V.mat_inj
#check Klein.Oct.V.mat_prod
#print axioms Klein.Oct.V.mat_prod
#check Klein.Oct.V.mat_sc
#print axioms Klein.Oct.V.mat_sc
#check Klein.Oct.V.mat_vec
#print axioms Klein.Oct.V.mat_vec
#check Klein.Oct.V.omega_sq
#print axioms Klein.Oct.V.omega_sq
#print Klein.Oct.V.prod
#print axioms Klein.Oct.V.prod
#check Klein.Oct.V.prod_e
#print axioms Klein.Oct.V.prod_e
#print Klein.Oct.V.sc
#print axioms Klein.Oct.V.sc
#check Klein.Oct.V.sc_mul
#print axioms Klein.Oct.V.sc_mul
#check Klein.Oct.V.sc_one
#print axioms Klein.Oct.V.sc_one
#check Klein.Oct.V.two
#print axioms Klein.Oct.V.two
#print Klein.Oct.V.vec
#print axioms Klein.Oct.V.vec
#check Klein.Oct.V.vec_mat
#print axioms Klein.Oct.V.vec_mat
#print Klein.Oct.X
#print axioms Klein.Oct.X
#print Klein.Oct.admissible
#print axioms Klein.Oct.admissible
#check Klein.Oct.admissible_of_face
#print axioms Klein.Oct.admissible_of_face
#print Klein.Oct.allI
#print axioms Klein.Oct.allI
#check Klein.Oct.all_iff
#print axioms Klein.Oct.all_iff
#print Klein.Oct.alt
#print axioms Klein.Oct.alt
#print Klein.Oct.base
#print axioms Klein.Oct.base
#print Klein.Oct.batch
#print axioms Klein.Oct.batch
#print Klein.Oct.candidate
#print axioms Klein.Oct.candidate
#check Klein.Oct.card_H
#print axioms Klein.Oct.card_H
#check Klein.Oct.card_group
#print axioms Klein.Oct.card_group
#check Klein.Oct.central_square
#print axioms Klein.Oct.central_square
#print Klein.Oct.cert
#print axioms Klein.Oct.cert
#check Klein.Oct.checked
#print axioms Klein.Oct.checked
#check Klein.Oct.comm1
#print axioms Klein.Oct.comm1
#check Klein.Oct.comm2
#print axioms Klein.Oct.comm2
#check Klein.Oct.comm_cyclic
#print axioms Klein.Oct.comm_cyclic
#check Klein.Oct.conjugacy_bridge
#print axioms Klein.Oct.conjugacy_bridge
#check Klein.Oct.conjugate_exact
#print axioms Klein.Oct.conjugate_exact
#check Klein.Oct.degree
#print axioms Klein.Oct.degree
#check Klein.Oct.discriminant
#print axioms Klein.Oct.discriminant
#print Klein.Oct.edge
#print axioms Klein.Oct.edge
#check Klein.Oct.edge_covariant
#print axioms Klein.Oct.edge_covariant
#print Klein.Oct.el
#print axioms Klein.Oct.el
#check Klein.Oct.el_inj
#print axioms Klein.Oct.el_inj
#check Klein.Oct.el_zero
#print axioms Klein.Oct.el_zero
#print Klein.Oct.eligible
#print axioms Klein.Oct.eligible
#print Klein.Oct.entries
#print axioms Klein.Oct.entries
#check Klein.Oct.exact_three
#print axioms Klein.Oct.exact_three
#check Klein.Oct.exclude
#print axioms Klein.Oct.exclude
#print Klein.Oct.excluded
#print axioms Klein.Oct.excluded
#check Klein.Oct.faithful
#print axioms Klein.Oct.faithful
#check Klein.Oct.fix_base
#print axioms Klein.Oct.fix_base
#check Klein.Oct.full_statement
#print axioms Klein.Oct.full_statement
#check Klein.Oct.gl_mat
#print axioms Klein.Oct.gl_mat
#check Klein.Oct.hole_quad
#print axioms Klein.Oct.hole_quad
#check Klein.Oct.illegal_choice
#print axioms Klein.Oct.illegal_choice
#print Klein.Oct.invI
#print axioms Klein.Oct.invI
#check Klein.Oct.inv_ok
#print axioms Klein.Oct.inv_ok
#print Klein.Oct.label
#print axioms Klein.Oct.label
#check Klein.Oct.label_bij
#print axioms Klein.Oct.label_bij
#check Klein.Oct.left_inv
#print axioms Klein.Oct.left_inv
#print Klein.Oct.lift
#print axioms Klein.Oct.lift
#check Klein.Oct.lift_N
#print axioms Klein.Oct.lift_N
#check Klein.Oct.lift_dot
#print axioms Klein.Oct.lift_dot
#check Klein.Oct.local_table
#print axioms Klein.Oct.local_table
#check Klein.Oct.lower
#print axioms Klein.Oct.lower
#check Klein.Oct.maximal
#print axioms Klein.Oct.maximal
#check Klein.Oct.mem_base
#print axioms Klein.Oct.mem_base
#print Klein.Oct.minor
#print axioms Klein.Oct.minor
#check Klein.Oct.minor_covariant
#print axioms Klein.Oct.minor_covariant
#check Klein.Oct.moves
#print axioms Klein.Oct.moves
#check Klein.Oct.must_be_six
#print axioms Klein.Oct.must_be_six
#check Klein.Oct.neg_eq_imp
#print axioms Klein.Oct.neg_eq_imp
#check Klein.Oct.no_excluded
#print axioms Klein.Oct.no_excluded
#check Klein.Oct.no_large_normal
#print axioms Klein.Oct.no_large_normal
#check Klein.Oct.no_quad
#print axioms Klein.Oct.no_quad
#check Klein.Oct.nonsquare_two
#print axioms Klein.Oct.nonsquare_two
#print Klein.Oct.octahedral
#print axioms Klein.Oct.octahedral
#print Klein.Oct.onList
#print axioms Klein.Oct.onList
#check Klein.Oct.onList_iff
#print axioms Klein.Oct.onList_iff
#check Klein.Oct.overlap
#print axioms Klein.Oct.overlap
#print Klein.Oct.perm
#print axioms Klein.Oct.perm
#print Klein.Oct.perp
#print axioms Klein.Oct.perp
#print Klein.Oct.pick
#print axioms Klein.Oct.pick
#check Klein.Oct.pick_nonzero
#print axioms Klein.Oct.pick_nonzero
#print Klein.Oct.plane
#print axioms Klein.Oct.plane
#check Klein.Oct.possible
#print axioms Klein.Oct.possible
#check Klein.Oct.primitive
#print axioms Klein.Oct.primitive
#print Klein.Oct.project
#print axioms Klein.Oct.project
#print Klein.Oct.recover
#print axioms Klein.Oct.recover
#check Klein.Oct.recovers
#print axioms Klein.Oct.recovers
#check Klein.Oct.rep_E
#print axioms Klein.Oct.rep_E
#check Klein.Oct.rep_all
#print axioms Klein.Oct.rep_all
#check Klein.Oct.rep_el
#print axioms Klein.Oct.rep_el
#check Klein.Oct.rep_one
#print axioms Klein.Oct.rep_one
#check Klein.Oct.rep_project
#print axioms Klein.Oct.rep_project
#print Klein.Oct.root
#print axioms Klein.Oct.root
#print Klein.Oct.rootPair
#print axioms Klein.Oct.rootPair
#check Klein.Oct.root_ne
#print axioms Klein.Oct.root_ne
#check Klein.Oct.root_norm
#print axioms Klein.Oct.root_norm
#check Klein.Oct.rt
#print axioms Klein.Oct.rt
#check Klein.Oct.ru
#print axioms Klein.Oct.ru
#print Klein.Oct.same
#print axioms Klein.Oct.same
#check Klein.Oct.same_iff
#print axioms Klein.Oct.same_iff
#check Klein.Oct.scalar_mul
#print axioms Klein.Oct.scalar_mul
#check Klein.Oct.self_normalizing
#print axioms Klein.Oct.self_normalizing
#print Klein.Oct.shortEdge
#print axioms Klein.Oct.shortEdge
#check Klein.Oct.shortEdge.values_exist
#print axioms Klein.Oct.shortEdge.values_exist
#check Klein.Oct.sign_of_commute
#print axioms Klein.Oct.sign_of_commute
#check Klein.Oct.six_iff
#print axioms Klein.Oct.six_iff
#check Klein.Oct.six_rep
#print axioms Klein.Oct.six_rep
#check Klein.Oct.six_shift
#print axioms Klein.Oct.six_shift
#print Klein.Oct.small
#print axioms Klein.Oct.small
#check Klein.Oct.small_mem
#print axioms Klein.Oct.small_mem
#check Klein.Oct.sound
#print axioms Klein.Oct.sound
#print Klein.Oct.special
#print axioms Klein.Oct.special
#check Klein.Oct.split_factor
#print axioms Klein.Oct.split_factor
#print Klein.Oct.stamp
#print axioms Klein.Oct.stamp
#check Klein.Oct.stamp.lift_ok
#print axioms Klein.Oct.stamp.lift_ok
#print Klein.Oct.standard
#print axioms Klein.Oct.standard
#check Klein.Oct.standard_of_quad
#print axioms Klein.Oct.standard_of_quad
#print Klein.Oct.t
#print axioms Klein.Oct.t
#check Klein.Oct.table
#print axioms Klein.Oct.table
#print Klein.Oct.times
#print axioms Klein.Oct.times
#check Klein.Oct.times_ok
#print axioms Klein.Oct.times_ok
#print Klein.Oct.tiny
#print axioms Klein.Oct.tiny
#check Klein.Oct.tiny_down
#print axioms Klein.Oct.tiny_down
#print Klein.Oct.tri
#print axioms Klein.Oct.tri
#check Klein.Oct.two_fixed
#print axioms Klein.Oct.two_fixed
#print Klein.Oct.u
#print axioms Klein.Oct.u
#check Klein.Oct.unequal_norm
#print axioms Klein.Oct.unequal_norm
#print Klein.Oct.uniqueCount
#print axioms Klein.Oct.uniqueCount
#check Klein.Oct.upper
#print axioms Klein.Oct.upper
#check Klein.Oct.value_list
#print axioms Klein.Oct.value_list
#print Klein.Oct.values
#print axioms Klein.Oct.values
#print Klein.Oct.vecDot
#print axioms Klein.Oct.vecDot
#print Klein.Oct.verify
#print axioms Klein.Oct.verify
#print Klein.Oct.vol
#print axioms Klein.Oct.vol
#print Klein.PairIso
#print axioms Klein.PairIso
#check Klein.PairIso.action
#print axioms Klein.PairIso.action
#print Klein.PairRule
#print axioms Klein.PairRule
#print Klein.Parameter
#print axioms Klein.Parameter
#print Klein.Popular
#print axioms Klein.Popular
#print Klein.RCLe
#print axioms Klein.RCLe
#print Klein.Realized
#print axioms Klein.Realized
#print Klein.Realizes
#print axioms Klein.Realizes
#print Klein.Star.circuit
#print axioms Klein.Star.circuit
#print Klein.Step
#print axioms Klein.Step
#print Klein.Sufficient
#print axioms Klein.Sufficient
#check Klein.Sufficient.interpolate
#print axioms Klein.Sufficient.interpolate
#check Klein.Sufficient.mono
#print axioms Klein.Sufficient.mono
#print Klein.TripleFactor
#print axioms Klein.TripleFactor
#print Klein.TripleRule
#print axioms Klein.TripleRule
#print Klein.TwoRigid
#print axioms Klein.TwoRigid
#check Klein.TwoRigid.upper
#print axioms Klein.TwoRigid.upper
#print Klein.conjugate
#print axioms Klein.conjugate
#check Klein.conjugate_mul
#print axioms Klein.conjugate_mul
#check Klein.conjugate_one
#print axioms Klein.conjugate_one
#check Klein.core_iff_faithful
#print axioms Klein.core_iff_faithful
#check Klein.coset_test
#print axioms Klein.coset_test
#check Klein.cosets_iso
#print axioms Klein.cosets_iso
#check Klein.diff_fix
#print axioms Klein.diff_fix
#check Klein.double_iff_pair
#print axioms Klein.double_iff_pair
#check Klein.exact_three_iff
#print axioms Klein.exact_three_iff
#check Klein.factors_iff_product
#print axioms Klein.factors_iff_product
#check Klein.failure_iff_circuit
#print axioms Klein.failure_iff_circuit
#check Klein.failure_iff_star
#print axioms Klein.failure_iff_star
#check Klein.hole_of_failure
#print axioms Klein.hole_of_failure
#print Klein.hull
#print axioms Klein.hull
#check Klein.inside_stab
#print axioms Klein.inside_stab
#check Klein.least_exception
#print axioms Klein.least_exception
#check Klein.mem_conjugate
#print axioms Klein.mem_conjugate
#check Klein.mem_hull
#print axioms Klein.mem_hull
#check Klein.not_hudson742
#print axioms Klein.not_hudson742
#check Klein.octahedral_exists
#print axioms Klein.octahedral_exists
#check Klein.pair_rule
#print axioms Klein.pair_rule
#check Klein.parametrization
#print axioms Klein.parametrization
#check Klein.pgl_s4
#print axioms Klein.pgl_s4
#check Klein.primitive_test
#print axioms Klein.primitive_test
#check Klein.rc_iff_sufficient
#print axioms Klein.rc_iff_sufficient
#check Klein.small_popular
#print axioms Klein.small_popular
#check Klein.standard_cosets
#print axioms Klein.standard_cosets
#check Klein.sufficient_iff_interpolates
#print axioms Klein.sufficient_iff_interpolates
#check Klein.triple_iff_rule
#print axioms Klein.triple_iff_rule
#check Klein.triple_rule
#print axioms Klein.triple_rule
#check Klein.unbounded_exceptions
#print axioms Klein.unbounded_exceptions
#check Klein.unbounded_four
#print axioms Klein.unbounded_four
#check Klein.upper_of_layers
#print axioms Klein.upper_of_layers

set_option pp.explicit true
#print Klein.Circuit
#print Klein.Hole
#print Klein.Family.Quad
#print Klein.Family.Config
#print Klein.Family.Large
#print Klein.Family.Mixed
#print Klein.Family.SquareCase
#print Klein.RCLe
#print Klein.ExactThree
#print Klein.ExactFour
#print Klein.Realized
