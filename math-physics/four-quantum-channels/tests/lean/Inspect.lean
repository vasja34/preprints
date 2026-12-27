module
import FourChannels

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print FourChannels.Quad.rev
#print axioms FourChannels.Quad.rev
#print FourChannels.reversal
#print axioms FourChannels.reversal
#print FourChannels.Observes
#print axioms FourChannels.Observes
#print FourChannels.upper
#print axioms FourChannels.upper
#print FourChannels.diagonalIndices
#print axioms FourChannels.diagonalIndices
#print FourChannels.omitted
#print axioms FourChannels.omitted
#print FourChannels.addresses
#print axioms FourChannels.addresses
#check FourChannels.upper_mem
#print axioms FourChannels.upper_mem
#check FourChannels.omitted_mem
#print axioms FourChannels.omitted_mem
#check FourChannels.address_mem
#print axioms FourChannels.address_mem
#check FourChannels.count_diagonal
#print axioms FourChannels.count_diagonal
#check FourChannels.count_upper
#print axioms FourChannels.count_upper
#check FourChannels.count_addresses
#print axioms FourChannels.count_addresses
#check FourChannels.complete_addresses
#print axioms FourChannels.complete_addresses
#print FourChannels.Bit
#print axioms FourChannels.Bit
#print FourChannels.Box
#print axioms FourChannels.Box
#print FourChannels.bitLabel
#print axioms FourChannels.bitLabel
#check FourChannels.bit_label
#print axioms FourChannels.bit_label
#print FourChannels.bitShift
#print axioms FourChannels.bitShift
#print FourChannels.rotate
#print axioms FourChannels.rotate
#print FourChannels.flip
#print axioms FourChannels.flip
#print FourChannels.first
#print axioms FourChannels.first
#print FourChannels.edge
#print axioms FourChannels.edge
#check FourChannels.cube_rotate
#print axioms FourChannels.cube_rotate
#check FourChannels.cube_first
#print axioms FourChannels.cube_first
#check FourChannels.get_flip
#print axioms FourChannels.get_flip
#check FourChannels.get_edge
#print axioms FourChannels.get_edge
#check FourChannels.move_swap
#print axioms FourChannels.move_swap
#check FourChannels.join_swaps
#print axioms FourChannels.join_swaps
#check FourChannels.bit_group
#print axioms FourChannels.bit_group
#check FourChannels.bit_covers
#print axioms FourChannels.bit_covers
#print FourChannels.shared
#print axioms FourChannels.shared
#check FourChannels.halfway
#print axioms FourChannels.halfway
#print FourChannels.discard
#print axioms FourChannels.discard
#check FourChannels.shared_marginal
#print axioms FourChannels.shared_marginal
#check FourChannels.shared_base
#print axioms FourChannels.shared_base
#check FourChannels.shared_level
#print axioms FourChannels.shared_level
#check FourChannels.shared_not_product
#print axioms FourChannels.shared_not_product
#check FourChannels.correlation_boundary
#print axioms FourChannels.correlation_boundary
#print FourChannels.transposeTable
#print axioms FourChannels.transposeTable
#check FourChannels.transpose_action
#print axioms FourChannels.transpose_action
#check FourChannels.transpose_universal
#print axioms FourChannels.transpose_universal
#check FourChannels.positivity_boundary
#print axioms FourChannels.positivity_boundary
#print FourChannels.successor
#print axioms FourChannels.successor
#check FourChannels.successor_label
#print axioms FourChannels.successor_label
#check FourChannels.iterate_label
#print axioms FourChannels.iterate_label
#check FourChannels.single_orbit
#print axioms FourChannels.single_orbit
#print FourChannels.Grid
#print axioms FourChannels.Grid
#print FourChannels.gridShift
#print axioms FourChannels.gridShift
#print FourChannels.moveX
#print axioms FourChannels.moveX
#print FourChannels.moveY
#print axioms FourChannels.moveY
#print FourChannels.exchange
#print axioms FourChannels.exchange
#print FourChannels.row
#print axioms FourChannels.row
#print FourChannels.column
#print axioms FourChannels.column
#check FourChannels.move_x_apply
#print axioms FourChannels.move_x_apply
#check FourChannels.move_y_apply
#print axioms FourChannels.move_y_apply
#check FourChannels.exchange_apply
#print axioms FourChannels.exchange_apply
#check FourChannels.row_apply
#print axioms FourChannels.row_apply
#check FourChannels.column_apply
#print axioms FourChannels.column_apply
#check FourChannels.label_mk
#print axioms FourChannels.label_mk
#check FourChannels.carry_big
#print axioms FourChannels.carry_big
#check FourChannels.free_shift
#print axioms FourChannels.free_shift
#check FourChannels.carry_step
#print axioms FourChannels.carry_step
#check FourChannels.repeated_move
#print axioms FourChannels.repeated_move
#check FourChannels.repeated_row
#print axioms FourChannels.repeated_row
#check FourChannels.lines
#print axioms FourChannels.lines
#print FourChannels.Kraus
#print axioms FourChannels.Kraus
#check FourChannels.pos_iff_kraus
#print axioms FourChannels.pos_iff_kraus
#print FourChannels.amplify
#print axioms FourChannels.amplify
#print FourChannels.CP
#print axioms FourChannels.CP
#check FourChannels.cp_iff_choi
#print axioms FourChannels.cp_iff_choi
#check FourChannels.channel_iff
#print axioms FourChannels.channel_iff
#check FourChannels.Channel.gram
#print axioms FourChannels.Channel.gram
#check FourChannels.Channel.diagonal
#print axioms FourChannels.Channel.diagonal
#check FourChannels.Channel.total
#print axioms FourChannels.Channel.total
#check FourChannels.Channel.minor
#print axioms FourChannels.Channel.minor
#check FourChannels.Channel.diag_le
#print axioms FourChannels.Channel.diag_le
#check FourChannels.Channel.row_le
#print axioms FourChannels.Channel.row_le
#check FourChannels.Channel.bounded
#print axioms FourChannels.Channel.bounded
#check FourChannels.Channel.large
#print axioms FourChannels.Channel.large
#check FourChannels.stable_patterns
#print axioms FourChannels.stable_patterns
#check FourChannels.loss_nonneg
#print axioms FourChannels.loss_nonneg
#check FourChannels.allowance_nonneg
#print axioms FourChannels.allowance_nonneg
#check FourChannels.zero_radius
#print axioms FourChannels.zero_radius
#check FourChannels.stable_shift
#print axioms FourChannels.stable_shift
#check FourChannels.cyclic_iff_four
#print axioms FourChannels.cyclic_iff_four
#check FourChannels.cyclic_iff_all
#print axioms FourChannels.cyclic_iff_all
#check FourChannels.matrix_test
#print axioms FourChannels.matrix_test
#check FourChannels.stable_swaps
#print axioms FourChannels.stable_swaps
#check FourChannels.two_swaps
#print axioms FourChannels.two_swaps
#print FourChannels.after
#print axioms FourChannels.after
#check FourChannels.composition_laws
#print axioms FourChannels.composition_laws
#check FourChannels.composition
#print axioms FourChannels.composition
#check FourChannels.shapes_separate
#print axioms FourChannels.shapes_separate
#check FourChannels.split_labels
#print axioms FourChannels.split_labels
#print FourChannels.bound
#print axioms FourChannels.bound
#check FourChannels.bound_gap
#print axioms FourChannels.bound_gap
#print FourChannels.closeTo
#print axioms FourChannels.closeTo
#check FourChannels.unique_near
#print axioms FourChannels.unique_near
#check FourChannels.continuous_rigidity
#print axioms FourChannels.continuous_rigidity
#check FourChannels.exact_rigidity
#print axioms FourChannels.exact_rigidity
#check FourChannels.escape
#print axioms FourChannels.escape
#check FourChannels.four_count
#print axioms FourChannels.four_count
#check FourChannels.insert_count
#print axioms FourChannels.insert_count
#check FourChannels.five_count
#print axioms FourChannels.five_count
#check FourChannels.seven_count
#print axioms FourChannels.seven_count
#check FourChannels.coin_outside
#print axioms FourChannels.coin_outside
#check FourChannels.binary_counts
#print axioms FourChannels.binary_counts
#check FourChannels.successor_counts
#print axioms FourChannels.successor_counts
#print FourChannels.seen
#print axioms FourChannels.seen
#print FourChannels.CoversEntries
#print axioms FourChannels.CoversEntries
#check FourChannels.Observes.seen_entry
#print axioms FourChannels.Observes.seen_entry
#check FourChannels.covers_complete
#print axioms FourChannels.covers_complete
#print FourChannels.Sparse
#print axioms FourChannels.Sparse
#print FourChannels.mark
#print axioms FourChannels.mark
#check FourChannels.mark_rev
#print axioms FourChannels.mark_rev
#check FourChannels.mark_hidden
#print axioms FourChannels.mark_hidden
#check FourChannels.uncovered_off
#print axioms FourChannels.uncovered_off
#check FourChannels.uncovered_diag
#print axioms FourChannels.uncovered_diag
#check FourChannels.sparse_direction
#print axioms FourChannels.sparse_direction
#check FourChannels.sparse_ambiguity
#print axioms FourChannels.sparse_ambiguity
#print FourChannels.Determines
#print axioms FourChannels.Determines
#print FourChannels.Distinguishes
#print axioms FourChannels.Distinguishes
#print FourChannels.CertifiesMixed
#print axioms FourChannels.CertifiesMixed
#check FourChannels.coverage_iff
#print axioms FourChannels.coverage_iff
#check FourChannels.coverage_on_mixed
#print axioms FourChannels.coverage_on_mixed
#print FourChannels.compareList
#print axioms FourChannels.compareList
#check FourChannels.fixed_list
#print axioms FourChannels.fixed_list
#check FourChannels.address_coverage
#print axioms FourChannels.address_coverage
#check FourChannels.optimal_list
#print axioms FourChannels.optimal_list
#print FourChannels.Policy
#print axioms FourChannels.Policy
#print FourChannels.Run
#print axioms FourChannels.Run
#check FourChannels.Run.unique
#print axioms FourChannels.Run.unique
#check FourChannels.Run.transfer
#print axioms FourChannels.Run.transfer
#print FourChannels.fixed
#print axioms FourChannels.fixed
#check FourChannels.fixed_run
#print axioms FourChannels.fixed_run
#print FourChannels.Solves
#print axioms FourChannels.Solves
#check FourChannels.adaptive_lower
#print axioms FourChannels.adaptive_lower
#print FourChannels.compareStandards
#print axioms FourChannels.compareStandards
#print FourChannels.verifier
#print axioms FourChannels.verifier
#check FourChannels.fixed_decides
#print axioms FourChannels.fixed_decides
#check FourChannels.fixed_upper
#print axioms FourChannels.fixed_upper
#check FourChannels.verification_optimal
#print axioms FourChannels.verification_optimal
#print FourChannels.mix
#print axioms FourChannels.mix
#print FourChannels.relabel
#print axioms FourChannels.relabel
#print FourChannels.prepare
#print axioms FourChannels.prepare
#check FourChannels.mix_channel
#print axioms FourChannels.mix_channel
#check FourChannels.relabel_channel
#print axioms FourChannels.relabel_channel
#check FourChannels.prepare_channel
#print axioms FourChannels.prepare_channel
#check FourChannels.relabel_action
#print axioms FourChannels.relabel_action
#check FourChannels.power_one
#print axioms FourChannels.power_one
#print FourChannels.singletonWord
#print axioms FourChannels.singletonWord
#check FourChannels.one_copy
#print axioms FourChannels.one_copy
#print FourChannels.partialDephase
#print axioms FourChannels.partialDephase
#check FourChannels.one_obstruction
#print axioms FourChannels.one_obstruction
#print FourChannels.applyAll
#print axioms FourChannels.applyAll
#check FourChannels.relabel_power
#print axioms FourChannels.relabel_power
#check FourChannels.prepare_power
#print axioms FourChannels.prepare_power
#check FourChannels.prepare_fixed
#print axioms FourChannels.prepare_fixed
#check FourChannels.relabel_commute
#print axioms FourChannels.relabel_commute
#print FourChannels.Quad
#print axioms FourChannels.Quad
#print FourChannels.Table
#print axioms FourChannels.Table
#print FourChannels.Quad.map
#print axioms FourChannels.Quad.map
#check FourChannels.Quad.map_map
#print axioms FourChannels.Quad.map_map
#check FourChannels.Quad.map_id
#print axioms FourChannels.Quad.map_id
#print FourChannels.Quad.zip
#print axioms FourChannels.Quad.zip
#print FourChannels.Quad.diag
#print axioms FourChannels.Quad.diag
#print FourChannels.Quad.const
#print axioms FourChannels.Quad.const
#check FourChannels.quad_card
#print axioms FourChannels.quad_card
#print FourChannels.Same
#print axioms FourChannels.Same
#print FourChannels.Covariant
#print axioms FourChannels.Covariant
#print FourChannels.symmetry
#print axioms FourChannels.symmetry
#print FourChannels.act
#print axioms FourChannels.act
#check FourChannels.act_entry
#print axioms FourChannels.act_entry
#print FourChannels.operate
#print axioms FourChannels.operate
#check FourChannels.operate_entry
#print axioms FourChannels.operate_entry
#check FourChannels.operate_unit
#print axioms FourChannels.operate_unit
#print FourChannels.entries
#print axioms FourChannels.entries
#check FourChannels.entries_operate
#print axioms FourChannels.entries_operate
#check FourChannels.operate_entries
#print axioms FourChannels.operate_entries
#check FourChannels.act_unit
#print axioms FourChannels.act_unit
#check FourChannels.covariant_iff
#print axioms FourChannels.covariant_iff
#print FourChannels.choi
#print axioms FourChannels.choi
#print FourChannels.TP
#print axioms FourChannels.TP
#print FourChannels.Channel
#print axioms FourChannels.Channel
#check FourChannels.tp_iff_trace
#print axioms FourChannels.tp_iff_trace
#print FourChannels.active
#print axioms FourChannels.active
#print FourChannels.Invariant
#print axioms FourChannels.Invariant
#check FourChannels.invariant_zero
#print axioms FourChannels.invariant_zero
#check FourChannels.invariant_all
#print axioms FourChannels.invariant_all
#check FourChannels.tick_patterns
#print axioms FourChannels.tick_patterns
#print FourChannels.Flat
#print axioms FourChannels.Flat
#check FourChannels.diagonal_witness
#print axioms FourChannels.diagonal_witness
#check FourChannels.flat_from_pairs
#print axioms FourChannels.flat_from_pairs
#check FourChannels.flat_from_cube
#print axioms FourChannels.flat_from_cube
#check FourChannels.Flat.value
#print axioms FourChannels.Flat.value
#check FourChannels.Flat.same
#print axioms FourChannels.Flat.same
#check FourChannels.Flat.equal_letter
#print axioms FourChannels.Flat.equal_letter
#check FourChannels.Flat.off_trace
#print axioms FourChannels.Flat.off_trace
#check FourChannels.Flat.coarser
#print axioms FourChannels.Flat.coarser
#check FourChannels.Flat.diagonal_contrast
#print axioms FourChannels.Flat.diagonal_contrast
#print FourChannels.NoFour
#print axioms FourChannels.NoFour
#check FourChannels.no_four_square
#print axioms FourChannels.no_four_square
#check FourChannels.no_four_cube
#print axioms FourChannels.no_four_cube
#print FourChannels.Chain
#print axioms FourChannels.Chain
#print FourChannels.Mat
#print axioms FourChannels.Mat
#print FourChannels.join
#print axioms FourChannels.join
#print FourChannels.splitEntries
#print axioms FourChannels.splitEntries
#print FourChannels.times
#print axioms FourChannels.times
#check FourChannels.times_apply
#print axioms FourChannels.times_apply
#check FourChannels.join_surjective
#print axioms FourChannels.join_surjective
#check FourChannels.split_power
#print axioms FourChannels.split_power
#check FourChannels.times_unit
#print axioms FourChannels.times_unit
#print FourChannels.independent
#print axioms FourChannels.independent
#check FourChannels.split_iff
#print axioms FourChannels.split_iff
#print FourChannels.Family
#print axioms FourChannels.Family
#check FourChannels.family_iff
#print axioms FourChannels.family_iff
#check FourChannels.classify_family
#print axioms FourChannels.classify_family
#print FourChannels.Marked.Pair
#print axioms FourChannels.Marked.Pair
#print FourChannels.Marked.four
#print axioms FourChannels.Marked.four
#check FourChannels.Marked.four_size
#print axioms FourChannels.Marked.four_size
#print FourChannels.Marked.feature
#print axioms FourChannels.Marked.feature
#print FourChannels.Marked.matchOn
#print axioms FourChannels.Marked.matchOn
#print FourChannels.Marked.factors
#print axioms FourChannels.Marked.factors
#check FourChannels.Marked.factors.mono
#print axioms FourChannels.Marked.factors.mono
#print FourChannels.Marked.recover
#print axioms FourChannels.Marked.recover
#check FourChannels.Marked.feature_orbit
#print axioms FourChannels.Marked.feature_orbit
#check FourChannels.Marked.six_iff_invariant
#print axioms FourChannels.Marked.six_iff_invariant
#check FourChannels.Marked.recover_all
#print axioms FourChannels.Marked.recover_all
#check FourChannels.Marked.four_enough
#print axioms FourChannels.Marked.four_enough
#check FourChannels.Marked.omitted
#print axioms FourChannels.Marked.omitted
#check FourChannels.Marked.precisely_four
#print axioms FourChannels.Marked.precisely_four
#check FourChannels.covers_of_alternating
#print axioms FourChannels.covers_of_alternating
#check FourChannels.block_move
#print axioms FourChannels.block_move
#check FourChannels.primitive_lines
#print axioms FourChannels.primitive_lines
#check FourChannels.three_corners
#print axioms FourChannels.three_corners
#check FourChannels.grid_covers
#print axioms FourChannels.grid_covers
#check FourChannels.square_exchange
#print axioms FourChannels.square_exchange
#print FourChannels.orient
#print axioms FourChannels.orient
#check FourChannels.orient_id
#print axioms FourChannels.orient_id
#check FourChannels.orient_rev
#print axioms FourChannels.orient_rev
#print FourChannels.equations
#print axioms FourChannels.equations
#check FourChannels.invisible
#print axioms FourChannels.invisible
#print FourChannels.Marked.asks
#print axioms FourChannels.Marked.asks
#print FourChannels.Marked.both
#print axioms FourChannels.Marked.both
#check FourChannels.Marked.asks_iff
#print axioms FourChannels.Marked.asks_iff
#check FourChannels.Marked.both_iff
#print axioms FourChannels.Marked.both_iff
#check FourChannels.Marked.both_move
#print axioms FourChannels.Marked.both_move
#check FourChannels.Marked.third_word
#print axioms FourChannels.Marked.third_word
#check FourChannels.Marked.both_below
#print axioms FourChannels.Marked.both_below
#check FourChannels.Marked.both_nontrivial
#print axioms FourChannels.Marked.both_nontrivial
#print FourChannels.Marked.probe
#print axioms FourChannels.Marked.probe
#check FourChannels.Marked.probe_same
#print axioms FourChannels.Marked.probe_same
#check FourChannels.Marked.two_values
#print axioms FourChannels.Marked.two_values
#check FourChannels.Marked.probe_eq
#print axioms FourChannels.Marked.probe_eq
#check FourChannels.Marked.zero_probe
#print axioms FourChannels.Marked.zero_probe
#check FourChannels.Marked.two_word_limit
#print axioms FourChannels.Marked.two_word_limit
#print FourChannels.floorScale
#print axioms FourChannels.floorScale
#print FourChannels.allowance
#print axioms FourChannels.allowance
#print FourChannels.radius
#print axioms FourChannels.radius
#print FourChannels.PatternError
#print axioms FourChannels.PatternError
#print FourChannels.Margins
#print axioms FourChannels.Margins
#check FourChannels.margins
#print axioms FourChannels.margins
#check FourChannels.scale_mul
#print axioms FourChannels.scale_mul
#check FourChannels.scale_twice
#print axioms FourChannels.scale_twice
#check FourChannels.Margins.half
#print axioms FourChannels.Margins.half
#check FourChannels.Margins.choinorm
#print axioms FourChannels.Margins.choinorm
#check FourChannels.anchor_square
#print axioms FourChannels.anchor_square
#check FourChannels.anchor_cube
#print axioms FourChannels.anchor_cube
#check FourChannels.dichotomy
#print axioms FourChannels.dichotomy
#print FourChannels.Marked.Index
#print axioms FourChannels.Marked.Index
#print FourChannels.Marked.Sample
#print axioms FourChannels.Marked.Sample
#print FourChannels.Marked.Words
#print axioms FourChannels.Marked.Words
#print FourChannels.Marked.slot
#print axioms FourChannels.Marked.slot
#print FourChannels.Marked.block
#print axioms FourChannels.Marked.block
#print FourChannels.Marked.read
#print axioms FourChannels.Marked.read
#check FourChannels.Marked.distinct
#print axioms FourChannels.Marked.distinct
#check FourChannels.Marked.block_size
#print axioms FourChannels.Marked.block_size
#check FourChannels.Marked.in_block
#print axioms FourChannels.Marked.in_block
#check FourChannels.Marked.slot_mem
#print axioms FourChannels.Marked.slot_mem
#print FourChannels.Marked.write
#print axioms FourChannels.Marked.write
#check FourChannels.Marked.read_write
#print axioms FourChannels.Marked.read_write
#check FourChannels.Marked.outside
#print axioms FourChannels.Marked.outside
#check FourChannels.Marked.equal_sample
#print axioms FourChannels.Marked.equal_sample
#check FourChannels.Marked.write_read
#print axioms FourChannels.Marked.write_read
#check FourChannels.Marked.overwrite
#print axioms FourChannels.Marked.overwrite
#print FourChannels.Marked.point
#print axioms FourChannels.Marked.point
#check FourChannels.Marked.inhabit
#print axioms FourChannels.Marked.inhabit
#check FourChannels.Marked.read_onto
#print axioms FourChannels.Marked.read_onto
#check FourChannels.Marked.agree
#print axioms FourChannels.Marked.agree
#print FourChannels.Marked.lift
#print axioms FourChannels.Marked.lift
#check FourChannels.Marked.read_lift
#print axioms FourChannels.Marked.read_lift
#check FourChannels.Marked.renames
#print axioms FourChannels.Marked.renames
#print FourChannels.Marked.localGroup
#print axioms FourChannels.Marked.localGroup
#print FourChannels.Marked.supported
#print axioms FourChannels.Marked.supported
#print FourChannels.Marked.global
#print axioms FourChannels.Marked.global
#check FourChannels.Marked.descend
#print axioms FourChannels.Marked.descend
#print FourChannels.Marked.induced
#print axioms FourChannels.Marked.induced
#check FourChannels.Marked.induce_read
#print axioms FourChannels.Marked.induce_read
#check FourChannels.Marked.lift_unique
#print axioms FourChannels.Marked.lift_unique
#print FourChannels.Marked.actionIso
#print axioms FourChannels.Marked.actionIso
#print FourChannels.Kind
#print axioms FourChannels.Kind
#print FourChannels.standard
#print axioms FourChannels.standard
#print FourChannels.Listed
#print axioms FourChannels.Listed
#check FourChannels.action_formulas
#print axioms FourChannels.action_formulas
#check FourChannels.standard_positive
#print axioms FourChannels.standard_positive
#check FourChannels.standard_channel
#print axioms FourChannels.standard_channel
#check FourChannels.product_indicator
#print axioms FourChannels.product_indicator
#check FourChannels.standard_power
#print axioms FourChannels.standard_power
#check FourChannels.standard_covariant
#print axioms FourChannels.standard_covariant
#check FourChannels.Listed.universal
#print axioms FourChannels.Listed.universal
#check FourChannels.same_diagonal
#print axioms FourChannels.same_diagonal
#print FourChannels.Near
#print axioms FourChannels.Near
#print FourChannels.weight
#print axioms FourChannels.weight
#check FourChannels.standard_on
#print axioms FourChannels.standard_on
#check FourChannels.standard_off
#print axioms FourChannels.standard_off
#check FourChannels.close_weight
#print axioms FourChannels.close_weight
#check FourChannels.normalize
#print axioms FourChannels.normalize
#check FourChannels.near_zero
#print axioms FourChannels.near_zero
#print FourChannels.Positive
#print axioms FourChannels.Positive
#print FourChannels.AtOne
#print axioms FourChannels.AtOne
#check FourChannels.CP.to_positive
#print axioms FourChannels.CP.to_positive
#check FourChannels.Positive.at_one
#print axioms FourChannels.Positive.at_one
#check FourChannels.wings_action
#print axioms FourChannels.wings_action
#check FourChannels.wings_tp
#print axioms FourChannels.wings_tp
#check FourChannels.wings_universal
#print axioms FourChannels.wings_universal
#check FourChannels.wings_forbidden
#print axioms FourChannels.wings_forbidden
#print FourChannels.Five
#print axioms FourChannels.Five
#print FourChannels.Seven
#print axioms FourChannels.Seven
#check FourChannels.Flat.options
#print axioms FourChannels.Flat.options
#check FourChannels.Five.positive
#print axioms FourChannels.Five.positive
#check FourChannels.Seven.passes
#print axioms FourChannels.Seven.passes
#check FourChannels.Seven.five
#print axioms FourChannels.Seven.five
#check FourChannels.small_perturbation
#print axioms FourChannels.small_perturbation
#print FourChannels.drift
#print axioms FourChannels.drift
#check FourChannels.drift_injective
#print axioms FourChannels.drift_injective
#check FourChannels.drift_channel
#print axioms FourChannels.drift_channel
#check FourChannels.ambiguity
#print axioms FourChannels.ambiguity
#check FourChannels.lower_entries
#print axioms FourChannels.lower_entries
#print FourChannels.Word
#print axioms FourChannels.Word
#print FourChannels.power
#print axioms FourChannels.power
#print FourChannels.square
#print axioms FourChannels.square
#print FourChannels.cube
#print axioms FourChannels.cube
#print FourChannels.triple
#print axioms FourChannels.triple
#check FourChannels.power_two
#print axioms FourChannels.power_two
#check FourChannels.power_three
#print axioms FourChannels.power_three
#check FourChannels.square_zip
#print axioms FourChannels.square_zip
#check FourChannels.cube_zip
#print axioms FourChannels.cube_zip
#check FourChannels.covariant_congr
#print axioms FourChannels.covariant_congr
#print FourChannels.Universal
#print axioms FourChannels.Universal
#print FourChannels.tensor
#print axioms FourChannels.tensor
#check FourChannels.operate_tensor
#print axioms FourChannels.operate_tensor
#check FourChannels.power_channel
#print axioms FourChannels.power_channel
#check FourChannels.extend_rows
#print axioms FourChannels.extend_rows
#check FourChannels.Same.extend
#print axioms FourChannels.Same.extend
#print FourChannels.Covers
#print axioms FourChannels.Covers
#check FourChannels.covers_of_all
#print axioms FourChannels.covers_of_all
#print FourChannels.Defect
#print axioms FourChannels.Defect
#check FourChannels.Covariant.exact
#print axioms FourChannels.Covariant.exact
#check FourChannels.Defect.weaken
#print axioms FourChannels.Defect.weaken
#check FourChannels.Defect.mul
#print axioms FourChannels.Defect.mul
#check FourChannels.Defect.inv
#print axioms FourChannels.Defect.inv
#check FourChannels.Defect.pow
#print axioms FourChannels.Defect.pow
#print FourChannels.proximity
#print axioms FourChannels.proximity
#print FourChannels.routed
#print axioms FourChannels.routed
#check FourChannels.Defect.routes
#print axioms FourChannels.Defect.routes
#check FourChannels.path_bound
#print axioms FourChannels.path_bound
#check FourChannels.propagated
#print axioms FourChannels.propagated
#check FourChannels.grid_error
#print axioms FourChannels.grid_error
#print FourChannels.Marked.question
#print axioms FourChannels.Marked.question
#print FourChannels.Marked.moved
#print axioms FourChannels.Marked.moved
#check FourChannels.Marked.on_block
#print axioms FourChannels.Marked.on_block
#check FourChannels.Marked.pull_injective
#print axioms FourChannels.Marked.pull_injective
#check FourChannels.Marked.all_questions
#print axioms FourChannels.Marked.all_questions
#check FourChannels.Marked.question_move
#print axioms FourChannels.Marked.question_move
#check FourChannels.Marked.same_entropy
#print axioms FourChannels.Marked.same_entropy
#print FourChannels.Marked.path
#print axioms FourChannels.Marked.path
#check FourChannels.Marked.valid
#print axioms FourChannels.Marked.valid
#check FourChannels.Marked.at_one
#print axioms FourChannels.Marked.at_one
#check FourChannels.Marked.path_move
#print axioms FourChannels.Marked.path_move
#print FourChannels.Marked.bitMove
#print axioms FourChannels.Marked.bitMove
#print FourChannels.Marked.leading
#print axioms FourChannels.Marked.leading
#check FourChannels.Marked.carry_changes_question
#print axioms FourChannels.Marked.carry_changes_question
#check FourChannels.Marked.enough_words
#print axioms FourChannels.Marked.enough_words
#check FourChannels.Marked.zero_impossible
#print axioms FourChannels.Marked.zero_impossible
#check FourChannels.Marked.rank_classification
#print axioms FourChannels.Marked.rank_classification
#print FourChannels.Marked.entropy
#print axioms FourChannels.Marked.entropy
#print FourChannels.Marked.reading
#print axioms FourChannels.Marked.reading
#check FourChannels.Marked.norm_sq
#print axioms FourChannels.Marked.norm_sq
#check FourChannels.Marked.strict_entropy
#print axioms FourChannels.Marked.strict_entropy
#check FourChannels.Marked.entropy_top
#print axioms FourChannels.Marked.entropy_top
#check FourChannels.Marked.strictly_positive
#print axioms FourChannels.Marked.strictly_positive
#check FourChannels.Marked.three_readings
#print axioms FourChannels.Marked.three_readings
#check FourChannels.Marked.reading_move
#print axioms FourChannels.Marked.reading_move
#print FourChannels.Marked.normal
#print axioms FourChannels.Marked.normal
#check FourChannels.Marked.calibrated
#print axioms FourChannels.Marked.calibrated
#check FourChannels.Marked.strict_normal
#print axioms FourChannels.Marked.strict_normal
#check FourChannels.Marked.strict_reading
#print axioms FourChannels.Marked.strict_reading
#check FourChannels.Marked.zero_reading
#print axioms FourChannels.Marked.zero_reading
#print FourChannels.decideKind
#print axioms FourChannels.decideKind
#print FourChannels.probes
#print axioms FourChannels.probes
#print FourChannels.follow
#print axioms FourChannels.follow
#check FourChannels.follow_probes
#print axioms FourChannels.follow_probes
#check FourChannels.read_standard
#print axioms FourChannels.read_standard
#check FourChannels.three_probes
#print axioms FourChannels.three_probes
#check FourChannels.four_distinct
#print axioms FourChannels.four_distinct
#check FourChannels.kind_count
#print axioms FourChannels.kind_count
#check FourChannels.no_pair
#print axioms FourChannels.no_pair
#check FourChannels.no_single
#print axioms FourChannels.no_single
#check FourChannels.decode
#print axioms FourChannels.decode
#print FourChannels.kept
#print axioms FourChannels.kept
#print FourChannels.Rounded
#print axioms FourChannels.Rounded
#check FourChannels.round_two
#print axioms FourChannels.round_two
#check FourChannels.round_three
#print axioms FourChannels.round_three
#check FourChannels.Rounded.good
#print axioms FourChannels.Rounded.good
#check FourChannels.Rounded.lower
#print axioms FourChannels.Rounded.lower
#check FourChannels.Rounded.unique_anchor
#print axioms FourChannels.Rounded.unique_anchor
#check FourChannels.Rounded.corners
#print axioms FourChannels.Rounded.corners
#check FourChannels.Rounded.trace_zero
#print axioms FourChannels.Rounded.trace_zero
#check FourChannels.Margins.trace_margin
#print axioms FourChannels.Margins.trace_margin
#print FourChannels.Point
#print axioms FourChannels.Point
#print FourChannels.checks
#print axioms FourChannels.checks
#check FourChannels.comparisons
#print axioms FourChannels.comparisons
#print FourChannels.violated
#print axioms FourChannels.violated
#print FourChannels.scan
#print axioms FourChannels.scan
#check FourChannels.scan_iff
#print axioms FourChannels.scan_iff
#check FourChannels.first_failure
#print axioms FourChannels.first_failure
#check FourChannels.all_products
#print axioms FourChannels.all_products
#check FourChannels.reverse_iff
#print axioms FourChannels.reverse_iff
#print FourChannels.Gap
#print axioms FourChannels.Gap
#check FourChannels.Gap.transport
#print axioms FourChannels.Gap.transport
#print FourChannels.kept2
#print axioms FourChannels.kept2
#print FourChannels.kept3
#print axioms FourChannels.kept3
#check FourChannels.gap_two
#print axioms FourChannels.gap_two
#check FourChannels.gap_three
#print axioms FourChannels.gap_three
#check FourChannels.support_two
#print axioms FourChannels.support_two
#check FourChannels.support_three
#print axioms FourChannels.support_three
#print FourChannels.coin
#print axioms FourChannels.coin
#check FourChannels.coin_channel
#print axioms FourChannels.coin_channel
#print FourChannels.balanced
#print axioms FourChannels.balanced
#print FourChannels.balancedDec
#print axioms FourChannels.balancedDec
#check FourChannels.coin_formula
#print axioms FourChannels.coin_formula
#check FourChannels.coin_power
#print axioms FourChannels.coin_power
#print FourChannels.pairing
#print axioms FourChannels.pairing
#print FourChannels.pairingDec
#print axioms FourChannels.pairingDec
#check FourChannels.pair_test
#print axioms FourChannels.pair_test
#check FourChannels.coin_square
#print axioms FourChannels.coin_square
#check FourChannels.coin_two
#print axioms FourChannels.coin_two
#check FourChannels.coin_one
#print axioms FourChannels.coin_one
#print FourChannels.missed
#print axioms FourChannels.missed
#check FourChannels.coin_failure
#print axioms FourChannels.coin_failure
#check FourChannels.coin_not_listed
#print axioms FourChannels.coin_not_listed
#check FourChannels.depth_sharp
#print axioms FourChannels.depth_sharp
#check FourChannels.excluded_prepare
#print axioms FourChannels.excluded_prepare
#check FourChannels.excluded_flip
#print axioms FourChannels.excluded_flip
#check FourChannels.sole_swap
#print axioms FourChannels.sole_swap
#print FourChannels.shape
#print axioms FourChannels.shape
#print FourChannels.Apart
#print axioms FourChannels.Apart
#check FourChannels.Apart.same
#print axioms FourChannels.Apart.same
#print FourChannels.PairRule
#print axioms FourChannels.PairRule
#print FourChannels.SupportRule
#print axioms FourChannels.SupportRule
#check FourChannels.SupportRule.coalesce
#print axioms FourChannels.SupportRule.coalesce
#check FourChannels.SupportRule.rigid
#print axioms FourChannels.SupportRule.rigid
#check FourChannels.SupportRule.reset
#print axioms FourChannels.SupportRule.reset
#check FourChannels.SupportRule.classify
#print axioms FourChannels.SupportRule.classify
#check FourChannels.Defect.conjugate
#print axioms FourChannels.Defect.conjugate
#check FourChannels.Defect.chain
#print axioms FourChannels.Defect.chain
#print FourChannels.align
#print axioms FourChannels.align
#check FourChannels.align_here
#print axioms FourChannels.align_here
#check FourChannels.align_fixed
#print axioms FourChannels.align_fixed
#check FourChannels.swap_pattern
#print axioms FourChannels.swap_pattern
#print FourChannels.mirror
#print axioms FourChannels.mirror
#check FourChannels.cube_mirror
#print axioms FourChannels.cube_mirror
#check FourChannels.low_to_pattern
#print axioms FourChannels.low_to_pattern
#check FourChannels.bit_error
#print axioms FourChannels.bit_error
#check FourChannels.first_error
#print axioms FourChannels.first_error
#check FourChannels.edge_error
#print axioms FourChannels.edge_error
#print FourChannels.depth
#print axioms FourChannels.depth
#print FourChannels.count
#print axioms FourChannels.count
#check FourChannels.count_eq
#print axioms FourChannels.count_eq
#check FourChannels.count_neZero
#print axioms FourChannels.count_neZero
#print FourChannels.label
#print axioms FourChannels.label
#check FourChannels.label_square
#print axioms FourChannels.label_square
#check FourChannels.label_cube
#print axioms FourChannels.label_cube
#print FourChannels.tick
#print axioms FourChannels.tick
#check FourChannels.tick_number
#print axioms FourChannels.tick_number
#check FourChannels.tick_orbit
#print axioms FourChannels.tick_orbit
#print FourChannels.Passes
#print axioms FourChannels.Passes
#print FourChannels.ErrorAtTick
#print axioms FourChannels.ErrorAtTick
#print FourChannels.loss
#print axioms FourChannels.loss
#print FourChannels.AllPatterns
#print axioms FourChannels.AllPatterns
#check FourChannels.defect_congr
#print axioms FourChannels.defect_congr
#check FourChannels.pattern_congr
#print axioms FourChannels.pattern_congr
#check FourChannels.tick_square
#print axioms FourChannels.tick_square
#check FourChannels.tick_cube
#print axioms FourChannels.tick_cube
#check FourChannels.patterns_square
#print axioms FourChannels.patterns_square
#check FourChannels.patterns_cube
#print axioms FourChannels.patterns_cube
#check FourChannels.from_tick
#print axioms FourChannels.from_tick
#print FourChannels.straight
#print axioms FourChannels.straight
#print FourChannels.crossed
#print axioms FourChannels.crossed
#print FourChannels.leftWing
#print axioms FourChannels.leftWing
#print FourChannels.rightWing
#print axioms FourChannels.rightWing
#print FourChannels.copyRow
#print axioms FourChannels.copyRow
#print FourChannels.copyCol
#print axioms FourChannels.copyCol
#print FourChannels.Thin
#print axioms FourChannels.Thin
#check FourChannels.Flat.thin_scale
#print axioms FourChannels.Flat.thin_scale
#check FourChannels.Flat.exclusive
#print axioms FourChannels.Flat.exclusive
#check FourChannels.Flat.thin_iff
#print axioms FourChannels.Flat.thin_iff
#check FourChannels.Flat.thin
#print axioms FourChannels.Flat.thin
#check FourChannels.seven_iff
#print axioms FourChannels.seven_iff
#check FourChannels.five_iff
#print axioms FourChannels.five_iff
#print FourChannels.TwoBitTest
#print axioms FourChannels.TwoBitTest
#check FourChannels.eight_iff
#print axioms FourChannels.eight_iff
#check FourChannels.six_iff
#print axioms FourChannels.six_iff
#check FourChannels.binary_square_iff
#print axioms FourChannels.binary_square_iff
#print FourChannels.Marked.step
#print axioms FourChannels.Marked.step
#print FourChannels.Marked.Transport
#print axioms FourChannels.Marked.Transport
#check FourChannels.Marked.transport
#print axioms FourChannels.Marked.transport
#check FourChannels.Marked.one_witness
#print axioms FourChannels.Marked.one_witness
#print FourChannels.Marked.Respects
#print axioms FourChannels.Marked.Respects
#check FourChannels.Marked.respects_iff
#print axioms FourChannels.Marked.respects_iff
#print FourChannels.Marked.chartShift
#print axioms FourChannels.Marked.chartShift
#print FourChannels.Marked.shiftOnSamples
#print axioms FourChannels.Marked.shiftOnSamples
#check FourChannels.Marked.marked_classification
#print axioms FourChannels.Marked.marked_classification
#print FourChannels.uniformVector
#print axioms FourChannels.uniformVector
#print FourChannels.uniformState
#print axioms FourChannels.uniformState
#check FourChannels.uniform_entry
#print axioms FourChannels.uniform_entry
#check FourChannels.uniform_norm
#print axioms FourChannels.uniform_norm
#check FourChannels.uniform_rank
#print axioms FourChannels.uniform_rank
#check FourChannels.pure_replacement
#print axioms FourChannels.pure_replacement
#print FourChannels.parityTable
#print axioms FourChannels.parityTable
#check FourChannels.Flat.full_diag
#print axioms FourChannels.Flat.full_diag
#check FourChannels.Flat.wide_scale
#print axioms FourChannels.Flat.wide_scale
#check FourChannels.Flat.wide_iff
#print axioms FourChannels.Flat.wide_iff
#check FourChannels.Flat.wide
#print axioms FourChannels.Flat.wide
#check FourChannels.parity_coin
#print axioms FourChannels.parity_coin
