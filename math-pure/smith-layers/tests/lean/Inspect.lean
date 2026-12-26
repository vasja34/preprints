module
import SmithLayers

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#check SmithLayers.Euclid.all_entries
#print axioms SmithLayers.Euclid.all_entries
#check SmithLayers.Euclid.continue_smith
#print axioms SmithLayers.Euclid.continue_smith
#check SmithLayers.Euclid.done
#print axioms SmithLayers.Euclid.done
#check SmithLayers.Euclid.elimination
#print axioms SmithLayers.Euclid.elimination
#print SmithLayers.Local.thickening
#print axioms SmithLayers.Local.thickening
#check SmithLayers.Local.separated
#print axioms SmithLayers.Local.separated
#check SmithLayers.Local.descending
#print axioms SmithLayers.Local.descending
#check SmithLayers.Local.continuous
#print axioms SmithLayers.Local.continuous
#print SmithLayers.Matching.alt
#print axioms SmithLayers.Matching.alt
#print SmithLayers.Matching.sign
#print axioms SmithLayers.Matching.sign
#check SmithLayers.Matching.alt_zeta
#print axioms SmithLayers.Matching.alt_zeta
#check SmithLayers.Matching.alt_support
#print axioms SmithLayers.Matching.alt_support
#check SmithLayers.Matching.alt_singletons
#print axioms SmithLayers.Matching.alt_singletons
#print SmithLayers.Tensor.axis
#print axioms SmithLayers.Tensor.axis
#print SmithLayers.Tensor.diagLine
#print axioms SmithLayers.Tensor.diagLine
#print SmithLayers.Tensor.project
#print axioms SmithLayers.Tensor.project
#print SmithLayers.Tensor.total
#print axioms SmithLayers.Tensor.total
#check SmithLayers.Tensor.axis_eq
#print axioms SmithLayers.Tensor.axis_eq
#check SmithLayers.Tensor.presented
#print axioms SmithLayers.Tensor.presented
#check SmithLayers.Tensor.section_of_project
#print axioms SmithLayers.Tensor.section_of_project
#check SmithLayers.Tensor.diagonal_split
#print axioms SmithLayers.Tensor.diagonal_split
#check SmithLayers.Tensor.centre_cold
#print axioms SmithLayers.Tensor.centre_cold
#check SmithLayers.Tensor.quotient_matrix
#print axioms SmithLayers.Tensor.quotient_matrix
#check SmithLayers.Tensor.quotient_smith
#print axioms SmithLayers.Tensor.quotient_smith
#check SmithLayers.Tensor.ambient_smith
#print axioms SmithLayers.Tensor.ambient_smith
#check SmithLayers.Tensor.triple_sum
#print axioms SmithLayers.Tensor.triple_sum
#print SmithLayers.Tensor.ambientIso
#print axioms SmithLayers.Tensor.ambientIso
#check SmithLayers.Tensor.ambient_rank
#print axioms SmithLayers.Tensor.ambient_rank
#print SmithLayers.Matching.Arcs
#print axioms SmithLayers.Matching.Arcs
#print SmithLayers.Matching.Arcs.opens
#print axioms SmithLayers.Matching.Arcs.opens
#print SmithLayers.Matching.Arcs.Latest
#print axioms SmithLayers.Matching.Arcs.Latest
#print SmithLayers.Matching.Arcs.Noncrossing
#print axioms SmithLayers.Matching.Arcs.Noncrossing
#check SmithLayers.Matching.Arcs.disj
#print axioms SmithLayers.Matching.Arcs.disj
#check SmithLayers.Matching.Arcs.together
#print axioms SmithLayers.Matching.Arcs.together
#check SmithLayers.Matching.Arcs.prefix_sub
#print axioms SmithLayers.Matching.Arcs.prefix_sub
#check SmithLayers.Matching.Arcs.ballot
#print axioms SmithLayers.Matching.Arcs.ballot
#check SmithLayers.Matching.Arcs.complete
#print axioms SmithLayers.Matching.Arcs.complete
#check SmithLayers.Matching.Arcs.latest_free
#print axioms SmithLayers.Matching.Arcs.latest_free
#check SmithLayers.Matching.Arcs.forced
#print axioms SmithLayers.Matching.Arcs.forced
#check SmithLayers.Matching.Arcs.latest_eq
#print axioms SmithLayers.Matching.Arcs.latest_eq
#check SmithLayers.Equal.col_mem
#print axioms SmithLayers.Equal.col_mem
#check SmithLayers.Equal.col_le
#print axioms SmithLayers.Equal.col_le
#print SmithLayers.Equal.Small
#print axioms SmithLayers.Equal.Small
#print SmithLayers.Equal.labels
#print axioms SmithLayers.Equal.labels
#check SmithLayers.Equal.lower
#print axioms SmithLayers.Equal.lower
#check SmithLayers.Equal.first_col
#print axioms SmithLayers.Equal.first_col
#check SmithLayers.Equal.second_col
#print axioms SmithLayers.Equal.second_col
#check SmithLayers.Equal.third_col
#print axioms SmithLayers.Equal.third_col
#print SmithLayers.Equal.axes
#print axioms SmithLayers.Equal.axes
#print SmithLayers.Equal.cuts
#print axioms SmithLayers.Equal.cuts
#check SmithLayers.Equal.axes_zero
#print axioms SmithLayers.Equal.axes_zero
#check SmithLayers.Equal.support_mem
#print axioms SmithLayers.Equal.support_mem
#check SmithLayers.Equal.cuts_eq
#print axioms SmithLayers.Equal.cuts_eq
#check SmithLayers.Matching.top_iff
#print axioms SmithLayers.Matching.top_iff
#print SmithLayers.Matching.arcs
#print axioms SmithLayers.Matching.arcs
#check SmithLayers.Matching.complete
#print axioms SmithLayers.Matching.complete
#check SmithLayers.Matching.no_crossing
#print axioms SmithLayers.Matching.no_crossing
#print SmithLayers.Matching.Perfect
#print axioms SmithLayers.Matching.Perfect
#check SmithLayers.Matching.as_tag
#print axioms SmithLayers.Matching.as_tag
#print SmithLayers.Matching.endpoints
#print axioms SmithLayers.Matching.endpoints
#check SmithLayers.Matching.catalan
#print axioms SmithLayers.Matching.catalan
#print SmithLayers.Measure.QuotientRows
#print axioms SmithLayers.Measure.QuotientRows
#print SmithLayers.Measure.Retracts
#print axioms SmithLayers.Measure.Retracts
#print SmithLayers.Measure.Presents
#print axioms SmithLayers.Measure.Presents
#check SmithLayers.Measure.canonical_rows
#print axioms SmithLayers.Measure.canonical_rows
#check SmithLayers.Measure.QuotientRows.cast
#print axioms SmithLayers.Measure.QuotientRows.cast
#check SmithLayers.Measure.Retracts.cast
#print axioms SmithLayers.Measure.Retracts.cast
#check SmithLayers.Measure.Presents.cast
#print axioms SmithLayers.Measure.Presents.cast
#check SmithLayers.Measure.Presents.same
#print axioms SmithLayers.Measure.Presents.same
#check SmithLayers.Measure.pre_diagonal
#print axioms SmithLayers.Measure.pre_diagonal
#check SmithLayers.Measure.rows_weaker
#print axioms SmithLayers.Measure.rows_weaker
#check SmithLayers.Measure.equivalent_rows
#print axioms SmithLayers.Measure.equivalent_rows
#check SmithLayers.Measure.change_tests
#print axioms SmithLayers.Measure.change_tests
#check SmithLayers.Integral.undo_two
#print axioms SmithLayers.Integral.undo_two
#check SmithLayers.Integral.gcd_test
#print axioms SmithLayers.Integral.gcd_test
#print SmithLayers.Integral.rotate
#print axioms SmithLayers.Integral.rotate
#check SmithLayers.Integral.rotate_bijective
#print axioms SmithLayers.Integral.rotate_bijective
#print SmithLayers.Integral.natDiag
#print axioms SmithLayers.Integral.natDiag
#print SmithLayers.Integral.replaceTwo
#print axioms SmithLayers.Integral.replaceTwo
#check SmithLayers.Integral.change_two
#print axioms SmithLayers.Integral.change_two
#check SmithLayers.Integral.gcd_pair
#print axioms SmithLayers.Integral.gcd_pair
#check SmithLayers.Integral.reflect_level
#print axioms SmithLayers.Integral.reflect_level
#check SmithLayers.Integral.separate_level
#print axioms SmithLayers.Integral.separate_level
#print SmithLayers.Integral.incidence
#print axioms SmithLayers.Integral.incidence
#check SmithLayers.Integral.act_moment
#print axioms SmithLayers.Integral.act_moment
#check SmithLayers.Integral.basis_size
#print axioms SmithLayers.Integral.basis_size
#check SmithLayers.Integral.bier_basis
#print axioms SmithLayers.Integral.bier_basis
#check SmithLayers.Integral.all_coordinates
#print axioms SmithLayers.Integral.all_coordinates
#print SmithLayers.Tensor.Sites
#print axioms SmithLayers.Tensor.Sites
#print SmithLayers.Tensor.bits
#print axioms SmithLayers.Tensor.bits
#print SmithLayers.Tensor.read
#print axioms SmithLayers.Tensor.read
#print SmithLayers.Tensor.marks
#print axioms SmithLayers.Tensor.marks
#check SmithLayers.Tensor.marks_mem
#print axioms SmithLayers.Tensor.marks_mem
#check SmithLayers.Tensor.marks_sub
#print axioms SmithLayers.Tensor.marks_sub
#check SmithLayers.Tensor.read_bits
#print axioms SmithLayers.Tensor.read_bits
#check SmithLayers.Tensor.bits_read
#print axioms SmithLayers.Tensor.bits_read
#check SmithLayers.Tensor.flip_marks
#print axioms SmithLayers.Tensor.flip_marks
#check SmithLayers.Tensor.bits_order
#print axioms SmithLayers.Tensor.bits_order
#check SmithLayers.Tensor.marks_mono
#print axioms SmithLayers.Tensor.marks_mono
#check SmithLayers.Tensor.bits_flip
#print axioms SmithLayers.Tensor.bits_flip
#print SmithLayers.Tensor.Pos
#print axioms SmithLayers.Tensor.Pos
#print SmithLayers.Tensor.HeavyWord
#print axioms SmithLayers.Tensor.HeavyWord
#print SmithLayers.Tensor.make
#print axioms SmithLayers.Tensor.make
#print SmithLayers.Tensor.leaves
#print axioms SmithLayers.Tensor.leaves
#print SmithLayers.Tensor.weight
#print axioms SmithLayers.Tensor.weight
#check SmithLayers.Tensor.leaves_sub
#print axioms SmithLayers.Tensor.leaves_sub
#check SmithLayers.Tensor.leaves_make
#print axioms SmithLayers.Tensor.leaves_make
#check SmithLayers.Tensor.weight_make
#print axioms SmithLayers.Tensor.weight_make
#check SmithLayers.Tensor.recover
#print axioms SmithLayers.Tensor.recover
#check SmithLayers.Tensor.weight_flip
#print axioms SmithLayers.Tensor.weight_flip
#check SmithLayers.Tensor.make_order
#print axioms SmithLayers.Tensor.make_order
#check SmithLayers.Tensor.make_flip
#print axioms SmithLayers.Tensor.make_flip
#check SmithLayers.Tensor.weight_mono
#print axioms SmithLayers.Tensor.weight_mono
#print SmithLayers.Measure.slope
#print axioms SmithLayers.Measure.slope
#print SmithLayers.Measure.mixed
#print axioms SmithLayers.Measure.mixed
#check SmithLayers.Measure.slope_cast
#print axioms SmithLayers.Measure.slope_cast
#check SmithLayers.Measure.mixed_cast
#print axioms SmithLayers.Measure.mixed_cast
#check SmithLayers.Measure.slope_pre
#print axioms SmithLayers.Measure.slope_pre
#check SmithLayers.Measure.horizontal
#print axioms SmithLayers.Measure.horizontal
#check SmithLayers.Measure.mixed_size
#print axioms SmithLayers.Measure.mixed_size
#check SmithLayers.Measure.sum_floor
#print axioms SmithLayers.Measure.sum_floor
#check SmithLayers.Measure.mixed_dimension
#print axioms SmithLayers.Measure.mixed_dimension
#check SmithLayers.Measure.mixed_at
#print axioms SmithLayers.Measure.mixed_at
#check SmithLayers.Measure.mixed_residue
#print axioms SmithLayers.Measure.mixed_residue
#check SmithLayers.Local.side
#print axioms SmithLayers.Local.side
#check SmithLayers.Local.above
#print axioms SmithLayers.Local.above
#print SmithLayers.Local.block
#print axioms SmithLayers.Local.block
#check SmithLayers.Local.both
#print axioms SmithLayers.Local.both
#print SmithLayers.Local.box
#print axioms SmithLayers.Local.box
#check SmithLayers.Local.box_spec
#print axioms SmithLayers.Local.box_spec
#check SmithLayers.Local.box_rational
#print axioms SmithLayers.Local.box_rational
#check SmithLayers.Local.plus_image
#print axioms SmithLayers.Local.plus_image
#print SmithLayers.Local.solve
#print axioms SmithLayers.Local.solve
#check SmithLayers.Local.solve_spec
#print axioms SmithLayers.Local.solve_spec
#print SmithLayers.Local.snd
#print axioms SmithLayers.Local.snd
#check SmithLayers.Local.last
#print axioms SmithLayers.Local.last
#check SmithLayers.Local.projected
#print axioms SmithLayers.Local.projected
#print SmithLayers.heavyTail
#print axioms SmithLayers.heavyTail
#check SmithLayers.top_bridge
#print axioms SmithLayers.top_bridge
#check SmithLayers.low_bridge
#print axioms SmithLayers.low_bridge
#check SmithLayers.bridge
#print axioms SmithLayers.bridge
#check SmithLayers.incidence_system
#print axioms SmithLayers.incidence_system
#check SmithLayers.Matching.final_three
#print axioms SmithLayers.Matching.final_three
#check SmithLayers.Matching.positions
#print axioms SmithLayers.Matching.positions
#check SmithLayers.Matching.full_rank
#print axioms SmithLayers.Matching.full_rank
#check SmithLayers.Matching.small_weights
#print axioms SmithLayers.Matching.small_weights
#check SmithLayers.Matching.catalan_rank
#print axioms SmithLayers.Matching.catalan_rank
#check SmithLayers.Matching.integral_relations
#print axioms SmithLayers.Matching.integral_relations
#check SmithLayers.Matching.matching_basis
#print axioms SmithLayers.Matching.matching_basis
#print SmithLayers.Extra.array
#print axioms SmithLayers.Extra.array
#print SmithLayers.Extra.table
#print axioms SmithLayers.Extra.table
#print SmithLayers.Extra.basis
#print axioms SmithLayers.Extra.basis
#print SmithLayers.Extra.recov
#print axioms SmithLayers.Extra.recov
#print SmithLayers.Extra.expand
#print axioms SmithLayers.Extra.expand
#check SmithLayers.Extra.certificate
#print axioms SmithLayers.Extra.certificate
#print SmithLayers.Extra.row
#print axioms SmithLayers.Extra.row
#print SmithLayers.Extra.col
#print axioms SmithLayers.Extra.col
#check SmithLayers.Extra.row_bij
#print axioms SmithLayers.Extra.row_bij
#check SmithLayers.Extra.col_bij
#print axioms SmithLayers.Extra.col_bij
#print SmithLayers.Extra.pairs
#print axioms SmithLayers.Extra.pairs
#print SmithLayers.Extra.affine
#print axioms SmithLayers.Extra.affine
#check SmithLayers.Extra.emitted
#print axioms SmithLayers.Extra.emitted
#check SmithLayers.Extra.act_table
#print axioms SmithLayers.Extra.act_table
#check SmithLayers.Extra.act_basis
#print axioms SmithLayers.Extra.act_basis
#check SmithLayers.Extra.basis_test
#print axioms SmithLayers.Extra.basis_test
#print SmithLayers.Extra.raised
#print axioms SmithLayers.Extra.raised
#check SmithLayers.Extra.affine_rows
#print axioms SmithLayers.Extra.affine_rows
#check SmithLayers.Extra.affine_conditions
#print axioms SmithLayers.Extra.affine_conditions
#check SmithLayers.Integral.Reform.trans
#print axioms SmithLayers.Integral.Reform.trans
#check SmithLayers.Integral.Reform.symm
#print axioms SmithLayers.Integral.Reform.symm
#check SmithLayers.Integral.Reform.self
#print axioms SmithLayers.Integral.Reform.self
#check SmithLayers.Integral.Reform.of_change
#print axioms SmithLayers.Integral.Reform.of_change
#check SmithLayers.Integral.inverse_of_bijective
#print axioms SmithLayers.Integral.inverse_of_bijective
#print SmithLayers.Integral.naturalMatrix
#print axioms SmithLayers.Integral.naturalMatrix
#print SmithLayers.Integral.Natural
#print axioms SmithLayers.Integral.Natural
#check SmithLayers.Integral.Natural.matrix
#print axioms SmithLayers.Integral.Natural.matrix
#check SmithLayers.Integral.Natural.reform
#print axioms SmithLayers.Integral.Natural.reform
#check SmithLayers.Integral.Reform.test
#print axioms SmithLayers.Integral.Reform.test
#check SmithLayers.Weighted.content_prime
#print axioms SmithLayers.Weighted.content_prime
#check SmithLayers.Weighted.prime_test
#print axioms SmithLayers.Weighted.prime_test
#check SmithLayers.Weighted.parity_test
#print axioms SmithLayers.Weighted.parity_test
#check SmithLayers.Weighted.content_pos
#print axioms SmithLayers.Weighted.content_pos
#check SmithLayers.Weighted.eps_pos
#print axioms SmithLayers.Weighted.eps_pos
#check SmithLayers.Weighted.base_ordered
#print axioms SmithLayers.Weighted.base_ordered
#check SmithLayers.Weighted.cut_smith
#print axioms SmithLayers.Weighted.cut_smith
#check SmithLayers.Weighted.field_count
#print axioms SmithLayers.Weighted.field_count
#check SmithLayers.Weighted.cut_rank
#print axioms SmithLayers.Weighted.cut_rank
#check SmithLayers.Weighted.cut_index
#print axioms SmithLayers.Weighted.cut_index
#check SmithLayers.Weighted.augmented_rank
#print axioms SmithLayers.Weighted.augmented_rank
#check SmithLayers.Weighted.augmented_smith
#print axioms SmithLayers.Weighted.augmented_smith
#check SmithLayers.Tensor.reindex_cols
#print axioms SmithLayers.Tensor.reindex_cols
#check SmithLayers.Tensor.delete_first
#print axioms SmithLayers.Tensor.delete_first
#check SmithLayers.Tensor.eliminate
#print axioms SmithLayers.Tensor.eliminate
#check SmithLayers.Tensor.padded_total
#print axioms SmithLayers.Tensor.padded_total
#print SmithLayers.Tensor.eraseIso
#print axioms SmithLayers.Tensor.eraseIso
#print SmithLayers.Tensor.select
#print axioms SmithLayers.Tensor.select
#print SmithLayers.Tensor.inject
#print axioms SmithLayers.Tensor.inject
#check SmithLayers.Tensor.pick
#print axioms SmithLayers.Tensor.pick
#check SmithLayers.Tensor.take
#print axioms SmithLayers.Tensor.take
#check SmithLayers.Tensor.proj_split
#print axioms SmithLayers.Tensor.proj_split
#check SmithLayers.Tensor.quotient_by_rest
#print axioms SmithLayers.Tensor.quotient_by_rest
#check SmithLayers.Matching.Arcs.available
#print axioms SmithLayers.Matching.Arcs.available
#print SmithLayers.Matching.Arcs.close
#print axioms SmithLayers.Matching.Arcs.close
#check SmithLayers.Matching.Arcs.close_latest
#print axioms SmithLayers.Matching.Arcs.close_latest
#check SmithLayers.Matching.Arcs.construct
#print axioms SmithLayers.Matching.Arcs.construct
#check SmithLayers.Observer.decay
#print axioms SmithLayers.Observer.decay
#check SmithLayers.Observer.thresholds
#print axioms SmithLayers.Observer.thresholds
#print SmithLayers.Observer.embed
#print axioms SmithLayers.Observer.embed
#check SmithLayers.Observer.embed_split
#print axioms SmithLayers.Observer.embed_split
#check SmithLayers.Observer.image_bound
#print axioms SmithLayers.Observer.image_bound
#check SmithLayers.Observer.projections
#print axioms SmithLayers.Observer.projections
#print SmithLayers.Observer.Strict
#print axioms SmithLayers.Observer.Strict
#print SmithLayers.Observer.Strict.push
#print axioms SmithLayers.Observer.Strict.push
#print SmithLayers.Observer.Strict.agrees
#print axioms SmithLayers.Observer.Strict.agrees
#print SmithLayers.Observer.Strict.tests
#print axioms SmithLayers.Observer.Strict.tests
#check SmithLayers.Observer.Strict.one_way
#print axioms SmithLayers.Observer.Strict.one_way
#check SmithLayers.Observer.Strict.equivalent
#print axioms SmithLayers.Observer.Strict.equivalent
#check SmithLayers.Measure.directed_join
#print axioms SmithLayers.Measure.directed_join
#check SmithLayers.Measure.cost_mono
#print axioms SmithLayers.Measure.cost_mono
#check SmithLayers.Measure.block_full
#print axioms SmithLayers.Measure.block_full
#check SmithLayers.Measure.profile_on_pure
#print axioms SmithLayers.Measure.profile_on_pure
#check SmithLayers.Measure.mixed_complement
#print axioms SmithLayers.Measure.mixed_complement
#print SmithLayers.Observer.Covered
#print axioms SmithLayers.Observer.Covered
#print SmithLayers.Observer.Strict.stage
#print axioms SmithLayers.Observer.Strict.stage
#print SmithLayers.Observer.Strict.chooseAt
#print axioms SmithLayers.Observer.Strict.chooseAt
#print SmithLayers.Observer.Strict.atTarget
#print axioms SmithLayers.Observer.Strict.atTarget
#print SmithLayers.Observer.Strict.Respects
#print axioms SmithLayers.Observer.Strict.Respects
#check SmithLayers.Observer.Strict.chosen
#print axioms SmithLayers.Observer.Strict.chosen
#check SmithLayers.Observer.Strict.by_stage
#print axioms SmithLayers.Observer.Strict.by_stage
#check SmithLayers.Observer.Strict.ext_stage
#print axioms SmithLayers.Observer.Strict.ext_stage
#check SmithLayers.Observer.Strict.unique_limit
#print axioms SmithLayers.Observer.Strict.unique_limit
#check SmithLayers.Observer.Strict.targets
#print axioms SmithLayers.Observer.Strict.targets
#check SmithLayers.Observer.Strict.extension
#print axioms SmithLayers.Observer.Strict.extension
#print SmithLayers.Observer.Strict.send
#print axioms SmithLayers.Observer.Strict.send
#check SmithLayers.Observer.Strict.respects
#print axioms SmithLayers.Observer.Strict.respects
#check SmithLayers.Observer.Strict.isometry
#print axioms SmithLayers.Observer.Strict.isometry
#print SmithLayers.Observer.Strict.InverseOn
#print axioms SmithLayers.Observer.Strict.InverseOn
#check SmithLayers.Observer.Strict.backwards
#print axioms SmithLayers.Observer.Strict.backwards
#check SmithLayers.Observer.Strict.undo
#print axioms SmithLayers.Observer.Strict.undo
#print SmithLayers.Observer.Strict.iso
#print axioms SmithLayers.Observer.Strict.iso
#check SmithLayers.Observer.Strict.unique_extension
#print axioms SmithLayers.Observer.Strict.unique_extension
#print SmithLayers.Equal.cone
#print axioms SmithLayers.Equal.cone
#print SmithLayers.Equal.strip
#print axioms SmithLayers.Equal.strip
#check SmithLayers.Equal.extend_strip
#print axioms SmithLayers.Equal.extend_strip
#check SmithLayers.Equal.delta_cone
#print axioms SmithLayers.Equal.delta_cone
#check SmithLayers.Equal.cone_mem
#print axioms SmithLayers.Equal.cone_mem
#print SmithLayers.Equal.build
#print axioms SmithLayers.Equal.build
#check SmithLayers.Equal.build_apply
#print axioms SmithLayers.Equal.build_apply
#check SmithLayers.Equal.build_mem
#print axioms SmithLayers.Equal.build_mem
#print SmithLayers.Equal.square
#print axioms SmithLayers.Equal.square
#print SmithLayers.Equal.shift
#print axioms SmithLayers.Equal.shift
#check SmithLayers.Equal.shift_rows
#print axioms SmithLayers.Equal.shift_rows
#check SmithLayers.Equal.shift_det
#print axioms SmithLayers.Equal.shift_det
#check SmithLayers.Equal.consecutive_det
#print axioms SmithLayers.Equal.consecutive_det
#print SmithLayers.Weighted.yVal
#print axioms SmithLayers.Weighted.yVal
#print SmithLayers.Weighted.zVal
#print axioms SmithLayers.Weighted.zVal
#print SmithLayers.Weighted.moments
#print axioms SmithLayers.Weighted.moments
#print SmithLayers.Weighted.tails
#print axioms SmithLayers.Weighted.tails
#print SmithLayers.Weighted.lowError
#print axioms SmithLayers.Weighted.lowError
#print SmithLayers.Weighted.tagError
#print axioms SmithLayers.Weighted.tagError
#print SmithLayers.Weighted.extract
#print axioms SmithLayers.Weighted.extract
#check SmithLayers.Weighted.tail_value
#print axioms SmithLayers.Weighted.tail_value
#check SmithLayers.Weighted.zero_lows
#print axioms SmithLayers.Weighted.zero_lows
#check SmithLayers.Weighted.zero_tags
#print axioms SmithLayers.Weighted.zero_tags
#check SmithLayers.Weighted.reduction_test
#print axioms SmithLayers.Weighted.reduction_test
#check SmithLayers.Weighted.map_moments
#print axioms SmithLayers.Weighted.map_moments
#check SmithLayers.Weighted.extract_natural
#print axioms SmithLayers.Weighted.extract_natural
#check SmithLayers.Weighted.extract_separates
#print axioms SmithLayers.Weighted.extract_separates
#check SmithLayers.Weighted.extract_inverse
#print axioms SmithLayers.Weighted.extract_inverse
#check SmithLayers.Weighted.extract_bijective
#print axioms SmithLayers.Weighted.extract_bijective
#print SmithLayers.Measure.amp
#print axioms SmithLayers.Measure.amp
#check SmithLayers.Measure.cast_amp
#print axioms SmithLayers.Measure.cast_amp
#check SmithLayers.Measure.amp_one
#print axioms SmithLayers.Measure.amp_one
#check SmithLayers.Measure.amp_mul
#print axioms SmithLayers.Measure.amp_mul
#check SmithLayers.Measure.amp_add
#print axioms SmithLayers.Measure.amp_add
#check SmithLayers.Measure.amp_zero
#print axioms SmithLayers.Measure.amp_zero
#check SmithLayers.Measure.cast_product
#print axioms SmithLayers.Measure.cast_product
#check SmithLayers.Measure.cast_sum
#print axioms SmithLayers.Measure.cast_sum
#check SmithLayers.Measure.cast_id
#print axioms SmithLayers.Measure.cast_id
#check SmithLayers.Measure.cast_nil
#print axioms SmithLayers.Measure.cast_nil
#check SmithLayers.Measure.cast_diag
#print axioms SmithLayers.Measure.cast_diag
#check SmithLayers.Measure.cast_self
#print axioms SmithLayers.Measure.cast_self
#check SmithLayers.Measure.cast_cols
#print axioms SmithLayers.Measure.cast_cols
#print SmithLayers.Measure.copies
#print axioms SmithLayers.Measure.copies
#check SmithLayers.Measure.copies_sup
#print axioms SmithLayers.Measure.copies_sup
#check SmithLayers.Measure.copies_inf
#print axioms SmithLayers.Measure.copies_inf
#check SmithLayers.Measure.copies_bot
#print axioms SmithLayers.Measure.copies_bot
#check SmithLayers.Measure.copies_top
#print axioms SmithLayers.Measure.copies_top
#check SmithLayers.Measure.copies_rel
#print axioms SmithLayers.Measure.copies_rel
#check SmithLayers.Measure.copies_dim
#print axioms SmithLayers.Measure.copies_dim
#check SmithLayers.Measure.col_action
#print axioms SmithLayers.Measure.col_action
#check SmithLayers.Measure.copies_map
#print axioms SmithLayers.Measure.copies_map
#check SmithLayers.Measure.pre_copies
#print axioms SmithLayers.Measure.pre_copies
#check SmithLayers.Measure.onto_copies
#print axioms SmithLayers.Measure.onto_copies
#print SmithLayers.Measure.badColumn
#print axioms SmithLayers.Measure.badColumn
#print SmithLayers.Measure.badPair
#print axioms SmithLayers.Measure.badPair
#check SmithLayers.Measure.bad_cast
#print axioms SmithLayers.Measure.bad_cast
#check SmithLayers.Measure.bad_size
#print axioms SmithLayers.Measure.bad_size
#check SmithLayers.Measure.not_split
#print axioms SmithLayers.Measure.not_split
#check SmithLayers.Measure.no_quotient_row
#print axioms SmithLayers.Measure.no_quotient_row
#check SmithLayers.Measure.top_mass
#print axioms SmithLayers.Measure.top_mass
#check SmithLayers.Measure.bad_length
#print axioms SmithLayers.Measure.bad_length
#check SmithLayers.Measure.failed_prediction
#print axioms SmithLayers.Measure.failed_prediction
#check SmithLayers.Weighted.plain_counts
#print axioms SmithLayers.Weighted.plain_counts
#check SmithLayers.Weighted.modulo_four
#print axioms SmithLayers.Weighted.modulo_four
#check SmithLayers.Weighted.cut_field_two
#print axioms SmithLayers.Weighted.cut_field_two
#check SmithLayers.Weighted.five_loss
#print axioms SmithLayers.Weighted.five_loss
#check SmithLayers.Weighted.weights_three_four
#print axioms SmithLayers.Weighted.weights_three_four
#check SmithLayers.count_extensions
#print axioms SmithLayers.count_extensions
#print SmithLayers.ordinary
#print axioms SmithLayers.ordinary
#print SmithLayers.weighted
#print axioms SmithLayers.weighted
#check SmithLayers.transform
#print axioms SmithLayers.transform
#check SmithLayers.cut_equations
#print axioms SmithLayers.cut_equations
#check SmithLayers.Measure.order54
#print axioms SmithLayers.Measure.order54
#check SmithLayers.Measure.lower_control
#print axioms SmithLayers.Measure.lower_control
#check SmithLayers.Measure.repeated_four_layers
#print axioms SmithLayers.Measure.repeated_four_layers
#print SmithLayers.Duality.Between
#print axioms SmithLayers.Duality.Between
#print SmithLayers.Duality.includeBetween
#print axioms SmithLayers.Duality.includeBetween
#check SmithLayers.Duality.include_injective
#print axioms SmithLayers.Duality.include_injective
#print SmithLayers.Duality.between_equiv
#print axioms SmithLayers.Duality.between_equiv
#print SmithLayers.Duality.Triple
#print axioms SmithLayers.Duality.Triple
#print SmithLayers.Duality.Total
#print axioms SmithLayers.Duality.Total
#check SmithLayers.Duality.dist_le
#print axioms SmithLayers.Duality.dist_le
#print SmithLayers.Duality.duality
#print axioms SmithLayers.Duality.duality
#check SmithLayers.Duality.bidual
#print axioms SmithLayers.Duality.bidual
#print SmithLayers.Duality.recover
#print axioms SmithLayers.Duality.recover
#check SmithLayers.Duality.free_defect
#print axioms SmithLayers.Duality.free_defect
#check SmithLayers.Local.undo
#print axioms SmithLayers.Local.undo
#check SmithLayers.Local.remaining
#print axioms SmithLayers.Local.remaining
#check SmithLayers.Local.visible
#print axioms SmithLayers.Local.visible
#check SmithLayers.Local.late
#print axioms SmithLayers.Local.late
#check SmithLayers.Local.reversed
#print axioms SmithLayers.Local.reversed
#check SmithLayers.Local.forever
#print axioms SmithLayers.Local.forever
#check SmithLayers.Observer.Strict.monotone
#print axioms SmithLayers.Observer.Strict.monotone
#check SmithLayers.Observer.read_mono
#print axioms SmithLayers.Observer.read_mono
#check SmithLayers.Observer.sandwich
#print axioms SmithLayers.Observer.sandwich
#check SmithLayers.Observer.lipschitz
#print axioms SmithLayers.Observer.lipschitz
#check SmithLayers.Observer.generated_suffice
#print axioms SmithLayers.Observer.generated_suffice
#check SmithLayers.first_layer
#print axioms SmithLayers.first_layer
#check SmithLayers.divide_image
#print axioms SmithLayers.divide_image
#print SmithLayers.Meter
#print axioms SmithLayers.Meter
#print SmithLayers.Meter.cut
#print axioms SmithLayers.Meter.cut
#print SmithLayers.Meter.readAt
#print axioms SmithLayers.Meter.readAt
#print SmithLayers.Meter.gap
#print axioms SmithLayers.Meter.gap
#print SmithLayers.Meter.thick
#print axioms SmithLayers.Meter.thick
#check SmithLayers.Meter.next_cut
#print axioms SmithLayers.Meter.next_cut
#check SmithLayers.Meter.sum_cut
#print axioms SmithLayers.Meter.sum_cut
#check SmithLayers.Meter.prefix_exact
#print axioms SmithLayers.Meter.prefix_exact
#check SmithLayers.Meter.directed
#print axioms SmithLayers.Meter.directed
#print SmithLayers.Observer.Input
#print axioms SmithLayers.Observer.Input
#print SmithLayers.Observer.add
#print axioms SmithLayers.Observer.add
#print SmithLayers.Observer.advance
#print axioms SmithLayers.Observer.advance
#print SmithLayers.Observer.value
#print axioms SmithLayers.Observer.value
#print SmithLayers.Observer.measure
#print axioms SmithLayers.Observer.measure
#print SmithLayers.Observer.amount
#print axioms SmithLayers.Observer.amount
#print SmithLayers.Observer.row
#print axioms SmithLayers.Observer.row
#print SmithLayers.Observer.due
#print axioms SmithLayers.Observer.due
#print SmithLayers.Observer.record
#print axioms SmithLayers.Observer.record
#check SmithLayers.Observer.rel_left
#print axioms SmithLayers.Observer.rel_left
#check SmithLayers.Observer.rel_right
#print axioms SmithLayers.Observer.rel_right
#check SmithLayers.Observer.value_add
#print axioms SmithLayers.Observer.value_add
#check SmithLayers.Observer.value_closed
#print axioms SmithLayers.Observer.value_closed
#check SmithLayers.Observer.value_le
#print axioms SmithLayers.Observer.value_le
#check SmithLayers.Observer.at_next
#print axioms SmithLayers.Observer.at_next
#check SmithLayers.Observer.divided
#print axioms SmithLayers.Observer.divided
#check SmithLayers.Observer.advance_mono
#print axioms SmithLayers.Observer.advance_mono
#check SmithLayers.Observer.increasing
#print axioms SmithLayers.Observer.increasing
#check SmithLayers.Observer.read_le
#print axioms SmithLayers.Observer.read_le
#check SmithLayers.Observer.history
#print axioms SmithLayers.Observer.history
#check SmithLayers.Observer.ordered
#print axioms SmithLayers.Observer.ordered
#check SmithLayers.Observer.readings_grow
#print axioms SmithLayers.Observer.readings_grow
#print SmithLayers.eps
#print axioms SmithLayers.eps
#print SmithLayers.mult
#print axioms SmithLayers.mult
#print SmithLayers.topRow
#print axioms SmithLayers.topRow
#print SmithLayers.lowRow
#print axioms SmithLayers.lowRow
#print SmithLayers.relations
#print axioms SmithLayers.relations
#check SmithLayers.content_divides
#print axioms SmithLayers.content_divides
#check SmithLayers.eps_coprime
#print axioms SmithLayers.eps_coprime
#check SmithLayers.adjacent
#print axioms SmithLayers.adjacent
#check SmithLayers.extreme
#print axioms SmithLayers.extreme
#check SmithLayers.last_coordinate
#print axioms SmithLayers.last_coordinate
#check SmithLayers.top_multiple
#print axioms SmithLayers.top_multiple
#check SmithLayers.contact_multiple
#print axioms SmithLayers.contact_multiple
#check SmithLayers.low_cancel
#print axioms SmithLayers.low_cancel
#check SmithLayers.top_cancel
#print axioms SmithLayers.top_cancel
#check SmithLayers.lower_iff
#print axioms SmithLayers.lower_iff
#check SmithLayers.first_iff
#print axioms SmithLayers.first_iff
#check SmithLayers.smith_layers
#print axioms SmithLayers.smith_layers
#print SmithLayers.Equal.value
#print axioms SmithLayers.Equal.value
#check SmithLayers.Equal.start
#print axioms SmithLayers.Equal.start
#check SmithLayers.Equal.diff
#print axioms SmithLayers.Equal.diff
#print SmithLayers.Equal.put
#print axioms SmithLayers.Equal.put
#check SmithLayers.Equal.fixed_sequence
#print axioms SmithLayers.Equal.fixed_sequence
#check SmithLayers.Equal.divide_window
#print axioms SmithLayers.Equal.divide_window
#print SmithLayers.Duality.Lattice
#print axioms SmithLayers.Duality.Lattice
#print SmithLayers.Duality.hull
#print axioms SmithLayers.Duality.hull
#print SmithLayers.Duality.Pure
#print axioms SmithLayers.Duality.Pure
#check SmithLayers.Duality.hull_iff
#print axioms SmithLayers.Duality.hull_iff
#check SmithLayers.Duality.hull_le
#print axioms SmithLayers.Duality.hull_le
#check SmithLayers.Duality.pure_hull
#print axioms SmithLayers.Duality.pure_hull
#check SmithLayers.Duality.pure_inf
#print axioms SmithLayers.Duality.pure_inf
#check SmithLayers.Duality.pure_quotient
#print axioms SmithLayers.Duality.pure_quotient
#check SmithLayers.Duality.retract
#print axioms SmithLayers.Duality.retract
#check SmithLayers.Duality.extend
#print axioms SmithLayers.Duality.extend
#check SmithLayers.Duality.hull_test
#print axioms SmithLayers.Duality.hull_test
#check SmithLayers.Duality.pure_ann
#print axioms SmithLayers.Duality.pure_ann
#check SmithLayers.Duality.polar
#print axioms SmithLayers.Duality.polar
#print SmithLayers.Duality.Paired.frac
#print axioms SmithLayers.Duality.Paired.frac
#check SmithLayers.Duality.Paired.symmetric
#print axioms SmithLayers.Duality.Paired.symmetric
#check SmithLayers.Duality.Paired.vanish
#print axioms SmithLayers.Duality.Paired.vanish
#check SmithLayers.Duality.Paired.replace
#print axioms SmithLayers.Duality.Paired.replace
#print SmithLayers.Duality.Paired.pairing
#print axioms SmithLayers.Duality.Paired.pairing
#check SmithLayers.Duality.Paired.pairing_flip
#print axioms SmithLayers.Duality.Paired.pairing_flip
#check SmithLayers.Duality.Paired.eval_lifts
#print axioms SmithLayers.Duality.Paired.eval_lifts
#check SmithLayers.Duality.Paired.right_add
#print axioms SmithLayers.Duality.Paired.right_add
#print SmithLayers.Duality.Paired.link
#print axioms SmithLayers.Duality.Paired.link
#check SmithLayers.Duality.smith_block
#print axioms SmithLayers.Duality.smith_block
#print SmithLayers.Duality.cutA
#print axioms SmithLayers.Duality.cutA
#print SmithLayers.Duality.cutB
#print axioms SmithLayers.Duality.cutB
#print SmithLayers.Duality.cutC
#print axioms SmithLayers.Duality.cutC
#print SmithLayers.Duality.DualDefect
#print axioms SmithLayers.Duality.DualDefect
#check SmithLayers.Duality.under_sum
#print axioms SmithLayers.Duality.under_sum
#check SmithLayers.Duality.separated_submodules
#print axioms SmithLayers.Duality.separated_submodules
#check SmithLayers.Duality.actual_sum
#print axioms SmithLayers.Duality.actual_sum
#check SmithLayers.Duality.original_free
#print axioms SmithLayers.Duality.original_free
#print SmithLayers.Duality.dual_cuts
#print axioms SmithLayers.Duality.dual_cuts
#check SmithLayers.Duality.no_half
#print axioms SmithLayers.Duality.no_half
#check SmithLayers.Duality.lines_fail
#print axioms SmithLayers.Duality.lines_fail
#print SmithLayers.Local.Presentation
#print axioms SmithLayers.Local.Presentation
#print SmithLayers.Local.Presentation.joint
#print axioms SmithLayers.Local.Presentation.joint
#print SmithLayers.Local.Presentation.divide
#print axioms SmithLayers.Local.Presentation.divide
#print SmithLayers.Local.Presentation.image
#print axioms SmithLayers.Local.Presentation.image
#print SmithLayers.Local.Presentation.rank
#print axioms SmithLayers.Local.Presentation.rank
#check SmithLayers.Local.Presentation.total
#print axioms SmithLayers.Local.Presentation.total
#check SmithLayers.Local.Presentation.disk
#print axioms SmithLayers.Local.Presentation.disk
#check SmithLayers.Local.Presentation.lifted
#print axioms SmithLayers.Local.Presentation.lifted
#print SmithLayers.Local.Presentation.observer
#print axioms SmithLayers.Local.Presentation.observer
#check SmithLayers.Local.Presentation.execute
#print axioms SmithLayers.Local.Presentation.execute
#check SmithLayers.Local.Presentation.execute_limit
#print axioms SmithLayers.Local.Presentation.execute_limit
#check SmithLayers.Local.diamond
#print axioms SmithLayers.Local.diamond
#print SmithLayers.Local.meter
#print axioms SmithLayers.Local.meter
#check SmithLayers.Local.finite_record
#print axioms SmithLayers.Local.finite_record
#check SmithLayers.Local.exact_limit
#print axioms SmithLayers.Local.exact_limit
#check SmithLayers.Local.complete
#print axioms SmithLayers.Local.complete
#print SmithLayers.Local.inputImage
#print axioms SmithLayers.Local.inputImage
#print SmithLayers.Local.residueImage
#print axioms SmithLayers.Local.residueImage
#print SmithLayers.Local.read
#print axioms SmithLayers.Local.read
#check SmithLayers.Local.red_image
#print axioms SmithLayers.Local.red_image
#check SmithLayers.Local.included
#print axioms SmithLayers.Local.included
#check SmithLayers.Local.residue_inclusion
#print axioms SmithLayers.Local.residue_inclusion
#check SmithLayers.Local.reduction_rank
#print axioms SmithLayers.Local.reduction_rank
#check SmithLayers.Local.first
#print axioms SmithLayers.Local.first
#check SmithLayers.Local.through
#print axioms SmithLayers.Local.through
#check SmithLayers.Local.bounds
#print axioms SmithLayers.Local.bounds
#check SmithLayers.Local.comparison
#print axioms SmithLayers.Local.comparison
#check SmithLayers.Local.ramified_two
#print axioms SmithLayers.Local.ramified_two
#check SmithLayers.alternating
#print axioms SmithLayers.alternating
#check SmithLayers.heavy_zero
#print axioms SmithLayers.heavy_zero
#check SmithLayers.omitted
#print axioms SmithLayers.omitted
#check SmithLayers.light_unique
#print axioms SmithLayers.light_unique
#print SmithLayers.Matching.atLeft
#print axioms SmithLayers.Matching.atLeft
#check SmithLayers.Matching.word_low
#print axioms SmithLayers.Matching.word_low
#check SmithLayers.Matching.word_high
#print axioms SmithLayers.Matching.word_high
#check SmithLayers.Matching.eq_make
#print axioms SmithLayers.Matching.eq_make
#check SmithLayers.Matching.first_entry
#print axioms SmithLayers.Matching.first_entry
#check SmithLayers.Matching.second_entry
#print axioms SmithLayers.Matching.second_entry
#check SmithLayers.Matching.diag_entry
#print axioms SmithLayers.Matching.diag_entry
#print SmithLayers.Matching.coefficients
#print axioms SmithLayers.Matching.coefficients
#check SmithLayers.Matching.expand
#print axioms SmithLayers.Matching.expand
#check SmithLayers.Matching.as_first
#print axioms SmithLayers.Matching.as_first
#check SmithLayers.Matching.as_second
#print axioms SmithLayers.Matching.as_second
#check SmithLayers.Matching.as_third
#print axioms SmithLayers.Matching.as_third
#print SmithLayers.Matching.Kernel
#print axioms SmithLayers.Matching.Kernel
#print SmithLayers.Matching.relation
#print axioms SmithLayers.Matching.relation
#check SmithLayers.Weighted.pascal_slots
#print axioms SmithLayers.Weighted.pascal_slots
#check SmithLayers.Weighted.panel_slots
#print axioms SmithLayers.Weighted.panel_slots
#check SmithLayers.Weighted.lead_limit
#print axioms SmithLayers.Weighted.lead_limit
#check SmithLayers.Weighted.binom_limit
#print axioms SmithLayers.Weighted.binom_limit
#check SmithLayers.Weighted.tail_limit
#print axioms SmithLayers.Weighted.tail_limit
#check SmithLayers.Weighted.scaled_limit
#print axioms SmithLayers.Weighted.scaled_limit
#check SmithLayers.Weighted.panel_bits
#print axioms SmithLayers.Weighted.panel_bits
#print SmithLayers.Local.linear
#print axioms SmithLayers.Local.linear
#print SmithLayers.Local.null
#print axioms SmithLayers.Local.null
#print SmithLayers.Local.span
#print axioms SmithLayers.Local.span
#check SmithLayers.Local.mv
#print axioms SmithLayers.Local.mv
#check SmithLayers.Local.product
#print axioms SmithLayers.Local.product
#check SmithLayers.Local.equations
#print axioms SmithLayers.Local.equations
#print SmithLayers.Local.equation
#print axioms SmithLayers.Local.equation
#print SmithLayers.Local.sp
#print axioms SmithLayers.Local.sp
#check SmithLayers.Local.on_rational
#print axioms SmithLayers.Local.on_rational
#check SmithLayers.Local.transport_zero
#print axioms SmithLayers.Local.transport_zero
#check SmithLayers.Local.unit_inj
#print axioms SmithLayers.Local.unit_inj
#check SmithLayers.Local.unit_rank
#print axioms SmithLayers.Local.unit_rank
#print SmithLayers.Extra.three
#print axioms SmithLayers.Extra.three
#check SmithLayers.Extra.pair_divisors
#print axioms SmithLayers.Extra.pair_divisors
#check SmithLayers.Extra.first_one
#print axioms SmithLayers.Extra.first_one
#check SmithLayers.Extra.affine_one
#print axioms SmithLayers.Extra.affine_one
#check SmithLayers.Extra.all_fields
#print axioms SmithLayers.Extra.all_fields
#check SmithLayers.Extra.enlarged_index
#print axioms SmithLayers.Extra.enlarged_index
#check SmithLayers.Extra.at_three
#print axioms SmithLayers.Extra.at_three
#check SmithLayers.Extra.exponent
#print axioms SmithLayers.Extra.exponent
#check SmithLayers.Extra.scaled_count
#print axioms SmithLayers.Extra.scaled_count
#check SmithLayers.Extra.scaled_spectrum
#print axioms SmithLayers.Extra.scaled_spectrum
#check SmithLayers.Extra.in_and_out
#print axioms SmithLayers.Extra.in_and_out
#check SmithLayers.Extra.marked_depth
#print axioms SmithLayers.Extra.marked_depth
#print SmithLayers.Extra.tau
#print axioms SmithLayers.Extra.tau
#check SmithLayers.Extra.pair_iff
#print axioms SmithLayers.Extra.pair_iff
#print SmithLayers.Extra.motion
#print axioms SmithLayers.Extra.motion
#check SmithLayers.Extra.motion_natural
#print axioms SmithLayers.Extra.motion_natural
#check SmithLayers.Extra.motion_bijective
#print axioms SmithLayers.Extra.motion_bijective
#print SmithLayers.Extra.factors
#print axioms SmithLayers.Extra.factors
#check SmithLayers.Extra.list_sorted
#print axioms SmithLayers.Extra.list_sorted
#check SmithLayers.Extra.factors_ordered
#print axioms SmithLayers.Extra.factors_ordered
#check SmithLayers.Extra.affine_smith
#print axioms SmithLayers.Extra.affine_smith
#check SmithLayers.Extra.pair_smith
#print axioms SmithLayers.Extra.pair_smith
#print SmithLayers.Extra.long
#print axioms SmithLayers.Extra.long
#check SmithLayers.Extra.enlarged
#print axioms SmithLayers.Extra.enlarged
#check SmithLayers.Extra.with_pairs
#print axioms SmithLayers.Extra.with_pairs
#print SmithLayers.Integral.Solutions
#print axioms SmithLayers.Integral.Solutions
#print SmithLayers.Integral.Killed
#print axioms SmithLayers.Integral.Killed
#print SmithLayers.Integral.killed
#print axioms SmithLayers.Integral.killed
#check SmithLayers.Integral.Reform.matches
#print axioms SmithLayers.Integral.Reform.matches
#print SmithLayers.Integral.diagonal_solutions
#print axioms SmithLayers.Integral.diagonal_solutions
#check SmithLayers.Integral.solution_count
#print axioms SmithLayers.Integral.solution_count
#check SmithLayers.Integral.killed_zero
#print axioms SmithLayers.Integral.killed_zero
#check SmithLayers.Integral.killed_one
#print axioms SmithLayers.Integral.killed_one
#check SmithLayers.Integral.killed_mod
#print axioms SmithLayers.Integral.killed_mod
#check SmithLayers.Integral.prime_gcd
#print axioms SmithLayers.Integral.prime_gcd
#check SmithLayers.Integral.modular_count
#print axioms SmithLayers.Integral.modular_count
#print SmithLayers.Integral.asHom
#print axioms SmithLayers.Integral.asHom
#print SmithLayers.Integral.Output
#print axioms SmithLayers.Integral.Output
#check SmithLayers.Integral.card_balance
#print axioms SmithLayers.Integral.card_balance
#check SmithLayers.Integral.output_count
#print axioms SmithLayers.Integral.output_count
#check SmithLayers.Integral.pad_count
#print axioms SmithLayers.Integral.pad_count
#print SmithLayers.Observer.reading
#print axioms SmithLayers.Observer.reading
#print SmithLayers.Observer.disk
#print axioms SmithLayers.Observer.disk
#check SmithLayers.Observer.first
#print axioms SmithLayers.Observer.first
#check SmithLayers.Observer.local_inclusion
#print axioms SmithLayers.Observer.local_inclusion
#check SmithLayers.Observer.inside_mark
#print axioms SmithLayers.Observer.inside_mark
#check SmithLayers.Observer.bounds
#print axioms SmithLayers.Observer.bounds
#print SmithLayers.Observer.last
#print axioms SmithLayers.Observer.last
#print SmithLayers.Observer.equation
#print axioms SmithLayers.Observer.equation
#check SmithLayers.Observer.last_cast
#print axioms SmithLayers.Observer.last_cast
#check SmithLayers.Observer.equation_local
#print axioms SmithLayers.Observer.equation_local
#print SmithLayers.Observer.prepared
#print axioms SmithLayers.Observer.prepared
#check SmithLayers.Observer.prepared_rational
#print axioms SmithLayers.Observer.prepared_rational
#check SmithLayers.Observer.prepared_upper
#print axioms SmithLayers.Observer.prepared_upper
#check SmithLayers.Observer.zero_interval
#print axioms SmithLayers.Observer.zero_interval
#check SmithLayers.Observer.prepared_bound
#print axioms SmithLayers.Observer.prepared_bound
#check SmithLayers.Observer.prepared_kernel
#print axioms SmithLayers.Observer.prepared_kernel
#check SmithLayers.Observer.complementary_reading
#print axioms SmithLayers.Observer.complementary_reading
#print SmithLayers.Five.times
#print axioms SmithLayers.Five.times
#print SmithLayers.Five.cut
#print axioms SmithLayers.Five.cut
#print SmithLayers.Five.basis
#print axioms SmithLayers.Five.basis
#print SmithLayers.Five.expand
#print axioms SmithLayers.Five.expand
#print SmithLayers.Five.recover
#print axioms SmithLayers.Five.recover
#check SmithLayers.Five.both_directions
#print axioms SmithLayers.Five.both_directions
#check SmithLayers.Five.profile
#print axioms SmithLayers.Five.profile
#check SmithLayers.Five.signed
#print axioms SmithLayers.Five.signed
#check SmithLayers.Five.three_powers
#print axioms SmithLayers.Five.three_powers
#print SmithLayers.Tensor.two
#print axioms SmithLayers.Tensor.two
#print SmithLayers.Tensor.five
#print axioms SmithLayers.Tensor.five
#print SmithLayers.Tensor.charge
#print axioms SmithLayers.Tensor.charge
#print SmithLayers.Tensor.visible
#print axioms SmithLayers.Tensor.visible
#print SmithLayers.Tensor.visible_dec
#print axioms SmithLayers.Tensor.visible_dec
#check SmithLayers.Tensor.prime_val
#print axioms SmithLayers.Tensor.prime_val
#check SmithLayers.Tensor.ten_val
#print axioms SmithLayers.Tensor.ten_val
#check SmithLayers.Tensor.ten_pow
#print axioms SmithLayers.Tensor.ten_pow
#check SmithLayers.Tensor.ten_visible
#print axioms SmithLayers.Tensor.ten_visible
#check SmithLayers.Tensor.panels
#print axioms SmithLayers.Tensor.panels
#check SmithLayers.Tensor.base_five
#print axioms SmithLayers.Tensor.base_five
#check SmithLayers.Tensor.at_five
#print axioms SmithLayers.Tensor.at_five
#check SmithLayers.Tensor.cut_five
#print axioms SmithLayers.Tensor.cut_five
#check SmithLayers.Tensor.sum_five
#print axioms SmithLayers.Tensor.sum_five
#check SmithLayers.Tensor.charge_valuation
#print axioms SmithLayers.Tensor.charge_valuation
#check SmithLayers.Tensor.log_formula
#print axioms SmithLayers.Tensor.log_formula
#print SmithLayers.Tensor.stackedEntries
#print axioms SmithLayers.Tensor.stackedEntries
#check SmithLayers.Tensor.stack_at_five
#print axioms SmithLayers.Tensor.stack_at_five
#print SmithLayers.Tensor.graphMatrix
#print axioms SmithLayers.Tensor.graphMatrix
#check SmithLayers.Tensor.graph_smith
#print axioms SmithLayers.Tensor.graph_smith
#check SmithLayers.Tensor.graph_index
#print axioms SmithLayers.Tensor.graph_index
#print SmithLayers.Tensor.addition
#print axioms SmithLayers.Tensor.addition
#print SmithLayers.Tensor.marksAt
#print axioms SmithLayers.Tensor.marksAt
#check SmithLayers.Tensor.marked_rank
#print axioms SmithLayers.Tensor.marked_rank
#check SmithLayers.Tensor.all_weights
#print axioms SmithLayers.Tensor.all_weights
#check SmithLayers.Tensor.same_reductions
#print axioms SmithLayers.Tensor.same_reductions
#check SmithLayers.Tensor.fixed_cost
#print axioms SmithLayers.Tensor.fixed_cost
#check SmithLayers.Tensor.other_cost
#print axioms SmithLayers.Tensor.other_cost
#check SmithLayers.Tensor.fixed_log
#print axioms SmithLayers.Tensor.fixed_log
#check SmithLayers.Tensor.fixed_ranks
#print axioms SmithLayers.Tensor.fixed_ranks
#check SmithLayers.Tensor.repeated_five
#print axioms SmithLayers.Tensor.repeated_five
#check SmithLayers.Tensor.full_unit
#print axioms SmithLayers.Tensor.full_unit
#check SmithLayers.Tensor.displayed_costs
#print axioms SmithLayers.Tensor.displayed_costs
#check SmithLayers.Equal.reflect_primitive
#print axioms SmithLayers.Equal.reflect_primitive
#print SmithLayers.Equal.flip
#print axioms SmithLayers.Equal.flip
#check SmithLayers.Equal.flip_flip
#print axioms SmithLayers.Equal.flip_flip
#print SmithLayers.Equal.summand
#print axioms SmithLayers.Equal.summand
#check SmithLayers.Equal.move
#print axioms SmithLayers.Equal.move
#print SmithLayers.Equal.exchange
#print axioms SmithLayers.Equal.exchange
#check SmithLayers.Equal.ex_sq
#print axioms SmithLayers.Equal.ex_sq
#print SmithLayers.Equal.other
#print axioms SmithLayers.Equal.other
#check SmithLayers.Equal.change_first
#print axioms SmithLayers.Equal.change_first
#check SmithLayers.Equal.change_second
#print axioms SmithLayers.Equal.change_second
#check SmithLayers.Equal.equal_weights
#print axioms SmithLayers.Equal.equal_weights
#print SmithLayers.topTags
#print axioms SmithLayers.topTags
#check SmithLayers.free_count
#print axioms SmithLayers.free_count
#print SmithLayers.prescribed
#print axioms SmithLayers.prescribed
#check SmithLayers.parameterize
#print axioms SmithLayers.parameterize
#check SmithLayers.small_two
#print axioms SmithLayers.small_two
#check SmithLayers.small_three
#print axioms SmithLayers.small_three
#print SmithLayers.Local.upper
#print axioms SmithLayers.Local.upper
#check SmithLayers.Local.realized
#print axioms SmithLayers.Local.realized
#check SmithLayers.Local.image_finite
#print axioms SmithLayers.Local.image_finite
#check SmithLayers.Local.rank_image
#print axioms SmithLayers.Local.rank_image
#check SmithLayers.Local.stationary
#print axioms SmithLayers.Local.stationary
#check SmithLayers.Local.eventually_exact
#print axioms SmithLayers.Local.eventually_exact
#check SmithLayers.Local.estimate
#print axioms SmithLayers.Local.estimate
#check SmithLayers.Local.weight_stage
#print axioms SmithLayers.Local.weight_stage
#check SmithLayers.Measure.value_eq
#print axioms SmithLayers.Measure.value_eq
#check SmithLayers.Measure.sum_exponents
#print axioms SmithLayers.Measure.sum_exponents
#print SmithLayers.Measure.weighted
#print axioms SmithLayers.Measure.weighted
#check SmithLayers.Measure.log_index
#print axioms SmithLayers.Measure.log_index
#check SmithLayers.Measure.full_from_diagonal
#print axioms SmithLayers.Measure.full_from_diagonal
#check SmithLayers.Duality.glue
#print axioms SmithLayers.Duality.glue
#check SmithLayers.Duality.ann_sum
#print axioms SmithLayers.Duality.ann_sum
#print SmithLayers.Measure.graph
#print axioms SmithLayers.Measure.graph
#check SmithLayers.Measure.graph_dim
#print axioms SmithLayers.Measure.graph_dim
#check SmithLayers.Measure.graph_horizontal
#print axioms SmithLayers.Measure.graph_horizontal
#check SmithLayers.Measure.graph_disjoint
#print axioms SmithLayers.Measure.graph_disjoint
#check SmithLayers.Measure.graph_local
#print axioms SmithLayers.Measure.graph_local
#check SmithLayers.Measure.graph_reduced
#print axioms SmithLayers.Measure.graph_reduced
#check SmithLayers.Measure.graph_reading
#print axioms SmithLayers.Measure.graph_reading
#check SmithLayers.Measure.graph_depth
#print axioms SmithLayers.Measure.graph_depth
#check SmithLayers.Measure.graph_profile
#print axioms SmithLayers.Measure.graph_profile
#check SmithLayers.Measure.graphs_in_block
#print axioms SmithLayers.Measure.graphs_in_block
#print SmithLayers.Measure.spectrum
#print axioms SmithLayers.Measure.spectrum
#check SmithLayers.Measure.spectrum_zero
#print axioms SmithLayers.Measure.spectrum_zero
#check SmithLayers.Measure.spectrum_mono
#print axioms SmithLayers.Measure.spectrum_mono
#check SmithLayers.Measure.first_drop
#print axioms SmithLayers.Measure.first_drop
#check SmithLayers.Measure.same_input
#print axioms SmithLayers.Measure.same_input
#check SmithLayers.Measure.equal_marks
#print axioms SmithLayers.Measure.equal_marks
#check SmithLayers.Measure.graph_slot
#print axioms SmithLayers.Measure.graph_slot
#check SmithLayers.Measure.graph_pair
#print axioms SmithLayers.Measure.graph_pair
#check SmithLayers.Measure.graph_full
#print axioms SmithLayers.Measure.graph_full
#check SmithLayers.Measure.graph_gap
#print axioms SmithLayers.Measure.graph_gap
#check SmithLayers.Observer.same_records
#print axioms SmithLayers.Observer.same_records
#check SmithLayers.Observer.depth_four
#print axioms SmithLayers.Observer.depth_four
#print SmithLayers.Observer.probeRow
#print axioms SmithLayers.Observer.probeRow
#check SmithLayers.Observer.probe_row
#print axioms SmithLayers.Observer.probe_row
#check SmithLayers.Observer.axes_only
#print axioms SmithLayers.Observer.axes_only
#check SmithLayers.Local.id_minus
#print axioms SmithLayers.Local.id_minus
#check SmithLayers.Local.split_span
#print axioms SmithLayers.Local.split_span
#check SmithLayers.Local.split_sp
#print axioms SmithLayers.Local.split_sp
#print SmithLayers.Local.select
#print axioms SmithLayers.Local.select
#print SmithLayers.Local.positions
#print axioms SmithLayers.Local.positions
#print SmithLayers.Local.activePart
#print axioms SmithLayers.Local.activePart
#check SmithLayers.Local.reassemble
#print axioms SmithLayers.Local.reassemble
#check SmithLayers.Local.pos_apply
#print axioms SmithLayers.Local.pos_apply
#check SmithLayers.Local.span_pos
#print axioms SmithLayers.Local.span_pos
#check SmithLayers.Local.span_full
#print axioms SmithLayers.Local.span_full
#check SmithLayers.Local.same_span
#print axioms SmithLayers.Local.same_span
#check SmithLayers.Local.active_frame
#print axioms SmithLayers.Local.active_frame
#check SmithLayers.Local.local_smith
#print axioms SmithLayers.Local.local_smith
#check SmithLayers.Local.pull_join
#print axioms SmithLayers.Local.pull_join
#check SmithLayers.Local.local_truncated
#print axioms SmithLayers.Local.local_truncated
#print SmithLayers.Integral.columns
#print axioms SmithLayers.Integral.columns
#print SmithLayers.Integral.Coker
#print axioms SmithLayers.Integral.Coker
#print SmithLayers.Integral.Parts
#print axioms SmithLayers.Integral.Parts
#print SmithLayers.Integral.volume
#print axioms SmithLayers.Integral.volume
#check SmithLayers.Integral.part_ne
#print axioms SmithLayers.Integral.part_ne
#check SmithLayers.Integral.part_finite
#print axioms SmithLayers.Integral.part_finite
#check SmithLayers.Integral.part_card
#print axioms SmithLayers.Integral.part_card
#print SmithLayers.Integral.coordinatesMod
#print axioms SmithLayers.Integral.coordinatesMod
#check SmithLayers.Integral.coordinates_onto
#print axioms SmithLayers.Integral.coordinates_onto
#check SmithLayers.Integral.residue_vanish
#print axioms SmithLayers.Integral.residue_vanish
#check SmithLayers.Integral.coordinates_ker
#print axioms SmithLayers.Integral.coordinates_ker
#check SmithLayers.Integral.Rectangular.cokernel
#print axioms SmithLayers.Integral.Rectangular.cokernel
#check SmithLayers.Integral.Rectangular.torsion
#print axioms SmithLayers.Integral.Rectangular.torsion
#check SmithLayers.Integral.Rectangular.index
#print axioms SmithLayers.Integral.Rectangular.index
#check SmithLayers.Weighted.cut_panel
#print axioms SmithLayers.Weighted.cut_panel
#check SmithLayers.Weighted.cut_reduce
#print axioms SmithLayers.Weighted.cut_reduce
#print SmithLayers.Weighted.plain
#print axioms SmithLayers.Weighted.plain
#print SmithLayers.Weighted.baseEntries
#print axioms SmithLayers.Weighted.baseEntries
#print SmithLayers.Weighted.normal
#print axioms SmithLayers.Weighted.normal
#check SmithLayers.Weighted.normal_natural
#print axioms SmithLayers.Weighted.normal_natural
#check SmithLayers.Weighted.normal_inverse
#print axioms SmithLayers.Weighted.normal_inverse
#check SmithLayers.Weighted.plain_relations
#print axioms SmithLayers.Weighted.plain_relations
#check SmithLayers.Weighted.three_rows
#print axioms SmithLayers.Weighted.three_rows
#print SmithLayers.Weighted.Positions
#print axioms SmithLayers.Weighted.Positions
#print SmithLayers.Weighted.entries
#print axioms SmithLayers.Weighted.entries
#check SmithLayers.Weighted.cut_diagonal
#print axioms SmithLayers.Weighted.cut_diagonal
#check SmithLayers.Euclid.relabel
#print axioms SmithLayers.Euclid.relabel
#print SmithLayers.Euclid.Rest
#print axioms SmithLayers.Euclid.Rest
#print SmithLayers.Euclid.splitAt
#print axioms SmithLayers.Euclid.splitAt
#print SmithLayers.Euclid.lower
#print axioms SmithLayers.Euclid.lower
#print SmithLayers.Euclid.adjoin
#print axioms SmithLayers.Euclid.adjoin
#check SmithLayers.Euclid.separate
#print axioms SmithLayers.Euclid.separate
#check SmithLayers.Euclid.attach_one
#print axioms SmithLayers.Euclid.attach_one
#print SmithLayers.Observer.Strict.indices
#print axioms SmithLayers.Observer.Strict.indices
#print SmithLayers.Observer.Strict.level
#print axioms SmithLayers.Observer.Strict.level
#check SmithLayers.Observer.Strict.add_push
#print axioms SmithLayers.Observer.Strict.add_push
#check SmithLayers.Observer.Strict.level_push
#print axioms SmithLayers.Observer.Strict.level_push
#check SmithLayers.Observer.Strict.advance_push
#print axioms SmithLayers.Observer.Strict.advance_push
#check SmithLayers.Observer.Strict.iter_push
#print axioms SmithLayers.Observer.Strict.iter_push
#check SmithLayers.Observer.Strict.level_value
#print axioms SmithLayers.Observer.Strict.level_value
#check SmithLayers.Observer.Strict.read_transfer
#print axioms SmithLayers.Observer.Strict.read_transfer
#check SmithLayers.Observer.Strict.record_transfer
#print axioms SmithLayers.Observer.Strict.record_transfer
#check SmithLayers.Observer.Strict.transfer
#print axioms SmithLayers.Observer.Strict.transfer
#check SmithLayers.Observer.Strict.detects
#print axioms SmithLayers.Observer.Strict.detects
#check SmithLayers.Observer.Strict.forward
#print axioms SmithLayers.Observer.Strict.forward
#check SmithLayers.Observer.Strict.independent
#print axioms SmithLayers.Observer.Strict.independent
#check SmithLayers.Local.supported
#print axioms SmithLayers.Local.supported
#print SmithLayers.Local.RightChange
#print axioms SmithLayers.Local.RightChange
#print SmithLayers.Local.Blanks
#print axioms SmithLayers.Local.Blanks
#print SmithLayers.Local.freeFrame
#print axioms SmithLayers.Local.freeFrame
#check SmithLayers.Local.RightChange.split
#print axioms SmithLayers.Local.RightChange.split
#check SmithLayers.Local.RightChange.exact
#print axioms SmithLayers.Local.RightChange.exact
#check SmithLayers.Local.frame
#print axioms SmithLayers.Local.frame
#check SmithLayers.Local.follows
#print axioms SmithLayers.Local.follows
#check SmithLayers.Local.monotone
#print axioms SmithLayers.Local.monotone
#check SmithLayers.Local.equations_commute
#print axioms SmithLayers.Local.equations_commute
#check SmithLayers.Local.sp_frame
#print axioms SmithLayers.Local.sp_frame
#check SmithLayers.Local.sp_rank
#print axioms SmithLayers.Local.sp_rank
#check SmithLayers.Local.sp_top
#print axioms SmithLayers.Local.sp_top
#check SmithLayers.Local.sp_sat
#print axioms SmithLayers.Local.sp_sat
#check SmithLayers.Local.sp_pure
#print axioms SmithLayers.Local.sp_pure
#print SmithLayers.Measure.logged
#print axioms SmithLayers.Measure.logged
#check SmithLayers.Measure.logged_eq
#print axioms SmithLayers.Measure.logged_eq
#check SmithLayers.Measure.maximum_kernel
#print axioms SmithLayers.Measure.maximum_kernel
#check SmithLayers.Measure.unbounded_rank
#print axioms SmithLayers.Measure.unbounded_rank
#check SmithLayers.Measure.common_gap
#print axioms SmithLayers.Measure.common_gap
#check SmithLayers.Measure.read_off
#print axioms SmithLayers.Measure.read_off
#print SmithLayers.Triple
#print axioms SmithLayers.Triple
#print SmithLayers.axisX
#print axioms SmithLayers.axisX
#print SmithLayers.axisY
#print axioms SmithLayers.axisY
#print SmithLayers.axisZ
#print axioms SmithLayers.axisZ
#print SmithLayers.pairTail
#print axioms SmithLayers.pairTail
#print SmithLayers.emptyVector
#print axioms SmithLayers.emptyVector
#print SmithLayers.otherVector
#print axioms SmithLayers.otherVector
#print SmithLayers.generators
#print axioms SmithLayers.generators
#print SmithLayers.smithBasis
#print axioms SmithLayers.smithBasis
#check SmithLayers.test_generators
#print axioms SmithLayers.test_generators
#check SmithLayers.same_tests
#print axioms SmithLayers.same_tests
#check SmithLayers.column_lattice
#print axioms SmithLayers.column_lattice
#check SmithLayers.Measure.image_rel
#print axioms SmithLayers.Measure.image_rel
#check SmithLayers.Measure.join_rel
#print axioms SmithLayers.Measure.join_rel
#check SmithLayers.Measure.meet_rel
#print axioms SmithLayers.Measure.meet_rel
#check SmithLayers.Measure.cut_rel
#print axioms SmithLayers.Measure.cut_rel
#print SmithLayers.Measure.mulId
#print axioms SmithLayers.Measure.mulId
#check SmithLayers.Measure.act_scalar_identity
#print axioms SmithLayers.Measure.act_scalar_identity
#check SmithLayers.Measure.cast_scalar_identity
#print axioms SmithLayers.Measure.cast_scalar_identity
#check SmithLayers.Measure.scalar_preimage
#print axioms SmithLayers.Measure.scalar_preimage
#print SmithLayers.Measure.specialization
#print axioms SmithLayers.Measure.specialization
#check SmithLayers.Measure.sp_top
#print axioms SmithLayers.Measure.sp_top
#check SmithLayers.Measure.sp_zero
#print axioms SmithLayers.Measure.sp_zero
#check SmithLayers.Measure.saturated
#print axioms SmithLayers.Measure.saturated
#print SmithLayers.Measure.floorAt
#print axioms SmithLayers.Measure.floorAt
#print SmithLayers.Measure.directed
#print axioms SmithLayers.Measure.directed
#print SmithLayers.Measure.full
#print axioms SmithLayers.Measure.full
#print SmithLayers.Measure.cost
#print axioms SmithLayers.Measure.cost
#print SmithLayers.Measure.gap
#print axioms SmithLayers.Measure.gap
#check SmithLayers.Measure.full_limit
#print axioms SmithLayers.Measure.full_limit
#print SmithLayers.Measure.dim
#print axioms SmithLayers.Measure.dim
#check SmithLayers.Measure.dim_finite
#print axioms SmithLayers.Measure.dim_finite
#check SmithLayers.Measure.above
#print axioms SmithLayers.Measure.above
#check SmithLayers.Measure.balance
#print axioms SmithLayers.Measure.balance
#check SmithLayers.Measure.reduction_dim
#print axioms SmithLayers.Measure.reduction_dim
#check SmithLayers.Measure.gap_balance
#print axioms SmithLayers.Measure.gap_balance
#print SmithLayers.Matching.read
#print axioms SmithLayers.Matching.read
#check SmithLayers.Matching.read_relation
#print axioms SmithLayers.Matching.read_relation
#check SmithLayers.Matching.leading_coeff
#print axioms SmithLayers.Matching.leading_coeff
#check SmithLayers.Matching.leading_square
#print axioms SmithLayers.Matching.leading_square
#print SmithLayers.Local.rel
#print axioms SmithLayers.Local.rel
#check SmithLayers.Local.quotient
#print axioms SmithLayers.Local.quotient
#check SmithLayers.Local.ker_test
#print axioms SmithLayers.Local.ker_test
#check SmithLayers.Local.image
#print axioms SmithLayers.Local.image
#check SmithLayers.Local.interval
#print axioms SmithLayers.Local.interval
#check SmithLayers.Local.self_zero
#print axioms SmithLayers.Local.self_zero
#check SmithLayers.Local.strict
#print axioms SmithLayers.Local.strict
#check SmithLayers.Local.join
#print axioms SmithLayers.Local.join
#check SmithLayers.Local.meet
#print axioms SmithLayers.Local.meet
#check SmithLayers.Local.chain
#print axioms SmithLayers.Local.chain
#check SmithLayers.Local.split
#print axioms SmithLayers.Local.split
#check SmithLayers.Local.mono
#print axioms SmithLayers.Local.mono
#check SmithLayers.Local.anti
#print axioms SmithLayers.Local.anti
#check SmithLayers.Local.thicken
#print axioms SmithLayers.Local.thicken
#check SmithLayers.Local.directed
#print axioms SmithLayers.Local.directed
#check SmithLayers.Duality.integer_on
#print axioms SmithLayers.Duality.integer_on
#check SmithLayers.Duality.rational_lift
#print axioms SmithLayers.Duality.rational_lift
#check SmithLayers.Duality.normalized_lift
#print axioms SmithLayers.Duality.normalized_lift
#check SmithLayers.Duality.Paired.compatible
#print axioms SmithLayers.Duality.Paired.compatible
#check SmithLayers.Duality.Paired.realizes
#print axioms SmithLayers.Duality.Paired.realizes
#print SmithLayers.Local.line
#print axioms SmithLayers.Local.line
#print SmithLayers.Local.lineIso
#print axioms SmithLayers.Local.lineIso
#check SmithLayers.Local.pure_line
#print axioms SmithLayers.Local.pure_line
#check SmithLayers.Local.one_line
#print axioms SmithLayers.Local.one_line
#check SmithLayers.Local.independent
#print axioms SmithLayers.Local.independent
#check SmithLayers.Local.strict_growth
#print axioms SmithLayers.Local.strict_growth
#print SmithLayers.Tensor.little
#print axioms SmithLayers.Tensor.little
#print SmithLayers.Tensor.upperTwo
#print axioms SmithLayers.Tensor.upperTwo
#check SmithLayers.Tensor.undo_upper
#print axioms SmithLayers.Tensor.undo_upper
#check SmithLayers.Tensor.little_smith
#print axioms SmithLayers.Tensor.little_smith
#check SmithLayers.Tensor.three_pairs
#print axioms SmithLayers.Tensor.three_pairs
#print SmithLayers.Local.Presentation.arity
#print axioms SmithLayers.Local.Presentation.arity
#check SmithLayers.Local.Presentation.arities
#print axioms SmithLayers.Local.Presentation.arities
#check SmithLayers.Local.Presentation.dimensions
#print axioms SmithLayers.Local.Presentation.dimensions
#print SmithLayers.Local.Presentation.request
#print axioms SmithLayers.Local.Presentation.request
#print SmithLayers.Local.Presentation.logbook
#print axioms SmithLayers.Local.Presentation.logbook
#check SmithLayers.Local.Presentation.reads
#print axioms SmithLayers.Local.Presentation.reads
#check SmithLayers.Local.Presentation.two_places
#print axioms SmithLayers.Local.Presentation.two_places
#print SmithLayers.Local.Presentation.upperAt
#print axioms SmithLayers.Local.Presentation.upperAt
#print SmithLayers.Local.Presentation.lowerAt
#print axioms SmithLayers.Local.Presentation.lowerAt
#check SmithLayers.Local.Presentation.actual
#print axioms SmithLayers.Local.Presentation.actual
#check SmithLayers.Local.Presentation.size_ok
#print axioms SmithLayers.Local.Presentation.size_ok
#check SmithLayers.Local.Presentation.lower_bound
#print axioms SmithLayers.Local.Presentation.lower_bound
#check SmithLayers.Local.Presentation.checkpoint
#print axioms SmithLayers.Local.Presentation.checkpoint
#check SmithLayers.Local.Presentation.bits
#print axioms SmithLayers.Local.Presentation.bits
#check SmithLayers.Local.Presentation.precision
#print axioms SmithLayers.Local.Presentation.precision
#print SmithLayers.Observer.pureInput
#print axioms SmithLayers.Observer.pureInput
#print SmithLayers.Observer.hull
#print axioms SmithLayers.Observer.hull
#print SmithLayers.Observer.loss
#print axioms SmithLayers.Observer.loss
#check SmithLayers.Observer.pure_value
#print axioms SmithLayers.Observer.pure_value
#check SmithLayers.Observer.pure_history
#print axioms SmithLayers.Observer.pure_history
#check SmithLayers.Observer.stationary
#print axioms SmithLayers.Observer.stationary
#check SmithLayers.Observer.row_le
#print axioms SmithLayers.Observer.row_le
#check SmithLayers.Observer.absolute_le
#print axioms SmithLayers.Observer.absolute_le
#check SmithLayers.Observer.loss_mono
#print axioms SmithLayers.Observer.loss_mono
#check SmithLayers.Observer.costs
#print axioms SmithLayers.Observer.costs
#check SmithLayers.Observer.total_loss
#print axioms SmithLayers.Observer.total_loss
#check SmithLayers.Observer.bound_loss
#print axioms SmithLayers.Observer.bound_loss
#check SmithLayers.Observer.stopped
#print axioms SmithLayers.Observer.stopped
#check SmithLayers.Observer.stationary_after
#print axioms SmithLayers.Observer.stationary_after
#check SmithLayers.Observer.same_rank_stop
#print axioms SmithLayers.Observer.same_rank_stop
#print SmithLayers.Pins.silent
#print axioms SmithLayers.Pins.silent
#print SmithLayers.Pins.diagonal
#print axioms SmithLayers.Pins.diagonal
#print SmithLayers.Pins.horizontal
#print axioms SmithLayers.Pins.horizontal
#print SmithLayers.Pins.vertical
#print axioms SmithLayers.Pins.vertical
#check SmithLayers.Pins.diag_domain
#print axioms SmithLayers.Pins.diag_domain
#check SmithLayers.Pins.diag_intersection
#print axioms SmithLayers.Pins.diag_intersection
#check SmithLayers.Pins.failed_pin
#print axioms SmithLayers.Pins.failed_pin
#print SmithLayers.Marked.Layers
#print axioms SmithLayers.Marked.Layers
#check SmithLayers.Marked.cost
#print axioms SmithLayers.Marked.cost
#check SmithLayers.Marked.truncate
#print axioms SmithLayers.Marked.truncate
#print SmithLayers.Marked.Frame
#print axioms SmithLayers.Marked.Frame
#check SmithLayers.Marked.absent
#print axioms SmithLayers.Marked.absent
#check SmithLayers.Marked.times_sum
#print axioms SmithLayers.Marked.times_sum
#check SmithLayers.Marked.full
#print axioms SmithLayers.Marked.full
#check SmithLayers.Marked.thickened
#print axioms SmithLayers.Marked.thickened
#print SmithLayers.Measure.Fibre
#print axioms SmithLayers.Measure.Fibre
#print SmithLayers.Measure.attainable
#print axioms SmithLayers.Measure.attainable
#check SmithLayers.Measure.slot_bound
#print axioms SmithLayers.Measure.slot_bound
#check SmithLayers.Measure.universal_bound
#print axioms SmithLayers.Measure.universal_bound
#check SmithLayers.Measure.in_fibre
#print axioms SmithLayers.Measure.in_fibre
#check SmithLayers.Measure.maximum
#print axioms SmithLayers.Measure.maximum
#check SmithLayers.Measure.graph_probe
#print axioms SmithLayers.Measure.graph_probe
#check SmithLayers.Measure.as_mass
#print axioms SmithLayers.Measure.as_mass
#check SmithLayers.Measure.missing
#print axioms SmithLayers.Measure.missing
#check SmithLayers.Measure.no_zero_bound
#print axioms SmithLayers.Measure.no_zero_bound
#print SmithLayers.Measure.attainedFull
#print axioms SmithLayers.Measure.attainedFull
#check SmithLayers.Measure.full_maximum
#print axioms SmithLayers.Measure.full_maximum
#check SmithLayers.Measure.unbounded_iff
#print axioms SmithLayers.Measure.unbounded_iff
#check SmithLayers.Measure.frequency_of_maxima
#print axioms SmithLayers.Measure.frequency_of_maxima
#print SmithLayers.Integral.DividesAll
#print axioms SmithLayers.Integral.DividesAll
#print SmithLayers.Integral.Divisor
#print axioms SmithLayers.Integral.Divisor
#check SmithLayers.Integral.DividesAll.left
#print axioms SmithLayers.Integral.DividesAll.left
#check SmithLayers.Integral.DividesAll.transpose
#print axioms SmithLayers.Integral.DividesAll.transpose
#check SmithLayers.Integral.DividesAll.right
#print axioms SmithLayers.Integral.DividesAll.right
#check SmithLayers.Integral.Reform.divides
#print axioms SmithLayers.Integral.Reform.divides
#check SmithLayers.Integral.Reform.divisor
#print axioms SmithLayers.Integral.Reform.divisor
#check SmithLayers.Integral.rising
#print axioms SmithLayers.Integral.rising
#check SmithLayers.Integral.initial_dvd
#print axioms SmithLayers.Integral.initial_dvd
#check SmithLayers.Integral.diagonal_minor
#print axioms SmithLayers.Integral.diagonal_minor
#check SmithLayers.Integral.initial_divisor
#print axioms SmithLayers.Integral.initial_divisor
#print SmithLayers.Mixed.high
#print axioms SmithLayers.Mixed.high
#print SmithLayers.Mixed.mix
#print axioms SmithLayers.Mixed.mix
#print SmithLayers.Mixed.low
#print axioms SmithLayers.Mixed.low
#print SmithLayers.Mixed.second
#print axioms SmithLayers.Mixed.second
#check SmithLayers.Mixed.project
#print axioms SmithLayers.Mixed.project
#check SmithLayers.Mixed.preimage
#print axioms SmithLayers.Mixed.preimage
#check SmithLayers.Mixed.inside
#print axioms SmithLayers.Mixed.inside
#check SmithLayers.Mixed.accounting
#print axioms SmithLayers.Mixed.accounting
#print SmithLayers.moment
#print axioms SmithLayers.moment
#check SmithLayers.disjoint_sum
#print axioms SmithLayers.disjoint_sum
#check SmithLayers.reflected
#print axioms SmithLayers.reflected
#check SmithLayers.separate
#print axioms SmithLayers.separate
#print SmithLayers.extend
#print axioms SmithLayers.extend
#print SmithLayers.coordinates
#print axioms SmithLayers.coordinates
#check SmithLayers.integral_coordinates
#print axioms SmithLayers.integral_coordinates
#check SmithLayers.Tensor.on_object
#print axioms SmithLayers.Tensor.on_object
#check SmithLayers.Tensor.arbitrary_mass
#print axioms SmithLayers.Tensor.arbitrary_mass
#check SmithLayers.Tensor.half_step_cost
#print axioms SmithLayers.Tensor.half_step_cost
#check SmithLayers.Tensor.all_primes_unbounded
#print axioms SmithLayers.Tensor.all_primes_unbounded
#print SmithLayers.Tensor.indexAt
#print axioms SmithLayers.Tensor.indexAt
#print SmithLayers.Tensor.chargeAt
#print axioms SmithLayers.Tensor.chargeAt
#print SmithLayers.Tensor.average
#print axioms SmithLayers.Tensor.average
#check SmithLayers.Tensor.copy_size
#print axioms SmithLayers.Tensor.copy_size
#check SmithLayers.Tensor.index_formula
#print axioms SmithLayers.Tensor.index_formula
#check SmithLayers.Tensor.primary_val
#print axioms SmithLayers.Tensor.primary_val
#check SmithLayers.Tensor.extra_val
#print axioms SmithLayers.Tensor.extra_val
#check SmithLayers.Tensor.charges
#print axioms SmithLayers.Tensor.charges
#check SmithLayers.Tensor.five_average
#print axioms SmithLayers.Tensor.five_average
#check SmithLayers.Tensor.weighted_average
#print axioms SmithLayers.Tensor.weighted_average
#check SmithLayers.Tensor.log_bound
#print axioms SmithLayers.Tensor.log_bound
#check SmithLayers.Tensor.everywhere
#print axioms SmithLayers.Tensor.everywhere
#check SmithLayers.Tensor.uniform_loss
#print axioms SmithLayers.Tensor.uniform_loss
#check SmithLayers.Tensor.log_loss
#print axioms SmithLayers.Tensor.log_loss
#print SmithLayers.Pins.ZeroPos
#print axioms SmithLayers.Pins.ZeroPos
#print SmithLayers.Pins.free
#print axioms SmithLayers.Pins.free
#check SmithLayers.Pins.free_count
#print axioms SmithLayers.Pins.free_count
#check SmithLayers.Pins.kernel_free
#print axioms SmithLayers.Pins.kernel_free
#check SmithLayers.Pins.kernel_mod
#print axioms SmithLayers.Pins.kernel_mod
#print SmithLayers.Pins.contribution
#print axioms SmithLayers.Pins.contribution
#check SmithLayers.Pins.contributions
#print axioms SmithLayers.Pins.contributions
#check SmithLayers.Pins.mod_coker
#print axioms SmithLayers.Pins.mod_coker
#check SmithLayers.Pins.active_sum
#print axioms SmithLayers.Pins.active_sum
#check SmithLayers.Pins.turned_count
#print axioms SmithLayers.Pins.turned_count
#check SmithLayers.Pins.turned_product
#print axioms SmithLayers.Pins.turned_product
#check SmithLayers.Pins.mod_transpose
#print axioms SmithLayers.Pins.mod_transpose
#check SmithLayers.Pins.pad_product
#print axioms SmithLayers.Pins.pad_product
#check SmithLayers.Pins.pad_active
#print axioms SmithLayers.Pins.pad_active
#check SmithLayers.Pins.pad_free
#print axioms SmithLayers.Pins.pad_free
#check SmithLayers.Pins.finite_pins
#print axioms SmithLayers.Pins.finite_pins
#check SmithLayers.Pins.first_second
#print axioms SmithLayers.Pins.first_second
#check SmithLayers.Pins.read_complete
#print axioms SmithLayers.Pins.read_complete
#print SmithLayers.Measure.toll
#print axioms SmithLayers.Measure.toll
#check SmithLayers.Measure.toll_zero
#print axioms SmithLayers.Measure.toll_zero
#check SmithLayers.Measure.toll_field
#print axioms SmithLayers.Measure.toll_field
#check SmithLayers.Measure.toll_field_zero
#print axioms SmithLayers.Measure.toll_field_zero
#print SmithLayers.Measure.profile
#print axioms SmithLayers.Measure.profile
#print SmithLayers.Measure.slot
#print axioms SmithLayers.Measure.slot
#check SmithLayers.Measure.dim_times
#print axioms SmithLayers.Measure.dim_times
#check SmithLayers.Measure.profile_balance
#print axioms SmithLayers.Measure.profile_balance
#check SmithLayers.Measure.finite_profile
#print axioms SmithLayers.Measure.finite_profile
#check SmithLayers.Measure.profile_as_interval
#print axioms SmithLayers.Measure.profile_as_interval
#check SmithLayers.Measure.intersection_bound
#print axioms SmithLayers.Measure.intersection_bound
#check SmithLayers.Measure.local_toll
#print axioms SmithLayers.Measure.local_toll
#check SmithLayers.Measure.slot_balance
#print axioms SmithLayers.Measure.slot_balance
#print SmithLayers.Integral.insertActive
#print axioms SmithLayers.Integral.insertActive
#print SmithLayers.Integral.selectActive
#print axioms SmithLayers.Integral.selectActive
#check SmithLayers.Integral.insert_selected
#print axioms SmithLayers.Integral.insert_selected
#check SmithLayers.Integral.active_scaled
#print axioms SmithLayers.Integral.active_scaled
#check SmithLayers.Integral.pair_matrices
#print axioms SmithLayers.Integral.pair_matrices
#check SmithLayers.Integral.Rectangular.reform
#print axioms SmithLayers.Integral.Rectangular.reform
#check SmithLayers.Integral.diagonal_iff
#print axioms SmithLayers.Integral.diagonal_iff
#check SmithLayers.Integral.Smith.presents
#print axioms SmithLayers.Integral.Smith.presents
#check SmithLayers.Integral.Smith.rank
#print axioms SmithLayers.Integral.Smith.rank
#check SmithLayers.Integral.Smith.rational
#print axioms SmithLayers.Integral.Smith.rational
#print SmithLayers.onHeavy
#print axioms SmithLayers.onHeavy
#print SmithLayers.lowSum
#print axioms SmithLayers.lowSum
#print SmithLayers.original
#print axioms SmithLayers.original
#print SmithLayers.signAt
#print axioms SmithLayers.signAt
#print SmithLayers.solvedLow
#print axioms SmithLayers.solvedLow
#check SmithLayers.sign_twice
#print axioms SmithLayers.sign_twice
#check SmithLayers.solve_constant
#print axioms SmithLayers.solve_constant
#check SmithLayers.heavy_solution
#print axioms SmithLayers.heavy_solution
#check SmithLayers.solve_heavy
#print axioms SmithLayers.solve_heavy
#check SmithLayers.sum_level
#print axioms SmithLayers.sum_level
#check SmithLayers.sum_cold
#print axioms SmithLayers.sum_cold
#check SmithLayers.cold_reading
#print axioms SmithLayers.cold_reading
#check SmithLayers.weighted_equations
#print axioms SmithLayers.weighted_equations
#check SmithLayers.full_cut
#print axioms SmithLayers.full_cut
#print SmithLayers.Integral.pad
#print axioms SmithLayers.Integral.pad
#print SmithLayers.Integral.finalPart
#print axioms SmithLayers.Integral.finalPart
#print SmithLayers.Integral.padded
#print axioms SmithLayers.Integral.padded
#check SmithLayers.Integral.pad_act
#print axioms SmithLayers.Integral.pad_act
#check SmithLayers.Integral.pad_test
#print axioms SmithLayers.Integral.pad_test
#print SmithLayers.Integral.onLast
#print axioms SmithLayers.Integral.onLast
#check SmithLayers.Integral.on_last_natural
#print axioms SmithLayers.Integral.on_last_natural
#check SmithLayers.Integral.on_last_inverse
#print axioms SmithLayers.Integral.on_last_inverse
#check SmithLayers.Integral.Reform.pad
#print axioms SmithLayers.Integral.Reform.pad
#check SmithLayers.Integral.pad_diagonal
#print axioms SmithLayers.Integral.pad_diagonal
#print SmithLayers.Duality.QZ
#print axioms SmithLayers.Duality.QZ
#print SmithLayers.Duality.Defect
#print axioms SmithLayers.Duality.Defect
#print SmithLayers.Duality.Char
#print axioms SmithLayers.Duality.Char
#print SmithLayers.Duality.residue
#print axioms SmithLayers.Duality.residue
#check SmithLayers.Duality.residue_zero
#print axioms SmithLayers.Duality.residue_zero
#print SmithLayers.Duality.project
#print axioms SmithLayers.Duality.project
#check SmithLayers.Duality.project_zero
#print axioms SmithLayers.Duality.project_zero
#check SmithLayers.Duality.project_onto
#print axioms SmithLayers.Duality.project_onto
#print SmithLayers.Duality.Lift
#print axioms SmithLayers.Duality.Lift
#print SmithLayers.Duality.lift
#print axioms SmithLayers.Duality.lift
#print SmithLayers.Duality.Paired
#print axioms SmithLayers.Duality.Paired
#print SmithLayers.Duality.Paired.flip
#print axioms SmithLayers.Duality.Paired.flip
#print SmithLayers.Duality.paired
#print axioms SmithLayers.Duality.paired
#print SmithLayers.Weighted.Tails
#print axioms SmithLayers.Weighted.Tails
#print SmithLayers.Weighted.Pairs
#print axioms SmithLayers.Weighted.Pairs
#print SmithLayers.Weighted.LowerTags
#print axioms SmithLayers.Weighted.LowerTags
#print SmithLayers.Weighted.Pivots
#print axioms SmithLayers.Weighted.Pivots
#print SmithLayers.Weighted.FreeTags
#print axioms SmithLayers.Weighted.FreeTags
#print SmithLayers.Weighted.Reduced
#print axioms SmithLayers.Weighted.Reduced
#check SmithLayers.Weighted.pair_count
#print axioms SmithLayers.Weighted.pair_count
#check SmithLayers.Weighted.lower_count
#print axioms SmithLayers.Weighted.lower_count
#check SmithLayers.Weighted.pivot_count
#print axioms SmithLayers.Weighted.pivot_count
#check SmithLayers.Weighted.free_size
#print axioms SmithLayers.Weighted.free_size
#check SmithLayers.Weighted.same_columns
#print axioms SmithLayers.Weighted.same_columns
#print SmithLayers.Weighted.last
#print axioms SmithLayers.Weighted.last
#print SmithLayers.Weighted.lead
#print axioms SmithLayers.Weighted.lead
#print SmithLayers.Weighted.tail
#print axioms SmithLayers.Weighted.tail
#print SmithLayers.Weighted.panel
#print axioms SmithLayers.Weighted.panel
#print SmithLayers.Weighted.value
#print axioms SmithLayers.Weighted.value
#check SmithLayers.Weighted.evaluate_lead
#print axioms SmithLayers.Weighted.evaluate_lead
#check SmithLayers.Weighted.evaluate_tail
#print axioms SmithLayers.Weighted.evaluate_tail
#check SmithLayers.Weighted.panel_eval
#print axioms SmithLayers.Weighted.panel_eval
#check SmithLayers.Weighted.panel_test
#print axioms SmithLayers.Weighted.panel_test
#check SmithLayers.Weighted.binary
#print axioms SmithLayers.Weighted.binary
#check SmithLayers.Weighted.even_inner
#print axioms SmithLayers.Weighted.even_inner
#check SmithLayers.Weighted.near
#print axioms SmithLayers.Weighted.near
#check SmithLayers.Weighted.far
#print axioms SmithLayers.Weighted.far
#print SmithLayers.Weighted.detect
#print axioms SmithLayers.Weighted.detect
#check SmithLayers.Weighted.same
#print axioms SmithLayers.Weighted.same
#check SmithLayers.Weighted.modulo_two
#print axioms SmithLayers.Weighted.modulo_two
#check SmithLayers.Weighted.six_nine
#print axioms SmithLayers.Weighted.six_nine
#print SmithLayers.Pascal.content
#print axioms SmithLayers.Pascal.content
#check SmithLayers.Pascal.value
#print axioms SmithLayers.Pascal.value
#check SmithLayers.Pascal.ends
#print axioms SmithLayers.Pascal.ends
#check SmithLayers.Pascal.row_mod
#print axioms SmithLayers.Pascal.row_mod
#check SmithLayers.Pascal.triangular
#print axioms SmithLayers.Pascal.triangular
#check SmithLayers.Pascal.main_div
#print axioms SmithLayers.Pascal.main_div
#print SmithLayers.Pascal.outer
#print axioms SmithLayers.Pascal.outer
#check SmithLayers.Pascal.side_div
#print axioms SmithLayers.Pascal.side_div
#check SmithLayers.Pascal.vertical
#print axioms SmithLayers.Pascal.vertical
#check SmithLayers.Pascal.nonempty_mod
#print axioms SmithLayers.Pascal.nonempty_mod
#check SmithLayers.Pascal.empty_mod
#print axioms SmithLayers.Pascal.empty_mod
#check SmithLayers.Pascal.second_projection
#print axioms SmithLayers.Pascal.second_projection
#print SmithLayers.Euclid.quotients
#print axioms SmithLayers.Euclid.quotients
#print SmithLayers.Euclid.sweep
#print axioms SmithLayers.Euclid.sweep
#check SmithLayers.Euclid.swept
#print axioms SmithLayers.Euclid.swept
#check SmithLayers.Euclid.remainder
#print axioms SmithLayers.Euclid.remainder
#check SmithLayers.Euclid.sweep_at
#print axioms SmithLayers.Euclid.sweep_at
#check SmithLayers.Euclid.sweep_column
#print axioms SmithLayers.Euclid.sweep_column
#check SmithLayers.Euclid.sweep_row
#print axioms SmithLayers.Euclid.sweep_row
#print SmithLayers.Euclid.accepted
#print axioms SmithLayers.Euclid.accepted
#print SmithLayers.Euclid.smaller
#print axioms SmithLayers.Euclid.smaller
#check SmithLayers.Euclid.strict
#print axioms SmithLayers.Euclid.strict
#print SmithLayers.Duality.Perfect
#print axioms SmithLayers.Duality.Perfect
#check SmithLayers.Duality.bijective_of_surjective
#print axioms SmithLayers.Duality.bijective_of_surjective
#print SmithLayers.Duality.transport
#print axioms SmithLayers.Duality.transport
#print SmithLayers.Duality.dual_pair
#print axioms SmithLayers.Duality.dual_pair
#print SmithLayers.Euclid.key
#print axioms SmithLayers.Euclid.key
#check SmithLayers.Euclid.orient
#print axioms SmithLayers.Euclid.orient
#print SmithLayers.Euclid.arrange
#print axioms SmithLayers.Euclid.arrange
#check SmithLayers.Euclid.monotone_dvd
#print axioms SmithLayers.Euclid.monotone_dvd
#check SmithLayers.Euclid.sorted_smith
#print axioms SmithLayers.Euclid.sorted_smith
#check SmithLayers.Euclid.tie_independent
#print axioms SmithLayers.Euclid.tie_independent
#print SmithLayers.Chain
#print axioms SmithLayers.Chain
#print SmithLayers.joint
#print axioms SmithLayers.joint
#print SmithLayers.PairQ
#print axioms SmithLayers.PairQ
#print SmithLayers.firstMap
#print axioms SmithLayers.firstMap
#print SmithLayers.secondMap
#print axioms SmithLayers.secondMap
#check SmithLayers.first_kernel
#print axioms SmithLayers.first_kernel
#print SmithLayers.Diagram
#print axioms SmithLayers.Diagram
#print SmithLayers.witness
#print axioms SmithLayers.witness
#check SmithLayers.diagram_step
#print axioms SmithLayers.diagram_step
#check SmithLayers.diagram_value
#print axioms SmithLayers.diagram_value
#check SmithLayers.vanishes
#print axioms SmithLayers.vanishes
#check SmithLayers.exact_pin
#print axioms SmithLayers.exact_pin
#print SmithLayers.domain
#print axioms SmithLayers.domain
#print SmithLayers.old
#print axioms SmithLayers.old
#print SmithLayers.pin
#print axioms SmithLayers.pin
#check SmithLayers.pin_multiple
#print axioms SmithLayers.pin_multiple
#check SmithLayers.initial_kernel
#print axioms SmithLayers.initial_kernel
#print SmithLayers.defectEquiv
#print axioms SmithLayers.defectEquiv
#check SmithLayers.witness_factor
#print axioms SmithLayers.witness_factor
#print SmithLayers.Pins.Model
#print axioms SmithLayers.Pins.Model
#check SmithLayers.Pins.mod_model
#print axioms SmithLayers.Pins.mod_model
#check SmithLayers.Pins.pin_product
#print axioms SmithLayers.Pins.pin_product
#print SmithLayers.Pins.exps
#print axioms SmithLayers.Pins.exps
#check SmithLayers.Pins.pin_power
#print axioms SmithLayers.Pins.pin_power
#print SmithLayers.Pins.consecutive
#print axioms SmithLayers.Pins.consecutive
#print SmithLayers.Pins.powers
#print axioms SmithLayers.Pins.powers
#check SmithLayers.Pins.ends
#print axioms SmithLayers.Pins.ends
#print SmithLayers.Pins.measured
#print axioms SmithLayers.Pins.measured
#check SmithLayers.Pins.profile
#print axioms SmithLayers.Pins.profile
#check SmithLayers.Pins.independent
#print axioms SmithLayers.Pins.independent
#check SmithLayers.Pins.reverse_pair
#print axioms SmithLayers.Pins.reverse_pair
#print SmithLayers.Pins.original
#print axioms SmithLayers.Pins.original
#print SmithLayers.Pins.dual
#print axioms SmithLayers.Pins.dual
#check SmithLayers.Pins.pin_indices
#print axioms SmithLayers.Pins.pin_indices
#check SmithLayers.Pins.five_nullity
#print axioms SmithLayers.Pins.five_nullity
#check SmithLayers.Pins.five_gcd
#print axioms SmithLayers.Pins.five_gcd
#check SmithLayers.Pins.five_ratio
#print axioms SmithLayers.Pins.five_ratio
#check SmithLayers.Pins.pair_readings
#print axioms SmithLayers.Pins.pair_readings
#check SmithLayers.Pins.locate_two
#print axioms SmithLayers.Pins.locate_two
#print SmithLayers.Pins.defect_identification
#print axioms SmithLayers.Pins.defect_identification
#check SmithLayers.Pins.ratio_at_five
#print axioms SmithLayers.Pins.ratio_at_five
#check SmithLayers.exists_tag
#print axioms SmithLayers.exists_tag
#print SmithLayers.reduced
#print axioms SmithLayers.reduced
#print SmithLayers.pivots
#print axioms SmithLayers.pivots
#check SmithLayers.pivot_iff
#print axioms SmithLayers.pivot_iff
#check SmithLayers.tail_product
#print axioms SmithLayers.tail_product
#print SmithLayers.Observer.column
#print axioms SmithLayers.Observer.column
#print SmithLayers.Observer.byRows
#print axioms SmithLayers.Observer.byRows
#print SmithLayers.Observer.feasible
#print axioms SmithLayers.Observer.feasible
#check SmithLayers.Observer.column_image
#print axioms SmithLayers.Observer.column_image
#check SmithLayers.Observer.column_hull
#print axioms SmithLayers.Observer.column_hull
#check SmithLayers.Observer.substitute
#print axioms SmithLayers.Observer.substitute
#check SmithLayers.Observer.global_substitute
#print axioms SmithLayers.Observer.global_substitute
#check SmithLayers.Observer.same_plan
#print axioms SmithLayers.Observer.same_plan
#check SmithLayers.Observer.product_by_rows
#print axioms SmithLayers.Observer.product_by_rows
#check SmithLayers.Local.prime_part
#print axioms SmithLayers.Local.prime_part
#check SmithLayers.Local.ideal_value
#print axioms SmithLayers.Local.ideal_value
#print SmithLayers.Local.powers
#print axioms SmithLayers.Local.powers
#check SmithLayers.Local.product_join
#print axioms SmithLayers.Local.product_join
#check SmithLayers.Local.lengths
#print axioms SmithLayers.Local.lengths
#check SmithLayers.Local.floors
#print axioms SmithLayers.Local.floors
#check SmithLayers.Local.positions_value
#print axioms SmithLayers.Local.positions_value
#check SmithLayers.Local.positive_sum
#print axioms SmithLayers.Local.positive_sum
#check SmithLayers.Local.local_length
#print axioms SmithLayers.Local.local_length
#check SmithLayers.Local.local_depth
#print axioms SmithLayers.Local.local_depth
#print SmithLayers.Local.prepared
#print axioms SmithLayers.Local.prepared
#check SmithLayers.Local.projected_eq
#print axioms SmithLayers.Local.projected_eq
#check SmithLayers.Local.rational_identity
#print axioms SmithLayers.Local.rational_identity
#check SmithLayers.Local.original
#print axioms SmithLayers.Local.original
#check SmithLayers.Local.prepared_kernel
#print axioms SmithLayers.Local.prepared_kernel
#print SmithLayers.Pins.Joined
#print axioms SmithLayers.Pins.Joined
#print SmithLayers.Pins.Relations
#print axioms SmithLayers.Pins.Relations
#print SmithLayers.Pins.Primal
#print axioms SmithLayers.Pins.Primal
#print SmithLayers.Pins.U
#print axioms SmithLayers.Pins.U
#print SmithLayers.Pins.xa
#print axioms SmithLayers.Pins.xa
#print SmithLayers.Pins.xb
#print axioms SmithLayers.Pins.xb
#print SmithLayers.Pins.xc
#print axioms SmithLayers.Pins.xc
#check SmithLayers.Pins.joint_zero
#print axioms SmithLayers.Pins.joint_zero
#check SmithLayers.Pins.split_ends
#print axioms SmithLayers.Pins.split_ends
#print SmithLayers.Pins.relation_image
#print axioms SmithLayers.Pins.relation_image
#check SmithLayers.Pins.image_onto
#print axioms SmithLayers.Pins.image_onto
#check SmithLayers.Pins.image_inj
#print axioms SmithLayers.Pins.image_inj
#print SmithLayers.Pins.primal_equiv
#print axioms SmithLayers.Pins.primal_equiv
#print SmithLayers.Tensor.Primitive
#print axioms SmithLayers.Tensor.Primitive
#check SmithLayers.Tensor.retract_primitive
#print axioms SmithLayers.Tensor.retract_primitive
#check SmithLayers.Tensor.retract_injective
#print axioms SmithLayers.Tensor.retract_injective
#check SmithLayers.Tensor.sum_columns
#print axioms SmithLayers.Tensor.sum_columns
#print SmithLayers.Tensor.Separated
#print axioms SmithLayers.Tensor.Separated
#check SmithLayers.Tensor.separated
#print axioms SmithLayers.Tensor.separated
#print SmithLayers.Tensor.swap
#print axioms SmithLayers.Tensor.swap
#print SmithLayers.Tensor.step
#print axioms SmithLayers.Tensor.step
#check SmithLayers.Tensor.swap_sq
#print axioms SmithLayers.Tensor.swap_sq
#check SmithLayers.Tensor.step_sq
#print axioms SmithLayers.Tensor.step_sq
#print SmithLayers.Tensor.opposite
#print axioms SmithLayers.Tensor.opposite
#check SmithLayers.Tensor.opposite_twice
#print axioms SmithLayers.Tensor.opposite_twice
#check SmithLayers.Tensor.opposite_inj
#print axioms SmithLayers.Tensor.opposite_inj
#check SmithLayers.Tensor.switch
#print axioms SmithLayers.Tensor.switch
#print SmithLayers.Tensor.Apart
#print axioms SmithLayers.Tensor.Apart
#check SmithLayers.Tensor.joint
#print axioms SmithLayers.Tensor.joint
#check SmithLayers.Tensor.separate_lines
#print axioms SmithLayers.Tensor.separate_lines
#print SmithLayers.Tensor.first
#print axioms SmithLayers.Tensor.first
#print SmithLayers.Tensor.second
#print axioms SmithLayers.Tensor.second
#print SmithLayers.Tensor.third
#print axioms SmithLayers.Tensor.third
#check SmithLayers.Tensor.third_entry
#print axioms SmithLayers.Tensor.third_entry
#check SmithLayers.Tensor.single_cuts
#print axioms SmithLayers.Tensor.single_cuts
#check SmithLayers.Tensor.pair_cuts
#print axioms SmithLayers.Tensor.pair_cuts
#print SmithLayers.mass
#print axioms SmithLayers.mass
#check SmithLayers.increment
#print axioms SmithLayers.increment
#check SmithLayers.frequency
#print axioms SmithLayers.frequency
#check SmithLayers.tail
#print axioms SmithLayers.tail
#check SmithLayers.reconstruction
#print axioms SmithLayers.reconstruction
#check SmithLayers.indistinguishable
#print axioms SmithLayers.indistinguishable
#print SmithLayers.Meter.Observer
#print axioms SmithLayers.Meter.Observer
#print SmithLayers.Meter.record
#print axioms SmithLayers.Meter.record
#check SmithLayers.Meter.semantics
#print axioms SmithLayers.Meter.semantics
#check SmithLayers.Meter.response
#print axioms SmithLayers.Meter.response
#print SmithLayers.Meter.run
#print axioms SmithLayers.Meter.run
#check SmithLayers.Meter.program_exact
#print axioms SmithLayers.Meter.program_exact
#check SmithLayers.Meter.program_index
#print axioms SmithLayers.Meter.program_index
#check SmithLayers.Meter.transfer
#print axioms SmithLayers.Meter.transfer
#print SmithLayers.visible
#print axioms SmithLayers.visible
#check SmithLayers.one_coordinate
#print axioms SmithLayers.one_coordinate
#check SmithLayers.false_stop
#print axioms SmithLayers.false_stop
#check SmithLayers.known_stop
#print axioms SmithLayers.known_stop
#check SmithLayers.Local.split_specialization
#print axioms SmithLayers.Local.split_specialization
#check SmithLayers.Local.split_observation
#print axioms SmithLayers.Local.split_observation
#print SmithLayers.Local.firstBlock
#print axioms SmithLayers.Local.firstBlock
#check SmithLayers.Local.axis_rank
#print axioms SmithLayers.Local.axis_rank
#check SmithLayers.Local.pair_readings
#print axioms SmithLayers.Local.pair_readings
#check SmithLayers.Local.graph_control
#print axioms SmithLayers.Local.graph_control
#check SmithLayers.Integral.Reform.card
#print axioms SmithLayers.Integral.Reform.card
#check SmithLayers.Integral.Reform.rank_le
#print axioms SmithLayers.Integral.Reform.rank_le
#check SmithLayers.Integral.Reform.rank
#print axioms SmithLayers.Integral.Reform.rank
#check SmithLayers.Integral.field_rank
#print axioms SmithLayers.Integral.field_rank
#check SmithLayers.Integral.field_sum
#print axioms SmithLayers.Integral.field_sum
#check SmithLayers.Integral.rational_count
#print axioms SmithLayers.Integral.rational_count
#check SmithLayers.Integral.rename_diag
#print axioms SmithLayers.Integral.rename_diag
#check SmithLayers.Integral.Reform.entries
#print axioms SmithLayers.Integral.Reform.entries
#check SmithLayers.Integral.rank_transpose
#print axioms SmithLayers.Integral.rank_transpose
#print SmithLayers.Integral.rational
#print axioms SmithLayers.Integral.rational
#check SmithLayers.Integral.clear
#print axioms SmithLayers.Integral.clear
#check SmithLayers.Integral.rational_action
#print axioms SmithLayers.Integral.rational_action
#check SmithLayers.Integral.rational_zsmul
#print axioms SmithLayers.Integral.rational_zsmul
#check SmithLayers.Integral.in_saturation
#print axioms SmithLayers.Integral.in_saturation
#check SmithLayers.Integral.volume_all
#print axioms SmithLayers.Integral.volume_all
#check SmithLayers.Integral.pad_volume
#print axioms SmithLayers.Integral.pad_volume
#check SmithLayers.Integral.pad_ordered
#print axioms SmithLayers.Integral.pad_ordered
#check SmithLayers.Pins.origin
#print axioms SmithLayers.Pins.origin
#check SmithLayers.Pins.stop
#print axioms SmithLayers.Pins.stop
#check SmithLayers.Pins.completion
#print axioms SmithLayers.Pins.completion
#check SmithLayers.Pins.stalled
#print axioms SmithLayers.Pins.stalled
#check SmithLayers.Pins.sorted_threshold
#print axioms SmithLayers.Pins.sorted_threshold
#print SmithLayers.Pins.decode
#print axioms SmithLayers.Pins.decode
#check SmithLayers.Pins.local_recovery
#print axioms SmithLayers.Pins.local_recovery
#print SmithLayers.Pins.recoverPrime
#print axioms SmithLayers.Pins.recoverPrime
#check SmithLayers.Pins.global_recovery
#print axioms SmithLayers.Pins.global_recovery
#print SmithLayers.Integral.Active
#print axioms SmithLayers.Integral.Active
#print SmithLayers.Integral.scaled
#print axioms SmithLayers.Integral.scaled
#print SmithLayers.Integral.Rectangular
#print axioms SmithLayers.Integral.Rectangular
#print SmithLayers.Integral.OrderedFactors
#print axioms SmithLayers.Integral.OrderedFactors
#print SmithLayers.Integral.Smith
#print axioms SmithLayers.Integral.Smith
#print SmithLayers.Integral.fromPair
#print axioms SmithLayers.Integral.fromPair
#print SmithLayers.Integral.decompose
#print axioms SmithLayers.Integral.decompose
#check SmithLayers.Integral.complete_split
#print axioms SmithLayers.Integral.complete_split
#check SmithLayers.Integral.active_inverse
#print axioms SmithLayers.Integral.active_inverse
#check SmithLayers.Integral.active_image
#print axioms SmithLayers.Integral.active_image
#check SmithLayers.Integral.Reform.rectangular
#print axioms SmithLayers.Integral.Reform.rectangular
#check SmithLayers.Integral.Rectangular.shape
#print axioms SmithLayers.Integral.Rectangular.shape
#print SmithLayers.Measure.zeros
#print axioms SmithLayers.Measure.zeros
#print SmithLayers.Measure.drops
#print axioms SmithLayers.Measure.drops
#check SmithLayers.Measure.lost
#print axioms SmithLayers.Measure.lost
#check SmithLayers.Measure.rational_rank
#print axioms SmithLayers.Measure.rational_rank
#check SmithLayers.Measure.special_rank
#print axioms SmithLayers.Measure.special_rank
#check SmithLayers.Measure.two_marks_gap
#print axioms SmithLayers.Measure.two_marks_gap
#print SmithLayers.Pins.Tag
#print axioms SmithLayers.Pins.Tag
#print SmithLayers.Pins.Room
#print axioms SmithLayers.Pins.Room
#print SmithLayers.Pins.X
#print axioms SmithLayers.Pins.X
#print SmithLayers.Pins.Y
#print axioms SmithLayers.Pins.Y
#print SmithLayers.Pins.W
#print axioms SmithLayers.Pins.W
#print SmithLayers.Pins.Edge
#print axioms SmithLayers.Pins.Edge
#print SmithLayers.Pins.relations
#print axioms SmithLayers.Pins.relations
#print SmithLayers.Pins.Presented
#print axioms SmithLayers.Pins.Presented
#print SmithLayers.Pins.forget
#print axioms SmithLayers.Pins.forget
#check SmithLayers.Pins.cancel_edge
#print axioms SmithLayers.Pins.cancel_edge
#check SmithLayers.Pins.edge_eq
#print axioms SmithLayers.Pins.edge_eq
#print SmithLayers.Pins.universal
#print axioms SmithLayers.Pins.universal
#print SmithLayers.Pins.assemble
#print axioms SmithLayers.Pins.assemble
#check SmithLayers.Pins.at_tag
#print axioms SmithLayers.Pins.at_tag
#check SmithLayers.Pins.as_x
#print axioms SmithLayers.Pins.as_x
#check SmithLayers.Pins.as_y
#print axioms SmithLayers.Pins.as_y
#check SmithLayers.Pins.as_w
#print axioms SmithLayers.Pins.as_w
#check SmithLayers.Pins.respects
#print axioms SmithLayers.Pins.respects
#print SmithLayers.Pins.descend
#print axioms SmithLayers.Pins.descend
#check SmithLayers.Pins.factor
#print axioms SmithLayers.Pins.factor
#check SmithLayers.Measure.indicator
#print axioms SmithLayers.Measure.indicator
#check SmithLayers.Measure.one_mass
#print axioms SmithLayers.Measure.one_mass
#check SmithLayers.Measure.one_balance
#print axioms SmithLayers.Measure.one_balance
#check SmithLayers.Measure.repeated_cost
#print axioms SmithLayers.Measure.repeated_cost
#check SmithLayers.Measure.repeated_full
#print axioms SmithLayers.Measure.repeated_full
#check SmithLayers.Measure.residue_indicator
#print axioms SmithLayers.Measure.residue_indicator
#check SmithLayers.Measure.repeated_gap
#print axioms SmithLayers.Measure.repeated_gap
#print SmithLayers.Observer.Strict.represented
#print axioms SmithLayers.Observer.Strict.represented
#check SmithLayers.Observer.Strict.compatible
#print axioms SmithLayers.Observer.Strict.compatible
#check SmithLayers.Observer.Strict.projection_criterion
#print axioms SmithLayers.Observer.Strict.projection_criterion
#check SmithLayers.Observer.Strict.extends_push
#print axioms SmithLayers.Observer.Strict.extends_push
#print SmithLayers.Local.reduction
#print axioms SmithLayers.Local.reduction
#print SmithLayers.Local.project
#print axioms SmithLayers.Local.project
#print SmithLayers.Local.red
#print axioms SmithLayers.Local.red
#print SmithLayers.Local.level
#print axioms SmithLayers.Local.level
#check SmithLayers.Local.onto
#print axioms SmithLayers.Local.onto
#check SmithLayers.Local.full_red
#print axioms SmithLayers.Local.full_red
#check SmithLayers.Local.levels
#print axioms SmithLayers.Local.levels
#check SmithLayers.Local.kernel
#print axioms SmithLayers.Local.kernel
#check SmithLayers.Local.layer
#print axioms SmithLayers.Local.layer
#check SmithLayers.Local.unary_step
#print axioms SmithLayers.Local.unary_step
#check SmithLayers.Euclid.interior
#print axioms SmithLayers.Euclid.interior
#check SmithLayers.Euclid.pass
#print axioms SmithLayers.Euclid.pass
#check SmithLayers.Euclid.pivot
#print axioms SmithLayers.Euclid.pivot
#check SmithLayers.Measure.split_dim
#print axioms SmithLayers.Measure.split_dim
#check SmithLayers.Measure.cast_minus
#print axioms SmithLayers.Measure.cast_minus
#check SmithLayers.Measure.slope_split
#print axioms SmithLayers.Measure.slope_split
#check SmithLayers.Measure.sp_split
#print axioms SmithLayers.Measure.sp_split
#check SmithLayers.Measure.red_split
#print axioms SmithLayers.Measure.red_split
#check SmithLayers.Measure.split_vanish
#print axioms SmithLayers.Measure.split_vanish
#check SmithLayers.Integral.transform_rows
#print axioms SmithLayers.Integral.transform_rows
#check SmithLayers.Integral.span_presentation
#print axioms SmithLayers.Integral.span_presentation
#check SmithLayers.Integral.diagonal_exists
#print axioms SmithLayers.Integral.diagonal_exists
#print SmithLayers.Observer.Tape
#print axioms SmithLayers.Observer.Tape
#print SmithLayers.Observer.sample
#print axioms SmithLayers.Observer.sample
#print SmithLayers.Observer.upto
#print axioms SmithLayers.Observer.upto
#print SmithLayers.Observer.decode
#print axioms SmithLayers.Observer.decode
#check SmithLayers.Observer.identity_read
#print axioms SmithLayers.Observer.identity_read
#check SmithLayers.Observer.recovery
#print axioms SmithLayers.Observer.recovery
#check SmithLayers.Observer.sampled_pair
#print axioms SmithLayers.Observer.sampled_pair
#check SmithLayers.Observer.missing_mass
#print axioms SmithLayers.Observer.missing_mass
#check SmithLayers.Observer.graph_menu
#print axioms SmithLayers.Observer.graph_menu
#check SmithLayers.Measure.prime_nonzero
#print axioms SmithLayers.Measure.prime_nonzero
#check SmithLayers.Measure.prime_order
#print axioms SmithLayers.Measure.prime_order
#check SmithLayers.Measure.floor_inside
#print axioms SmithLayers.Measure.floor_inside
#check SmithLayers.Measure.floor_closed
#print axioms SmithLayers.Measure.floor_closed
#check SmithLayers.Measure.step_scale
#print axioms SmithLayers.Measure.step_scale
#check SmithLayers.Measure.step_floor
#print axioms SmithLayers.Measure.step_floor
#check SmithLayers.Measure.scale_floor
#print axioms SmithLayers.Measure.scale_floor
#check SmithLayers.Measure.multiply_floor
#print axioms SmithLayers.Measure.multiply_floor
#check SmithLayers.Measure.deeper
#print axioms SmithLayers.Measure.deeper
#check SmithLayers.Measure.cancel_inside
#print axioms SmithLayers.Measure.cancel_inside
#check SmithLayers.Measure.scalar_cut
#print axioms SmithLayers.Measure.scalar_cut
#check SmithLayers.Measure.pull_thickening
#print axioms SmithLayers.Measure.pull_thickening
#print SmithLayers.Local.pairRow
#print axioms SmithLayers.Local.pairRow
#print SmithLayers.Local.axis
#print axioms SmithLayers.Local.axis
#check SmithLayers.Local.sp_bot
#print axioms SmithLayers.Local.sp_bot
#check SmithLayers.Local.vertical
#print axioms SmithLayers.Local.vertical
#check SmithLayers.Local.identity
#print axioms SmithLayers.Local.identity
#check SmithLayers.Local.plane
#print axioms SmithLayers.Local.plane
#check SmithLayers.Local.two_domains
#print axioms SmithLayers.Local.two_domains
#check SmithLayers.Local.unit_multiple
#print axioms SmithLayers.Local.unit_multiple
#check SmithLayers.Local.scalar_input
#print axioms SmithLayers.Local.scalar_input
#check SmithLayers.Local.original_scalar
#print axioms SmithLayers.Local.original_scalar
#check SmithLayers.Local.intrinsic_first
#print axioms SmithLayers.Local.intrinsic_first
#check SmithLayers.Local.natural
#print axioms SmithLayers.Local.natural
#check SmithLayers.Local.null_iff
#print axioms SmithLayers.Local.null_iff
#print SmithLayers.Local.scalarSpan
#print axioms SmithLayers.Local.scalarSpan
#check SmithLayers.Local.spans
#print axioms SmithLayers.Local.spans
#check SmithLayers.Local.field_identity
#print axioms SmithLayers.Local.field_identity
#check SmithLayers.Local.fraction
#print axioms SmithLayers.Local.fraction
#check SmithLayers.Local.image_inclusion
#print axioms SmithLayers.Local.image_inclusion
#check SmithLayers.Five.split_ten
#print axioms SmithLayers.Five.split_ten
#check SmithLayers.Five.cyclic_block
#print axioms SmithLayers.Five.cyclic_block
#check SmithLayers.Five.scaled_relations
#print axioms SmithLayers.Five.scaled_relations
#print SmithLayers.Pins.mod_product
#print axioms SmithLayers.Pins.mod_product
#print SmithLayers.Pins.mod_pi
#print axioms SmithLayers.Pins.mod_pi
#check SmithLayers.Pins.mod_integer
#print axioms SmithLayers.Pins.mod_integer
#check SmithLayers.Pins.mod_finite
#print axioms SmithLayers.Pins.mod_finite
#check SmithLayers.Pins.mod_cyclic
#print axioms SmithLayers.Pins.mod_cyclic
#check SmithLayers.Pins.mod_free
#print axioms SmithLayers.Pins.mod_free
#check SmithLayers.Pins.mod_parts
#print axioms SmithLayers.Pins.mod_parts
#print SmithLayers.Matching.height
#print axioms SmithLayers.Matching.height
#print SmithLayers.Matching.Arcs.ones
#print axioms SmithLayers.Matching.Arcs.ones
#check SmithLayers.Matching.Arcs.disjoint_choice
#print axioms SmithLayers.Matching.Arcs.disjoint_choice
#check SmithLayers.Matching.Arcs.selection_size
#print axioms SmithLayers.Matching.Arcs.selection_size
#check SmithLayers.Matching.Arcs.selection_sub
#print axioms SmithLayers.Matching.Arcs.selection_sub
#check SmithLayers.Matching.Arcs.right_end
#print axioms SmithLayers.Matching.Arcs.right_end
#check SmithLayers.Matching.Arcs.left_end
#print axioms SmithLayers.Matching.Arcs.left_end
#check SmithLayers.Matching.Arcs.height_lt
#print axioms SmithLayers.Matching.Arcs.height_lt
#check SmithLayers.Matching.Arcs.minimum
#print axioms SmithLayers.Matching.Arcs.minimum
#print SmithLayers.Matching.Choice
#print axioms SmithLayers.Matching.Choice
#print SmithLayers.Matching.word
#print axioms SmithLayers.Matching.word
#print SmithLayers.Matching.index
#print axioms SmithLayers.Matching.index
#print SmithLayers.Matching.oppositeSet
#print axioms SmithLayers.Matching.oppositeSet
#check SmithLayers.Matching.invert
#print axioms SmithLayers.Matching.invert
#check SmithLayers.Matching.height_complement
#print axioms SmithLayers.Matching.height_complement
#print SmithLayers.Matching.endpoint
#print axioms SmithLayers.Matching.endpoint
#print SmithLayers.Matching.last
#print axioms SmithLayers.Matching.last
#check SmithLayers.Matching.leading
#print axioms SmithLayers.Matching.leading
#check SmithLayers.Matching.lower
#print axioms SmithLayers.Matching.lower
#check SmithLayers.Measure.plus_dim
#print axioms SmithLayers.Measure.plus_dim
#check SmithLayers.Measure.common_rel
#print axioms SmithLayers.Measure.common_rel
#check SmithLayers.Measure.sum_level
#print axioms SmithLayers.Measure.sum_level
#check SmithLayers.Measure.common_prefix
#print axioms SmithLayers.Measure.common_prefix
#check SmithLayers.Measure.common_profile
#print axioms SmithLayers.Measure.common_profile
#check SmithLayers.Measure.common_loss
#print axioms SmithLayers.Measure.common_loss
#print SmithLayers.Measure.three
#print axioms SmithLayers.Measure.three
#check SmithLayers.Measure.common_check
#print axioms SmithLayers.Measure.common_check
#check SmithLayers.Measure.cost_one
#print axioms SmithLayers.Measure.cost_one
#check SmithLayers.Measure.simultaneously
#print axioms SmithLayers.Measure.simultaneously
#check SmithLayers.Measure.finite_unbounded
#print axioms SmithLayers.Measure.finite_unbounded
#check SmithLayers.Measure.maxima_tail
#print axioms SmithLayers.Measure.maxima_tail
#check SmithLayers.Measure.unit_slots
#print axioms SmithLayers.Measure.unit_slots
#check SmithLayers.Measure.normalized
#print axioms SmithLayers.Measure.normalized
#check SmithLayers.Tensor.individual_bound
#print axioms SmithLayers.Tensor.individual_bound
#check SmithLayers.Tensor.sharp_often
#print axioms SmithLayers.Tensor.sharp_often
#print SmithLayers.Euclid.shear
#print axioms SmithLayers.Euclid.shear
#check SmithLayers.Euclid.apply_row
#print axioms SmithLayers.Euclid.apply_row
#check SmithLayers.Euclid.apply_col
#print axioms SmithLayers.Euclid.apply_col
#check SmithLayers.Euclid.undo
#print axioms SmithLayers.Euclid.undo
#check SmithLayers.Euclid.row_equiv
#print axioms SmithLayers.Euclid.row_equiv
#check SmithLayers.Euclid.col_equiv
#print axioms SmithLayers.Euclid.col_equiv
#print SmithLayers.Tensor.Labels
#print axioms SmithLayers.Tensor.Labels
#print SmithLayers.Tensor.Outside
#print axioms SmithLayers.Tensor.Outside
#print SmithLayers.Tensor.All
#print axioms SmithLayers.Tensor.All
#print SmithLayers.Tensor.shortWord
#print axioms SmithLayers.Tensor.shortWord
#print SmithLayers.Tensor.midWord
#print axioms SmithLayers.Tensor.midWord
#print SmithLayers.Tensor.small
#print axioms SmithLayers.Tensor.small
#print SmithLayers.Tensor.high
#print axioms SmithLayers.Tensor.high
#print SmithLayers.Tensor.outer
#print axioms SmithLayers.Tensor.outer
#print SmithLayers.Tensor.warm
#print axioms SmithLayers.Tensor.warm
#print SmithLayers.Tensor.central
#print axioms SmithLayers.Tensor.central
#print SmithLayers.Tensor.label
#print axioms SmithLayers.Tensor.label
#check SmithLayers.Tensor.lo
#print axioms SmithLayers.Tensor.lo
#check SmithLayers.Tensor.mi
#print axioms SmithLayers.Tensor.mi
#check SmithLayers.Tensor.mid_inv
#print axioms SmithLayers.Tensor.mid_inv
#check SmithLayers.Tensor.low_wt
#print axioms SmithLayers.Tensor.low_wt
#check SmithLayers.Tensor.middle_wt
#print axioms SmithLayers.Tensor.middle_wt
#check SmithLayers.Tensor.small_wt
#print axioms SmithLayers.Tensor.small_wt
#check SmithLayers.Tensor.small_onto
#print axioms SmithLayers.Tensor.small_onto
#check SmithLayers.Tensor.small_down
#print axioms SmithLayers.Tensor.small_down
#check SmithLayers.Tensor.small_apart
#print axioms SmithLayers.Tensor.small_apart
#check SmithLayers.Tensor.sum_inj
#print axioms SmithLayers.Tensor.sum_inj
#check SmithLayers.Tensor.short_inj
#print axioms SmithLayers.Tensor.short_inj
#check SmithLayers.Tensor.mid_inj
#print axioms SmithLayers.Tensor.mid_inj
#check SmithLayers.Tensor.small_inj
#print axioms SmithLayers.Tensor.small_inj
#check SmithLayers.Tensor.warm_inj
#print axioms SmithLayers.Tensor.warm_inj
#check SmithLayers.Tensor.centre_bounds
#print axioms SmithLayers.Tensor.centre_bounds
#check SmithLayers.Tensor.label_inj
#print axioms SmithLayers.Tensor.label_inj
#check SmithLayers.Tensor.warm_onto
#print axioms SmithLayers.Tensor.warm_onto
#check SmithLayers.Tensor.label_onto
#print axioms SmithLayers.Tensor.label_onto
#print SmithLayers.Tensor.labelEquiv
#print axioms SmithLayers.Tensor.labelEquiv
#check SmithLayers.Tensor.weighted_cuts
#print axioms SmithLayers.Tensor.weighted_cuts
#print SmithLayers.Integral.withinSet
#print axioms SmithLayers.Integral.withinSet
#check SmithLayers.Integral.first_factor
#print axioms SmithLayers.Integral.first_factor
#check SmithLayers.Integral.order_set
#print axioms SmithLayers.Integral.order_set
#check SmithLayers.Integral.abs_diag
#print axioms SmithLayers.Integral.abs_diag
#check SmithLayers.Integral.smith_exists
#print axioms SmithLayers.Integral.smith_exists
#check SmithLayers.Measure.spectrum_rename
#print axioms SmithLayers.Measure.spectrum_rename
#check SmithLayers.Measure.count_rename
#print axioms SmithLayers.Measure.count_rename
#check SmithLayers.Measure.smith_repeated
#print axioms SmithLayers.Measure.smith_repeated
#check SmithLayers.Measure.smith_pair
#print axioms SmithLayers.Measure.smith_pair
#check SmithLayers.Measure.smith_pair_gap
#print axioms SmithLayers.Measure.smith_pair_gap
#check SmithLayers.Measure.smith_graph
#print axioms SmithLayers.Measure.smith_graph
#check SmithLayers.Sparse.support
#print axioms SmithLayers.Sparse.support
#print SmithLayers.Sparse.per
#print axioms SmithLayers.Sparse.per
#print SmithLayers.Sparse.absPer
#print axioms SmithLayers.Sparse.absPer
#check SmithLayers.Sparse.local_nonzeros
#print axioms SmithLayers.Sparse.local_nonzeros
#check SmithLayers.Sparse.abs_nonzeros
#print axioms SmithLayers.Sparse.abs_nonzeros
#check SmithLayers.Split.eliminate
#print axioms SmithLayers.Split.eliminate
#check SmithLayers.Split.change
#print axioms SmithLayers.Split.change
#check SmithLayers.Split.diagonal
#print axioms SmithLayers.Split.diagonal
#check SmithLayers.Measure.map_sum
#print axioms SmithLayers.Measure.map_sum
#check SmithLayers.Measure.amp_recover
#print axioms SmithLayers.Measure.amp_recover
#check SmithLayers.Measure.quotient_test
#print axioms SmithLayers.Measure.quotient_test
#check SmithLayers.Measure.split_preimage
#print axioms SmithLayers.Measure.split_preimage
#print SmithLayers.Measure.pairMap
#print axioms SmithLayers.Measure.pairMap
#print SmithLayers.Measure.pairInput
#print axioms SmithLayers.Measure.pairInput
#check SmithLayers.Measure.split_size
#print axioms SmithLayers.Measure.split_size
#check SmithLayers.Measure.one_size
#print axioms SmithLayers.Measure.one_size
#print SmithLayers.Tensor.stack
#print axioms SmithLayers.Tensor.stack
#print SmithLayers.Tensor.capped
#print axioms SmithLayers.Tensor.capped
#check SmithLayers.Tensor.stack_change
#print axioms SmithLayers.Tensor.stack_change
#check SmithLayers.Tensor.gcd_kills
#print axioms SmithLayers.Tensor.gcd_kills
#check SmithLayers.Tensor.stack_diag
#print axioms SmithLayers.Tensor.stack_diag
#check SmithLayers.Tensor.cap_order
#print axioms SmithLayers.Tensor.cap_order
#check SmithLayers.Tensor.stack_smith
#print axioms SmithLayers.Tensor.stack_smith
#check SmithLayers.Tensor.same_repeated
#print axioms SmithLayers.Tensor.same_repeated
#print SmithLayers.Tensor.normalized
#print axioms SmithLayers.Tensor.normalized
#check SmithLayers.Tensor.per_copy
#print axioms SmithLayers.Tensor.per_copy
#check SmithLayers.Tensor.uniform_arithmetic
#print axioms SmithLayers.Tensor.uniform_arithmetic
#check SmithLayers.Local.up
#print axioms SmithLayers.Local.up
#check SmithLayers.Local.climbs
#print axioms SmithLayers.Local.climbs
#check SmithLayers.Local.fraction_rank
#print axioms SmithLayers.Local.fraction_rank
#check SmithLayers.Local.rank_lift
#print axioms SmithLayers.Local.rank_lift
#check SmithLayers.Local.rank_all
#print axioms SmithLayers.Local.rank_all
#check SmithLayers.Local.stable_rank
#print axioms SmithLayers.Local.stable_rank
#check SmithLayers.Local.readings_grow
#print axioms SmithLayers.Local.readings_grow
#check SmithLayers.Local.terminal
#print axioms SmithLayers.Local.terminal
#check SmithLayers.Local.bounded_rank
#print axioms SmithLayers.Local.bounded_rank
#check SmithLayers.Local.stays
#print axioms SmithLayers.Local.stays
#check SmithLayers.Local.safe_stop
#print axioms SmithLayers.Local.safe_stop
#check SmithLayers.Local.after
#print axioms SmithLayers.Local.after
#check SmithLayers.Local.finite_iff
#print axioms SmithLayers.Local.finite_iff
#check SmithLayers.Local.infinite_iff
#print axioms SmithLayers.Local.infinite_iff
#check SmithLayers.Local.loss_bound
#print axioms SmithLayers.Local.loss_bound
#print SmithLayers.Equal.testSum
#print axioms SmithLayers.Equal.testSum
#check SmithLayers.Equal.tag_extend
#print axioms SmithLayers.Equal.tag_extend
#check SmithLayers.Equal.test_wide
#print axioms SmithLayers.Equal.test_wide
#check SmithLayers.Equal.test_matrix
#print axioms SmithLayers.Equal.test_matrix
#check SmithLayers.Equal.test_dvd
#print axioms SmithLayers.Equal.test_dvd
#check SmithLayers.Equal.test_delta
#print axioms SmithLayers.Equal.test_delta
#print SmithLayers.Mask
#print axioms SmithLayers.Mask
#print SmithLayers.layer
#print axioms SmithLayers.layer
#print SmithLayers.good
#print axioms SmithLayers.good
#check SmithLayers.good_empty
#print axioms SmithLayers.good_empty
#check SmithLayers.hereditary
#print axioms SmithLayers.hereditary
#check SmithLayers.append_good
#print axioms SmithLayers.append_good
#print SmithLayers.tags
#print axioms SmithLayers.tags
#check SmithLayers.is_tag
#print axioms SmithLayers.is_tag
#check SmithLayers.none_last
#print axioms SmithLayers.none_last
#check SmithLayers.insert_injective
#print axioms SmithLayers.insert_injective
#check SmithLayers.apart
#print axioms SmithLayers.apart
#check SmithLayers.split_tags
#print axioms SmithLayers.split_tags
#check SmithLayers.middle_tags
#print axioms SmithLayers.middle_tags
#check SmithLayers.tag_count
#print axioms SmithLayers.tag_count
#print SmithLayers.Tensor.Word
#print axioms SmithLayers.Tensor.Word
#print SmithLayers.Tensor.Plane
#print axioms SmithLayers.Tensor.Plane
#print SmithLayers.Tensor.Frame
#print axioms SmithLayers.Tensor.Frame
#print SmithLayers.Tensor.power
#print axioms SmithLayers.Tensor.power
#check SmithLayers.Tensor.power_one
#print axioms SmithLayers.Tensor.power_one
#check SmithLayers.Tensor.power_mul
#print axioms SmithLayers.Tensor.power_mul
#check SmithLayers.Tensor.power_left
#print axioms SmithLayers.Tensor.power_left
#print SmithLayers.Tensor.slice
#print axioms SmithLayers.Tensor.slice
#check SmithLayers.Tensor.mul_slice
#print axioms SmithLayers.Tensor.mul_slice
#check SmithLayers.Tensor.slice_left
#print axioms SmithLayers.Tensor.slice_left
#print SmithLayers.Tensor.Down
#print axioms SmithLayers.Tensor.Down
#print SmithLayers.Tensor.Upper
#print axioms SmithLayers.Tensor.Upper
#check SmithLayers.Tensor.support
#print axioms SmithLayers.Tensor.support
#check SmithLayers.Tensor.preserve
#print axioms SmithLayers.Tensor.preserve
#check SmithLayers.Tensor.contained
#print axioms SmithLayers.Tensor.contained
#check SmithLayers.Tensor.complement
#print axioms SmithLayers.Tensor.complement
#print SmithLayers.Tensor.sameLine
#print axioms SmithLayers.Tensor.sameLine
#check SmithLayers.Tensor.change_line
#print axioms SmithLayers.Tensor.change_line
#print SmithLayers.Tensor.Space
#print axioms SmithLayers.Tensor.Space
#print SmithLayers.Tensor.words
#print axioms SmithLayers.Tensor.words
#print SmithLayers.Tensor.pure
#print axioms SmithLayers.Tensor.pure
#check SmithLayers.Tensor.tensor_coordinates
#print axioms SmithLayers.Tensor.tensor_coordinates
#check SmithLayers.Tensor.cut_span
#print axioms SmithLayers.Tensor.cut_span
#print SmithLayers.Pins.Form
#print axioms SmithLayers.Pins.Form
#print SmithLayers.Pins.values
#print axioms SmithLayers.Pins.values
#print SmithLayers.Pins.linearForm
#print axioms SmithLayers.Pins.linearForm
#check SmithLayers.Pins.realize
#print axioms SmithLayers.Pins.realize
#check SmithLayers.Pins.transposed
#print axioms SmithLayers.Pins.transposed
#print SmithLayers.Pins.perp
#print axioms SmithLayers.Pins.perp
#check SmithLayers.Pins.perp_iff
#print axioms SmithLayers.Pins.perp_iff
#check SmithLayers.Pins.lift_values
#print axioms SmithLayers.Pins.lift_values
#check SmithLayers.Pins.dual_covers
#print axioms SmithLayers.Pins.dual_covers
#check SmithLayers.Pins.restricted
#print axioms SmithLayers.Pins.restricted
#print SmithLayers.Euclid.partialProduct
#print axioms SmithLayers.Euclid.partialProduct
#check SmithLayers.Euclid.partial_product_next
#print axioms SmithLayers.Euclid.partial_product_next
#check SmithLayers.Euclid.after_zero
#print axioms SmithLayers.Euclid.after_zero
#check SmithLayers.Euclid.unique_chain
#print axioms SmithLayers.Euclid.unique_chain
#print SmithLayers.Integral.Tor
#print axioms SmithLayers.Integral.Tor
#print SmithLayers.Integral.saturation
#print axioms SmithLayers.Integral.saturation
#check SmithLayers.Integral.sat_iff
#print axioms SmithLayers.Integral.sat_iff
#check SmithLayers.Integral.inside_sat
#print axioms SmithLayers.Integral.inside_sat
#print SmithLayers.Integral.iso_quot
#print axioms SmithLayers.Integral.iso_quot
#print SmithLayers.Integral.sat_quot
#print axioms SmithLayers.Integral.sat_quot
#check SmithLayers.Integral.sat_index
#print axioms SmithLayers.Integral.sat_index
#check SmithLayers.Integral.torsion_map
#print axioms SmithLayers.Integral.torsion_map
#print SmithLayers.Integral.tor_congr
#print axioms SmithLayers.Integral.tor_congr
#check SmithLayers.Integral.tor_int
#print axioms SmithLayers.Integral.tor_int
#print SmithLayers.Integral.tor_product
#print axioms SmithLayers.Integral.tor_product
#check SmithLayers.Observer.finite
#print axioms SmithLayers.Observer.finite
#check SmithLayers.Observer.initial
#print axioms SmithLayers.Observer.initial
#check SmithLayers.Observer.shift
#print axioms SmithLayers.Observer.shift
#check SmithLayers.Observer.decompose
#print axioms SmithLayers.Observer.decompose
#check SmithLayers.Observer.accumulate
#print axioms SmithLayers.Observer.accumulate
#check SmithLayers.Observer.loop
#print axioms SmithLayers.Observer.loop
#check SmithLayers.Observer.cutoff
#print axioms SmithLayers.Observer.cutoff
#check SmithLayers.Observer.limit
#print axioms SmithLayers.Observer.limit
#check SmithLayers.Observer.complete
#print axioms SmithLayers.Observer.complete
#check SmithLayers.Observer.congr
#print axioms SmithLayers.Observer.congr
#print SmithLayers.Tensor.translated
#print axioms SmithLayers.Tensor.translated
#print SmithLayers.Tensor.extra
#print axioms SmithLayers.Tensor.extra
#check SmithLayers.Tensor.raise
#print axioms SmithLayers.Tensor.raise
#check SmithLayers.Tensor.split_bottom
#print axioms SmithLayers.Tensor.split_bottom
#check SmithLayers.Tensor.translated_smith
#print axioms SmithLayers.Tensor.translated_smith
#print SmithLayers.Measure.putCol
#print axioms SmithLayers.Measure.putCol
#print SmithLayers.Measure.getCol
#print axioms SmithLayers.Measure.getCol
#check SmithLayers.Measure.put_eval
#print axioms SmithLayers.Measure.put_eval
#check SmithLayers.Measure.get_eval
#print axioms SmithLayers.Measure.get_eval
#check SmithLayers.Measure.put_le
#print axioms SmithLayers.Measure.put_le
#check SmithLayers.Measure.get_le
#print axioms SmithLayers.Measure.get_le
#check SmithLayers.Measure.commute_copies
#print axioms SmithLayers.Measure.commute_copies
#check SmithLayers.Measure.origin_copies
#print axioms SmithLayers.Measure.origin_copies
#check SmithLayers.Measure.scalar_copies
#print axioms SmithLayers.Measure.scalar_copies
#check SmithLayers.Measure.floors
#print axioms SmithLayers.Measure.floors
#check SmithLayers.Measure.sp_copies
#print axioms SmithLayers.Measure.sp_copies
#check SmithLayers.Measure.red_copies
#print axioms SmithLayers.Measure.red_copies
#print SmithLayers.Integral.turned
#print axioms SmithLayers.Integral.turned
#print SmithLayers.Integral.selectRows
#print axioms SmithLayers.Integral.selectRows
#print SmithLayers.Integral.block
#print axioms SmithLayers.Integral.block
#check SmithLayers.Integral.block_action
#print axioms SmithLayers.Integral.block_action
#check SmithLayers.Integral.select_block
#print axioms SmithLayers.Integral.select_block
#check SmithLayers.Integral.recover_block
#print axioms SmithLayers.Integral.recover_block
#check SmithLayers.Integral.Rectangular.blocks
#print axioms SmithLayers.Integral.Rectangular.blocks
#check SmithLayers.Integral.Rectangular.transpose
#print axioms SmithLayers.Integral.Rectangular.transpose
#check SmithLayers.Integral.OrderedFactors.turned
#print axioms SmithLayers.Integral.OrderedFactors.turned
#check SmithLayers.Integral.Smith.transpose
#print axioms SmithLayers.Integral.Smith.transpose
#check SmithLayers.Integral.statistics
#print axioms SmithLayers.Integral.statistics
#print SmithLayers.Pins.DualSide
#print axioms SmithLayers.Pins.DualSide
#print SmithLayers.Pins.Middle
#print axioms SmithLayers.Pins.Middle
#print SmithLayers.Pins.triple
#print axioms SmithLayers.Pins.triple
#check SmithLayers.Pins.coordinates
#print axioms SmithLayers.Pins.coordinates
#print SmithLayers.Pins.onlyB
#print axioms SmithLayers.Pins.onlyB
#check SmithLayers.Pins.in_transpose
#print axioms SmithLayers.Pins.in_transpose
#print SmithLayers.Pins.middleMap
#print axioms SmithLayers.Pins.middleMap
#check SmithLayers.Pins.middle_ker
#print axioms SmithLayers.Pins.middle_ker
#check SmithLayers.Pins.middle_onto
#print axioms SmithLayers.Pins.middle_onto
#print SmithLayers.Pins.dual_equiv
#print axioms SmithLayers.Pins.dual_equiv
#check SmithLayers.Matching.singles
#print axioms SmithLayers.Matching.singles
#check SmithLayers.Matching.triangular
#print axioms SmithLayers.Matching.triangular
#check SmithLayers.Matching.integral_basis
#print axioms SmithLayers.Matching.integral_basis
#check SmithLayers.Measure.pair_cast
#print axioms SmithLayers.Measure.pair_cast
#check SmithLayers.Measure.mass_split
#print axioms SmithLayers.Measure.mass_split
#check SmithLayers.Measure.local_split
#print axioms SmithLayers.Measure.local_split
#check SmithLayers.Measure.residue_split
#print axioms SmithLayers.Measure.residue_split
#check SmithLayers.Measure.cost_finite
#print axioms SmithLayers.Measure.cost_finite
#check SmithLayers.Measure.split_sum
#print axioms SmithLayers.Measure.split_sum
#check SmithLayers.Measure.slots
#print axioms SmithLayers.Measure.slots
#check SmithLayers.Measure.two_marks
#print axioms SmithLayers.Measure.two_marks
#check SmithLayers.Measure.two_marks_limit
#print axioms SmithLayers.Measure.two_marks_limit
#print SmithLayers.Pins.Defect
#print axioms SmithLayers.Pins.Defect
#print SmithLayers.Pins.multiples
#print axioms SmithLayers.Pins.multiples
#print SmithLayers.Pins.Mod
#print axioms SmithLayers.Pins.Mod
#print SmithLayers.Pins.modMap
#print axioms SmithLayers.Pins.modMap
#check SmithLayers.Pins.mod_zero
#print axioms SmithLayers.Pins.mod_zero
#print SmithLayers.Pins.transportMod
#print axioms SmithLayers.Pins.transportMod
#print SmithLayers.Pins.pinned
#print axioms SmithLayers.Pins.pinned
#print SmithLayers.Pins.initial
#print axioms SmithLayers.Pins.initial
#print SmithLayers.Pins.last
#print axioms SmithLayers.Pins.last
#print SmithLayers.Pins.outcome
#print axioms SmithLayers.Pins.outcome
#check SmithLayers.Pins.pinned_iff
#print axioms SmithLayers.Pins.pinned_iff
#check SmithLayers.Pins.multiple_iff
#print axioms SmithLayers.Pins.multiple_iff
#check SmithLayers.Pins.pin_le
#print axioms SmithLayers.Pins.pin_le
#print SmithLayers.Pins.read
#print axioms SmithLayers.Pins.read
#check SmithLayers.Pins.read_onto
#print axioms SmithLayers.Pins.read_onto
#print SmithLayers.Pins.Ratio
#print axioms SmithLayers.Pins.Ratio
#print SmithLayers.Pins.two_pins
#print axioms SmithLayers.Pins.two_pins
#print SmithLayers.Pins.index
#print axioms SmithLayers.Pins.index
#check SmithLayers.Pins.index_eq
#print axioms SmithLayers.Pins.index_eq
#check SmithLayers.Pins.chain_pos
#print axioms SmithLayers.Pins.chain_pos
#check SmithLayers.Pins.pinned_saturation
#print axioms SmithLayers.Pins.pinned_saturation
#check SmithLayers.Pins.saturated_read
#print axioms SmithLayers.Pins.saturated_read
#check SmithLayers.Local.rank_null
#print axioms SmithLayers.Local.rank_null
#check SmithLayers.Local.complementary
#print axioms SmithLayers.Local.complementary
#check SmithLayers.Local.lipschitz
#print axioms SmithLayers.Local.lipschitz
#check SmithLayers.Local.embedding
#print axioms SmithLayers.Local.embedding
#check SmithLayers.Local.start
#print axioms SmithLayers.Local.start
#check SmithLayers.Local.next_level
#print axioms SmithLayers.Local.next_level
#print SmithLayers.Local.lift
#print axioms SmithLayers.Local.lift
#check SmithLayers.Local.lift_mono
#print axioms SmithLayers.Local.lift_mono
#check SmithLayers.Local.divide
#print axioms SmithLayers.Local.divide
#check SmithLayers.Local.tower
#print axioms SmithLayers.Local.tower
#check SmithLayers.Local.cancel
#print axioms SmithLayers.Local.cancel
#check SmithLayers.Local.step
#print axioms SmithLayers.Local.step
#check SmithLayers.Local.margin
#print axioms SmithLayers.Local.margin
#check SmithLayers.Local.scaled
#print axioms SmithLayers.Local.scaled
#check SmithLayers.Local.intrinsic
#print axioms SmithLayers.Local.intrinsic
#check SmithLayers.Local.bounded
#print axioms SmithLayers.Local.bounded
#check SmithLayers.Local.limit
#print axioms SmithLayers.Local.limit
#print SmithLayers.Integral.act
#print axioms SmithLayers.Integral.act
#print SmithLayers.Integral.evaluate
#print axioms SmithLayers.Integral.evaluate
#check SmithLayers.Integral.at_unit
#print axioms SmithLayers.Integral.at_unit
#check SmithLayers.Integral.unit_expansion
#print axioms SmithLayers.Integral.unit_expansion
#check SmithLayers.Integral.eval_hom
#print axioms SmithLayers.Integral.eval_hom
#check SmithLayers.Integral.act_integer
#print axioms SmithLayers.Integral.act_integer
#check SmithLayers.Integral.compose
#print axioms SmithLayers.Integral.compose
#check SmithLayers.Integral.identity
#print axioms SmithLayers.Integral.identity
#check SmithLayers.Integral.diagonal
#print axioms SmithLayers.Integral.diagonal
#check SmithLayers.Integral.act_zero
#print axioms SmithLayers.Integral.act_zero
#print SmithLayers.Integral.rowModule
#print axioms SmithLayers.Integral.rowModule
#check SmithLayers.Integral.row_test
#print axioms SmithLayers.Integral.row_test
#check SmithLayers.Integral.write_rows
#print axioms SmithLayers.Integral.write_rows
#check SmithLayers.Integral.factor_test
#print axioms SmithLayers.Integral.factor_test
#print SmithLayers.Integral.Reform
#print axioms SmithLayers.Integral.Reform
#check SmithLayers.Integral.reform_diag
#print axioms SmithLayers.Integral.reform_diag
#check SmithLayers.Integral.left_of_tests
#print axioms SmithLayers.Integral.left_of_tests
#print SmithLayers.Observer.valid
#print axioms SmithLayers.Observer.valid
#print SmithLayers.Observer.validate
#print axioms SmithLayers.Observer.validate
#check SmithLayers.Observer.reject
#print axioms SmithLayers.Observer.reject
#check SmithLayers.Observer.accept
#print axioms SmithLayers.Observer.accept
#check SmithLayers.Observer.nonauthentication
#print axioms SmithLayers.Observer.nonauthentication
#print SmithLayers.Observer.compatible
#print axioms SmithLayers.Observer.compatible
#check SmithLayers.Observer.mismatch
#print axioms SmithLayers.Observer.mismatch
#check SmithLayers.Observer.checked
#print axioms SmithLayers.Observer.checked
#print SmithLayers.Equal.Vector
#print axioms SmithLayers.Equal.Vector
#print SmithLayers.Equal.Family
#print axioms SmithLayers.Equal.Family
#print SmithLayers.Equal.evaluated
#print axioms SmithLayers.Equal.evaluated
#print SmithLayers.Equal.synth
#print axioms SmithLayers.Equal.synth
#print SmithLayers.Equal.middle
#print axioms SmithLayers.Equal.middle
#print SmithLayers.Equal.bands
#print axioms SmithLayers.Equal.bands
#check SmithLayers.Equal.divide_tag
#print axioms SmithLayers.Equal.divide_tag
#check SmithLayers.Equal.primitive_band
#print axioms SmithLayers.Equal.primitive_band
#print SmithLayers.Weighted.lights
#print axioms SmithLayers.Weighted.lights
#print SmithLayers.Weighted.short
#print axioms SmithLayers.Weighted.short
#print SmithLayers.Weighted.Low
#print axioms SmithLayers.Weighted.Low
#print SmithLayers.Weighted.Mid
#print axioms SmithLayers.Weighted.Mid
#print SmithLayers.Weighted.Rows
#print axioms SmithLayers.Weighted.Rows
#print SmithLayers.Weighted.Cols
#print axioms SmithLayers.Weighted.Cols
#print SmithLayers.Weighted.levels
#print axioms SmithLayers.Weighted.levels
#check SmithLayers.Weighted.is_short
#print axioms SmithLayers.Weighted.is_short
#check SmithLayers.Weighted.levels_disjoint
#print axioms SmithLayers.Weighted.levels_disjoint
#check SmithLayers.Weighted.low_count
#print axioms SmithLayers.Weighted.low_count
#check SmithLayers.Weighted.mid_count
#print axioms SmithLayers.Weighted.mid_count
#check SmithLayers.Weighted.shape
#print axioms SmithLayers.Weighted.shape
#print SmithLayers.Weighted.atEmpty
#print axioms SmithLayers.Weighted.atEmpty
#print SmithLayers.Weighted.atHeavy
#print axioms SmithLayers.Weighted.atHeavy
#print SmithLayers.Weighted.extra
#print axioms SmithLayers.Weighted.extra
#print SmithLayers.Weighted.input
#print axioms SmithLayers.Weighted.input
#print SmithLayers.Weighted.middle
#print axioms SmithLayers.Weighted.middle
#print SmithLayers.Weighted.columnStat
#print axioms SmithLayers.Weighted.columnStat
#print SmithLayers.Weighted.cut
#print axioms SmithLayers.Weighted.cut
#check SmithLayers.Weighted.input_empty
#print axioms SmithLayers.Weighted.input_empty
#check SmithLayers.Weighted.low_aggregate
#print axioms SmithLayers.Weighted.low_aggregate
#check SmithLayers.Weighted.low_whole
#print axioms SmithLayers.Weighted.low_whole
#check SmithLayers.Weighted.heavy_value
#print axioms SmithLayers.Weighted.heavy_value
#check SmithLayers.Weighted.cold_value
#print axioms SmithLayers.Weighted.cold_value
#check SmithLayers.Weighted.cut_test
#print axioms SmithLayers.Weighted.cut_test
#print SmithLayers.Observer.arity
#print axioms SmithLayers.Observer.arity
#check SmithLayers.Observer.arities
#print axioms SmithLayers.Observer.arities
#check SmithLayers.Observer.dimensions
#print axioms SmithLayers.Observer.dimensions
#print SmithLayers.Observer.request
#print axioms SmithLayers.Observer.request
#print SmithLayers.Observer.logbook
#print axioms SmithLayers.Observer.logbook
#check SmithLayers.Observer.reads
#print axioms SmithLayers.Observer.reads
#check SmithLayers.Observer.two_places
#print axioms SmithLayers.Observer.two_places
#check SmithLayers.Observer.accumulation
#print axioms SmithLayers.Observer.accumulation
#check SmithLayers.Observer.precision
#print axioms SmithLayers.Observer.precision
