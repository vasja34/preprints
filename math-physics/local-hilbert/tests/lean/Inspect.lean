module
import LocalHilbert

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print LocalHilbert.question
#print axioms LocalHilbert.question
#print LocalHilbert.ask
#print axioms LocalHilbert.ask
#check LocalHilbert.ask_on
#print axioms LocalHilbert.ask_on
#check LocalHilbert.label_card
#print axioms LocalHilbert.label_card
#check LocalHilbert.combine
#print axioms LocalHilbert.combine
#check LocalHilbert.coordinates
#print axioms LocalHilbert.coordinates
#print LocalHilbert.Bit
#print axioms LocalHilbert.Bit
#print LocalHilbert.Vec
#print axioms LocalHilbert.Vec
#print LocalHilbert.Mat
#print axioms LocalHilbert.Mat
#print LocalHilbert.Form
#print axioms LocalHilbert.Form
#print LocalHilbert.matFinite
#print axioms LocalHilbert.matFinite
#print LocalHilbert.formFinite
#print axioms LocalHilbert.formFinite
#print LocalHilbert.size
#print axioms LocalHilbert.size
#check LocalHilbert.size_pos
#print axioms LocalHilbert.size_pos
#check LocalHilbert.size_ge
#print axioms LocalHilbert.size_ge
#check LocalHilbert.size_two
#print axioms LocalHilbert.size_two
#check LocalHilbert.bit_cases
#print axioms LocalHilbert.bit_cases
#check LocalHilbert.char_two
#print axioms LocalHilbert.char_two
#check LocalHilbert.neg_vec
#print axioms LocalHilbert.neg_vec
#check LocalHilbert.vec_card
#print axioms LocalHilbert.vec_card
#check LocalHilbert.form_card
#print axioms LocalHilbert.form_card
#print LocalHilbert.rank
#print axioms LocalHilbert.rank
#print LocalHilbert.tr
#print axioms LocalHilbert.tr
#print LocalHilbert.dyad
#print axioms LocalHilbert.dyad
#check LocalHilbert.act
#print axioms LocalHilbert.act
#check LocalHilbert.tr_dyad
#print axioms LocalHilbert.tr_dyad
#check LocalHilbert.test
#print axioms LocalHilbert.test
#check LocalHilbert.detected
#print axioms LocalHilbert.detected
#check LocalHilbert.rank_id
#print axioms LocalHilbert.rank_id
#check LocalHilbert.rank_zero
#print axioms LocalHilbert.rank_zero
#check LocalHilbert.rank_dyad
#print axioms LocalHilbert.rank_dyad
#check LocalHilbert.split_one
#print axioms LocalHilbert.split_one
#check LocalHilbert.dyad_unique
#print axioms LocalHilbert.dyad_unique
#print LocalHilbert.graph
#print axioms LocalHilbert.graph
#check LocalHilbert.overlap
#print axioms LocalHilbert.overlap
#check LocalHilbert.unit_graph
#print axioms LocalHilbert.unit_graph
#check LocalHilbert.graph_distance
#print axioms LocalHilbert.graph_distance
#check LocalHilbert.logarithm
#print axioms LocalHilbert.logarithm
#print LocalHilbert.lamp
#print axioms LocalHilbert.lamp
#check LocalHilbert.triangle
#print axioms LocalHilbert.triangle
#check LocalHilbert.fresh_word
#print axioms LocalHilbert.fresh_word
#print LocalHilbert.readPart
#print axioms LocalHilbert.readPart
#check LocalHilbert.part_outcome
#print axioms LocalHilbert.part_outcome
#print LocalHilbert.encode
#print axioms LocalHilbert.encode
#print LocalHilbert.Parts
#print axioms LocalHilbert.Parts
#check LocalHilbert.parts_exist
#print axioms LocalHilbert.parts_exist
#check LocalHilbert.part_ext
#print axioms LocalHilbert.part_ext
#check LocalHilbert.Three.inverse_gap
#print axioms LocalHilbert.Three.inverse_gap
#check LocalHilbert.Three.strict_min
#print axioms LocalHilbert.Three.strict_min
#print LocalHilbert.probe
#print axioms LocalHilbert.probe
#check LocalHilbert.probe_diagonal
#print axioms LocalHilbert.probe_diagonal
#check LocalHilbert.probe_equiv
#print axioms LocalHilbert.probe_equiv
#check LocalHilbert.probe_bound
#print axioms LocalHilbert.probe_bound
#check LocalHilbert.family_compare
#print axioms LocalHilbert.family_compare
#check LocalHilbert.family_mean
#print axioms LocalHilbert.family_mean
#print LocalHilbert.Pair
#print axioms LocalHilbert.Pair
#print LocalHilbert.pulse
#print axioms LocalHilbert.pulse
#check LocalHilbert.pulse_cast
#print axioms LocalHilbert.pulse_cast
#print LocalHilbert.votes
#print axioms LocalHilbert.votes
#check LocalHilbert.votes_sum
#print axioms LocalHilbert.votes_sum
#check LocalHilbert.test_list
#print axioms LocalHilbert.test_list
#print LocalHilbert.picture
#print axioms LocalHilbert.picture
#check LocalHilbert.picture_sq
#print axioms LocalHilbert.picture_sq
#print LocalHilbert.Outcome
#print axioms LocalHilbert.Outcome
#print LocalHilbert.Event
#print axioms LocalHilbert.Event
#print LocalHilbert.Word
#print axioms LocalHilbert.Word
#print LocalHilbert.read
#print axioms LocalHilbert.read
#print LocalHilbert.Binary
#print axioms LocalHilbert.Binary
#check LocalHilbert.binary_sub
#print axioms LocalHilbert.binary_sub
#check LocalHilbert.word_card
#print axioms LocalHilbert.word_card
#check LocalHilbert.read_extend
#print axioms LocalHilbert.read_extend
#check LocalHilbert.coor_iff
#print axioms LocalHilbert.coor_iff
#check LocalHilbert.coor_union
#print axioms LocalHilbert.coor_union
#check LocalHilbert.entropy
#print axioms LocalHilbert.entropy
#print LocalHilbert.indicator
#print axioms LocalHilbert.indicator
#check LocalHilbert.coor_norm
#print axioms LocalHilbert.coor_norm
#check LocalHilbert.union_indicator
#print axioms LocalHilbert.union_indicator
#check LocalHilbert.strip
#print axioms LocalHilbert.strip
#print LocalHilbert.sign
#print axioms LocalHilbert.sign
#print LocalHilbert.hit
#print axioms LocalHilbert.hit
#check LocalHilbert.sign_zero
#print axioms LocalHilbert.sign_zero
#check LocalHilbert.sign_one
#print axioms LocalHilbert.sign_one
#check LocalHilbert.hit_zero
#print axioms LocalHilbert.hit_zero
#check LocalHilbert.hit_one
#print axioms LocalHilbert.hit_one
#check LocalHilbert.sign_add
#print axioms LocalHilbert.sign_add
#check LocalHilbert.sign_sq
#print axioms LocalHilbert.sign_sq
#check LocalHilbert.hit_sign
#print axioms LocalHilbert.hit_sign
#check LocalHilbert.hit_product
#print axioms LocalHilbert.hit_product
#check LocalHilbert.sum_sign
#print axioms LocalHilbert.sum_sign
#print LocalHilbert.nullSize
#print axioms LocalHilbert.nullSize
#check LocalHilbert.null_pow
#print axioms LocalHilbert.null_pow
#check LocalHilbert.null_pos
#print axioms LocalHilbert.null_pos
#check LocalHilbert.dimensions
#print axioms LocalHilbert.dimensions
#check LocalHilbert.rank_null
#print axioms LocalHilbert.rank_null
#check LocalHilbert.null_id
#print axioms LocalHilbert.null_id
#check LocalHilbert.null_zero
#print axioms LocalHilbert.null_zero
#check LocalHilbert.fixed_one
#print axioms LocalHilbert.fixed_one
#check LocalHilbert.odd_null
#print axioms LocalHilbert.odd_null
#print LocalHilbert.layer
#print axioms LocalHilbert.layer
#check LocalHilbert.finite_layer
#print axioms LocalHilbert.finite_layer
#check LocalHilbert.layer_rank
#print axioms LocalHilbert.layer_rank
#print LocalHilbert.defect
#print axioms LocalHilbert.defect
#print LocalHilbert.intrinsic
#print axioms LocalHilbert.intrinsic
#check LocalHilbert.intrinsic_eq
#print axioms LocalHilbert.intrinsic_eq
#check LocalHilbert.same
#print axioms LocalHilbert.same
#check LocalHilbert.separated
#print axioms LocalHilbert.separated
#check LocalHilbert.quadrant
#print axioms LocalHilbert.quadrant
#print LocalHilbert.dot
#print axioms LocalHilbert.dot
#check LocalHilbert.dot_eq
#print axioms LocalHilbert.dot_eq
#check LocalHilbert.fraction_bound
#print axioms LocalHilbert.fraction_bound
#print LocalHilbert.loss
#print axioms LocalHilbert.loss
#check LocalHilbert.denom_pos
#print axioms LocalHilbert.denom_pos
#check LocalHilbert.upper
#print axioms LocalHilbert.upper
#check LocalHilbert.lower
#print axioms LocalHilbert.lower
#print LocalHilbert.width
#print axioms LocalHilbert.width
#check LocalHilbert.width_pos
#print axioms LocalHilbert.width_pos
#check LocalHilbert.width_two
#print axioms LocalHilbert.width_two
#print LocalHilbert.Free
#print axioms LocalHilbert.Free
#check LocalHilbert.free_left
#print axioms LocalHilbert.free_left
#check LocalHilbert.free_right
#print axioms LocalHilbert.free_right
#check LocalHilbert.free_one
#print axioms LocalHilbert.free_one
#check LocalHilbert.free_inj
#print axioms LocalHilbert.free_inj
#check LocalHilbert.halves
#print axioms LocalHilbert.halves
#check LocalHilbert.changes_zero
#print axioms LocalHilbert.changes_zero
#check LocalHilbert.changes_pos
#print axioms LocalHilbert.changes_pos
#check LocalHilbert.changes_lower
#print axioms LocalHilbert.changes_lower
#print LocalHilbert.nz
#print axioms LocalHilbert.nz
#check LocalHilbert.nz_sum
#print axioms LocalHilbert.nz_sum
#print LocalHilbert.budget
#print axioms LocalHilbert.budget
#print LocalHilbert.factor
#print axioms LocalHilbert.factor
#check LocalHilbert.budget_pos
#print axioms LocalHilbert.budget_pos
#check LocalHilbert.factor_key
#print axioms LocalHilbert.factor_key
#check LocalHilbert.spectrum_bound
#print axioms LocalHilbert.spectrum_bound
#check LocalHilbert.scalar_free
#print axioms LocalHilbert.scalar_free
#check LocalHilbert.scalar_reciprocal
#print axioms LocalHilbert.scalar_reciprocal
#check LocalHilbert.at_divisor
#print axioms LocalHilbert.at_divisor
#print LocalHilbert.fieldFinite
#print axioms LocalHilbert.fieldFinite
#check LocalHilbert.field_width
#print axioms LocalHilbert.field_width
#check LocalHilbert.at_maximum
#print axioms LocalHilbert.at_maximum
#print LocalHilbert.Four.u
#print axioms LocalHilbert.Four.u
#print LocalHilbert.Four.row
#print axioms LocalHilbert.Four.row
#print LocalHilbert.Four.phi
#print axioms LocalHilbert.Four.phi
#print LocalHilbert.Four.mat
#print axioms LocalHilbert.Four.mat
#check LocalHilbert.Four.expand
#print axioms LocalHilbert.Four.expand
#check LocalHilbert.Four.vec_all
#print axioms LocalHilbert.Four.vec_all
#check LocalHilbert.Four.form_all
#print axioms LocalHilbert.Four.form_all
#check LocalHilbert.Four.mat_all
#print axioms LocalHilbert.Four.mat_all
#check LocalHilbert.Four.mat_id
#print axioms LocalHilbert.Four.mat_id
#check LocalHilbert.Four.u_xor
#print axioms LocalHilbert.Four.u_xor
#print LocalHilbert.Four.X
#print axioms LocalHilbert.Four.X
#print LocalHilbert.Four.Z
#print axioms LocalHilbert.Four.Z
#check LocalHilbert.Four.inverse_columns
#print axioms LocalHilbert.Four.inverse_columns
#check LocalHilbert.Four.all_full
#print axioms LocalHilbert.Four.all_full
#check LocalHilbert.Four.trace_cols
#print axioms LocalHilbert.Four.trace_cols
#print LocalHilbert.Four.direct
#print axioms LocalHilbert.Four.direct
#check LocalHilbert.Four.direct_eq
#print axioms LocalHilbert.Four.direct_eq
#check LocalHilbert.Four.columns
#print axioms LocalHilbert.Four.columns
#print LocalHilbert.Four.trial
#print axioms LocalHilbert.Four.trial
#print LocalHilbert.Four.Y
#print axioms LocalHilbert.Four.Y
#print LocalHilbert.Four.demand
#print axioms LocalHilbert.Four.demand
#check LocalHilbert.Four.demand_eq
#print axioms LocalHilbert.Four.demand_eq
#check LocalHilbert.Four.complement
#print axioms LocalHilbert.Four.complement
#check LocalHilbert.Four.field_pair
#print axioms LocalHilbert.Four.field_pair
#check LocalHilbert.Four.field_ranks
#print axioms LocalHilbert.Four.field_ranks
#check LocalHilbert.Four.weak_checks
#print axioms LocalHilbert.Four.weak_checks
#check LocalHilbert.Four.all_dyads
#print axioms LocalHilbert.Four.all_dyads
#check LocalHilbert.Four.rejects
#print axioms LocalHilbert.Four.rejects
#check LocalHilbert.Four.gap
#print axioms LocalHilbert.Four.gap
#check LocalHilbert.Four.fifteen
#print axioms LocalHilbert.Four.fifteen
#check LocalHilbert.Four.column_sum
#print axioms LocalHilbert.Four.column_sum
#check LocalHilbert.Four.packed
#print axioms LocalHilbert.Four.packed
#check LocalHilbert.Four.no_carry
#print axioms LocalHilbert.Four.no_carry
#check LocalHilbert.Four.read_diag
#print axioms LocalHilbert.Four.read_diag
#check LocalHilbert.Four.bit_sum
#print axioms LocalHilbert.Four.bit_sum
#check LocalHilbert.Four.comparison
#print axioms LocalHilbert.Four.comparison
#check LocalHilbert.Four.weighted
#print axioms LocalHilbert.Four.weighted
#check LocalHilbert.Four.two_bounds
#print axioms LocalHilbert.Four.two_bounds
#check LocalHilbert.Four.mean_bound
#print axioms LocalHilbert.Four.mean_bound
#check LocalHilbert.Four.minimum_bound
#print axioms LocalHilbert.Four.minimum_bound
#check LocalHilbert.Four.mean_sharp
#print axioms LocalHilbert.Four.mean_sharp
#check LocalHilbert.Four.minimum_sharp
#print axioms LocalHilbert.Four.minimum_sharp
#check LocalHilbert.Four.incompatible
#print axioms LocalHilbert.Four.incompatible
#check LocalHilbert.Four.separation
#print axioms LocalHilbert.Four.separation
#print LocalHilbert.Four.plane
#print axioms LocalHilbert.Four.plane
#check LocalHilbert.Four.three_values
#print axioms LocalHilbert.Four.three_values
#check LocalHilbert.Four.free_plane
#print axioms LocalHilbert.Four.free_plane
#check LocalHilbert.Four.both_planes
#print axioms LocalHilbert.Four.both_planes
#check LocalHilbert.Four.reciprocal
#print axioms LocalHilbert.Four.reciprocal
#check LocalHilbert.Four.plane_values
#print axioms LocalHilbert.Four.plane_values
#check LocalHilbert.Four.comparison_plane
#print axioms LocalHilbert.Four.comparison_plane
#check LocalHilbert.Four.attained
#print axioms LocalHilbert.Four.attained
#print LocalHilbert.Four.orbit
#print axioms LocalHilbert.Four.orbit
#check LocalHilbert.Four.orbit_table
#print axioms LocalHilbert.Four.orbit_table
#check LocalHilbert.Four.recode_table
#print axioms LocalHilbert.Four.recode_table
#print LocalHilbert.Four.meanTest
#print axioms LocalHilbert.Four.meanTest
#print LocalHilbert.Four.floorTest
#print axioms LocalHilbert.Four.floorTest
#print LocalHilbert.Four.meanMap
#print axioms LocalHilbert.Four.meanMap
#print LocalHilbert.Four.floorMap
#print axioms LocalHilbert.Four.floorMap
#check LocalHilbert.Four.counts
#print axioms LocalHilbert.Four.counts
#check LocalHilbert.Four.caps
#print axioms LocalHilbert.Four.caps
#check LocalHilbert.Four.partners
#print axioms LocalHilbert.Four.partners
#print LocalHilbert.Four.fetch
#print axioms LocalHilbert.Four.fetch
#print LocalHilbert.Four.dualTable
#print axioms LocalHilbert.Four.dualTable
#print LocalHilbert.Four.total
#print axioms LocalHilbert.Four.total
#print LocalHilbert.Four.diag
#print axioms LocalHilbert.Four.diag
#print LocalHilbert.Four.accepts
#print axioms LocalHilbert.Four.accepts
#print LocalHilbert.Four.acceptsDecidable
#print axioms LocalHilbert.Four.acceptsDecidable
#check LocalHilbert.Four.table_eq
#print axioms LocalHilbert.Four.table_eq
#check LocalHilbert.Four.small_row
#print axioms LocalHilbert.Four.small_row
#check LocalHilbert.Four.exhaust
#print axioms LocalHilbert.Four.exhaust
#print LocalHilbert.Four.Weights
#print axioms LocalHilbert.Four.Weights
#print LocalHilbert.Four.recode
#print axioms LocalHilbert.Four.recode
#print LocalHilbert.Four.mask
#print axioms LocalHilbert.Four.mask
#print LocalHilbert.Four.step
#print axioms LocalHilbert.Four.step
#check LocalHilbert.Four.available
#print axioms LocalHilbert.Four.available
#check LocalHilbert.Four.short_step
#print axioms LocalHilbert.Four.short_step
#print LocalHilbert.Four.charge
#print axioms LocalHilbert.Four.charge
#print LocalHilbert.Four.totalVotes
#print axioms LocalHilbert.Four.totalVotes
#check LocalHilbert.Four.cast_votes
#print axioms LocalHilbert.Four.cast_votes
#print LocalHilbert.Four.Slots
#print axioms LocalHilbert.Four.Slots
#print LocalHilbert.Four.Screen
#print axioms LocalHilbert.Four.Screen
#print LocalHilbert.Four.freq
#print axioms LocalHilbert.Four.freq
#print LocalHilbert.Four.coeff
#print axioms LocalHilbert.Four.coeff
#print LocalHilbert.Four.signs
#print axioms LocalHilbert.Four.signs
#check LocalHilbert.Four.length_sq
#print axioms LocalHilbert.Four.length_sq
#check LocalHilbert.Four.ceiling
#print axioms LocalHilbert.Four.ceiling
#print LocalHilbert.sample
#print axioms LocalHilbert.sample
#check LocalHilbert.scale_control
#print axioms LocalHilbert.scale_control
#check LocalHilbert.short_eventually
#print axioms LocalHilbert.short_eventually
#check LocalHilbert.collapse
#print axioms LocalHilbert.collapse
#check LocalHilbert.no_embedding
#print axioms LocalHilbert.no_embedding
#check LocalHilbert.open_obstruction
#print axioms LocalHilbert.open_obstruction
#check LocalHilbert.most
#print axioms LocalHilbert.most
#print LocalHilbert.shortEnergy
#print axioms LocalHilbert.shortEnergy
#check LocalHilbert.project_diagonal
#print axioms LocalHilbert.project_diagonal
#check LocalHilbert.projection_mean
#print axioms LocalHilbert.projection_mean
#print LocalHilbert.Short
#print axioms LocalHilbert.Short
#check LocalHilbert.short_bound
#print axioms LocalHilbert.short_bound
#check LocalHilbert.matching_mean
#print axioms LocalHilbert.matching_mean
#check LocalHilbert.matching
#print axioms LocalHilbert.matching
#print LocalHilbert.post
#print axioms LocalHilbert.post
#check LocalHilbert.post_add
#print axioms LocalHilbert.post_add
#check LocalHilbert.post_rank
#print axioms LocalHilbert.post_rank
#check LocalHilbert.post_id
#print axioms LocalHilbert.post_id
#check LocalHilbert.invertible_direction
#print axioms LocalHilbert.invertible_direction
#print LocalHilbert.Quantum.Op
#print axioms LocalHilbert.Quantum.Op
#print LocalHilbert.Quantum.rt
#print axioms LocalHilbert.Quantum.rt
#check LocalHilbert.Quantum.positive_product
#print axioms LocalHilbert.Quantum.positive_product
#print LocalHilbert.Quantum.rotate
#print axioms LocalHilbert.Quantum.rotate
#check LocalHilbert.Quantum.rotate_pos
#print axioms LocalHilbert.Quantum.rotate_pos
#check LocalHilbert.Quantum.rotate_mul
#print axioms LocalHilbert.Quantum.rotate_mul
#check LocalHilbert.Quantum.rotate_sub
#print axioms LocalHilbert.Quantum.rotate_sub
#check LocalHilbert.Quantum.rotate_add
#print axioms LocalHilbert.Quantum.rotate_add
#check LocalHilbert.Quantum.rotate_one
#print axioms LocalHilbert.Quantum.rotate_one
#check LocalHilbert.Quantum.rotate_trace
#print axioms LocalHilbert.Quantum.rotate_trace
#print LocalHilbert.Two.x
#print axioms LocalHilbert.Two.x
#print LocalHilbert.Two.y
#print axioms LocalHilbert.Two.y
#print LocalHilbert.Two.a
#print axioms LocalHilbert.Two.a
#print LocalHilbert.Two.b
#print axioms LocalHilbert.Two.b
#print LocalHilbert.Two.tests
#print axioms LocalHilbert.Two.tests
#print LocalHilbert.Two.turn
#print axioms LocalHilbert.Two.turn
#check LocalHilbert.Two.decompose
#print axioms LocalHilbert.Two.decompose
#check LocalHilbert.Two.dual
#print axioms LocalHilbert.Two.dual
#check LocalHilbert.Two.counts
#print axioms LocalHilbert.Two.counts
#check LocalHilbert.Two.full
#print axioms LocalHilbert.Two.full
#check LocalHilbert.Two.rotated
#print axioms LocalHilbert.Two.rotated
#print LocalHilbert.weight
#print axioms LocalHilbert.weight
#print LocalHilbert.threshold
#print axioms LocalHilbert.threshold
#print LocalHilbert.ratio
#print axioms LocalHilbert.ratio
#check LocalHilbert.threshold_pos
#print axioms LocalHilbert.threshold_pos
#check LocalHilbert.ratio_lt
#print axioms LocalHilbert.ratio_lt
#check LocalHilbert.ratio_mul
#print axioms LocalHilbert.ratio_mul
#check LocalHilbert.dyad_step
#print axioms LocalHilbert.dyad_step
#print LocalHilbert.changes
#print axioms LocalHilbert.changes
#check LocalHilbert.scalar_total_div
#print axioms LocalHilbert.scalar_total_div
#check LocalHilbert.sum_hits
#print axioms LocalHilbert.sum_hits
#check LocalHilbert.sum_weight
#print axioms LocalHilbert.sum_weight
#check LocalHilbert.sum_to_zero
#print axioms LocalHilbert.sum_to_zero
#check LocalHilbert.count_changes
#print axioms LocalHilbert.count_changes
#check LocalHilbert.odd_changes
#print axioms LocalHilbert.odd_changes
#check LocalHilbert.unit_changes
#print axioms LocalHilbert.unit_changes
#check LocalHilbert.changes_le
#print axioms LocalHilbert.changes_le
#check LocalHilbert.changes_id
#print axioms LocalHilbert.changes_id
#print LocalHilbert.Reciprocal
#print axioms LocalHilbert.Reciprocal
#check LocalHilbert.unit_total
#print axioms LocalHilbert.unit_total
#check LocalHilbert.null_of_full
#print axioms LocalHilbert.null_of_full
#check LocalHilbert.full_total
#print axioms LocalHilbert.full_total
#print LocalHilbert.Panel
#print axioms LocalHilbert.Panel
#print LocalHilbert.exhibit
#print axioms LocalHilbert.exhibit
#check LocalHilbert.exhibit_sq
#print axioms LocalHilbert.exhibit_sq
#check LocalHilbert.family_sharp
#print axioms LocalHilbert.family_sharp
#print LocalHilbert.balances
#print axioms LocalHilbert.balances
#print LocalHilbert.coefficients
#print axioms LocalHilbert.coefficients
#print LocalHilbert.residual
#print axioms LocalHilbert.residual
#check LocalHilbert.mixed
#print axioms LocalHilbert.mixed
#check LocalHilbert.remainder
#print axioms LocalHilbert.remainder
#check LocalHilbert.nearest
#print axioms LocalHilbert.nearest
#check LocalHilbert.criterion
#print axioms LocalHilbert.criterion
#check LocalHilbert.recognize
#print axioms LocalHilbert.recognize
#print LocalHilbert.Quantum.HS
#print axioms LocalHilbert.Quantum.HS
#print LocalHilbert.Quantum.pack
#print axioms LocalHilbert.Quantum.pack
#check LocalHilbert.Quantum.pairing
#print axioms LocalHilbert.Quantum.pairing
#check LocalHilbert.Quantum.squared
#print axioms LocalHilbert.Quantum.squared
#check LocalHilbert.Quantum.difference
#print axioms LocalHilbert.Quantum.difference
#check LocalHilbert.Quantum.telescope
#print axioms LocalHilbert.Quantum.telescope
#check LocalHilbert.Quantum.reverse
#print axioms LocalHilbert.Quantum.reverse
#check LocalHilbert.Quantum.forward
#print axioms LocalHilbert.Quantum.forward
#print LocalHilbert.raw
#print axioms LocalHilbert.raw
#check LocalHilbert.raw_on
#print axioms LocalHilbert.raw_on
#check LocalHilbert.relabel
#print axioms LocalHilbert.relabel
#check LocalHilbert.raw_measure
#print axioms LocalHilbert.raw_measure
#print LocalHilbert.Screen
#print axioms LocalHilbert.Screen
#print LocalHilbert.model
#print axioms LocalHilbert.model
#check LocalHilbert.model_difference
#print axioms LocalHilbert.model_difference
#check LocalHilbert.model_sq
#print axioms LocalHilbert.model_sq
#check LocalHilbert.model_short
#print axioms LocalHilbert.model_short
#check LocalHilbert.model_full
#print axioms LocalHilbert.model_full
#check LocalHilbert.model_step
#print axioms LocalHilbert.model_step
#check LocalHilbert.sharp
#print axioms LocalHilbert.sharp
#print LocalHilbert.Shear.site
#print axioms LocalHilbert.Shear.site
#print LocalHilbert.Shear.one
#print axioms LocalHilbert.Shear.one
#print LocalHilbert.Shear.atBit
#print axioms LocalHilbert.Shear.atBit
#print LocalHilbert.Shear.toggle
#print axioms LocalHilbert.Shear.toggle
#check LocalHilbert.Shear.here
#print axioms LocalHilbert.Shear.here
#check LocalHilbert.Shear.away
#print axioms LocalHilbert.Shear.away
#check LocalHilbert.Shear.apart
#print axioms LocalHilbert.Shear.apart
#check LocalHilbert.Shear.twice
#print axioms LocalHilbert.Shear.twice
#print LocalHilbert.Shear.shift
#print axioms LocalHilbert.Shear.shift
#print LocalHilbert.Shear.parity
#print axioms LocalHilbert.Shear.parity
#check LocalHilbert.Shear.single
#print axioms LocalHilbert.Shear.single
#check LocalHilbert.Shear.action
#print axioms LocalHilbert.Shear.action
#check LocalHilbert.Shear.other
#print axioms LocalHilbert.Shear.other
#check LocalHilbert.Shear.away_partition
#print axioms LocalHilbert.Shear.away_partition
#check LocalHilbert.Shear.fixed
#print axioms LocalHilbert.Shear.fixed
#check LocalHilbert.Shear.apply_here
#print axioms LocalHilbert.Shear.apply_here
#check LocalHilbert.Shear.apply_elsewhere
#print axioms LocalHilbert.Shear.apply_elsewhere
#print LocalHilbert.Shear.point
#print axioms LocalHilbert.Shear.point
#check LocalHilbert.Shear.genuine
#print axioms LocalHilbert.Shear.genuine
#check LocalHilbert.Shear.right_angle
#print axioms LocalHilbert.Shear.right_angle
#check LocalHilbert.Shear.norm_one
#print axioms LocalHilbert.Shear.norm_one
#check LocalHilbert.Shear.opposite_reading
#print axioms LocalHilbert.Shear.opposite_reading
#print LocalHilbert.Shear.reversed
#print axioms LocalHilbert.Shear.reversed
#check LocalHilbert.Shear.failure
#print axioms LocalHilbert.Shear.failure
#print LocalHilbert.Point
#print axioms LocalHilbert.Point
#print LocalHilbert.On
#print axioms LocalHilbert.On
#check LocalHilbert.inhabited_point
#print axioms LocalHilbert.inhabited_point
#check LocalHilbert.supported_steps
#print axioms LocalHilbert.supported_steps
#check LocalHilbert.translated
#print axioms LocalHilbert.translated
#check LocalHilbert.add_sites
#print axioms LocalHilbert.add_sites
#print LocalHilbert.inserted
#print axioms LocalHilbert.inserted
#check LocalHilbert.inserted_dist
#print axioms LocalHilbert.inserted_dist
#check LocalHilbert.inserted_radius
#print axioms LocalHilbert.inserted_radius
#print LocalHilbert.nextSite
#print axioms LocalHilbert.nextSite
#check LocalHilbert.next_out
#print axioms LocalHilbert.next_out
#print LocalHilbert.fresh
#print axioms LocalHilbert.fresh
#check LocalHilbert.flat
#print axioms LocalHilbert.flat
#print LocalHilbert.Three.rowVotes
#print axioms LocalHilbert.Three.rowVotes
#print LocalHilbert.Three.records
#print axioms LocalHilbert.Three.records
#print LocalHilbert.Three.tests
#print axioms LocalHilbert.Three.tests
#print LocalHilbert.Three.display
#print axioms LocalHilbert.Three.display
#check LocalHilbert.Three.counts
#print axioms LocalHilbert.Three.counts
#check LocalHilbert.Three.directions
#print axioms LocalHilbert.Three.directions
#check LocalHilbert.Three.inverse_test
#print axioms LocalHilbert.Three.inverse_test
#check LocalHilbert.Three.inputs
#print axioms LocalHilbert.Three.inputs
#check LocalHilbert.Three.primal
#print axioms LocalHilbert.Three.primal
#check LocalHilbert.Three.fills
#print axioms LocalHilbert.Three.fills
#check LocalHilbert.Three.dual
#print axioms LocalHilbert.Three.dual
#print LocalHilbert.Quantum.total
#print axioms LocalHilbert.Quantum.total
#print LocalHilbert.Quantum.Test
#print axioms LocalHilbert.Quantum.Test
#check LocalHilbert.Quantum.spectral
#print axioms LocalHilbert.Quantum.spectral
#check LocalHilbert.Quantum.variational
#print axioms LocalHilbert.Quantum.variational
#print LocalHilbert.Chart
#print axioms LocalHilbert.Chart
#check LocalHilbert.charts
#print axioms LocalHilbert.charts
#check LocalHilbert.Chart.injective
#print axioms LocalHilbert.Chart.injective
#check LocalHilbert.Chart.step
#print axioms LocalHilbert.Chart.step
#check LocalHilbert.Chart.matched
#print axioms LocalHilbert.Chart.matched
#check LocalHilbert.patch
#print axioms LocalHilbert.patch
#print LocalHilbert.SignedAxes.Coord
#print axioms LocalHilbert.SignedAxes.Coord
#print LocalHilbert.SignedAxes.Normal
#print axioms LocalHilbert.SignedAxes.Normal
#check LocalHilbert.SignedAxes.mates
#print axioms LocalHilbert.SignedAxes.mates
#check LocalHilbert.SignedAxes.stable
#print axioms LocalHilbert.SignedAxes.stable
#check LocalHilbert.SignedAxes.along
#print axioms LocalHilbert.SignedAxes.along
#check LocalHilbert.SignedAxes.add_compatible
#print axioms LocalHilbert.SignedAxes.add_compatible
#check LocalHilbert.SignedAxes.read_shift
#print axioms LocalHilbert.SignedAxes.read_shift
#check LocalHilbert.SignedAxes.decompose
#print axioms LocalHilbert.SignedAxes.decompose
#check LocalHilbert.SignedAxes.null
#print axioms LocalHilbert.SignedAxes.null
#check LocalHilbert.SignedAxes.product
#print axioms LocalHilbert.SignedAxes.product
#check LocalHilbert.SignedAxes.unique
#print axioms LocalHilbert.SignedAxes.unique
#print LocalHilbert.Quantum.State
#print axioms LocalHilbert.Quantum.State
#print LocalHilbert.Quantum.root
#print axioms LocalHilbert.Quantum.root
#check LocalHilbert.Quantum.root_positive
#print axioms LocalHilbert.Quantum.root_positive
#check LocalHilbert.Quantum.root_sq
#print axioms LocalHilbert.Quantum.root_sq
#check LocalHilbert.Quantum.normalized
#print axioms LocalHilbert.Quantum.normalized
#print LocalHilbert.Quantum.lift
#print axioms LocalHilbert.Quantum.lift
#print LocalHilbert.Quantum.td
#print axioms LocalHilbert.Quantum.td
#check LocalHilbert.Quantum.nonneg
#print axioms LocalHilbert.Quantum.nonneg
#check LocalHilbert.Quantum.estimates
#print axioms LocalHilbert.Quantum.estimates
#check LocalHilbert.Quantum.finite_collapse
#print axioms LocalHilbert.Quantum.finite_collapse
#check LocalHilbert.Quantum.any_dimension
#print axioms LocalHilbert.Quantum.any_dimension
#check LocalHilbert.Quantum.no_decoder
#print axioms LocalHilbert.Quantum.no_decoder
#check LocalHilbert.Three.full
#print axioms LocalHilbert.Three.full
#check LocalHilbert.Three.all_full
#print axioms LocalHilbert.Three.all_full
#check LocalHilbert.Three.not_closed
#print axioms LocalHilbert.Three.not_closed
#check LocalHilbert.Three.short_tests
#print axioms LocalHilbert.Three.short_tests
#check LocalHilbert.Three.comparison
#print axioms LocalHilbert.Three.comparison
#check LocalHilbert.Three.strict_mean
#print axioms LocalHilbert.Three.strict_mean
#check LocalHilbert.Three.strict_sharp
#print axioms LocalHilbert.Three.strict_sharp
#check LocalHilbert.Three.smaller
#print axioms LocalHilbert.Three.smaller
#check LocalHilbert.max_width
#print axioms LocalHilbert.max_width
#print LocalHilbert.directions
#print axioms LocalHilbert.directions
#check LocalHilbert.invertible_of_full
#print axioms LocalHilbert.invertible_of_full
#check LocalHilbert.inverse_set
#print axioms LocalHilbert.inverse_set
#check LocalHilbert.family_min
#print axioms LocalHilbert.family_min
#check LocalHilbert.subset_sharp
#print axioms LocalHilbert.subset_sharp
#print LocalHilbert.perm
#print axioms LocalHilbert.perm
#check LocalHilbert.transported
#print axioms LocalHilbert.transported
#check LocalHilbert.prescribed_mean
#print axioms LocalHilbert.prescribed_mean
#print LocalHilbert.exceptional
#print axioms LocalHilbert.exceptional
#check LocalHilbert.tail
#print axioms LocalHilbert.tail
#print LocalHilbert.Three.u
#print axioms LocalHilbert.Three.u
#print LocalHilbert.Three.row
#print axioms LocalHilbert.Three.row
#print LocalHilbert.Three.phi
#print axioms LocalHilbert.Three.phi
#print LocalHilbert.Three.cols
#print axioms LocalHilbert.Three.cols
#print LocalHilbert.Three.mat
#print axioms LocalHilbert.Three.mat
#check LocalHilbert.Three.expand
#print axioms LocalHilbert.Three.expand
#check LocalHilbert.Three.vec_all
#print axioms LocalHilbert.Three.vec_all
#check LocalHilbert.Three.form_all
#print axioms LocalHilbert.Three.form_all
#check LocalHilbert.Three.mat_all
#print axioms LocalHilbert.Three.mat_all
#print LocalHilbert.Three.X
#print axioms LocalHilbert.Three.X
#print LocalHilbert.Three.Y
#print axioms LocalHilbert.Three.Y
#check LocalHilbert.Three.trace_cols
#print axioms LocalHilbert.Three.trace_cols
#print LocalHilbert.Three.crossings
#print axioms LocalHilbert.Three.crossings
#check LocalHilbert.Three.crossings_real
#print axioms LocalHilbert.Three.crossings_real
#check LocalHilbert.flip
#print axioms LocalHilbert.flip
#print LocalHilbert.chi
#print axioms LocalHilbert.chi
#check LocalHilbert.chi_right
#print axioms LocalHilbert.chi_right
#check LocalHilbert.chi_left
#print axioms LocalHilbert.chi_left
#check LocalHilbert.chi_total
#print axioms LocalHilbert.chi_total
#check LocalHilbert.orthogonal
#print axioms LocalHilbert.orthogonal
#print LocalHilbert.transform
#print axioms LocalHilbert.transform
#check LocalHilbert.parseval
#print axioms LocalHilbert.parseval
#check LocalHilbert.shifted
#print axioms LocalHilbert.shifted
#print LocalHilbert.energy
#print axioms LocalHilbert.energy
#check LocalHilbert.diagonal
#print axioms LocalHilbert.diagonal
#print LocalHilbert.M
#print axioms LocalHilbert.M
#check LocalHilbert.same_ball
#print axioms LocalHilbert.same_ball
#check LocalHilbert.shtuka
#print axioms LocalHilbert.shtuka
#check LocalHilbert.dense_extension
#print axioms LocalHilbert.dense_extension
