module
import PathFactorization

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print PathFactorization.Accept
#print axioms PathFactorization.Accept
#print PathFactorization.Alphabet
#print axioms PathFactorization.Alphabet
#print PathFactorization.Alphabet.carries
#print axioms PathFactorization.Alphabet.carries
#check PathFactorization.Alphabet.carries_extend
#print axioms PathFactorization.Alphabet.carries_extend
#check PathFactorization.Alphabet.carries_lifted
#print axioms PathFactorization.Alphabet.carries_lifted
#print PathFactorization.Alphabet.combine
#print axioms PathFactorization.Alphabet.combine
#check PathFactorization.Alphabet.combine_onto
#print axioms PathFactorization.Alphabet.combine_onto
#check PathFactorization.Alphabet.outside
#print axioms PathFactorization.Alphabet.outside
#check PathFactorization.Alphabet.produces
#print axioms PathFactorization.Alphabet.produces
#print PathFactorization.Alphabet.usual
#print axioms PathFactorization.Alphabet.usual
#print PathFactorization.Block
#print axioms PathFactorization.Block
#print PathFactorization.Calibration
#print axioms PathFactorization.Calibration
#print PathFactorization.Captures
#print axioms PathFactorization.Captures
#print PathFactorization.Carrier
#print axioms PathFactorization.Carrier
#print PathFactorization.Chain
#print axioms PathFactorization.Chain
#print PathFactorization.Charts
#print axioms PathFactorization.Charts
#print PathFactorization.Codes
#print axioms PathFactorization.Codes
#print PathFactorization.Compatible
#print axioms PathFactorization.Compatible
#print PathFactorization.Conic
#print axioms PathFactorization.Conic
#print PathFactorization.CopyData
#print axioms PathFactorization.CopyData
#print PathFactorization.Fixes
#print axioms PathFactorization.Fixes
#print PathFactorization.FreshAt
#print axioms PathFactorization.FreshAt
#print PathFactorization.GaussianPair
#print axioms PathFactorization.GaussianPair
#print PathFactorization.Grid
#print axioms PathFactorization.Grid
#print PathFactorization.Grid.area
#print axioms PathFactorization.Grid.area
#check PathFactorization.Grid.area_add
#print axioms PathFactorization.Grid.area_add
#check PathFactorization.Grid.area_mono
#print axioms PathFactorization.Grid.area_mono
#check PathFactorization.Grid.area_sum
#print axioms PathFactorization.Grid.area_sum
#check PathFactorization.Grid.cell_area
#print axioms PathFactorization.Grid.cell_area
#print PathFactorization.Grid.cross
#print axioms PathFactorization.Grid.cross
#check PathFactorization.Grid.crossed
#print axioms PathFactorization.Grid.crossed
#print PathFactorization.Grid.decCross
#print axioms PathFactorization.Grid.decCross
#check PathFactorization.Grid.exists_grid
#print axioms PathFactorization.Grid.exists_grid
#print PathFactorization.Grid.increment
#print axioms PathFactorization.Grid.increment
#check PathFactorization.Grid.interval
#print axioms PathFactorization.Grid.interval
#check PathFactorization.Grid.positive_part
#print axioms PathFactorization.Grid.positive_part
#print PathFactorization.IndependentPair
#print axioms PathFactorization.IndependentPair
#check PathFactorization.Information.class_sum
#print axioms PathFactorization.Information.class_sum
#check PathFactorization.Information.condition_sum
#print axioms PathFactorization.Information.condition_sum
#print PathFactorization.Information.cost
#print axioms PathFactorization.Information.cost
#check PathFactorization.Information.cost_nonneg
#print axioms PathFactorization.Information.cost_nonneg
#print PathFactorization.Information.count
#print axioms PathFactorization.Information.count
#check PathFactorization.Information.count_slice
#print axioms PathFactorization.Information.count_slice
#print PathFactorization.Information.fibre
#print axioms PathFactorization.Information.fibre
#check PathFactorization.Information.full_entropy
#print axioms PathFactorization.Information.full_entropy
#check PathFactorization.Information.gap_block
#print axioms PathFactorization.Information.gap_block
#print PathFactorization.Information.given
#print axioms PathFactorization.Information.given
#check PathFactorization.Information.given_nonneg
#print axioms PathFactorization.Information.given_nonneg
#check PathFactorization.Information.given_zero
#print axioms PathFactorization.Information.given_zero
#check PathFactorization.Information.in_fibre
#print axioms PathFactorization.Information.in_fibre
#check PathFactorization.Information.mean_slice
#print axioms PathFactorization.Information.mean_slice
#print PathFactorization.Information.minimum
#print axioms PathFactorization.Information.minimum
#check PathFactorization.Information.minimum_pos
#print axioms PathFactorization.Information.minimum_pos
#check PathFactorization.Information.overlap_bound
#print axioms PathFactorization.Information.overlap_bound
#check PathFactorization.Information.positive
#print axioms PathFactorization.Information.positive
#check PathFactorization.Information.ratio_bound
#print axioms PathFactorization.Information.ratio_bound
#check PathFactorization.Information.same_count
#print axioms PathFactorization.Information.same_count
#check PathFactorization.Information.same_fibre
#print axioms PathFactorization.Information.same_fibre
#print PathFactorization.Information.slice
#print axioms PathFactorization.Information.slice
#check PathFactorization.Information.split_cost
#print axioms PathFactorization.Information.split_cost
#print PathFactorization.Inside
#print axioms PathFactorization.Inside
#print PathFactorization.Invariant
#print axioms PathFactorization.Invariant
#print PathFactorization.Label
#print axioms PathFactorization.Label
#print PathFactorization.LocalTables
#print axioms PathFactorization.LocalTables
#print PathFactorization.Mark
#print axioms PathFactorization.Mark
#print PathFactorization.Mask.Demand
#print axioms PathFactorization.Mask.Demand
#print PathFactorization.Mask.Erase
#print axioms PathFactorization.Mask.Erase
#print PathFactorization.Mask.Experiment
#print axioms PathFactorization.Mask.Experiment
#print PathFactorization.Mask.Fixed
#print axioms PathFactorization.Mask.Fixed
#print PathFactorization.Mask.Gain
#print axioms PathFactorization.Mask.Gain
#print PathFactorization.Mask.Layers
#print axioms PathFactorization.Mask.Layers
#print PathFactorization.Mask.Moves
#print axioms PathFactorization.Mask.Moves
#print PathFactorization.Mask.Plane
#print axioms PathFactorization.Mask.Plane
#print PathFactorization.Mask.Probe
#print axioms PathFactorization.Mask.Probe
#print PathFactorization.Mask.Reveal
#print axioms PathFactorization.Mask.Reveal
#print PathFactorization.Mask.Symmetry
#print axioms PathFactorization.Mask.Symmetry
#print PathFactorization.Mask.Three
#print axioms PathFactorization.Mask.Three
#print PathFactorization.Mask.base
#print axioms PathFactorization.Mask.base
#check PathFactorization.Mask.base_bound
#print axioms PathFactorization.Mask.base_bound
#check PathFactorization.Mask.constants_eight
#print axioms PathFactorization.Mask.constants_eight
#check PathFactorization.Mask.delayed_face
#print axioms PathFactorization.Mask.delayed_face
#check PathFactorization.Mask.demand_iff
#print axioms PathFactorization.Mask.demand_iff
#check PathFactorization.Mask.denominator
#print axioms PathFactorization.Mask.denominator
#print PathFactorization.Mask.discount
#print axioms PathFactorization.Mask.discount
#check PathFactorization.Mask.dominates
#print axioms PathFactorization.Mask.dominates
#print PathFactorization.Mask.envelope
#print axioms PathFactorization.Mask.envelope
#check PathFactorization.Mask.envelope_dist
#print axioms PathFactorization.Mask.envelope_dist
#check PathFactorization.Mask.erase_probe
#print axioms PathFactorization.Mask.erase_probe
#print PathFactorization.Mask.eta
#print axioms PathFactorization.Mask.eta
#print PathFactorization.Mask.extra
#print axioms PathFactorization.Mask.extra
#check PathFactorization.Mask.finite_improvement
#print axioms PathFactorization.Mask.finite_improvement
#check PathFactorization.Mask.fixed_optimizer
#print axioms PathFactorization.Mask.fixed_optimizer
#check PathFactorization.Mask.gap_numeric
#print axioms PathFactorization.Mask.gap_numeric
#print PathFactorization.Mask.h
#print axioms PathFactorization.Mask.h
#check PathFactorization.Mask.improves
#print axioms PathFactorization.Mask.improves
#check PathFactorization.Mask.invariant_floor
#print axioms PathFactorization.Mask.invariant_floor
#check PathFactorization.Mask.invariant_minimum
#print axioms PathFactorization.Mask.invariant_minimum
#check PathFactorization.Mask.large_gain
#print axioms PathFactorization.Mask.large_gain
#check PathFactorization.Mask.layer_ceiling
#print axioms PathFactorization.Mask.layer_ceiling
#check PathFactorization.Mask.layer_floor
#print axioms PathFactorization.Mask.layer_floor
#print PathFactorization.Mask.list
#print axioms PathFactorization.Mask.list
#check PathFactorization.Mask.max_fixed
#print axioms PathFactorization.Mask.max_fixed
#check PathFactorization.Mask.max_valid
#print axioms PathFactorization.Mask.max_valid
#print PathFactorization.Mask.maximum
#print axioms PathFactorization.Mask.maximum
#check PathFactorization.Mask.near_symmetric
#print axioms PathFactorization.Mask.near_symmetric
#check PathFactorization.Mask.normalize_score
#print axioms PathFactorization.Mask.normalize_score
#print PathFactorization.Mask.point
#print axioms PathFactorization.Mask.point
#check PathFactorization.Mask.point_bounds
#print axioms PathFactorization.Mask.point_bounds
#check PathFactorization.Mask.point_identity
#print axioms PathFactorization.Mask.point_identity
#check PathFactorization.Mask.price_lower
#print axioms PathFactorization.Mask.price_lower
#check PathFactorization.Mask.price_upper
#print axioms PathFactorization.Mask.price_upper
#check PathFactorization.Mask.price_witness
#print axioms PathFactorization.Mask.price_witness
#check PathFactorization.Mask.reciprocal_gap
#print axioms PathFactorization.Mask.reciprocal_gap
#check PathFactorization.Mask.reveal_probe
#print axioms PathFactorization.Mask.reveal_probe
#check PathFactorization.Mask.root_bounds
#print axioms PathFactorization.Mask.root_bounds
#print PathFactorization.Mask.saving
#print axioms PathFactorization.Mask.saving
#check PathFactorization.Mask.scale_layers
#print axioms PathFactorization.Mask.scale_layers
#check PathFactorization.Mask.separation
#print axioms PathFactorization.Mask.separation
#print PathFactorization.Mask.shuffled
#print axioms PathFactorization.Mask.shuffled
#check PathFactorization.Mask.small_gain
#print axioms PathFactorization.Mask.small_gain
#print PathFactorization.Mask.step
#print axioms PathFactorization.Mask.step
#check PathFactorization.Mask.viable_bound
#print axioms PathFactorization.Mask.viable_bound
#print PathFactorization.Measurements
#print axioms PathFactorization.Measurements
#print PathFactorization.Nearest
#print axioms PathFactorization.Nearest
#check PathFactorization.Nearest.cost
#print axioms PathFactorization.Nearest.cost
#check PathFactorization.Nearest.exists_nearest
#print axioms PathFactorization.Nearest.exists_nearest
#check PathFactorization.Nearest.monotone
#print axioms PathFactorization.Nearest.monotone
#print PathFactorization.Net
#print axioms PathFactorization.Net
#print PathFactorization.Q
#print axioms PathFactorization.Q
#print PathFactorization.Reference
#print axioms PathFactorization.Reference
#print PathFactorization.SameTests
#print axioms PathFactorization.SameTests
#print PathFactorization.Sample
#print axioms PathFactorization.Sample
#print PathFactorization.Slot
#print axioms PathFactorization.Slot
#print PathFactorization.Stable
#print axioms PathFactorization.Stable
#print PathFactorization.Stair
#print axioms PathFactorization.Stair
#print PathFactorization.Support
#print axioms PathFactorization.Support
#print PathFactorization.System
#print axioms PathFactorization.System
#print PathFactorization.Table
#print axioms PathFactorization.Table
#print PathFactorization.Table.Represents
#print axioms PathFactorization.Table.Represents
#check PathFactorization.Table.area_energy
#print axioms PathFactorization.Table.area_energy
#check PathFactorization.Table.crossing_cost
#print axioms PathFactorization.Table.crossing_cost
#print PathFactorization.Table.energy
#print axioms PathFactorization.Table.energy
#check PathFactorization.Table.energy_nonneg
#print axioms PathFactorization.Table.energy_nonneg
#print PathFactorization.Table.levels
#print axioms PathFactorization.Table.levels
#print PathFactorization.Table.lifted
#print axioms PathFactorization.Table.lifted
#print PathFactorization.Table.loss
#print axioms PathFactorization.Table.loss
#check PathFactorization.Table.loss_control
#print axioms PathFactorization.Table.loss_control
#check PathFactorization.Table.loss_realized
#print axioms PathFactorization.Table.loss_realized
#check PathFactorization.Table.lower
#print axioms PathFactorization.Table.lower
#check PathFactorization.Table.lower_side
#print axioms PathFactorization.Table.lower_side
#check PathFactorization.Table.mass_total
#print axioms PathFactorization.Table.mass_total
#check PathFactorization.Table.merge_gap
#print axioms PathFactorization.Table.merge_gap
#check PathFactorization.Table.one_section
#print axioms PathFactorization.Table.one_section
#check PathFactorization.Table.original_slice
#print axioms PathFactorization.Table.original_slice
#check PathFactorization.Table.rounding_cost
#print axioms PathFactorization.Table.rounding_cost
#print PathFactorization.Table.sectionChain
#print axioms PathFactorization.Table.sectionChain
#check PathFactorization.Table.section_energy
#print axioms PathFactorization.Table.section_energy
#print PathFactorization.Table.swapped
#print axioms PathFactorization.Table.swapped
#check PathFactorization.Table.swapped_slice
#print axioms PathFactorization.Table.swapped_slice
#check PathFactorization.Table.switched
#print axioms PathFactorization.Table.switched
#check PathFactorization.Table.upper
#print axioms PathFactorization.Table.upper
#check PathFactorization.Table.vanish_outside
#print axioms PathFactorization.Table.vanish_outside
#print PathFactorization.Table.variation
#print axioms PathFactorization.Table.variation
#print PathFactorization.TransportLaw
#print axioms PathFactorization.TransportLaw
#print PathFactorization.Trial
#print axioms PathFactorization.Trial
#print PathFactorization.Twin
#print axioms PathFactorization.Twin
#print PathFactorization.Twin.twice
#print axioms PathFactorization.Twin.twice
#print PathFactorization.Valid
#print axioms PathFactorization.Valid
#print PathFactorization.Viable
#print axioms PathFactorization.Viable
#print PathFactorization.Word
#print axioms PathFactorization.Word
#check PathFactorization.absolute_rate
#print axioms PathFactorization.absolute_rate
#check PathFactorization.accepted
#print axioms PathFactorization.accepted
#check PathFactorization.accepted_score
#print axioms PathFactorization.accepted_score
#check PathFactorization.actual_block
#print axioms PathFactorization.actual_block
#print PathFactorization.agreement
#print axioms PathFactorization.agreement
#check PathFactorization.agreement_pair
#print axioms PathFactorization.agreement_pair
#print PathFactorization.allMarks
#print axioms PathFactorization.allMarks
#check PathFactorization.alone
#print axioms PathFactorization.alone
#check PathFactorization.ambient_bound
#print axioms PathFactorization.ambient_bound
#check PathFactorization.append_empty
#print axioms PathFactorization.append_empty
#check PathFactorization.attenuation
#print axioms PathFactorization.attenuation
#print PathFactorization.birth
#print axioms PathFactorization.birth
#check PathFactorization.bounds
#print axioms PathFactorization.bounds
#print PathFactorization.budget
#print axioms PathFactorization.budget
#check PathFactorization.budget_count
#print axioms PathFactorization.budget_count
#check PathFactorization.calibrate
#print axioms PathFactorization.calibrate
#check PathFactorization.captures
#print axioms PathFactorization.captures
#check PathFactorization.carries_on
#print axioms PathFactorization.carries_on
#print PathFactorization.classes
#print axioms PathFactorization.classes
#print PathFactorization.clears
#print axioms PathFactorization.clears
#check PathFactorization.clears_foot
#print axioms PathFactorization.clears_foot
#print PathFactorization.closedCuts
#print axioms PathFactorization.closedCuts
#check PathFactorization.closed_agreement
#print axioms PathFactorization.closed_agreement
#check PathFactorization.closed_original
#print axioms PathFactorization.closed_original
#check PathFactorization.closed_top
#print axioms PathFactorization.closed_top
#print PathFactorization.common
#print axioms PathFactorization.common
#check PathFactorization.compact_units
#print axioms PathFactorization.compact_units
#check PathFactorization.containment
#print axioms PathFactorization.containment
#check PathFactorization.convex_agreement
#print axioms PathFactorization.convex_agreement
#check PathFactorization.convolution
#print axioms PathFactorization.convolution
#print PathFactorization.copied
#print axioms PathFactorization.copied
#check PathFactorization.copied_top
#print axioms PathFactorization.copied_top
#check PathFactorization.copy_descent
#print axioms PathFactorization.copy_descent
#check PathFactorization.copy_for_mark
#print axioms PathFactorization.copy_for_mark
#print PathFactorization.cost
#print axioms PathFactorization.cost
#check PathFactorization.cost_order
#print axioms PathFactorization.cost_order
#check PathFactorization.cut_calibration
#print axioms PathFactorization.cut_calibration
#check PathFactorization.cut_closed
#print axioms PathFactorization.cut_closed
#check PathFactorization.cut_interpolates
#print axioms PathFactorization.cut_interpolates
#print PathFactorization.decPast
#print axioms PathFactorization.decPast
#print PathFactorization.decode
#print axioms PathFactorization.decode
#check PathFactorization.decode_stair
#print axioms PathFactorization.decode_stair
#check PathFactorization.decode_times
#print axioms PathFactorization.decode_times
#print PathFactorization.depth
#print axioms PathFactorization.depth
#check PathFactorization.depth_le_one
#print axioms PathFactorization.depth_le_one
#check PathFactorization.descend
#print axioms PathFactorization.descend
#check PathFactorization.descend_of_copies
#print axioms PathFactorization.descend_of_copies
#print PathFactorization.detected
#print axioms PathFactorization.detected
#print PathFactorization.direction
#print axioms PathFactorization.direction
#check PathFactorization.direction_clears
#print axioms PathFactorization.direction_clears
#check PathFactorization.direction_fixed
#print axioms PathFactorization.direction_fixed
#print PathFactorization.double
#print axioms PathFactorization.double
#check PathFactorization.double_continuous
#print axioms PathFactorization.double_continuous
#check PathFactorization.double_distance
#print axioms PathFactorization.double_distance
#check PathFactorization.double_isometric
#print axioms PathFactorization.double_isometric
#check PathFactorization.double_scale
#print axioms PathFactorization.double_scale
#print PathFactorization.draw
#print axioms PathFactorization.draw
#check PathFactorization.dyadic_char
#print axioms PathFactorization.dyadic_char
#check PathFactorization.dyadic_limit
#print axioms PathFactorization.dyadic_limit
#check PathFactorization.edge_lower
#print axioms PathFactorization.edge_lower
#print PathFactorization.entry
#print axioms PathFactorization.entry
#check PathFactorization.event_cost
#print axioms PathFactorization.event_cost
#check PathFactorization.exact_edge
#print axioms PathFactorization.exact_edge
#check PathFactorization.exact_factorization
#print axioms PathFactorization.exact_factorization
#check PathFactorization.exact_rate
#print axioms PathFactorization.exact_rate
#print PathFactorization.expand
#print axioms PathFactorization.expand
#check PathFactorization.expand_dist
#print axioms PathFactorization.expand_dist
#print PathFactorization.extend
#print axioms PathFactorization.extend
#check PathFactorization.extend_mul
#print axioms PathFactorization.extend_mul
#check PathFactorization.extend_on
#print axioms PathFactorization.extend_on
#check PathFactorization.extend_project
#print axioms PathFactorization.extend_project
#check PathFactorization.far_probe
#print axioms PathFactorization.far_probe
#check PathFactorization.fewer
#print axioms PathFactorization.fewer
#check PathFactorization.finite_probes
#print axioms PathFactorization.finite_probes
#check PathFactorization.fixed_closure
#print axioms PathFactorization.fixed_closure
#check PathFactorization.fixed_pair
#print axioms PathFactorization.fixed_pair
#print PathFactorization.foot
#print axioms PathFactorization.foot
#check PathFactorization.fresh_copy
#print axioms PathFactorization.fresh_copy
#check PathFactorization.from_original
#print axioms PathFactorization.from_original
#check PathFactorization.gaussian_of_stable
#print axioms PathFactorization.gaussian_of_stable
#print PathFactorization.halfRoot
#print axioms PathFactorization.halfRoot
#check PathFactorization.half_root_pos
#print axioms PathFactorization.half_root_pos
#check PathFactorization.half_root_sq
#print axioms PathFactorization.half_root_sq
#print PathFactorization.height
#print axioms PathFactorization.height
#print PathFactorization.heightOf
#print axioms PathFactorization.heightOf
#print PathFactorization.hull
#print axioms PathFactorization.hull
#check PathFactorization.hull_properties
#print axioms PathFactorization.hull_properties
#check PathFactorization.hull_subset
#print axioms PathFactorization.hull_subset
#check PathFactorization.image_draw
#print axioms PathFactorization.image_draw
#check PathFactorization.in_hull
#print axioms PathFactorization.in_hull
#print PathFactorization.inc
#print axioms PathFactorization.inc
#check PathFactorization.inc_inside
#print axioms PathFactorization.inc_inside
#check PathFactorization.inc_isometry
#print axioms PathFactorization.inc_isometry
#check PathFactorization.inc_on
#print axioms PathFactorization.inc_on
#print PathFactorization.inclusion
#print axioms PathFactorization.inclusion
#check PathFactorization.independent
#print axioms PathFactorization.independent
#check PathFactorization.independent_closure
#print axioms PathFactorization.independent_closure
#print PathFactorization.into
#print axioms PathFactorization.into
#print PathFactorization.inverseConstant
#print axioms PathFactorization.inverseConstant
#print PathFactorization.joint
#print axioms PathFactorization.joint
#print PathFactorization.larger_budget
#print axioms PathFactorization.larger_budget
#print PathFactorization.letters
#print axioms PathFactorization.letters
#check PathFactorization.letters_pos
#print axioms PathFactorization.letters_pos
#print PathFactorization.level
#print axioms PathFactorization.level
#check PathFactorization.lifted_budget
#print axioms PathFactorization.lifted_budget
#check PathFactorization.local_tables
#print axioms PathFactorization.local_tables
#check PathFactorization.log_precision
#print axioms PathFactorization.log_precision
#print PathFactorization.lossFactor
#print axioms PathFactorization.lossFactor
#check PathFactorization.loss_at_margin
#print axioms PathFactorization.loss_at_margin
#check PathFactorization.loss_factor_pos
#print axioms PathFactorization.loss_factor_pos
#print PathFactorization.margin
#print axioms PathFactorization.margin
#check PathFactorization.margin_valid
#print axioms PathFactorization.margin_valid
#check PathFactorization.marginal
#print axioms PathFactorization.marginal
#check PathFactorization.marked_pairs
#print axioms PathFactorization.marked_pairs
#print PathFactorization.marksOn
#print axioms PathFactorization.marksOn
#print PathFactorization.mass
#print axioms PathFactorization.mass
#check PathFactorization.mass_lower
#print axioms PathFactorization.mass_lower
#check PathFactorization.mass_upper
#print axioms PathFactorization.mass_upper
#check PathFactorization.measured_reference
#print axioms PathFactorization.measured_reference
#check PathFactorization.measurements_trial
#print axioms PathFactorization.measurements_trial
#print PathFactorization.meet
#print axioms PathFactorization.meet
#check PathFactorization.meet_loss
#print axioms PathFactorization.meet_loss
#check PathFactorization.merger_count
#print axioms PathFactorization.merger_count
#print PathFactorization.mergers
#print axioms PathFactorization.mergers
#check PathFactorization.near_probe
#print axioms PathFactorization.near_probe
#print PathFactorization.normal
#print axioms PathFactorization.normal
#check PathFactorization.normal_lower
#print axioms PathFactorization.normal_lower
#check PathFactorization.normal_upper
#print axioms PathFactorization.normal_upper
#check PathFactorization.normalize_near
#print axioms PathFactorization.normalize_near
#check PathFactorization.observed
#print axioms PathFactorization.observed
#print PathFactorization.offset
#print axioms PathFactorization.offset
#print PathFactorization.omegaPrime
#print axioms PathFactorization.omegaPrime
#check PathFactorization.on_label
#print axioms PathFactorization.on_label
#check PathFactorization.on_word
#print axioms PathFactorization.on_word
#check PathFactorization.one_height
#print axioms PathFactorization.one_height
#check PathFactorization.opposite_tail
#print axioms PathFactorization.opposite_tail
#print PathFactorization.original
#print axioms PathFactorization.original
#check PathFactorization.original_budget
#print axioms PathFactorization.original_budget
#check PathFactorization.original_cone
#print axioms PathFactorization.original_cone
#check PathFactorization.original_conic
#print axioms PathFactorization.original_conic
#check PathFactorization.original_included
#print axioms PathFactorization.original_included
#check PathFactorization.original_top
#print axioms PathFactorization.original_top
#check PathFactorization.original_zero
#print axioms PathFactorization.original_zero
#print PathFactorization.overlap
#print axioms PathFactorization.overlap
#print PathFactorization.pairAt
#print axioms PathFactorization.pairAt
#check PathFactorization.pair_foot
#print axioms PathFactorization.pair_foot
#print PathFactorization.past
#print axioms PathFactorization.past
#check PathFactorization.path_factorization
#print axioms PathFactorization.path_factorization
#print PathFactorization.penalty
#print axioms PathFactorization.penalty
#check PathFactorization.penalty_ge
#print axioms PathFactorization.penalty_ge
#check PathFactorization.positive_supremum
#print axioms PathFactorization.positive_supremum
#check PathFactorization.probe_bounds
#print axioms PathFactorization.probe_bounds
#check PathFactorization.probe_noise
#print axioms PathFactorization.probe_noise
#print PathFactorization.project
#print axioms PathFactorization.project
#check PathFactorization.project_extend
#print axioms PathFactorization.project_extend
#check PathFactorization.project_stair
#print axioms PathFactorization.project_stair
#check PathFactorization.projection_bound
#print axioms PathFactorization.projection_bound
#check PathFactorization.promised
#print axioms PathFactorization.promised
#check PathFactorization.quadratic_bound
#print axioms PathFactorization.quadratic_bound
#check PathFactorization.quadratic_cost
#print axioms PathFactorization.quadratic_cost
#check PathFactorization.rank_map
#print axioms PathFactorization.rank_map
#print PathFactorization.rate
#print axioms PathFactorization.rate
#check PathFactorization.rate_envelope
#print axioms PathFactorization.rate_envelope
#print PathFactorization.rational
#print axioms PathFactorization.rational
#print PathFactorization.reading
#print axioms PathFactorization.reading
#check PathFactorization.refinement_bound
#print axioms PathFactorization.refinement_bound
#check PathFactorization.regression
#print axioms PathFactorization.regression
#check PathFactorization.regression_loss
#print axioms PathFactorization.regression_loss
#check PathFactorization.regression_upper
#print axioms PathFactorization.regression_upper
#check PathFactorization.rejected
#print axioms PathFactorization.rejected
#check PathFactorization.rejected_gap
#print axioms PathFactorization.rejected_gap
#check PathFactorization.renaming_fixes
#print axioms PathFactorization.renaming_fixes
#check PathFactorization.reverse_transport
#print axioms PathFactorization.reverse_transport
#check PathFactorization.robust_test
#print axioms PathFactorization.robust_test
#check PathFactorization.root_precision
#print axioms PathFactorization.root_precision
#check PathFactorization.scaled_agreement
#print axioms PathFactorization.scaled_agreement
#check PathFactorization.score_ceiling
#print axioms PathFactorization.score_ceiling
#print PathFactorization.scores
#print axioms PathFactorization.scores
#check PathFactorization.section_stair
#print axioms PathFactorization.section_stair
#check PathFactorization.sixfold
#print axioms PathFactorization.sixfold
#print PathFactorization.source
#print axioms PathFactorization.source
#check PathFactorization.source_range
#print axioms PathFactorization.source_range
#check PathFactorization.sq_sum_limit
#print axioms PathFactorization.sq_sum_limit
#check PathFactorization.stable_step
#print axioms PathFactorization.stable_step
#check PathFactorization.step_slack
#print axioms PathFactorization.step_slack
#check PathFactorization.synchronized
#print axioms PathFactorization.synchronized
#check PathFactorization.synchronous
#print axioms PathFactorization.synchronous
#check PathFactorization.tail_ratio
#print axioms PathFactorization.tail_ratio
#check PathFactorization.three_edges
#print axioms PathFactorization.three_edges
#print PathFactorization.threshold
#print axioms PathFactorization.threshold
#check PathFactorization.threshold_precision
#print axioms PathFactorization.threshold_precision
#check PathFactorization.timed
#print axioms PathFactorization.timed
#print PathFactorization.times
#print axioms PathFactorization.times
#check PathFactorization.transfer
#print axioms PathFactorization.transfer
#check PathFactorization.transfer_flags
#print axioms PathFactorization.transfer_flags
#check PathFactorization.twin_exists
#print axioms PathFactorization.twin_exists
#check PathFactorization.twin_inside
#print axioms PathFactorization.twin_inside
#check PathFactorization.twin_joint
#print axioms PathFactorization.twin_joint
#check PathFactorization.two_clocks
#print axioms PathFactorization.two_clocks
#check PathFactorization.unit_direction
#print axioms PathFactorization.unit_direction
#print PathFactorization.units
#print axioms PathFactorization.units
#print PathFactorization.upperConstant
#print axioms PathFactorization.upperConstant
#check PathFactorization.valid_closed
#print axioms PathFactorization.valid_closed
#check PathFactorization.valid_times
#print axioms PathFactorization.valid_times
