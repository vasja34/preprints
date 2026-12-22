import Borrowing

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print Borrowing.regularPoint
#print axioms Borrowing.regularPoint
#print Borrowing.Adjustment
#print axioms Borrowing.Adjustment
#check Borrowing.centered_speed
#print axioms Borrowing.centered_speed
#print Borrowing.localShare
#print axioms Borrowing.localShare
#check Borrowing.share_limits
#print axioms Borrowing.share_limits
#check Borrowing.share_unit
#print axioms Borrowing.share_unit
#check Borrowing.measurable_share
#print axioms Borrowing.measurable_share
#print Borrowing.logPosition
#print axioms Borrowing.logPosition
#check Borrowing.log_position_continuous
#print axioms Borrowing.log_position_continuous
#check Borrowing.log_position_slope
#print axioms Borrowing.log_position_slope
#check Borrowing.position_total
#print axioms Borrowing.position_total
#check Borrowing.weight_compare
#print axioms Borrowing.weight_compare
#print Borrowing.alignmentBound
#print axioms Borrowing.alignmentBound
#check Borrowing.align
#print axioms Borrowing.align
#print Borrowing.displacement
#print axioms Borrowing.displacement
#check Borrowing.displacement_norm
#print axioms Borrowing.displacement_norm
#check Borrowing.displacement_weight
#print axioms Borrowing.displacement_weight
#check Borrowing.integrated_exits
#print axioms Borrowing.integrated_exits
#check Borrowing.rotation_bound
#print axioms Borrowing.rotation_bound
#check Borrowing.exit_same
#print axioms Borrowing.exit_same
#check Borrowing.gaussian_angle
#print axioms Borrowing.gaussian_angle
#print Borrowing.upperStep
#print axioms Borrowing.upperStep
#check Borrowing.step_difference
#print axioms Borrowing.step_difference
#check Borrowing.separated_minus
#print axioms Borrowing.separated_minus
#check Borrowing.binary_formula
#print axioms Borrowing.binary_formula
#check Borrowing.binary_entry
#print axioms Borrowing.binary_entry
#check Borrowing.endpoint_lower
#print axioms Borrowing.endpoint_lower
#check Borrowing.binary_lower
#print axioms Borrowing.binary_lower
#check Borrowing.first_column
#print axioms Borrowing.first_column
#check Borrowing.second_column
#print axioms Borrowing.second_column
#check Borrowing.two_ends
#print axioms Borrowing.two_ends
#check Borrowing.mass_bound
#print axioms Borrowing.mass_bound
#check Borrowing.binary_upper
#print axioms Borrowing.binary_upper
#print Borrowing.halfWidth
#print axioms Borrowing.halfWidth
#print Borrowing.advanceLower
#print axioms Borrowing.advanceLower
#print Borrowing.lowerPoint
#print axioms Borrowing.lowerPoint
#check Borrowing.count_decision
#print axioms Borrowing.count_decision
#check Borrowing.bisection_bracket
#print axioms Borrowing.bisection_bracket
#print Borrowing.bisectSteps
#print axioms Borrowing.bisectSteps
#check Borrowing.enough_steps
#print axioms Borrowing.enough_steps
#check Borrowing.steps_bound
#print axioms Borrowing.steps_bound
#print Borrowing.logApprox
#print axioms Borrowing.logApprox
#check Borrowing.ends_exact
#print axioms Borrowing.ends_exact
#check Borrowing.log_approximation
#print axioms Borrowing.log_approximation
#print Borrowing.slot
#print axioms Borrowing.slot
#check Borrowing.slot_one
#print axioms Borrowing.slot_one
#check Borrowing.slot_pos
#print axioms Borrowing.slot_pos
#check Borrowing.slot_end
#print axioms Borrowing.slot_end
#print Borrowing.share
#print axioms Borrowing.share
#print Borrowing.scaled
#print axioms Borrowing.scaled
#check Borrowing.scaled_nonneg
#print axioms Borrowing.scaled_nonneg
#check Borrowing.share_nonneg
#print axioms Borrowing.share_nonneg
#check Borrowing.share_le
#print axioms Borrowing.share_le
#check Borrowing.share_total
#print axioms Borrowing.share_total
#check Borrowing.last_bound
#print axioms Borrowing.last_bound
#print Borrowing.testShare
#print axioms Borrowing.testShare
#check Borrowing.test_share_bounds
#print axioms Borrowing.test_share_bounds
#check Borrowing.next_position
#print axioms Borrowing.next_position
#check Borrowing.next_bound
#print axioms Borrowing.next_bound
#print Borrowing.prediction
#print axioms Borrowing.prediction
#check Borrowing.prediction_bounds
#print axioms Borrowing.prediction_bounds
#check Borrowing.weighted_shift
#print axioms Borrowing.weighted_shift
#check Borrowing.coarse_shift
#print axioms Borrowing.coarse_shift
#check Borrowing.coarse_return
#print axioms Borrowing.coarse_return
#check Borrowing.correction_continuous
#print axioms Borrowing.correction_continuous
#check Borrowing.correction_centered
#print axioms Borrowing.correction_centered
#check Borrowing.correction_smooth
#print axioms Borrowing.correction_smooth
#check Borrowing.correction_regular
#print axioms Borrowing.correction_regular
#print Borrowing.cappedAdjustment
#print axioms Borrowing.cappedAdjustment
#print Borrowing.cappedAllocation
#print axioms Borrowing.cappedAllocation
#check Borrowing.positive_allocation
#print axioms Borrowing.positive_allocation
#print Borrowing.taper
#print axioms Borrowing.taper
#print Borrowing.clipped
#print axioms Borrowing.clipped
#print Borrowing.cappedMean
#print axioms Borrowing.cappedMean
#print Borrowing.capDiff
#print axioms Borrowing.capDiff
#check Borrowing.taper_range
#print axioms Borrowing.taper_range
#check Borrowing.taper_off
#print axioms Borrowing.taper_off
#check Borrowing.taper_on
#print axioms Borrowing.taper_on
#check Borrowing.taper_continuous
#print axioms Borrowing.taper_continuous
#check Borrowing.clipped_continuous
#print axioms Borrowing.clipped_continuous
#check Borrowing.cap_diff_continuous
#print axioms Borrowing.cap_diff_continuous
#check Borrowing.edge_regular
#print axioms Borrowing.edge_regular
#check Borrowing.taper_regular
#print axioms Borrowing.taper_regular
#check Borrowing.clipped_regular
#print axioms Borrowing.clipped_regular
#check Borrowing.ordered_slot
#print axioms Borrowing.ordered_slot
#check Borrowing.slot_information
#print axioms Borrowing.slot_information
#check Borrowing.weighted_slots
#print axioms Borrowing.weighted_slots
#check Borrowing.integrable_cell_log
#print axioms Borrowing.integrable_cell_log
#check Borrowing.mean_cell_log
#print axioms Borrowing.mean_cell_log
#print Borrowing.traffic
#print axioms Borrowing.traffic
#check Borrowing.traffic_finite
#print axioms Borrowing.traffic_finite
#check Borrowing.row_capacity
#print axioms Borrowing.row_capacity
#check Borrowing.traffic_admissible
#print axioms Borrowing.traffic_admissible
#check Borrowing.integrated_score
#print axioms Borrowing.integrated_score
#check Borrowing.traffic_score
#print axioms Borrowing.traffic_score
#print Borrowing.Capacity
#print axioms Borrowing.Capacity
#check Borrowing.capacity_le
#print axioms Borrowing.capacity_le
#print Borrowing.slotLabel
#print axioms Borrowing.slotLabel
#print Borrowing.arrival
#print axioms Borrowing.arrival
#check Borrowing.arrival_size
#print axioms Borrowing.arrival_size
#check Borrowing.arrival_one
#print axioms Borrowing.arrival_one
#print Borrowing.occupied
#print axioms Borrowing.occupied
#check Borrowing.slot_mean
#print axioms Borrowing.slot_mean
#check Borrowing.clipped_range
#print axioms Borrowing.clipped_range
#check Borrowing.mean_range
#print axioms Borrowing.mean_range
#check Borrowing.mean_entropy
#print axioms Borrowing.mean_entropy
#check Borrowing.cap_size
#print axioms Borrowing.cap_size
#check Borrowing.cap_information
#print axioms Borrowing.cap_information
#check Borrowing.cap_centered
#print axioms Borrowing.cap_centered
#check Borrowing.cap_regular
#print axioms Borrowing.cap_regular
#check Borrowing.clip_error
#print axioms Borrowing.clip_error
#check Borrowing.capped_tail
#print axioms Borrowing.capped_tail
#check Borrowing.tiny_mass
#print axioms Borrowing.tiny_mass
#check Borrowing.clip_loss
#print axioms Borrowing.clip_loss
#check Borrowing.weighted_increment
#print axioms Borrowing.weighted_increment
#print Borrowing.above
#print axioms Borrowing.above
#check Borrowing.above_count
#print axioms Borrowing.above_count
#check Borrowing.separated
#print axioms Borrowing.separated
#check Borrowing.peak_mass
#print axioms Borrowing.peak_mass
#check Borrowing.two_labels
#print axioms Borrowing.two_labels
#check Borrowing.common_integrable
#print axioms Borrowing.common_integrable
#check Borrowing.common_mass
#print axioms Borrowing.common_mass
#check Borrowing.common_limit
#print axioms Borrowing.common_limit
#check Borrowing.continuous_branch
#print axioms Borrowing.continuous_branch
#check Borrowing.continuous_cost
#print axioms Borrowing.continuous_cost
#check Borrowing.minimum_attained
#print axioms Borrowing.minimum_attained
#check Borrowing.maximum_attained
#print axioms Borrowing.maximum_attained
#check Borrowing.continuous_maximum
#print axioms Borrowing.continuous_maximum
#check Borrowing.best_attained
#print axioms Borrowing.best_attained
#check Borrowing.linear_term
#print axioms Borrowing.linear_term
#check Borrowing.secant_term
#print axioms Borrowing.secant_term
#check Borrowing.mean_freeze
#print axioms Borrowing.mean_freeze
#check Borrowing.freeze
#print axioms Borrowing.freeze
#check Borrowing.pad_length
#print axioms Borrowing.pad_length
#check Borrowing.uniform_length
#print axioms Borrowing.uniform_length
#check Borrowing.unit_pad
#print axioms Borrowing.unit_pad
#check Borrowing.unit_product
#print axioms Borrowing.unit_product
#check Borrowing.raw_lipschitz
#print axioms Borrowing.raw_lipschitz
#check Borrowing.rearrange_close
#print axioms Borrowing.rearrange_close
#check Borrowing.copy_deficit
#print axioms Borrowing.copy_deficit
#check Borrowing.piecewise_increase
#print axioms Borrowing.piecewise_increase
#check Borrowing.cofinite_increase
#print axioms Borrowing.cofinite_increase
#check Borrowing.outside_finite
#print axioms Borrowing.outside_finite
#check Borrowing.cofinite_substitution
#print axioms Borrowing.cofinite_substitution
#print Borrowing.missingCost
#print axioms Borrowing.missingCost
#check Borrowing.cost_missing_nonneg
#print axioms Borrowing.cost_missing_nonneg
#check Borrowing.reweight
#print axioms Borrowing.reweight
#check Borrowing.majorize_branch
#print axioms Borrowing.majorize_branch
#check Borrowing.majorize_count
#print axioms Borrowing.majorize_count
#check Borrowing.stretch_branch
#print axioms Borrowing.stretch_branch
#check Borrowing.stretch_count
#print axioms Borrowing.stretch_count
#print Borrowing.shiftBudget
#print axioms Borrowing.shiftBudget
#print Borrowing.adjustment
#print axioms Borrowing.adjustment
#check Borrowing.shift_ge
#print axioms Borrowing.shift_ge
#check Borrowing.shift_pos
#print axioms Borrowing.shift_pos
#check Borrowing.smooth_upper
#print axioms Borrowing.smooth_upper
#check Borrowing.smooth_lower
#print axioms Borrowing.smooth_lower
#check Borrowing.adjustment_range
#print axioms Borrowing.adjustment_range
#check Borrowing.shifted_smoothed
#print axioms Borrowing.shifted_smoothed
#check Borrowing.shifted_count
#print axioms Borrowing.shifted_count
#print Borrowing.rankOf
#print axioms Borrowing.rankOf
#check Borrowing.rank_order
#print axioms Borrowing.rank_order
#check Borrowing.label_monotone
#print axioms Borrowing.label_monotone
#print Borrowing.countIn
#print axioms Borrowing.countIn
#check Borrowing.count_iff
#print axioms Borrowing.count_iff
#check Borrowing.count_sum
#print axioms Borrowing.count_sum
#check Borrowing.count_le
#print axioms Borrowing.count_le
#check Borrowing.count_le_slots
#print axioms Borrowing.count_le_slots
#check Borrowing.last_selected
#print axioms Borrowing.last_selected
#check Borrowing.next_unselected
#print axioms Borrowing.next_unselected
#check Borrowing.full_branch
#print axioms Borrowing.full_branch
#print Borrowing.coupled
#print axioms Borrowing.coupled
#check Borrowing.left_mix
#print axioms Borrowing.left_mix
#check Borrowing.right_mix
#print axioms Borrowing.right_mix
#check Borrowing.constant_mix
#print axioms Borrowing.constant_mix
#check Borrowing.within_constant
#print axioms Borrowing.within_constant
#check Borrowing.within_left
#print axioms Borrowing.within_left
#check Borrowing.within_right
#print axioms Borrowing.within_right
#print Borrowing.mixtureMean
#print axioms Borrowing.mixtureMean
#check Borrowing.mixed_distance
#print axioms Borrowing.mixed_distance
#print Borrowing.exitFlag
#print axioms Borrowing.exitFlag
#print Borrowing.turns
#print axioms Borrowing.turns
#check Borrowing.cross_mark
#print axioms Borrowing.cross_mark
#check Borrowing.exit_turns
#print axioms Borrowing.exit_turns
#check Borrowing.count_exits
#print axioms Borrowing.count_exits
#print Borrowing.oscillation
#print axioms Borrowing.oscillation
#check Borrowing.oscillation_exits
#print axioms Borrowing.oscillation_exits
#print Borrowing.remainderRate
#print axioms Borrowing.remainderRate
#check Borrowing.defect_estimate
#print axioms Borrowing.defect_estimate
#print Borrowing.alignmentError
#print axioms Borrowing.alignmentError
#check Borrowing.alignment_error
#print axioms Borrowing.alignment_error
#print Borrowing.margin
#print axioms Borrowing.margin
#check Borrowing.margin_sq
#print axioms Borrowing.margin_sq
#check Borrowing.margin_limit
#print axioms Borrowing.margin_limit
#print Borrowing.Sequence
#print axioms Borrowing.Sequence
#print Borrowing.scaledError
#print axioms Borrowing.scaledError
#print Borrowing.optimalAt
#print axioms Borrowing.optimalAt
#check Borrowing.remainder_limit
#print axioms Borrowing.remainder_limit
#check Borrowing.aligned
#print axioms Borrowing.aligned
#print Borrowing.rowGap
#print axioms Borrowing.rowGap
#print Borrowing.colGap
#print axioms Borrowing.colGap
#print Borrowing.deficits
#print axioms Borrowing.deficits
#print Borrowing.completed
#print axioms Borrowing.completed
#check Borrowing.deficits_eq
#print axioms Borrowing.deficits_eq
#check Borrowing.completion
#print axioms Borrowing.completion
#print Borrowing.smallTable
#print axioms Borrowing.smallTable
#check Borrowing.small_table
#print axioms Borrowing.small_table
#check Borrowing.freq_pos
#print axioms Borrowing.freq_pos
#check Borrowing.freq_end
#print axioms Borrowing.freq_end
#check Borrowing.argument_le
#print axioms Borrowing.argument_le
#check Borrowing.sample_nonneg
#print axioms Borrowing.sample_nonneg
#check Borrowing.raw_nonneg
#print axioms Borrowing.raw_nonneg
#check Borrowing.raw_antitone
#print axioms Borrowing.raw_antitone
#check Borrowing.raw_final
#print axioms Borrowing.raw_final
#print Borrowing.energy
#print axioms Borrowing.energy
#check Borrowing.energy_pos
#print axioms Borrowing.energy_pos
#print Borrowing.first
#print axioms Borrowing.first
#print Borrowing.sine
#print axioms Borrowing.sine
#check Borrowing.sine_value
#print axioms Borrowing.sine_value
#check Borrowing.sine_single
#print axioms Borrowing.sine_single
#check Borrowing.sine_antitone
#print axioms Borrowing.sine_antitone
#check Borrowing.sine_final
#print axioms Borrowing.sine_final
#print Borrowing.mixture
#print axioms Borrowing.mixture
#check Borrowing.mixture_pair
#print axioms Borrowing.mixture_pair
#check Borrowing.mixture_nonneg
#print axioms Borrowing.mixture_nonneg
#check Borrowing.sorted_mixture
#print axioms Borrowing.sorted_mixture
#check Borrowing.detect_drift
#print axioms Borrowing.detect_drift
#check Borrowing.detect_cost
#print axioms Borrowing.detect_cost
#check Borrowing.control_weight
#print axioms Borrowing.control_weight
#print Borrowing.weightedDimension
#print axioms Borrowing.weightedDimension
#check Borrowing.weighted_columns
#print axioms Borrowing.weighted_columns
#print Borrowing.maskColumn
#print axioms Borrowing.maskColumn
#print Borrowing.totalDimension
#print axioms Borrowing.totalDimension
#check Borrowing.mask_size
#print axioms Borrowing.mask_size
#check Borrowing.mask_columns
#print axioms Borrowing.mask_columns
#check Borrowing.mask_total
#print axioms Borrowing.mask_total
#print Borrowing.dyadic
#print axioms Borrowing.dyadic
#check Borrowing.dyadic_rank_limit
#print axioms Borrowing.dyadic_rank_limit
#check Borrowing.dyadic_upper
#print axioms Borrowing.dyadic_upper
#check Borrowing.dyadic_double
#print axioms Borrowing.dyadic_double
#check Borrowing.shell_limits
#print axioms Borrowing.shell_limits
#check Borrowing.lag_limits
#print axioms Borrowing.lag_limits
#check Borrowing.dyadic_overlap
#print axioms Borrowing.dyadic_overlap
#print Borrowing.thirdLimit
#print axioms Borrowing.thirdLimit
#check Borrowing.third_limit_pos
#print axioms Borrowing.third_limit_pos
#check Borrowing.dyadic_third
#print axioms Borrowing.dyadic_third
#check Borrowing.dyadic_obstruction
#print axioms Borrowing.dyadic_obstruction
#print Borrowing.edge
#print axioms Borrowing.edge
#print Borrowing.ratio
#print axioms Borrowing.ratio
#check Borrowing.edge_continuous
#print axioms Borrowing.edge_continuous
#check Borrowing.edge_avoid
#print axioms Borrowing.edge_avoid
#check Borrowing.edge_sine
#print axioms Borrowing.edge_sine
#check Borrowing.edge_half
#print axioms Borrowing.edge_half
#check Borrowing.edge_value
#print axioms Borrowing.edge_value
#check Borrowing.wave_inside
#print axioms Borrowing.wave_inside
#check Borrowing.cosine_distance
#print axioms Borrowing.cosine_distance
#check Borrowing.ratio_size
#print axioms Borrowing.ratio_size
#check Borrowing.wave_slope
#print axioms Borrowing.wave_slope
#check Borrowing.ratio_slope
#print axioms Borrowing.ratio_slope
#print Borrowing.lastSlot
#print axioms Borrowing.lastSlot
#print Borrowing.neighborLoss
#print axioms Borrowing.neighborLoss
#check Borrowing.chord_half
#print axioms Borrowing.chord_half
#check Borrowing.endpoint_chord
#print axioms Borrowing.endpoint_chord
#check Borrowing.reciprocal_step
#print axioms Borrowing.reciprocal_step
#print Borrowing.leftPotential
#print axioms Borrowing.leftPotential
#print Borrowing.rightPotential
#print axioms Borrowing.rightPotential
#print Borrowing.edgeMass
#print axioms Borrowing.edgeMass
#check Borrowing.edge_step
#print axioms Borrowing.edge_step
#check Borrowing.edge_sum
#print axioms Borrowing.edge_sum
#print Borrowing.derivativeEnergy
#print axioms Borrowing.derivativeEnergy
#check Borrowing.energy_sum
#print axioms Borrowing.energy_sum
#check Borrowing.cosine_energy
#print axioms Borrowing.cosine_energy
#check Borrowing.total_energy
#print axioms Borrowing.total_energy
#check Borrowing.energy_scale
#print axioms Borrowing.energy_scale
#check Borrowing.sqrt_scale
#print axioms Borrowing.sqrt_scale
#check Borrowing.derivative_scale
#print axioms Borrowing.derivative_scale
#check Borrowing.cosine_both
#print axioms Borrowing.cosine_both
#check Borrowing.total_both
#print axioms Borrowing.total_both
#check Borrowing.sine_energy_upper
#print axioms Borrowing.sine_energy_upper
#print Borrowing.groupDistance
#print axioms Borrowing.groupDistance
#check Borrowing.copies_le_group
#print axioms Borrowing.copies_le_group
#check Borrowing.group_range
#print axioms Borrowing.group_range
#check Borrowing.correlation_floor
#print axioms Borrowing.correlation_floor
#check Borrowing.chord_angle
#print axioms Borrowing.chord_angle
#check Borrowing.correlation_angle
#print axioms Borrowing.correlation_angle
#print Borrowing.threeLeft
#print axioms Borrowing.threeLeft
#print Borrowing.threeRight
#print axioms Borrowing.threeRight
#check Borrowing.left_moments
#print axioms Borrowing.left_moments
#check Borrowing.right_moments
#print axioms Borrowing.right_moments
#check Borrowing.exact_entropy
#print axioms Borrowing.exact_entropy
#check Borrowing.exact_second
#print axioms Borrowing.exact_second
#check Borrowing.exact_order_two
#print axioms Borrowing.exact_order_two
#check Borrowing.exact_pair
#print axioms Borrowing.exact_pair
#check Borrowing.ordered_ext
#print axioms Borrowing.ordered_ext
#check Borrowing.Catalyst.peak
#print axioms Borrowing.Catalyst.peak
#check Borrowing.ordered_product_sum
#print axioms Borrowing.ordered_product_sum
#check Borrowing.first_difference
#print axioms Borrowing.first_difference
#check Borrowing.branch_injective
#print axioms Borrowing.branch_injective
#check Borrowing.cost_zero_iff
#print axioms Borrowing.cost_zero_iff
#check Borrowing.best_zero_iff
#print axioms Borrowing.best_zero_iff
#print Borrowing.lengthOf
#print axioms Borrowing.lengthOf
#check Borrowing.length_nonneg
#print axioms Borrowing.length_nonneg
#check Borrowing.length_sq
#print axioms Borrowing.length_sq
#check Borrowing.length_scale
#print axioms Borrowing.length_scale
#check Borrowing.length_neg
#print axioms Borrowing.length_neg
#check Borrowing.length_add
#print axioms Borrowing.length_add
#check Borrowing.length_sub
#print axioms Borrowing.length_sub
#check Borrowing.length_cauchy
#print axioms Borrowing.length_cauchy
#check Borrowing.length_bound
#print axioms Borrowing.length_bound
#check Borrowing.common_height
#print axioms Borrowing.common_height
#print Borrowing.Events
#print axioms Borrowing.Events
#print Borrowing.eventDimension
#print axioms Borrowing.eventDimension
#print Borrowing.stepEvent
#print axioms Borrowing.stepEvent
#check Borrowing.event_presentation
#print axioms Borrowing.event_presentation
#check Borrowing.event_loss
#print axioms Borrowing.event_loss
#print Borrowing.reciprocalList
#print axioms Borrowing.reciprocalList
#check Borrowing.reciprocal_positive
#print axioms Borrowing.reciprocal_positive
#check Borrowing.raise_reciprocal
#print axioms Borrowing.raise_reciprocal
#print Borrowing.sixList
#print axioms Borrowing.sixList
#check Borrowing.six_reciprocal
#print axioms Borrowing.six_reciprocal
#check Borrowing.six_gap
#print axioms Borrowing.six_gap
#print Borrowing.rationalGap
#print axioms Borrowing.rationalGap
#check Borrowing.gap_succ
#print axioms Borrowing.gap_succ
#check Borrowing.every_moment
#print axioms Borrowing.every_moment
#check Borrowing.rational_gap_ne
#print axioms Borrowing.rational_gap_ne
#print Borrowing.info
#print axioms Borrowing.info
#print Borrowing.mean
#print axioms Borrowing.mean
#print Borrowing.weight
#print axioms Borrowing.weight
#check Borrowing.info_pos
#print axioms Borrowing.info_pos
#check Borrowing.weight_identity
#print axioms Borrowing.weight_identity
#check Borrowing.weight_ge_one
#print axioms Borrowing.weight_ge_one
#check Borrowing.mean_branch
#print axioms Borrowing.mean_branch
#check Borrowing.mean_diff
#print axioms Borrowing.mean_diff
#check Borrowing.product_drift
#print axioms Borrowing.product_drift
#print Borrowing.bestOverlap
#print axioms Borrowing.bestOverlap
#check Borrowing.overlap_maximum
#print axioms Borrowing.overlap_maximum
#check Borrowing.overlap_limits
#print axioms Borrowing.overlap_limits
#check Borrowing.optimal_loss
#print axioms Borrowing.optimal_loss
#check Borrowing.sine_loss
#print axioms Borrowing.sine_loss
#check Borrowing.matched_entropy_loss
#print axioms Borrowing.matched_entropy_loss
#print Borrowing.Allocation
#print axioms Borrowing.Allocation
#check Borrowing.inactive
#print axioms Borrowing.inactive
#check Borrowing.counted_pullback
#print axioms Borrowing.counted_pullback
#print Borrowing.pull
#print axioms Borrowing.pull
#check Borrowing.pull_measurable
#print axioms Borrowing.pull_measurable
#check Borrowing.pull_energy
#print axioms Borrowing.pull_energy
#check Borrowing.pull_within
#print axioms Borrowing.pull_within
#check Borrowing.step_energy
#print axioms Borrowing.step_energy
#check Borrowing.nearby_log
#print axioms Borrowing.nearby_log
#check Borrowing.nearby_info
#print axioms Borrowing.nearby_info
#check Borrowing.frozen_move
#print axioms Borrowing.frozen_move
#check Borrowing.frozen_cell
#print axioms Borrowing.frozen_cell
#print Borrowing.projectionPair
#print axioms Borrowing.projectionPair
#print Borrowing.joint
#print axioms Borrowing.joint
#check Borrowing.measurable_projectionPair
#print axioms Borrowing.measurable_projectionPair
#check Borrowing.projection_character
#print axioms Borrowing.projection_character
#check Borrowing.gram_law
#print axioms Borrowing.gram_law
#print Borrowing.sector
#print axioms Borrowing.sector
#print Borrowing.exitMass
#print axioms Borrowing.exitMass
#check Borrowing.measurable_sector
#print axioms Borrowing.measurable_sector
#check Borrowing.exit_indicator
#print axioms Borrowing.exit_indicator
#check Borrowing.integrable_exit
#print axioms Borrowing.integrable_exit
#check Borrowing.exit_integral
#print axioms Borrowing.exit_integral
#print Borrowing.geometricMass
#print axioms Borrowing.geometricMass
#check Borrowing.geometric_positive
#print axioms Borrowing.geometric_positive
#print Borrowing.geometric
#print axioms Borrowing.geometric
#check Borrowing.geometric_charge
#print axioms Borrowing.geometric_charge
#print Borrowing.ground
#print axioms Borrowing.ground
#print Borrowing.groundDensity
#print axioms Borrowing.groundDensity
#check Borrowing.ground_nonneg
#print axioms Borrowing.ground_nonneg
#check Borrowing.ground_measurable
#print axioms Borrowing.ground_measurable
#check Borrowing.ground_sq
#print axioms Borrowing.ground_sq
#check Borrowing.ground_integrable
#print axioms Borrowing.ground_integrable
#check Borrowing.ground_total
#print axioms Borrowing.ground_total
#check Borrowing.ground_test
#print axioms Borrowing.ground_test
#check Borrowing.density_change
#print axioms Borrowing.density_change
#print Borrowing.constrain
#print axioms Borrowing.constrain
#check Borrowing.constrain_lip
#print axioms Borrowing.constrain_lip
#check Borrowing.ground_value
#print axioms Borrowing.ground_value
#check Borrowing.ground_shift
#print axioms Borrowing.ground_shift
#print Borrowing.Layers
#print axioms Borrowing.Layers
#print Borrowing.coefficientVector
#print axioms Borrowing.coefficientVector
#print Borrowing.before
#print axioms Borrowing.before
#print Borrowing.after
#print axioms Borrowing.after
#print Borrowing.copiesCost
#print axioms Borrowing.copiesCost
#print Borrowing.lossSum
#print axioms Borrowing.lossSum
#print Borrowing.correlation
#print axioms Borrowing.correlation
#check Borrowing.vector_overlap
#print axioms Borrowing.vector_overlap
#check Borrowing.vector_variance
#print axioms Borrowing.vector_variance
#check Borrowing.weighted_loss
#print axioms Borrowing.weighted_loss
#check Borrowing.loss_limits
#print axioms Borrowing.loss_limits
#check Borrowing.grouped_gram
#print axioms Borrowing.grouped_gram
#print Borrowing.rankX
#print axioms Borrowing.rankX
#print Borrowing.rankT
#print axioms Borrowing.rankT
#check Borrowing.rank_one
#print axioms Borrowing.rank_one
#check Borrowing.rank_pos
#print axioms Borrowing.rank_pos
#check Borrowing.rank_next
#print axioms Borrowing.rank_next
#check Borrowing.rank_log_nonneg
#print axioms Borrowing.rank_log_nonneg
#check Borrowing.rank_log_zero
#print axioms Borrowing.rank_log_zero
#check Borrowing.log_increment
#print axioms Borrowing.log_increment
#check Borrowing.log_step
#print axioms Borrowing.log_step
#check Borrowing.squared_step
#print axioms Borrowing.squared_step
#check Borrowing.harmonic_lower
#print axioms Borrowing.harmonic_lower
#check Borrowing.freq_le
#print axioms Borrowing.freq_le
#check Borrowing.cosine_increment
#print axioms Borrowing.cosine_increment
#check Borrowing.cosine_sum
#print axioms Borrowing.cosine_sum
#check Borrowing.harmonic_upper
#print axioms Borrowing.harmonic_upper
#check Borrowing.neg_cosine_increment
#print axioms Borrowing.neg_cosine_increment
#check Borrowing.cosine_sum_lower
#print axioms Borrowing.cosine_sum_lower
#print Borrowing.momentBudget
#print axioms Borrowing.momentBudget
#check Borrowing.moment_budget_pos
#print axioms Borrowing.moment_budget_pos
#check Borrowing.log_size
#print axioms Borrowing.log_size
#check Borrowing.moment_total
#print axioms Borrowing.moment_total
#check Borrowing.moment_accuracy
#print axioms Borrowing.moment_accuracy
#check Borrowing.moment_upper
#print axioms Borrowing.moment_upper
#print Borrowing.converseBudget
#print axioms Borrowing.converseBudget
#check Borrowing.converse_budget_pos
#print axioms Borrowing.converse_budget_pos
#check Borrowing.hierarchy
#print axioms Borrowing.hierarchy
#check Borrowing.sharp_order
#print axioms Borrowing.sharp_order
#check Borrowing.clip_stretch
#print axioms Borrowing.clip_stretch
#check Borrowing.test_unclipped_error
#print axioms Borrowing.test_unclipped_error
#check Borrowing.test_increment
#print axioms Borrowing.test_increment
#check Borrowing.test_square_increment
#print axioms Borrowing.test_square_increment
#print Borrowing.moment
#print axioms Borrowing.moment
#print Borrowing.agrees
#print axioms Borrowing.agrees
#print Borrowing.listMoment
#print axioms Borrowing.listMoment
#check Borrowing.moment_zero
#print axioms Borrowing.moment_zero
#check Borrowing.moment_one
#print axioms Borrowing.moment_one
#check Borrowing.agrees_one
#print axioms Borrowing.agrees_one
#check Borrowing.agrees_two
#print axioms Borrowing.agrees_two
#check Borrowing.shifted_moment
#print axioms Borrowing.shifted_moment
#check Borrowing.cancel_shift
#print axioms Borrowing.cancel_shift
#check Borrowing.cancel_product
#print axioms Borrowing.cancel_product
#check Borrowing.power_increment
#print axioms Borrowing.power_increment
#print Borrowing.momentMajorant
#print axioms Borrowing.momentMajorant
#print Borrowing.bump
#print axioms Borrowing.bump
#check Borrowing.bump_pos
#print axioms Borrowing.bump_pos
#check Borrowing.tiny_bump
#print axioms Borrowing.tiny_bump
#check Borrowing.information_magnitude
#print axioms Borrowing.information_magnitude
#check Borrowing.length_bump
#print axioms Borrowing.length_bump
#check Borrowing.log_above_one
#print axioms Borrowing.log_above_one
#check Borrowing.log_census
#print axioms Borrowing.log_census
#check Borrowing.log_count_change
#print axioms Borrowing.log_count_change
#check Borrowing.count_stretch
#print axioms Borrowing.count_stretch
#check Borrowing.census_strict
#print axioms Borrowing.census_strict
#check Borrowing.inverse_exists
#print axioms Borrowing.inverse_exists
#print Borrowing.massLog
#print axioms Borrowing.massLog
#check Borrowing.mass_log_range
#print axioms Borrowing.mass_log_range
#check Borrowing.mass_count
#print axioms Borrowing.mass_count
#check Borrowing.locate_mass
#print axioms Borrowing.locate_mass
#check Borrowing.mass_location
#print axioms Borrowing.mass_location
#print Borrowing.leastSlot
#print axioms Borrowing.leastSlot
#check Borrowing.rank_feasible
#print axioms Borrowing.rank_feasible
#check Borrowing.first_feasible
#print axioms Borrowing.first_feasible
#check Borrowing.slot_limit
#print axioms Borrowing.slot_limit
#check Borrowing.slot_log_step
#print axioms Borrowing.slot_log_step
#check Borrowing.invert_cost
#print axioms Borrowing.invert_cost
#check Borrowing.positive_borrow
#print axioms Borrowing.positive_borrow
#print Borrowing.requiredRank
#print axioms Borrowing.requiredRank
#check Borrowing.rank_prescription
#print axioms Borrowing.rank_prescription
#print Borrowing.allocated
#print axioms Borrowing.allocated
#check Borrowing.allocation_rate
#print axioms Borrowing.allocation_rate
#check Borrowing.allocation_value
#print axioms Borrowing.allocation_value
#check Borrowing.allocation_unit
#print axioms Borrowing.allocation_unit
#check Borrowing.allocation_derivative
#print axioms Borrowing.allocation_derivative
#check Borrowing.allocation_increasing
#print axioms Borrowing.allocation_increasing
#check Borrowing.allocation_bijection
#print axioms Borrowing.allocation_bijection
#check Borrowing.allocation_increments
#print axioms Borrowing.allocation_increments
#print Borrowing.ray
#print axioms Borrowing.ray
#print Borrowing.Shares
#print axioms Borrowing.Shares
#print Borrowing.squareMix
#print axioms Borrowing.squareMix
#check Borrowing.mix_nonneg
#print axioms Borrowing.mix_nonneg
#check Borrowing.mix_measurable
#print axioms Borrowing.mix_measurable
#print Borrowing.Within
#print axioms Borrowing.Within
#check Borrowing.square_add_bound
#print axioms Borrowing.square_add_bound
#check Borrowing.Within.enlarge
#print axioms Borrowing.Within.enlarge
#check Borrowing.Within.add_pos
#print axioms Borrowing.Within.add_pos
#check Borrowing.Within.add
#print axioms Borrowing.Within.add
#check Borrowing.Within.neg
#print axioms Borrowing.Within.neg
#check Borrowing.Within.sub
#print axioms Borrowing.Within.sub
#check Borrowing.Within.scale
#print axioms Borrowing.Within.scale
#check Borrowing.raw_congr
#print axioms Borrowing.raw_congr
#print Borrowing.treeVector
#print axioms Borrowing.treeVector
#check Borrowing.treeVector_entry
#print axioms Borrowing.treeVector_entry
#check Borrowing.treeVector_raw
#print axioms Borrowing.treeVector_raw
#print Borrowing.treeOpt
#print axioms Borrowing.treeOpt
#check Borrowing.level_upper
#print axioms Borrowing.level_upper
#check Borrowing.level_maximum
#print axioms Borrowing.level_maximum
#check Borrowing.tree_distance
#print axioms Borrowing.tree_distance
#print Borrowing.treeLevel
#print axioms Borrowing.treeLevel
#print Borrowing.depth
#print axioms Borrowing.depth
#check Borrowing.depth_level
#print axioms Borrowing.depth_level
#check Borrowing.level_depth
#print axioms Borrowing.level_depth
#check Borrowing.level_range
#print axioms Borrowing.level_range
#check Borrowing.depth_bound
#print axioms Borrowing.depth_bound
#check Borrowing.parent_level
#print axioms Borrowing.parent_level
#check Borrowing.sum_levels
#print axioms Borrowing.sum_levels
#check Borrowing.level_size
#print axioms Borrowing.level_size
#check Borrowing.size_pos
#print axioms Borrowing.size_pos
#print Borrowing.children
#print axioms Borrowing.children
#check Borrowing.child_count
#print axioms Borrowing.child_count
#check Borrowing.sum_parents
#print axioms Borrowing.sum_parents
#check Borrowing.sum_parent_level
#print axioms Borrowing.sum_parent_level
#print Borrowing.linearDimension
#print axioms Borrowing.linearDimension
#check Borrowing.image_nullity
#print axioms Borrowing.image_nullity
#check Borrowing.linear_columns
#print axioms Borrowing.linear_columns
#print Borrowing.Catalyst
#print axioms Borrowing.Catalyst
#print Borrowing.Spectrum
#print axioms Borrowing.Spectrum
#check Borrowing.Catalyst.nonneg
#print axioms Borrowing.Catalyst.nonneg
#check Borrowing.Catalyst.unit
#print axioms Borrowing.Catalyst.unit
#check Borrowing.Spectrum.nonneg
#print axioms Borrowing.Spectrum.nonneg
#check Borrowing.Spectrum.unit
#print axioms Borrowing.Spectrum.unit
#check Borrowing.Catalyst.le_one
#print axioms Borrowing.Catalyst.le_one
#check Borrowing.Spectrum.le_one
#print axioms Borrowing.Spectrum.le_one
#print Borrowing.purePair
#print axioms Borrowing.purePair
#print Borrowing.entropy
#print axioms Borrowing.entropy
#check Borrowing.entropy_nonneg
#print axioms Borrowing.entropy_nonneg
#check Borrowing.pure_entropy
#print axioms Borrowing.pure_entropy
#print Borrowing.product
#print axioms Borrowing.product
#print Borrowing.sorted
#print axioms Borrowing.sorted
#print Borrowing.branch
#print axioms Borrowing.branch
#print Borrowing.overlap
#print axioms Borrowing.overlap
#print Borrowing.cost
#print axioms Borrowing.cost
#print Borrowing.best
#print axioms Borrowing.best
#check Borrowing.sum_sorted
#print axioms Borrowing.sum_sorted
#check Borrowing.sum_branch
#print axioms Borrowing.sum_branch
#check Borrowing.product_nonneg
#print axioms Borrowing.product_nonneg
#check Borrowing.branch_nonneg
#print axioms Borrowing.branch_nonneg
#check Borrowing.branch_ordered
#print axioms Borrowing.branch_ordered
#check Borrowing.branch_unit
#print axioms Borrowing.branch_unit
#check Borrowing.branch_mass
#print axioms Borrowing.branch_mass
#check Borrowing.squared_cost
#print axioms Borrowing.squared_cost
#check Borrowing.cost_nonneg
#print axioms Borrowing.cost_nonneg
#check Borrowing.cost_self
#print axioms Borrowing.cost_self
#check Borrowing.overlap_cost
#print axioms Borrowing.overlap_cost
#check Borrowing.overlap_nonneg
#print axioms Borrowing.overlap_nonneg
#check Borrowing.overlap_le_one
#print axioms Borrowing.overlap_le_one
#check Borrowing.best_le
#print axioms Borrowing.best_le
#check Borrowing.cost_symm
#print axioms Borrowing.cost_symm
#print Borrowing.nearby
#print axioms Borrowing.nearby
#check Borrowing.nearby_value
#print axioms Borrowing.nearby_value
#check Borrowing.binary_squeeze
#print axioms Borrowing.binary_squeeze
#check Borrowing.multiplicative_failure
#print axioms Borrowing.multiplicative_failure
#print Borrowing.reciprocalSum
#print axioms Borrowing.reciprocalSum
#check Borrowing.charge_identity
#print axioms Borrowing.charge_identity
#check Borrowing.charge_limit
#print axioms Borrowing.charge_limit
#check Borrowing.optimized_local
#print axioms Borrowing.optimized_local
#check Borrowing.binary_derivative
#print axioms Borrowing.binary_derivative
#check Borrowing.frozen_derivative
#print axioms Borrowing.frozen_derivative
#check Borrowing.local_ratio
#print axioms Borrowing.local_ratio
#print Borrowing.lowerBudget
#print axioms Borrowing.lowerBudget
#check Borrowing.lower_budget_nonneg
#print axioms Borrowing.lower_budget_nonneg
#check Borrowing.detect_scaled
#print axioms Borrowing.detect_scaled
#check Borrowing.detect_pi
#print axioms Borrowing.detect_pi
#check Borrowing.entropy_lower
#print axioms Borrowing.entropy_lower
#check Borrowing.stable_numbering
#print axioms Borrowing.stable_numbering
#check Borrowing.row_major
#print axioms Borrowing.row_major
#check Borrowing.label_ties
#print axioms Borrowing.label_ties
#print Borrowing.pairing
#print axioms Borrowing.pairing
#check Borrowing.pairing_at
#print axioms Borrowing.pairing_at
#check Borrowing.pairing_exact
#print axioms Borrowing.pairing_exact
#check Borrowing.least_pairing
#print axioms Borrowing.least_pairing
#print Borrowing.accumulate
#print axioms Borrowing.accumulate
#check Borrowing.accumulator_prefix
#print axioms Borrowing.accumulator_prefix
#check Borrowing.accumulator_full
#print axioms Borrowing.accumulator_full
#check Borrowing.two_scores
#print axioms Borrowing.two_scores
#print Borrowing.mergeCalls
#print axioms Borrowing.mergeCalls
#check Borrowing.merge_bound
#print axioms Borrowing.merge_bound
#print Borrowing.mergeTree
#print axioms Borrowing.mergeTree
#check Borrowing.tiny_merge
#print axioms Borrowing.tiny_merge
#check Borrowing.merge_tree_cost
#print axioms Borrowing.merge_tree_cost
#print Borrowing.sortSlots
#print axioms Borrowing.sortSlots
#check Borrowing.sort_space
#print axioms Borrowing.sort_space
#check Borrowing.sorted_budget
#print axioms Borrowing.sorted_budget
#print Borrowing.precedes
#print axioms Borrowing.precedes
#check Borrowing.precedes_trans
#print axioms Borrowing.precedes_trans
#check Borrowing.precedes_total
#print axioms Borrowing.precedes_total
#check Borrowing.precedes_antisymm
#print axioms Borrowing.precedes_antisymm
#check Borrowing.merge_labels
#print axioms Borrowing.merge_labels
#print Borrowing.slice
#print axioms Borrowing.slice
#print Borrowing.increment
#print axioms Borrowing.increment
#check Borrowing.increment_le
#print axioms Borrowing.increment_le
#check Borrowing.increment_middle
#print axioms Borrowing.increment_middle
#check Borrowing.slice_mass
#print axioms Borrowing.slice_mass
#check Borrowing.middle_height
#print axioms Borrowing.middle_height
#check Borrowing.weighted_entry
#print axioms Borrowing.weighted_entry
#check Borrowing.mass_energy_scale
#print axioms Borrowing.mass_energy_scale
#check Borrowing.positive_neighborhood
#print axioms Borrowing.positive_neighborhood
#check Borrowing.vary_moment
#print axioms Borrowing.vary_moment
#check Borrowing.simple_example
#print axioms Borrowing.simple_example
#check Borrowing.minimal_examples
#print axioms Borrowing.minimal_examples
#check Borrowing.slots_necessary
#print axioms Borrowing.slots_necessary
#print Borrowing.worst
#print axioms Borrowing.worst
#print Borrowing.game
#print axioms Borrowing.game
#print Borrowing.borrowGame
#print axioms Borrowing.borrowGame
#print Borrowing.exchangeGame
#print axioms Borrowing.exchangeGame
#check Borrowing.cost_le_two
#print axioms Borrowing.cost_le_two
#check Borrowing.cost_le_worst
#print axioms Borrowing.cost_le_worst
#check Borrowing.game_le
#print axioms Borrowing.game_le
#check Borrowing.game_extrema
#print axioms Borrowing.game_extrema
#check Borrowing.game_estimate
#print axioms Borrowing.game_estimate
#check Borrowing.minimax
#print axioms Borrowing.minimax
#check Borrowing.minimax_limits
#print axioms Borrowing.minimax_limits
#print Borrowing.missingBound
#print axioms Borrowing.missingBound
#check Borrowing.missing_one
#print axioms Borrowing.missing_one
#check Borrowing.missing_weight
#print axioms Borrowing.missing_weight
#check Borrowing.missing_height
#print axioms Borrowing.missing_height
#check Borrowing.missing_term
#print axioms Borrowing.missing_term
#check Borrowing.all_beyond
#print axioms Borrowing.all_beyond
#print Borrowing.Dimension
#print axioms Borrowing.Dimension
#print Borrowing.ColumnMaps
#print axioms Borrowing.ColumnMaps
#check Borrowing.sup_increment
#print axioms Borrowing.sup_increment
#check Borrowing.sup_increments
#print axioms Borrowing.sup_increments
#print Borrowing.imageRank
#print axioms Borrowing.imageRank
#check Borrowing.one_sided_images
#print axioms Borrowing.one_sided_images
#check Borrowing.rank_by_column
#print axioms Borrowing.rank_by_column
#check Borrowing.quadratic_triangle
#print axioms Borrowing.quadratic_triangle
#print Borrowing.accuracy
#print axioms Borrowing.accuracy
#check Borrowing.accuracy_symm
#print axioms Borrowing.accuracy_symm
#check Borrowing.exact_accuracy
#print axioms Borrowing.exact_accuracy
#check Borrowing.difference_size
#print axioms Borrowing.difference_size
#check Borrowing.matched_sum
#print axioms Borrowing.matched_sum
#print Borrowing.smoothed
#print axioms Borrowing.smoothed
#check Borrowing.matched_polynomial
#print axioms Borrowing.matched_polynomial
#check Borrowing.smooth_point
#print axioms Borrowing.smooth_point
#check Borrowing.polynomial_leading
#print axioms Borrowing.polynomial_leading
#print Borrowing.momentMap
#print axioms Borrowing.momentMap
#print Borrowing.momentSlope
#print axioms Borrowing.momentSlope
#check Borrowing.atom_strict
#print axioms Borrowing.atom_strict
#print Borrowing.momentJacobian
#print axioms Borrowing.momentJacobian
#check Borrowing.strict_momentMap
#print axioms Borrowing.strict_momentMap
#check Borrowing.jacobian_apply
#print axioms Borrowing.jacobian_apply
#check Borrowing.jacobian_powers
#print axioms Borrowing.jacobian_powers
#check Borrowing.vandermonde_kernel
#print axioms Borrowing.vandermonde_kernel
#check Borrowing.moment_local
#print axioms Borrowing.moment_local
#check Borrowing.product_expansion
#print axioms Borrowing.product_expansion
#check Borrowing.moment_power_bound
#print axioms Borrowing.moment_power_bound
#print Borrowing.momentModulus
#print axioms Borrowing.momentModulus
#check Borrowing.modulus_pos
#print axioms Borrowing.modulus_pos
#check Borrowing.modulus_step
#print axioms Borrowing.modulus_step
#check Borrowing.abs_le_of_add_left
#print axioms Borrowing.abs_le_of_add_left
#check Borrowing.unconditional_moments
#print axioms Borrowing.unconditional_moments
#check Borrowing.smaller_log
#print axioms Borrowing.smaller_log
#check Borrowing.single_moment_increment
#print axioms Borrowing.single_moment_increment
#check Borrowing.moment_increment
#print axioms Borrowing.moment_increment
#print Borrowing.momentFactor
#print axioms Borrowing.momentFactor
#check Borrowing.moment_lipschitz
#print axioms Borrowing.moment_lipschitz
#check Borrowing.moment_lower
#print axioms Borrowing.moment_lower
#check Borrowing.finite_interpolation
#print axioms Borrowing.finite_interpolation
#check Borrowing.information_identity
#print axioms Borrowing.information_identity
#check Borrowing.first_mismatch
#print axioms Borrowing.first_mismatch
#check Borrowing.info_nonneg
#print axioms Borrowing.info_nonneg
#check Borrowing.info_moment
#print axioms Borrowing.info_moment
#check Borrowing.info_weight
#print axioms Borrowing.info_weight
#check Borrowing.info_square
#print axioms Borrowing.info_square
#check Borrowing.info_cushion
#print axioms Borrowing.info_cushion
#check Borrowing.entropy_le_card
#print axioms Borrowing.entropy_le_card
#check Borrowing.log_product_bound
#print axioms Borrowing.log_product_bound
#check Borrowing.entropy_le_log
#print axioms Borrowing.entropy_le_log
#print Borrowing.uniform
#print axioms Borrowing.uniform
#check Borrowing.uniform_entropy
#print axioms Borrowing.uniform_entropy
#check Borrowing.ratio_log
#print axioms Borrowing.ratio_log
#check Borrowing.log_cut
#print axioms Borrowing.log_cut
#print Borrowing.compareTerm
#print axioms Borrowing.compareTerm
#print Borrowing.compareBudget
#print axioms Borrowing.compareBudget
#check Borrowing.term_positive
#print axioms Borrowing.term_positive
#check Borrowing.compare_nonneg
#print axioms Borrowing.compare_nonneg
#check Borrowing.detect_discrepancy
#print axioms Borrowing.detect_discrepancy
#check Borrowing.compare_best
#print axioms Borrowing.compare_best
#print Borrowing.neighbor
#print axioms Borrowing.neighbor
#check Borrowing.neighbor_twice
#print axioms Borrowing.neighbor_twice
#print Borrowing.adjacent
#print axioms Borrowing.adjacent
#print Borrowing.upperRatio
#print axioms Borrowing.upperRatio
#print Borrowing.lowerRatio
#print axioms Borrowing.lowerRatio
#check Borrowing.upper_spec
#print axioms Borrowing.upper_spec
#check Borrowing.lower_spec
#print axioms Borrowing.lower_spec
#check Borrowing.joint_spec
#print axioms Borrowing.joint_spec
#check Borrowing.binary_roots
#print axioms Borrowing.binary_roots
#check Borrowing.length_delta
#print axioms Borrowing.length_delta
#check Borrowing.length_unit
#print axioms Borrowing.length_unit
#check Borrowing.normalization_stable
#print axioms Borrowing.normalization_stable
#print Borrowing.normalizeList
#print axioms Borrowing.normalizeList
#check Borrowing.normalized_entry
#print axioms Borrowing.normalized_entry
#print Borrowing.sineInput
#print axioms Borrowing.sineInput
#check Borrowing.sine_input
#print axioms Borrowing.sine_input
#check Borrowing.sine_length
#print axioms Borrowing.sine_length
#check Borrowing.sine_input_pos
#print axioms Borrowing.sine_input_pos
#check Borrowing.sine_input_nonneg
#print axioms Borrowing.sine_input_nonneg
#check Borrowing.generated_sine
#print axioms Borrowing.generated_sine
#check Borrowing.sine_accumulation
#print axioms Borrowing.sine_accumulation
#check Borrowing.weighted_prefix
#print axioms Borrowing.weighted_prefix
#print Borrowing.Admissible
#print axioms Borrowing.Admissible
#check Borrowing.rectangle_bound
#print axioms Borrowing.rectangle_bound
#check Borrowing.ordered_matching
#print axioms Borrowing.ordered_matching
#check Borrowing.oscillation_nonnegative
#print axioms Borrowing.oscillation_nonnegative
#check Borrowing.oscillation_zero
#print axioms Borrowing.oscillation_zero
#check Borrowing.oscillation_even
#print axioms Borrowing.oscillation_even
#check Borrowing.oscillation_subadditive
#print axioms Borrowing.oscillation_subadditive
#check Borrowing.oscillation_nat
#print axioms Borrowing.oscillation_nat
#check Borrowing.shift_lower
#print axioms Borrowing.shift_lower
#check Borrowing.oscillation_positive
#print axioms Borrowing.oscillation_positive
#check Borrowing.oscillation_uniform
#print axioms Borrowing.oscillation_uniform
#check Borrowing.near_translation
#print axioms Borrowing.near_translation
#print Borrowing.allShells
#print axioms Borrowing.allShells
#check Borrowing.on_powers
#print axioms Borrowing.on_powers
#check Borrowing.all_ordered
#print axioms Borrowing.all_ordered
#check Borrowing.all_double
#print axioms Borrowing.all_double
#check Borrowing.all_obstruction
#print axioms Borrowing.all_obstruction
#check Borrowing.extended_nonneg
#print axioms Borrowing.extended_nonneg
#print Borrowing.extendSpectrum
#print axioms Borrowing.extendSpectrum
#check Borrowing.extended_branch
#print axioms Borrowing.extended_branch
#check Borrowing.extended_difference
#print axioms Borrowing.extended_difference
#check Borrowing.padding_cost
#print axioms Borrowing.padding_cost
#check Borrowing.padding_overlap
#print axioms Borrowing.padding_overlap
#check Borrowing.padding_moment
#print axioms Borrowing.padding_moment
#check Borrowing.only_entry
#print axioms Borrowing.only_entry
#check Borrowing.single_branch
#print axioms Borrowing.single_branch
#check Borrowing.rank_one_overlap
#print axioms Borrowing.rank_one_overlap
#print Borrowing.productEntry
#print axioms Borrowing.productEntry
#print Borrowing.label
#print axioms Borrowing.label
#check Borrowing.branch_label
#print axioms Borrowing.branch_label
#check Borrowing.sorted_by
#print axioms Borrowing.sorted_by
#check Borrowing.pairing_le
#print axioms Borrowing.pairing_le
#check Borrowing.closest_entry
#print axioms Borrowing.closest_entry
#print Borrowing.location
#print axioms Borrowing.location
#check Borrowing.location_range
#print axioms Borrowing.location_range
#check Borrowing.location_eq
#print axioms Borrowing.location_eq
#check Borrowing.location_near
#print axioms Borrowing.location_near
#check Borrowing.cell_estimate
#print axioms Borrowing.cell_estimate
#print Borrowing.PhaseProbe
#print axioms Borrowing.PhaseProbe
#print Borrowing.coordinate
#print axioms Borrowing.coordinate
#print Borrowing.probe
#print axioms Borrowing.probe
#print Borrowing.speed
#print axioms Borrowing.speed
#check Borrowing.coord_bound
#print axioms Borrowing.coord_bound
#check Borrowing.coord_change
#print axioms Borrowing.coord_change
#check Borrowing.mass_factor
#print axioms Borrowing.mass_factor
#check Borrowing.trig_residual
#print axioms Borrowing.trig_residual
#check Borrowing.coord_quadratic
#print axioms Borrowing.coord_quadratic
#check Borrowing.cosine_probe
#print axioms Borrowing.cosine_probe
#check Borrowing.step_probe
#print axioms Borrowing.step_probe
#check Borrowing.speed_succ
#print axioms Borrowing.speed_succ
#check Borrowing.phase_probes
#print axioms Borrowing.phase_probes
#check Borrowing.probe_test
#print axioms Borrowing.probe_test
#check Borrowing.product_registers
#print axioms Borrowing.product_registers
#check Borrowing.product_frame
#print axioms Borrowing.product_frame
#print Borrowing.output
#print axioms Borrowing.output
#print Borrowing.target
#print axioms Borrowing.target
#check Borrowing.output_coordinates
#print axioms Borrowing.output_coordinates
#check Borrowing.output_unit
#print axioms Borrowing.output_unit
#check Borrowing.realize_target
#print axioms Borrowing.realize_target
#check Borrowing.aligned_value
#print axioms Borrowing.aligned_value
#check Borrowing.physical_overlap
#print axioms Borrowing.physical_overlap
#check Borrowing.phase_norm
#print axioms Borrowing.phase_norm
#check Borrowing.physical_error
#print axioms Borrowing.physical_error
#print Borrowing.width
#print axioms Borrowing.width
#print Borrowing.curve
#print axioms Borrowing.curve
#print Borrowing.height
#print axioms Borrowing.height
#print Borrowing.census
#print axioms Borrowing.census
#check Borrowing.width_ge
#print axioms Borrowing.width_ge
#check Borrowing.width_pos
#print axioms Borrowing.width_pos
#check Borrowing.curve_pos
#print axioms Borrowing.curve_pos
#check Borrowing.curve_scale
#print axioms Borrowing.curve_scale
#check Borrowing.curve_shallow
#print axioms Borrowing.curve_shallow
#check Borrowing.height_base
#print axioms Borrowing.height_base
#check Borrowing.height_change
#print axioms Borrowing.height_change
#check Borrowing.height_left
#print axioms Borrowing.height_left
#check Borrowing.height_right
#print axioms Borrowing.height_right
#check Borrowing.height_curve
#print axioms Borrowing.height_curve
#check Borrowing.census_ends
#print axioms Borrowing.census_ends
#check Borrowing.census_positive
#print axioms Borrowing.census_positive
#print Borrowing.radial
#print axioms Borrowing.radial
#print Borrowing.phasePolynomial
#print axioms Borrowing.phasePolynomial
#check Borrowing.radial_continuous
#print axioms Borrowing.radial_continuous
#check Borrowing.near_radial
#print axioms Borrowing.near_radial
#check Borrowing.continuous_integrand
#print axioms Borrowing.continuous_integrand
#check Borrowing.integral_law_add
#print axioms Borrowing.integral_law_add
#check Borrowing.polynomial_limits
#print axioms Borrowing.polynomial_limits
#check Borrowing.integral_law_bound
#print axioms Borrowing.integral_law_bound
#print Borrowing.level
#print axioms Borrowing.level
#print Borrowing.entry
#print axioms Borrowing.entry
#print Borrowing.massEnergy
#print axioms Borrowing.massEnergy
#check Borrowing.level_positive
#print axioms Borrowing.level_positive
#check Borrowing.level_sq
#print axioms Borrowing.level_sq
#check Borrowing.level_le
#print axioms Borrowing.level_le
#check Borrowing.level_le_one
#print axioms Borrowing.level_le_one
#check Borrowing.level_product
#print axioms Borrowing.level_product
#check Borrowing.entry_sq
#print axioms Borrowing.entry_sq
#check Borrowing.mass_energy_positive
#print axioms Borrowing.mass_energy_positive
#print Borrowing.profile
#print axioms Borrowing.profile
#check Borrowing.profile_value
#print axioms Borrowing.profile_value
#check Borrowing.profile_antitone
#print axioms Borrowing.profile_antitone
#print Borrowing.heightsAt
#print axioms Borrowing.heightsAt
#check Borrowing.heights_ordered
#print axioms Borrowing.heights_ordered
#check Borrowing.heights_nonneg
#print axioms Borrowing.heights_nonneg
#check Borrowing.heights_sum
#print axioms Borrowing.heights_sum
#check Borrowing.heights_le_one
#print axioms Borrowing.heights_le_one
#print Borrowing.linearShift
#print axioms Borrowing.linearShift
#print Borrowing.shiftedSum
#print axioms Borrowing.shiftedSum
#print Borrowing.polyBound
#print axioms Borrowing.polyBound
#check Borrowing.poly_nonneg
#print axioms Borrowing.poly_nonneg
#check Borrowing.linear_bound
#print axioms Borrowing.linear_bound
#check Borrowing.quadratic_shift
#print axioms Borrowing.quadratic_shift
#check Borrowing.shifted_zero
#print axioms Borrowing.shifted_zero
#check Borrowing.shifted_succ
#print axioms Borrowing.shifted_succ
#check Borrowing.moment_nonneg
#print axioms Borrowing.moment_nonneg
#check Borrowing.moment_size
#print axioms Borrowing.moment_size
#check Borrowing.shifted_difference
#print axioms Borrowing.shifted_difference
#print Borrowing.positionBudget
#print axioms Borrowing.positionBudget
#check Borrowing.position_budget_pos
#print axioms Borrowing.position_budget_pos
#check Borrowing.shift_cubic
#print axioms Borrowing.shift_cubic
#check Borrowing.level_decay
#print axioms Borrowing.level_decay
#check Borrowing.back_to_mass
#print axioms Borrowing.back_to_mass
#check Borrowing.high_position
#print axioms Borrowing.high_position
#check Borrowing.larger_position
#print axioms Borrowing.larger_position
#check Borrowing.moment_position
#print axioms Borrowing.moment_position
#check Borrowing.position_secant
#print axioms Borrowing.position_secant
#check Borrowing.position_strict
#print axioms Borrowing.position_strict
#check Borrowing.position_bounds
#print axioms Borrowing.position_bounds
#check Borrowing.position_range
#print axioms Borrowing.position_range
#check Borrowing.log_marginal
#print axioms Borrowing.log_marginal
#check Borrowing.branch_isometry
#print axioms Borrowing.branch_isometry
#check Borrowing.branch_contraction
#print axioms Borrowing.branch_contraction
#check Borrowing.cost_lipschitz
#print axioms Borrowing.cost_lipschitz
#check Borrowing.relative_level
#print axioms Borrowing.relative_level
#print Borrowing.roundedProfile
#print axioms Borrowing.roundedProfile
#check Borrowing.approximation_length
#print axioms Borrowing.approximation_length
#check Borrowing.rounded_cost
#print axioms Borrowing.rounded_cost
#check Borrowing.bisection_cost
#print axioms Borrowing.bisection_cost
#print Borrowing.atomMoment
#print axioms Borrowing.atomMoment
#check Borrowing.atom_derivative
#print axioms Borrowing.atom_derivative
#check Borrowing.atom_zero_bound
#print axioms Borrowing.atom_zero_bound
#check Borrowing.atom_continuous
#print axioms Borrowing.atom_continuous
#print Borrowing.infoPrimitive
#print axioms Borrowing.infoPrimitive
#check Borrowing.primitive_continuous
#print axioms Borrowing.primitive_continuous
#check Borrowing.primitive_derivative
#print axioms Borrowing.primitive_derivative
#print Borrowing.sameAtoms
#print axioms Borrowing.sameAtoms
#check Borrowing.primitive_sum
#print axioms Borrowing.primitive_sum
#print Borrowing.cutProduct
#print axioms Borrowing.cutProduct
#check Borrowing.cut_primitive
#print axioms Borrowing.cut_primitive
#print Borrowing.trigMoment
#print axioms Borrowing.trigMoment
#check Borrowing.probe_displacement
#print axioms Borrowing.probe_displacement
#check Borrowing.coordinate_power
#print axioms Borrowing.coordinate_power
#check Borrowing.trig_product
#print axioms Borrowing.trig_product
#check Borrowing.smooth_drift
#print axioms Borrowing.smooth_drift
#check Borrowing.trig_speed
#print axioms Borrowing.trig_speed
#print Borrowing.probeBound
#print axioms Borrowing.probeBound
#print Borrowing.stein
#print axioms Borrowing.stein
#check Borrowing.stein_estimate
#print axioms Borrowing.stein_estimate
#check Borrowing.atom_drift
#print axioms Borrowing.atom_drift
#check Borrowing.product_test
#print axioms Borrowing.product_test
#check Borrowing.atom_square
#print axioms Borrowing.atom_square
#check Borrowing.product_square_test
#print axioms Borrowing.product_square_test
#print Borrowing.rankConstant
#print axioms Borrowing.rankConstant
#check Borrowing.rank_constant_pos
#print axioms Borrowing.rank_constant_pos
#check Borrowing.predicted_total
#print axioms Borrowing.predicted_total
#check Borrowing.predicted_error
#print axioms Borrowing.predicted_error
#check Borrowing.root_error
#print axioms Borrowing.root_error
#check Borrowing.sorted_position
#print axioms Borrowing.sorted_position
#print Borrowing.tripleRow
#print axioms Borrowing.tripleRow
#print Borrowing.raiseSpectrum
#print axioms Borrowing.raiseSpectrum
#check Borrowing.raise_positive
#print axioms Borrowing.raise_positive
#print Borrowing.shiftedInfo
#print axioms Borrowing.shiftedInfo
#check Borrowing.shifted_entry
#print axioms Borrowing.shifted_entry
#check Borrowing.raise_moment
#print axioms Borrowing.raise_moment
#check Borrowing.raise_agrees
#print axioms Borrowing.raise_agrees
#check Borrowing.next_shift
#print axioms Borrowing.next_shift
#check Borrowing.raise_gap
#print axioms Borrowing.raise_gap
#print Borrowing.Presented
#print axioms Borrowing.Presented
#check Borrowing.presented_loss
#print axioms Borrowing.presented_loss
#check Borrowing.rank_angle
#print axioms Borrowing.rank_angle
#check Borrowing.zero_variance_rank
#print axioms Borrowing.zero_variance_rank
#print Borrowing.certificate
#print axioms Borrowing.certificate
#check Borrowing.rank_certificate
#print axioms Borrowing.rank_certificate
#check Borrowing.decision_iff
#print axioms Borrowing.decision_iff
#print Borrowing.cellIndex
#print axioms Borrowing.cellIndex
#print Borrowing.rankCell
#print axioms Borrowing.rankCell
#print Borrowing.cellStep
#print axioms Borrowing.cellStep
#check Borrowing.index_spec
#print axioms Borrowing.index_spec
#check Borrowing.index_eq
#print axioms Borrowing.index_eq
#check Borrowing.index_div
#print axioms Borrowing.index_div
#check Borrowing.step_at
#print axioms Borrowing.step_at
#check Borrowing.step_sub
#print axioms Borrowing.step_sub
#check Borrowing.step_apply
#print axioms Borrowing.step_apply
#check Borrowing.cell_expand
#print axioms Borrowing.cell_expand
#check Borrowing.step_nonneg
#print axioms Borrowing.step_nonneg
#check Borrowing.step_antitone
#print axioms Borrowing.step_antitone
#check Borrowing.copies_limit
#print axioms Borrowing.copies_limit
#check Borrowing.group_limit
#print axioms Borrowing.group_limit
#check Borrowing.distance_limit
#print axioms Borrowing.distance_limit
#check Borrowing.arcsin_sinc
#print axioms Borrowing.arcsin_sinc
#check Borrowing.certificate_limit
#print axioms Borrowing.certificate_limit
#check Borrowing.rank_limsup
#print axioms Borrowing.rank_limsup
#check Borrowing.growing_columns
#print axioms Borrowing.growing_columns
#print Borrowing.EventLists
#print axioms Borrowing.EventLists
#print Borrowing.stepDimension
#print axioms Borrowing.stepDimension
#print Borrowing.attainableRank
#print axioms Borrowing.attainableRank
#check Borrowing.rank_angular_maximum
#print axioms Borrowing.rank_angular_maximum
#check Borrowing.rank_exact_test
#print axioms Borrowing.rank_exact_test
#check Borrowing.rank_test_cell
#print axioms Borrowing.rank_test_cell
#check Borrowing.rank_test_bound
#print axioms Borrowing.rank_test_bound
#check Borrowing.tiny_log
#print axioms Borrowing.tiny_log
#check Borrowing.rank_test_limit
#print axioms Borrowing.rank_test_limit
#check Borrowing.ratio_curvature
#print axioms Borrowing.ratio_curvature
#check Borrowing.ratio_factor
#print axioms Borrowing.ratio_factor
#check Borrowing.correction_slope
#print axioms Borrowing.correction_slope
#print Borrowing.correction
#print axioms Borrowing.correction
#check Borrowing.correction_off
#print axioms Borrowing.correction_off
#check Borrowing.correction_size
#print axioms Borrowing.correction_size
#print Borrowing.rearrange
#print axioms Borrowing.rearrange
#check Borrowing.rearrange_ordered
#print axioms Borrowing.rearrange_ordered
#check Borrowing.rearrange_branch
#print axioms Borrowing.rearrange_branch
#check Borrowing.rearrange_copy
#print axioms Borrowing.rearrange_copy
#print Borrowing.pad
#print axioms Borrowing.pad
#check Borrowing.pad_sorted
#print axioms Borrowing.pad_sorted
#print Borrowing.rawCopy
#print axioms Borrowing.rawCopy
#check Borrowing.uniform_entry
#print axioms Borrowing.uniform_entry
#check Borrowing.raw_copy_sum
#print axioms Borrowing.raw_copy_sum
#check Borrowing.raw_le_overlap
#print axioms Borrowing.raw_le_overlap
#check Borrowing.raw_of_ordered
#print axioms Borrowing.raw_of_ordered
#check Borrowing.raw_rearranged
#print axioms Borrowing.raw_rearranged
#print Borrowing.treePair
#print axioms Borrowing.treePair
#check Borrowing.tree_diagonal
#print axioms Borrowing.tree_diagonal
#check Borrowing.tree_expansion
#print axioms Borrowing.tree_expansion
#check Borrowing.tree_rescale
#print axioms Borrowing.tree_rescale
#check Borrowing.tree_unrestricted
#print axioms Borrowing.tree_unrestricted
#check Borrowing.linear_zero
#print axioms Borrowing.linear_zero
#print Borrowing.treeEigen
#print axioms Borrowing.treeEigen
#check Borrowing.largest_tree_eigenvalue
#print axioms Borrowing.largest_tree_eigenvalue
#print Borrowing.binary
#print axioms Borrowing.binary
#check Borrowing.fourth_le
#print axioms Borrowing.fourth_le
#print Borrowing.rare
#print axioms Borrowing.rare
#check Borrowing.rare_entropy
#print axioms Borrowing.rare_entropy
#check Borrowing.rare_gap
#print axioms Borrowing.rare_gap
#check Borrowing.no_relative_bound
#print axioms Borrowing.no_relative_bound
#print Borrowing.padded
#print axioms Borrowing.padded
#print Borrowing.centerLine
#print axioms Borrowing.centerLine
#print Borrowing.tangentLine
#print axioms Borrowing.tangentLine
#print Borrowing.residue
#print axioms Borrowing.residue
#check Borrowing.sum_padded
#print axioms Borrowing.sum_padded
#check Borrowing.length_tangent
#print axioms Borrowing.length_tangent
#check Borrowing.residue_inside
#print axioms Borrowing.residue_inside
#check Borrowing.residue_outside
#print axioms Borrowing.residue_outside
#check Borrowing.outside_weight
#print axioms Borrowing.outside_weight
#print Borrowing.errorBudget
#print axioms Borrowing.errorBudget
#check Borrowing.residue_bound
#print axioms Borrowing.residue_bound
#check Borrowing.return_error
#print axioms Borrowing.return_error
#check Borrowing.lower_share
#print axioms Borrowing.lower_share
#check Borrowing.smoothed_limits
#print axioms Borrowing.smoothed_limits
#check Borrowing.smooth_law
#print axioms Borrowing.smooth_law
#check Borrowing.variation_law
#print axioms Borrowing.variation_law
#check Borrowing.square_root_bound
#print axioms Borrowing.square_root_bound
#check Borrowing.strong_integrable
#print axioms Borrowing.strong_integrable
#check Borrowing.two_scale_rigidity
#print axioms Borrowing.two_scale_rigidity
#print Borrowing.spin
#print axioms Borrowing.spin
#check Borrowing.spin_gram
#print axioms Borrowing.spin_gram
#check Borrowing.spin_self
#print axioms Borrowing.spin_self
#check Borrowing.spin_representation
#print axioms Borrowing.spin_representation
#check Borrowing.projection_spin
#print axioms Borrowing.projection_spin
#check Borrowing.rotated_exit
#print axioms Borrowing.rotated_exit
#print Borrowing.amplitude
#print axioms Borrowing.amplitude
#print Borrowing.scaledRank
#print axioms Borrowing.scaledRank
#check Borrowing.amplitude_nonneg
#print axioms Borrowing.amplitude_nonneg
#check Borrowing.amplitude_measurable
#print axioms Borrowing.amplitude_measurable
#check Borrowing.scaled_at
#print axioms Borrowing.scaled_at
#check Borrowing.scaled_integrable
#print axioms Borrowing.scaled_integrable
#check Borrowing.rescale_integral
#print axioms Borrowing.rescale_integral
#check Borrowing.scaled_total
#print axioms Borrowing.scaled_total
#check Borrowing.scaled_oscillation
#print axioms Borrowing.scaled_oscillation
#check Borrowing.scaled_shifts
#print axioms Borrowing.scaled_shifts
#check Borrowing.signed_pos
#print axioms Borrowing.signed_pos
#check Borrowing.stein_limit
#print axioms Borrowing.stein_limit
#check Borrowing.trig_limit
#print axioms Borrowing.trig_limit
#check Borrowing.null_projection
#print axioms Borrowing.null_projection
#check Borrowing.exit_opposite
#print axioms Borrowing.exit_opposite
#check Borrowing.exit_triangle
#print axioms Borrowing.exit_triangle
#check Borrowing.zero_angle
#print axioms Borrowing.zero_angle
#check Borrowing.surplus
#print axioms Borrowing.surplus
#check Borrowing.small_share
#print axioms Borrowing.small_share
#check Borrowing.upper_share
#print axioms Borrowing.upper_share
#check Borrowing.rank_rounding
#print axioms Borrowing.rank_rounding
#check Borrowing.inflated_bound
#print axioms Borrowing.inflated_bound
#check Borrowing.flat_cell
#print axioms Borrowing.flat_cell
#check Borrowing.flat_length
#print axioms Borrowing.flat_length
#check Borrowing.sorted_third
#print axioms Borrowing.sorted_third
#print Borrowing.lagOne
#print axioms Borrowing.lagOne
#print Borrowing.lagTwo
#print axioms Borrowing.lagTwo
#check Borrowing.first_lag
#print axioms Borrowing.first_lag
#check Borrowing.second_lag
#print axioms Borrowing.second_lag
#check Borrowing.raw_double
#print axioms Borrowing.raw_double
#check Borrowing.double_distance
#print axioms Borrowing.double_distance
#print Borrowing.shellValue
#print axioms Borrowing.shellValue
#check Borrowing.shell_value_nonneg
#print axioms Borrowing.shell_value_nonneg
#check Borrowing.shell_scale_pos
#print axioms Borrowing.shell_scale_pos
#check Borrowing.shell_value_bound
#print axioms Borrowing.shell_value_bound
#check Borrowing.shell_ratio
#print axioms Borrowing.shell_ratio
#check Borrowing.shell_step
#print axioms Borrowing.shell_step
#check Borrowing.shell_decreases
#print axioms Borrowing.shell_decreases
#check Borrowing.depth_ordered
#print axioms Borrowing.depth_ordered
#print Borrowing.flattened
#print axioms Borrowing.flattened
#check Borrowing.flat_depth
#print axioms Borrowing.flat_depth
#check Borrowing.flattened_nonneg
#print axioms Borrowing.flattened_nonneg
#check Borrowing.flattened_order
#print axioms Borrowing.flattened_order
#print Borrowing.shellAngle
#print axioms Borrowing.shellAngle
#print Borrowing.shellScale
#print axioms Borrowing.shellScale
#print Borrowing.shellWave
#print axioms Borrowing.shellWave
#check Borrowing.shell_angle_pos
#print axioms Borrowing.shell_angle_pos
#check Borrowing.shell_angle_end
#print axioms Borrowing.shell_angle_end
#check Borrowing.shell_angle_lt
#print axioms Borrowing.shell_angle_lt
#check Borrowing.shell_phase_le
#print axioms Borrowing.shell_phase_le
#check Borrowing.shell_nonneg
#print axioms Borrowing.shell_nonneg
#check Borrowing.shell_zero
#print axioms Borrowing.shell_zero
#check Borrowing.shell_end
#print axioms Borrowing.shell_end
#check Borrowing.shell_symmetry
#print axioms Borrowing.shell_symmetry
#check Borrowing.shell_recurrence
#print axioms Borrowing.shell_recurrence
#check Borrowing.sine_sum_sq
#print axioms Borrowing.sine_sum_sq
#check Borrowing.shell_unit
#print axioms Borrowing.shell_unit
#print Borrowing.shells
#print axioms Borrowing.shells
#print Borrowing.copyError
#print axioms Borrowing.copyError
#check Borrowing.lift_pure
#print axioms Borrowing.lift_pure
#check Borrowing.lift_uniform
#print axioms Borrowing.lift_uniform
#check Borrowing.copy_shift
#print axioms Borrowing.copy_shift
#check Borrowing.square_distance
#print axioms Borrowing.square_distance
#print Borrowing.shiftVariation
#print axioms Borrowing.shiftVariation
#print Borrowing.rankDensity
#print axioms Borrowing.rankDensity
#check Borrowing.lift_difference
#print axioms Borrowing.lift_difference
#check Borrowing.oscillation_copy
#print axioms Borrowing.oscillation_copy
#check Borrowing.signed_increment
#print axioms Borrowing.signed_increment
#check Borrowing.ordered_moment_identity
#print axioms Borrowing.ordered_moment_identity
#check Borrowing.short_identity
#print axioms Borrowing.short_identity
#check Borrowing.short_mismatch
#print axioms Borrowing.short_mismatch
#check Borrowing.short_universal_order
#print axioms Borrowing.short_universal_order
#check Borrowing.same_direction
#print axioms Borrowing.same_direction
#check Borrowing.opposite_gap
#print axioms Borrowing.opposite_gap
#print Borrowing.intervalSigns
#print axioms Borrowing.intervalSigns
#print Borrowing.firstSign
#print axioms Borrowing.firstSign
#check Borrowing.signs_prepend
#print axioms Borrowing.signs_prepend
#check Borrowing.cuts_exist
#print axioms Borrowing.cuts_exist
#print Borrowing.depthCost
#print axioms Borrowing.depthCost
#print Borrowing.allOrdersBudget
#print axioms Borrowing.allOrdersBudget
#check Borrowing.depth_ge
#print axioms Borrowing.depth_ge
#check Borrowing.depth_accuracy
#print axioms Borrowing.depth_accuracy
#check Borrowing.simultaneous
#print axioms Borrowing.simultaneous
#print Borrowing.fullDepth
#print axioms Borrowing.fullDepth
#check Borrowing.universal_order
#print axioms Borrowing.universal_order
#print Borrowing.density
#print axioms Borrowing.density
#print Borrowing.integralLaw
#print axioms Borrowing.integralLaw
#print Borrowing.cosineMoment
#print axioms Borrowing.cosineMoment
#check Borrowing.continuous_density
#print axioms Borrowing.continuous_density
#check Borrowing.total_density
#print axioms Borrowing.total_density
#check Borrowing.cosine_zero
#print axioms Borrowing.cosine_zero
#check Borrowing.polynomial_trig
#print axioms Borrowing.polynomial_trig
#check Borrowing.primitive_density
#print axioms Borrowing.primitive_density
#check Borrowing.cosine_recurrence
#print axioms Borrowing.cosine_recurrence
#check Borrowing.cosine_limits
#print axioms Borrowing.cosine_limits
#check Borrowing.count_steps
#print axioms Borrowing.count_steps
#check Borrowing.short_steps
#print axioms Borrowing.short_steps
#check Borrowing.long_steps
#print axioms Borrowing.long_steps
#check Borrowing.phase_change
#print axioms Borrowing.phase_change
#check Borrowing.smooth_cell
#print axioms Borrowing.smooth_cell
#check Borrowing.smooth_freeze
#print axioms Borrowing.smooth_freeze
#check Borrowing.smooth_clip
#print axioms Borrowing.smooth_clip
#check Borrowing.slope_comparison
#print axioms Borrowing.slope_comparison
#check Borrowing.phase_square
#print axioms Borrowing.phase_square
#check Borrowing.smooth_increment
#print axioms Borrowing.smooth_increment
#check Borrowing.smooth_atom
#print axioms Borrowing.smooth_atom
#check Borrowing.smooth_product
#print axioms Borrowing.smooth_product
#check Borrowing.smooth_difference
#print axioms Borrowing.smooth_difference
#print Borrowing.variation
#print axioms Borrowing.variation
#print Borrowing.smoothRank
#print axioms Borrowing.smoothRank
#check Borrowing.variation_nonneg
#print axioms Borrowing.variation_nonneg
#check Borrowing.variation_symm
#print axioms Borrowing.variation_symm
#check Borrowing.variation_triangle
#print axioms Borrowing.variation_triangle
#check Borrowing.smooth_integrable
#print axioms Borrowing.smooth_integrable
#check Borrowing.smooth_total
#print axioms Borrowing.smooth_total
#check Borrowing.smooth_nonneg
#print axioms Borrowing.smooth_nonneg
#check Borrowing.smooth_flip
#print axioms Borrowing.smooth_flip
#check Borrowing.pointwise_smoothed
#print axioms Borrowing.pointwise_smoothed
#check Borrowing.smoothing_bound
#print axioms Borrowing.smoothing_bound
#check Borrowing.permutation_overlap
#print axioms Borrowing.permutation_overlap
#check Borrowing.sorting_overlap
#print axioms Borrowing.sorting_overlap
#check Borrowing.sorting_contraction
#print axioms Borrowing.sorting_contraction
#check Borrowing.continuous_sorted
#print axioms Borrowing.continuous_sorted
#print Borrowing.twoProb
#print axioms Borrowing.twoProb
#print Borrowing.fair
#print axioms Borrowing.fair
#print Borrowing.splitPair
#print axioms Borrowing.splitPair
#check Borrowing.fair_value
#print axioms Borrowing.fair_value
#print Borrowing.twin
#print axioms Borrowing.twin
#check Borrowing.continuous_twin
#print axioms Borrowing.continuous_twin
#check Borrowing.fixed_block
#print axioms Borrowing.fixed_block
#print Borrowing.binaryCharge
#print axioms Borrowing.binaryCharge
#check Borrowing.fixed_charge
#print axioms Borrowing.fixed_charge
#check Borrowing.charged
#print axioms Borrowing.charged
#check Borrowing.charge_lower
#print axioms Borrowing.charge_lower
#check Borrowing.split_positive
#print axioms Borrowing.split_positive
#print Borrowing.schmidt
#print axioms Borrowing.schmidt
#check Borrowing.inner_scaled
#print axioms Borrowing.inner_scaled
#check Borrowing.inner_schmidt
#print axioms Borrowing.inner_schmidt
#check Borrowing.inner_aligned
#print axioms Borrowing.inner_aligned
#check Borrowing.schmidt_unit
#print axioms Borrowing.schmidt_unit
#print Borrowing.capacity
#print axioms Borrowing.capacity
#check Borrowing.capacity_admissible
#print axioms Borrowing.capacity_admissible
#check Borrowing.schmidt_bound
#print axioms Borrowing.schmidt_bound
#check Borrowing.realize_frame
#print axioms Borrowing.realize_frame
#check Borrowing.sorted_frame
#print axioms Borrowing.sorted_frame
#check Borrowing.volume_cell
#print axioms Borrowing.volume_cell
#check Borrowing.cell_measurable
#print axioms Borrowing.cell_measurable
#check Borrowing.cell_integrable
#print axioms Borrowing.cell_integrable
#check Borrowing.step_integrable
#print axioms Borrowing.step_integrable
#check Borrowing.step_measurable
#print axioms Borrowing.step_measurable
#check Borrowing.step_total
#print axioms Borrowing.step_total
#check Borrowing.step_positive_total
#print axioms Borrowing.step_positive_total
#print Borrowing.logLift
#print axioms Borrowing.logLift
#check Borrowing.lift_measurable
#print axioms Borrowing.lift_measurable
#check Borrowing.lift_sq
#print axioms Borrowing.lift_sq
#check Borrowing.lift_integrable
#print axioms Borrowing.lift_integrable
#check Borrowing.lift_total
#print axioms Borrowing.lift_total
#check Borrowing.lift_sub
#print axioms Borrowing.lift_sub
#check Borrowing.scaled_copy
#print axioms Borrowing.scaled_copy
#print Borrowing.profileLoss
#print axioms Borrowing.profileLoss
#check Borrowing.three_losses
#print axioms Borrowing.three_losses
#check Borrowing.strong_shift_estimate
#print axioms Borrowing.strong_shift_estimate
#check Borrowing.copies_of_strong
#print axioms Borrowing.copies_of_strong
#print Borrowing.suppSize
#print axioms Borrowing.suppSize
#print Borrowing.rootSum
#print axioms Borrowing.rootSum
#print Borrowing.flag
#print axioms Borrowing.flag
#check Borrowing.rootSum_pure
#print axioms Borrowing.rootSum_pure
#check Borrowing.rootSum_ge_one
#print axioms Borrowing.rootSum_ge_one
#check Borrowing.Catalyst.mass
#print axioms Borrowing.Catalyst.mass
#check Borrowing.support_bound
#print axioms Borrowing.support_bound
#check Borrowing.borrowing_obstruction
#print axioms Borrowing.borrowing_obstruction
#check Borrowing.optimal_obstruction
#print axioms Borrowing.optimal_obstruction
#print Borrowing.surfaceArea
#print axioms Borrowing.surfaceArea
#check Borrowing.fiber_reduction
#print axioms Borrowing.fiber_reduction
#check Borrowing.graph_reduction
#print axioms Borrowing.graph_reduction
#check Borrowing.nef_after
#print axioms Borrowing.nef_after
#check Borrowing.kernel_comparison
#print axioms Borrowing.kernel_comparison
#check Borrowing.area_witness
#print axioms Borrowing.area_witness
#print Borrowing.baseArea
#print axioms Borrowing.baseArea
#print Borrowing.equalArea
#print axioms Borrowing.equalArea
#print Borrowing.mixedArea
#print axioms Borrowing.mixedArea
#check Borrowing.area_order
#print axioms Borrowing.area_order
#print Borrowing.rankExcess
#print axioms Borrowing.rankExcess
#check Borrowing.excess_positive_box
#print axioms Borrowing.excess_positive_box
#check Borrowing.excess_example
#print axioms Borrowing.excess_example
#check Borrowing.expected_strict
#print axioms Borrowing.expected_strict
#check Borrowing.table_cluster
#print axioms Borrowing.table_cluster
#check Borrowing.cluster_equality
#print axioms Borrowing.cluster_equality
#check Borrowing.cluster_replication
#print axioms Borrowing.cluster_replication
#check Borrowing.populated_branch
#print axioms Borrowing.populated_branch
#check Borrowing.sorted_tail
#print axioms Borrowing.sorted_tail
#check Borrowing.tail_le_card
#print axioms Borrowing.tail_le_card
#print Borrowing.rate
#print axioms Borrowing.rate
#print Borrowing.coefficient
#print axioms Borrowing.coefficient
#print Borrowing.clip
#print axioms Borrowing.clip
#print Borrowing.phase
#print axioms Borrowing.phase
#print Borrowing.test
#print axioms Borrowing.test
#print Borrowing.secant
#print axioms Borrowing.secant
#check Borrowing.rate_pos
#print axioms Borrowing.rate_pos
#check Borrowing.rate_pi
#print axioms Borrowing.rate_pi
#check Borrowing.coefficient_pos
#print axioms Borrowing.coefficient_pos
#check Borrowing.coefficient_bound
#print axioms Borrowing.coefficient_bound
#check Borrowing.coefficient_loss
#print axioms Borrowing.coefficient_loss
#check Borrowing.phase_bound
#print axioms Borrowing.phase_bound
#check Borrowing.cos_margin
#print axioms Borrowing.cos_margin
#check Borrowing.cos_phase_pos
#print axioms Borrowing.cos_phase_pos
#check Borrowing.secant_bounds
#print axioms Borrowing.secant_bounds
#check Borrowing.secant_pos
#print axioms Borrowing.secant_pos
#check Borrowing.test_bounds
#print axioms Borrowing.test_bounds
#check Borrowing.secant_identity
#print axioms Borrowing.secant_identity
#check Borrowing.phase_sub
#print axioms Borrowing.phase_sub
#check Borrowing.phase_lipschitz
#print axioms Borrowing.phase_lipschitz
#check Borrowing.test_difference
#print axioms Borrowing.test_difference
#check Borrowing.secant_difference
#print axioms Borrowing.secant_difference
#check Borrowing.difference_bound
#print axioms Borrowing.difference_bound
#check Borrowing.test_lipschitz
#print axioms Borrowing.test_lipschitz
#check Borrowing.secant_lipschitz
#print axioms Borrowing.secant_lipschitz
#print Borrowing.tent
#print axioms Borrowing.tent
#print Borrowing.tentArea
#print axioms Borrowing.tentArea
#print Borrowing.tentKernel
#print axioms Borrowing.tentKernel
#check Borrowing.tent_continuous
#print axioms Borrowing.tent_continuous
#check Borrowing.tent_nonneg
#print axioms Borrowing.tent_nonneg
#check Borrowing.tent_zero
#print axioms Borrowing.tent_zero
#check Borrowing.tent_compact
#print axioms Borrowing.tent_compact
#check Borrowing.integrable_tent
#print axioms Borrowing.integrable_tent
#check Borrowing.tent_positive
#print axioms Borrowing.tent_positive
#check Borrowing.kernel_nonnegative
#print axioms Borrowing.kernel_nonnegative
#check Borrowing.kernel_off
#print axioms Borrowing.kernel_off
#check Borrowing.kernel_continuous
#print axioms Borrowing.kernel_continuous
#check Borrowing.kernel_integrable
#print axioms Borrowing.kernel_integrable
#check Borrowing.kernel_unit
#print axioms Borrowing.kernel_unit
#check Borrowing.kernel_bound
#print axioms Borrowing.kernel_bound
#check Borrowing.kernel_movement
#print axioms Borrowing.kernel_movement
#check Borrowing.lower_half
#print axioms Borrowing.lower_half
#check Borrowing.upper_half
#print axioms Borrowing.upper_half
#check Borrowing.binary_level
#print axioms Borrowing.binary_level
#check Borrowing.lower_total
#print axioms Borrowing.lower_total
#check Borrowing.upper_total
#print axioms Borrowing.upper_total
#check Borrowing.third_level
#print axioms Borrowing.third_level
#check Borrowing.third_first
#print axioms Borrowing.third_first
#check Borrowing.raw_third
#print axioms Borrowing.raw_third
#print Borrowing.hits
#print axioms Borrowing.hits
#check Borrowing.hits_card
#print axioms Borrowing.hits_card
#check Borrowing.hits_rank
#print axioms Borrowing.hits_rank
#check Borrowing.floor_count
#print axioms Borrowing.floor_count
#print Borrowing.branchCount
#print axioms Borrowing.branchCount
#check Borrowing.if_active
#print axioms Borrowing.if_active
#check Borrowing.if_absent
#print axioms Borrowing.if_absent
#check Borrowing.if_zero
#print axioms Borrowing.if_zero
#check Borrowing.count_nonneg
#print axioms Borrowing.count_nonneg
#check Borrowing.count_le_size
#print axioms Borrowing.count_le_size
#print Borrowing.productCount
#print axioms Borrowing.productCount
#check Borrowing.count_rank
#print axioms Borrowing.count_rank
#check Borrowing.branch_peak
#print axioms Borrowing.branch_peak
#check Borrowing.cell_lower
#print axioms Borrowing.cell_lower
#check Borrowing.high_origin
#print axioms Borrowing.high_origin
#check Borrowing.sine_origin
#print axioms Borrowing.sine_origin
#check Borrowing.sine_slower
#print axioms Borrowing.sine_slower
#check Borrowing.exact_sine_pair
#print axioms Borrowing.exact_sine_pair
#print Borrowing.coupledDifference
#print axioms Borrowing.coupledDifference
#check Borrowing.interval_matching
#print axioms Borrowing.interval_matching
#check Borrowing.cells_bound
#print axioms Borrowing.cells_bound
#check Borrowing.replacement
#print axioms Borrowing.replacement
#check Borrowing.finite_transport
#print axioms Borrowing.finite_transport
#print Borrowing.treeForm
#print axioms Borrowing.treeForm
#print Borrowing.levelRadius
#print axioms Borrowing.levelRadius
#check Borrowing.level_radius_sq
#print axioms Borrowing.level_radius_sq
#check Borrowing.unit_range
#print axioms Borrowing.unit_range
#check Borrowing.level_radius_unit
#print axioms Borrowing.level_radius_unit
#check Borrowing.raw_to_levels
#print axioms Borrowing.raw_to_levels
#check Borrowing.tree_abs
#print axioms Borrowing.tree_abs
#print Borrowing.levelList
#print axioms Borrowing.levelList
#check Borrowing.radial_at
#print axioms Borrowing.radial_at
#check Borrowing.radial_root
#print axioms Borrowing.radial_root
#check Borrowing.radial_mass
#print axioms Borrowing.radial_mass
#check Borrowing.radial_unit
#print axioms Borrowing.radial_unit
#check Borrowing.radial_edge
#print axioms Borrowing.radial_edge
#check Borrowing.radial_form
#print axioms Borrowing.radial_form
#check Borrowing.logarithm_independence
#print axioms Borrowing.logarithm_independence
#check Borrowing.real_generator
#print axioms Borrowing.real_generator
#check Borrowing.two_logs_dense
#print axioms Borrowing.two_logs_dense
#print Borrowing.stableShifts
#print axioms Borrowing.stableShifts
#check Borrowing.stable_copy
#print axioms Borrowing.stable_copy
#check Borrowing.vanishing_copy
#print axioms Borrowing.vanishing_copy
#print Borrowing.budget
#print axioms Borrowing.budget
#check Borrowing.budget_nonneg
#print axioms Borrowing.budget_nonneg
#check Borrowing.best_nonneg
#print axioms Borrowing.best_nonneg
#check Borrowing.optimal_lower
#print axioms Borrowing.optimal_lower
#check Borrowing.uniform_entropy_estimate
#print axioms Borrowing.uniform_entropy_estimate
#check Borrowing.borrowing_estimate
#print axioms Borrowing.borrowing_estimate
#check Borrowing.log_rank_limit
#print axioms Borrowing.log_rank_limit
#check Borrowing.error_limit
#print axioms Borrowing.error_limit
#check Borrowing.from_bounds
#print axioms Borrowing.from_bounds
#check Borrowing.entropy_limits
#print axioms Borrowing.entropy_limits
#check Borrowing.borrowing_limits
#print axioms Borrowing.borrowing_limits
#print Borrowing.extended
#print axioms Borrowing.extended
#check Borrowing.extended_at
#print axioms Borrowing.extended_at
#check Borrowing.extended_off
#print axioms Borrowing.extended_off
#check Borrowing.extended_monotone
#print axioms Borrowing.extended_monotone
#check Borrowing.extended_sum
#print axioms Borrowing.extended_sum
#check Borrowing.branch_pure
#print axioms Borrowing.branch_pure
#check Borrowing.branch_uniform
#print axioms Borrowing.branch_uniform
#check Borrowing.expanded_uniform
#print axioms Borrowing.expanded_uniform
#check Borrowing.expanded_pure
#print axioms Borrowing.expanded_pure
#print Borrowing.gap
#print axioms Borrowing.gap
#check Borrowing.gap_nonneg
#print axioms Borrowing.gap_nonneg
#check Borrowing.gap_le_card
#print axioms Borrowing.gap_le_card
#check Borrowing.gap_le_log
#print axioms Borrowing.gap_le_log
#check Borrowing.gap_pure
#print axioms Borrowing.gap_pure
#check Borrowing.difference_length
#print axioms Borrowing.difference_length
#check Borrowing.upper_before_scaling
#print axioms Borrowing.upper_before_scaling
#print Borrowing.upperBudget
#print axioms Borrowing.upperBudget
#check Borrowing.upper_budget_nonneg
#print axioms Borrowing.upper_budget_nonneg
#check Borrowing.large_rank
#print axioms Borrowing.large_rank
#check Borrowing.entropy_upper
#print axioms Borrowing.entropy_upper
#print Borrowing.signedRate
#print axioms Borrowing.signedRate
#check Borrowing.abs_signed
#print axioms Borrowing.abs_signed
#print Borrowing.drift
#print axioms Borrowing.drift
#check Borrowing.drift_freeze
#print axioms Borrowing.drift_freeze
#check Borrowing.signed_product
#print axioms Borrowing.signed_product
#print Borrowing.wave
#print axioms Borrowing.wave
#print Borrowing.slope
#print axioms Borrowing.slope
#print Borrowing.sample
#print axioms Borrowing.sample
#print Borrowing.frequency
#print axioms Borrowing.frequency
#print Borrowing.raw
#print axioms Borrowing.raw
#check Borrowing.wave_diff
#print axioms Borrowing.wave_diff
#check Borrowing.wave_nonneg
#print axioms Borrowing.wave_nonneg
#check Borrowing.wave_left
#print axioms Borrowing.wave_left
#check Borrowing.wave_right
#print axioms Borrowing.wave_right
#check Borrowing.slope_bound
#print axioms Borrowing.slope_bound
#check Borrowing.sin_remainder
#print axioms Borrowing.sin_remainder
#check Borrowing.cos_remainder
#print axioms Borrowing.cos_remainder
#check Borrowing.translated_wave
#print axioms Borrowing.translated_wave
#check Borrowing.translated_square
#print axioms Borrowing.translated_square
#check Borrowing.sin_chord
#print axioms Borrowing.sin_chord
#check Borrowing.sample_antitone
#print axioms Borrowing.sample_antitone
#print Borrowing.logMassAverage
#print axioms Borrowing.logMassAverage
#check Borrowing.move_location
#print axioms Borrowing.move_location
#check Borrowing.approximate_location
#print axioms Borrowing.approximate_location
#check Borrowing.weak_log_mass
#print axioms Borrowing.weak_log_mass
#check Borrowing.weighted_step
#print axioms Borrowing.weighted_step
#check Borrowing.cell_test_integrable
#print axioms Borrowing.cell_test_integrable
#check Borrowing.weighted_rank
#print axioms Borrowing.weighted_rank
