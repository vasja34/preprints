module
import FeedbackLoss

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print FeedbackLoss.Table
#print axioms FeedbackLoss.Table
#check FeedbackLoss.adjustable_loss
#print axioms FeedbackLoss.adjustable_loss
#check FeedbackLoss.balanced_edges
#print axioms FeedbackLoss.balanced_edges
#check FeedbackLoss.base_law
#print axioms FeedbackLoss.base_law
#check FeedbackLoss.bin_estimate
#print axioms FeedbackLoss.bin_estimate
#check FeedbackLoss.both_edges
#print axioms FeedbackLoss.both_edges
#check FeedbackLoss.branch_cost
#print axioms FeedbackLoss.branch_cost
#check FeedbackLoss.branch_density
#print axioms FeedbackLoss.branch_density
#print FeedbackLoss.calibrated
#print axioms FeedbackLoss.calibrated
#check FeedbackLoss.ceiling
#print axioms FeedbackLoss.ceiling
#check FeedbackLoss.clipped_error
#print axioms FeedbackLoss.clipped_error
#check FeedbackLoss.contact_slopes
#print axioms FeedbackLoss.contact_slopes
#check FeedbackLoss.core_floor
#print axioms FeedbackLoss.core_floor
#print FeedbackLoss.core_mass
#print axioms FeedbackLoss.core_mass
#print FeedbackLoss.corner_relation
#print axioms FeedbackLoss.corner_relation
#check FeedbackLoss.corner_reverse
#print axioms FeedbackLoss.corner_reverse
#print FeedbackLoss.count
#print axioms FeedbackLoss.count
#print FeedbackLoss.credit
#print axioms FeedbackLoss.credit
#print FeedbackLoss.cross
#print axioms FeedbackLoss.cross
#check FeedbackLoss.cross_sign
#print axioms FeedbackLoss.cross_sign
#check FeedbackLoss.crossing_mass
#print axioms FeedbackLoss.crossing_mass
#check FeedbackLoss.crossing_negative
#print axioms FeedbackLoss.crossing_negative
#check FeedbackLoss.cut_loss
#print axioms FeedbackLoss.cut_loss
#check FeedbackLoss.deck_drift
#print axioms FeedbackLoss.deck_drift
#check FeedbackLoss.deck_law
#print axioms FeedbackLoss.deck_law
#check FeedbackLoss.deck_prefix
#print axioms FeedbackLoss.deck_prefix
#check FeedbackLoss.deficit_nonneg
#print axioms FeedbackLoss.deficit_nonneg
#print FeedbackLoss.diagonal
#print axioms FeedbackLoss.diagonal
#check FeedbackLoss.distance_norm
#print axioms FeedbackLoss.distance_norm
#check FeedbackLoss.distance_repair
#print axioms FeedbackLoss.distance_repair
#print FeedbackLoss.drift
#print axioms FeedbackLoss.drift
#check FeedbackLoss.drift_nonneg
#print axioms FeedbackLoss.drift_nonneg
#check FeedbackLoss.dual_step
#print axioms FeedbackLoss.dual_step
#check FeedbackLoss.equalities
#print axioms FeedbackLoss.equalities
#check FeedbackLoss.exchange_identity
#print axioms FeedbackLoss.exchange_identity
#print FeedbackLoss.extreme
#print axioms FeedbackLoss.extreme
#check FeedbackLoss.fixed_coefficient
#print axioms FeedbackLoss.fixed_coefficient
#check FeedbackLoss.flow_period
#print axioms FeedbackLoss.flow_period
#check FeedbackLoss.forced_table
#print axioms FeedbackLoss.forced_table
#check FeedbackLoss.graph_overlap
#print axioms FeedbackLoss.graph_overlap
#check FeedbackLoss.half_price
#print axioms FeedbackLoss.half_price
#check FeedbackLoss.half_sign
#print axioms FeedbackLoss.half_sign
#check FeedbackLoss.interior_distance
#print axioms FeedbackLoss.interior_distance
#check FeedbackLoss.layer_exact
#print axioms FeedbackLoss.layer_exact
#check FeedbackLoss.limit_support
#print axioms FeedbackLoss.limit_support
#check FeedbackLoss.linear_gate
#print axioms FeedbackLoss.linear_gate
#check FeedbackLoss.marked_interval
#print axioms FeedbackLoss.marked_interval
#check FeedbackLoss.mass_bound
#print axioms FeedbackLoss.mass_bound
#print FeedbackLoss.mix
#print axioms FeedbackLoss.mix
#check FeedbackLoss.mix_credit
#print axioms FeedbackLoss.mix_credit
#check FeedbackLoss.mix_drift
#print axioms FeedbackLoss.mix_drift
#check FeedbackLoss.mix_law
#print axioms FeedbackLoss.mix_law
#check FeedbackLoss.mix_prefix
#print axioms FeedbackLoss.mix_prefix
#check FeedbackLoss.monotone_step
#print axioms FeedbackLoss.monotone_step
#check FeedbackLoss.no_corners
#print axioms FeedbackLoss.no_corners
#check FeedbackLoss.no_mixing
#print axioms FeedbackLoss.no_mixing
#check FeedbackLoss.opposite_inner
#print axioms FeedbackLoss.opposite_inner
#check FeedbackLoss.pair_credit
#print axioms FeedbackLoss.pair_credit
#check FeedbackLoss.pair_obstruction
#print axioms FeedbackLoss.pair_obstruction
#check FeedbackLoss.prefix_of_gate
#print axioms FeedbackLoss.prefix_of_gate
#print FeedbackLoss.prefixes
#print axioms FeedbackLoss.prefixes
#check FeedbackLoss.quotient_linear
#print axioms FeedbackLoss.quotient_linear
#check FeedbackLoss.reduction_limit
#print axioms FeedbackLoss.reduction_limit
#check FeedbackLoss.repaired_limit
#print axioms FeedbackLoss.repaired_limit
#check FeedbackLoss.repaired_partial
#print axioms FeedbackLoss.repaired_partial
#check FeedbackLoss.representative
#print axioms FeedbackLoss.representative
#check FeedbackLoss.reverse_law
#print axioms FeedbackLoss.reverse_law
#print FeedbackLoss.reversed
#print axioms FeedbackLoss.reversed
#check FeedbackLoss.row_center
#print axioms FeedbackLoss.row_center
#check FeedbackLoss.scalar_interval
#print axioms FeedbackLoss.scalar_interval
#check FeedbackLoss.scaled_noise
#print axioms FeedbackLoss.scaled_noise
#print FeedbackLoss.score
#print axioms FeedbackLoss.score
#check FeedbackLoss.sign_minorant
#print axioms FeedbackLoss.sign_minorant
#check FeedbackLoss.signed_cancel
#print axioms FeedbackLoss.signed_cancel
#check FeedbackLoss.sorted_loss
#print axioms FeedbackLoss.sorted_loss
#check FeedbackLoss.squeeze_cost
#print axioms FeedbackLoss.squeeze_cost
#check FeedbackLoss.stable_mass
#print axioms FeedbackLoss.stable_mass
#check FeedbackLoss.tail_contact
#print axioms FeedbackLoss.tail_contact
#check FeedbackLoss.triangle
#print axioms FeedbackLoss.triangle
#check FeedbackLoss.two_branches
#print axioms FeedbackLoss.two_branches
#check FeedbackLoss.two_moment
#print axioms FeedbackLoss.two_moment
#check FeedbackLoss.unique_cell
#print axioms FeedbackLoss.unique_cell
#check FeedbackLoss.zero_credits
#print axioms FeedbackLoss.zero_credits
