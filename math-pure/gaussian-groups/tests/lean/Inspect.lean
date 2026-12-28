module
import GaussianGroups

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print GaussianGroups.Paid
#print axioms GaussianGroups.Paid
#print GaussianGroups.TreeRoot
#print axioms GaussianGroups.TreeRoot
#print GaussianGroups.above
#print axioms GaussianGroups.above
#check GaussianGroups.above_iff
#print axioms GaussianGroups.above_iff
#print GaussianGroups.active
#print axioms GaussianGroups.active
#check GaussianGroups.active_iff
#print axioms GaussianGroups.active_iff
#print GaussianGroups.addCuts
#print axioms GaussianGroups.addCuts
#check GaussianGroups.add_mono
#print axioms GaussianGroups.add_mono
#check GaussianGroups.all_orders
#print axioms GaussianGroups.all_orders
#check GaussianGroups.at_node
#print axioms GaussianGroups.at_node
#print GaussianGroups.atom
#print axioms GaussianGroups.atom
#check GaussianGroups.bill
#print axioms GaussianGroups.bill
#check GaussianGroups.bill_nonneg
#print axioms GaussianGroups.bill_nonneg
#check GaussianGroups.binary_moments
#print axioms GaussianGroups.binary_moments
#check GaussianGroups.block_distance
#print axioms GaussianGroups.block_distance
#check GaussianGroups.block_limit
#print axioms GaussianGroups.block_limit
#print GaussianGroups.bonf
#print axioms GaussianGroups.bonf
#check GaussianGroups.circuit_upper
#print axioms GaussianGroups.circuit_upper
#check GaussianGroups.close_count
#print axioms GaussianGroups.close_count
#check GaussianGroups.comparison_bound
#print axioms GaussianGroups.comparison_bound
#check GaussianGroups.coordinate_cap
#print axioms GaussianGroups.coordinate_cap
#check GaussianGroups.crossing
#print axioms GaussianGroups.crossing
#print GaussianGroups.density
#print axioms GaussianGroups.density
#check GaussianGroups.density_decreasing
#print axioms GaussianGroups.density_decreasing
#check GaussianGroups.density_integrable
#print axioms GaussianGroups.density_integrable
#check GaussianGroups.density_nonneg
#print axioms GaussianGroups.density_nonneg
#check GaussianGroups.density_shift
#print axioms GaussianGroups.density_shift
#check GaussianGroups.disjoint_groups
#print axioms GaussianGroups.disjoint_groups
#check GaussianGroups.distance_from_ranks
#print axioms GaussianGroups.distance_from_ranks
#check GaussianGroups.early_support
#print axioms GaussianGroups.early_support
#check GaussianGroups.endpoint_bound
#print axioms GaussianGroups.endpoint_bound
#check GaussianGroups.endpoint_masses
#print axioms GaussianGroups.endpoint_masses
#check GaussianGroups.exact_remainder
#print axioms GaussianGroups.exact_remainder
#check GaussianGroups.far_count
#print axioms GaussianGroups.far_count
#check GaussianGroups.finite_scalar
#print axioms GaussianGroups.finite_scalar
#check GaussianGroups.impose_all
#print axioms GaussianGroups.impose_all
#check GaussianGroups.independent_spans
#print axioms GaussianGroups.independent_spans
#check GaussianGroups.integrate_pair
#print axioms GaussianGroups.integrate_pair
#check GaussianGroups.late_support
#print axioms GaussianGroups.late_support
#check GaussianGroups.leaf_paid
#print axioms GaussianGroups.leaf_paid
#check GaussianGroups.line_below
#print axioms GaussianGroups.line_below
#print GaussianGroups.localSplitting
#print axioms GaussianGroups.localSplitting
#check GaussianGroups.merge_paid
#print axioms GaussianGroups.merge_paid
#check GaussianGroups.merge_size
#print axioms GaussianGroups.merge_size
#print GaussianGroups.missed
#print axioms GaussianGroups.missed
#check GaussianGroups.missed_nonnegative
#print axioms GaussianGroups.missed_nonnegative
#check GaussianGroups.missed_subspace
#print axioms GaussianGroups.missed_subspace
#print GaussianGroups.move
#print axioms GaussianGroups.move
#print GaussianGroups.named
#print axioms GaussianGroups.named
#check GaussianGroups.named_add
#print axioms GaussianGroups.named_add
#check GaussianGroups.named_mono
#print axioms GaussianGroups.named_mono
#print GaussianGroups.pairIntegrand
#print axioms GaussianGroups.pairIntegrand
#check GaussianGroups.pair_bound
#print axioms GaussianGroups.pair_bound
#check GaussianGroups.pair_integrand_bound
#print axioms GaussianGroups.pair_integrand_bound
#check GaussianGroups.positive_scale
#print axioms GaussianGroups.positive_scale
#check GaussianGroups.power_lower
#print axioms GaussianGroups.power_lower
#check GaussianGroups.raise_to_blocks
#print axioms GaussianGroups.raise_to_blocks
#check GaussianGroups.read_shift
#print axioms GaussianGroups.read_shift
#check GaussianGroups.reduction_limit
#print axioms GaussianGroups.reduction_limit
#check GaussianGroups.reference_rank
#print axioms GaussianGroups.reference_rank
#print GaussianGroups.remainder
#print axioms GaussianGroups.remainder
#check GaussianGroups.remainder_bounds
#print axioms GaussianGroups.remainder_bounds
#check GaussianGroups.replace_cuts
#print axioms GaussianGroups.replace_cuts
#check GaussianGroups.rho_difference
#print axioms GaussianGroups.rho_difference
#check GaussianGroups.root_le_shift
#print axioms GaussianGroups.root_le_shift
#check GaussianGroups.select_threshold
#print axioms GaussianGroups.select_threshold
#check GaussianGroups.shift_density
#print axioms GaussianGroups.shift_density
#check GaussianGroups.shifted_comparison
#print axioms GaussianGroups.shifted_comparison
#check GaussianGroups.shifted_width
#print axioms GaussianGroups.shifted_width
#check GaussianGroups.small_radius_gap
#print axioms GaussianGroups.small_radius_gap
#check GaussianGroups.sparse_sum
#print axioms GaussianGroups.sparse_sum
#print GaussianGroups.squareDistance
#print axioms GaussianGroups.squareDistance
#print GaussianGroups.tail
#print axioms GaussianGroups.tail
#check GaussianGroups.tail_measurable
#print axioms GaussianGroups.tail_measurable
#check GaussianGroups.tail_nonneg
#print axioms GaussianGroups.tail_nonneg
#check GaussianGroups.tail_reverse
#print axioms GaussianGroups.tail_reverse
#check GaussianGroups.tail_shift
#print axioms GaussianGroups.tail_shift
#check GaussianGroups.threshold_covered
#print axioms GaussianGroups.threshold_covered
#check GaussianGroups.trace_cap
#print axioms GaussianGroups.trace_cap
#check GaussianGroups.tree_certificate
#print axioms GaussianGroups.tree_certificate
#check GaussianGroups.tree_minimum
#print axioms GaussianGroups.tree_minimum
#check GaussianGroups.tree_scale
#print axioms GaussianGroups.tree_scale
#print GaussianGroups.trim
#print axioms GaussianGroups.trim
#check GaussianGroups.trim_above
#print axioms GaussianGroups.trim_above
#check GaussianGroups.trim_bounds
#print axioms GaussianGroups.trim_bounds
#check GaussianGroups.trim_budget
#print axioms GaussianGroups.trim_budget
#check GaussianGroups.two_sided
#print axioms GaussianGroups.two_sided
#check GaussianGroups.uniform_envelope
#print axioms GaussianGroups.uniform_envelope
#check GaussianGroups.width_below
#print axioms GaussianGroups.width_below
#check GaussianGroups.zero_count
#print axioms GaussianGroups.zero_count
#check GaussianGroups.zero_interval
#print axioms GaussianGroups.zero_interval
