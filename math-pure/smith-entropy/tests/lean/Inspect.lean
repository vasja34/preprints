module
import SmithEntropy

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#check SmithEntropy.Layers.strict_step
#print axioms SmithEntropy.Layers.strict_step
#check SmithEntropy.Layers.bounded_search
#print axioms SmithEntropy.Layers.bounded_search
#check SmithEntropy.Layers.adaptive_optimum
#print axioms SmithEntropy.Layers.adaptive_optimum
#print SmithEntropy.Gluing.Uniform
#print axioms SmithEntropy.Gluing.Uniform
#check SmithEntropy.Gluing.by_steps
#print axioms SmithEntropy.Gluing.by_steps
#check SmithEntropy.Gluing.pay_all
#print axioms SmithEntropy.Gluing.pay_all
#check SmithEntropy.Gluing.accepts
#print axioms SmithEntropy.Gluing.accepts
#check SmithEntropy.ArithmeticTest.same_transport
#print axioms SmithEntropy.ArithmeticTest.same_transport
#check SmithEntropy.ArithmeticTest.same_price
#print axioms SmithEntropy.ArithmeticTest.same_price
#print SmithEntropy.ArithmeticTest.stages
#print axioms SmithEntropy.ArithmeticTest.stages
#print SmithEntropy.ArithmeticTest.diagonalCost
#print axioms SmithEntropy.ArithmeticTest.diagonalCost
#check SmithEntropy.ArithmeticTest.actual
#print axioms SmithEntropy.ArithmeticTest.actual
#print SmithEntropy.ArithmeticTest.object
#print axioms SmithEntropy.ArithmeticTest.object
#check SmithEntropy.ArithmeticTest.on_witness
#print axioms SmithEntropy.ArithmeticTest.on_witness
#check SmithEntropy.ArithmeticTest.matching_pair
#print axioms SmithEntropy.ArithmeticTest.matching_pair
#print SmithEntropy.cap
#print axioms SmithEntropy.cap
#check SmithEntropy.log_amount
#print axioms SmithEntropy.log_amount
#check SmithEntropy.below_cap
#print axioms SmithEntropy.below_cap
#check SmithEntropy.cap_pos
#print axioms SmithEntropy.cap_pos
#check SmithEntropy.cap_equal
#print axioms SmithEntropy.cap_equal
#check SmithEntropy.Gluing.integer_criterion
#print axioms SmithEntropy.Gluing.integer_criterion
#print SmithEntropy.Layers.Certifies
#print axioms SmithEntropy.Layers.Certifies
#print SmithEntropy.Layers.certificate
#print axioms SmithEntropy.Layers.certificate
#check SmithEntropy.Layers.Valid.corner_in
#print axioms SmithEntropy.Layers.Valid.corner_in
#check SmithEntropy.Layers.Valid.obligatory
#print axioms SmithEntropy.Layers.Valid.obligatory
#check SmithEntropy.Layers.Valid.forced_floor
#print axioms SmithEntropy.Layers.Valid.forced_floor
#check SmithEntropy.Layers.affordable_growth
#print axioms SmithEntropy.Layers.affordable_growth
#check SmithEntropy.Layers.Valid.certificate_iff
#print axioms SmithEntropy.Layers.Valid.certificate_iff
#check SmithEntropy.Layers.least_certificate
#print axioms SmithEntropy.Layers.least_certificate
#check SmithEntropy.Layers.rearrange
#print axioms SmithEntropy.Layers.rearrange
#check SmithEntropy.Layers.classified
#print axioms SmithEntropy.Layers.classified
#check SmithEntropy.Layers.smith
#print axioms SmithEntropy.Layers.smith
#check SmithEntropy.Layers.adaptive
#print axioms SmithEntropy.Layers.adaptive
#check SmithEntropy.Layers.fixed
#print axioms SmithEntropy.Layers.fixed
#print SmithEntropy.Full
#print axioms SmithEntropy.Full
#print SmithEntropy.ambientFlag
#print axioms SmithEntropy.ambientFlag
#check SmithEntropy.mem_ambient
#print axioms SmithEntropy.mem_ambient
#print SmithEntropy.column
#print axioms SmithEntropy.column
#check SmithEntropy.split_den
#print axioms SmithEntropy.split_den
#check SmithEntropy.into_next
#print axioms SmithEntropy.into_next
#check SmithEntropy.split_step
#print axioms SmithEntropy.split_step
#check SmithEntropy.in_lattice
#print axioms SmithEntropy.in_lattice
#check SmithEntropy.Index.square
#print axioms SmithEntropy.Index.square
#check SmithEntropy.present
#print axioms SmithEntropy.present
#print SmithEntropy.Layers.ceiling
#print axioms SmithEntropy.Layers.ceiling
#print SmithEntropy.Layers.Corner
#print axioms SmithEntropy.Layers.Corner
#print SmithEntropy.Layers.raiseCell
#print axioms SmithEntropy.Layers.raiseCell
#print SmithEntropy.Layers.lowerCell
#print axioms SmithEntropy.Layers.lowerCell
#check SmithEntropy.Layers.cost_inc
#print axioms SmithEntropy.Layers.cost_inc
#check SmithEntropy.Layers.Valid.cost_le
#print axioms SmithEntropy.Layers.Valid.cost_le
#check SmithEntropy.Layers.price_of_cell
#print axioms SmithEntropy.Layers.price_of_cell
#check SmithEntropy.Layers.Valid.raise
#print axioms SmithEntropy.Layers.Valid.raise
#check SmithEntropy.Layers.Valid.lower
#print axioms SmithEntropy.Layers.Valid.lower
#check SmithEntropy.Layers.count_grid
#print axioms SmithEntropy.Layers.count_grid
#check SmithEntropy.count_mono
#print axioms SmithEntropy.count_mono
#check SmithEntropy.start_rank
#print axioms SmithEntropy.start_rank
#check SmithEntropy.count_active
#print axioms SmithEntropy.count_active
#print SmithEntropy.onlyL
#print axioms SmithEntropy.onlyL
#print SmithEntropy.onlyR
#print axioms SmithEntropy.onlyR
#check SmithEntropy.count_decompose
#print axioms SmithEntropy.count_decompose
#check SmithEntropy.overlap_bounds
#print axioms SmithEntropy.overlap_bounds
#print SmithEntropy.Diagonal.axis
#print axioms SmithEntropy.Diagonal.axis
#print SmithEntropy.Diagonal.ones
#print axioms SmithEntropy.Diagonal.ones
#print SmithEntropy.Diagonal.marks
#print axioms SmithEntropy.Diagonal.marks
#check SmithEntropy.Diagonal.filled_up
#print axioms SmithEntropy.Diagonal.filled_up
#check SmithEntropy.Diagonal.strict
#print axioms SmithEntropy.Diagonal.strict
#check SmithEntropy.Diagonal.index_one
#print axioms SmithEntropy.Diagonal.index_one
#check SmithEntropy.Diagonal.no_zeros
#print axioms SmithEntropy.Diagonal.no_zeros
#check SmithEntropy.Diagonal.two_rows
#print axioms SmithEntropy.Diagonal.two_rows
#check SmithEntropy.Diagonal.one_joint
#print axioms SmithEntropy.Diagonal.one_joint
#check SmithEntropy.Diagonal.full
#print axioms SmithEntropy.Diagonal.full
#check SmithEntropy.Diagonal.d_eq
#print axioms SmithEntropy.Diagonal.d_eq
#check SmithEntropy.Diagonal.forced
#print axioms SmithEntropy.Diagonal.forced
#check SmithEntropy.Diagonal.order
#print axioms SmithEntropy.Diagonal.order
#check SmithEntropy.ArithmeticTest.endpoint
#print axioms SmithEntropy.ArithmeticTest.endpoint
#print SmithEntropy.Probe.SameTotals
#print axioms SmithEntropy.Probe.SameTotals
#check SmithEntropy.Probe.totals_iff
#print axioms SmithEntropy.Probe.totals_iff
#check SmithEntropy.Probe.first_iff
#print axioms SmithEntropy.Probe.first_iff
#print SmithEntropy.filled
#print axioms SmithEntropy.filled
#print SmithEntropy.count
#print axioms SmithEntropy.count
#check SmithEntropy.count_eq
#print axioms SmithEntropy.count_eq
#check SmithEntropy.count_compl
#print axioms SmithEntropy.count_compl
#print SmithEntropy.Gluing.start
#print axioms SmithEntropy.Gluing.start
#check SmithEntropy.Gluing.start_vanish
#print axioms SmithEntropy.Gluing.start_vanish
#check SmithEntropy.Gluing.start_onto
#print axioms SmithEntropy.Gluing.start_onto
#check SmithEntropy.Gluing.first_change
#print axioms SmithEntropy.Gluing.first_change
#check SmithEntropy.Gluing.last_change
#print axioms SmithEntropy.Gluing.last_change
#print SmithEntropy.Escape.demand
#print axioms SmithEntropy.Escape.demand
#print SmithEntropy.Escape.fill
#print axioms SmithEntropy.Escape.fill
#check SmithEntropy.Escape.demand_mono
#print axioms SmithEntropy.Escape.demand_mono
#check SmithEntropy.Escape.demand_ge
#print axioms SmithEntropy.Escape.demand_ge
#check SmithEntropy.Escape.fill_down
#print axioms SmithEntropy.Escape.fill_down
#check SmithEntropy.Escape.keep
#print axioms SmithEntropy.Escape.keep
#check SmithEntropy.Escape.close
#print axioms SmithEntropy.Escape.close
#check SmithEntropy.Escape.cumulative
#print axioms SmithEntropy.Escape.cumulative
#check SmithEntropy.Escape.eventually_empty
#print axioms SmithEntropy.Escape.eventually_empty
#check SmithEntropy.Escape.complete
#print axioms SmithEntropy.Escape.complete
#check SmithEntropy.Escape.rounded_budget
#print axioms SmithEntropy.Escape.rounded_budget
#check SmithEntropy.Escape.rounded_down
#print axioms SmithEntropy.Escape.rounded_down
#check SmithEntropy.Escape.rounding_error
#print axioms SmithEntropy.Escape.rounding_error
#print SmithEntropy.Layers.Separates
#print axioms SmithEntropy.Layers.Separates
#check SmithEntropy.Layers.differ_at
#print axioms SmithEntropy.Layers.differ_at
#check SmithEntropy.Layers.differ
#print axioms SmithEntropy.Layers.differ
#check SmithEntropy.Layers.fixed_iff
#print axioms SmithEntropy.Layers.fixed_iff
#check SmithEntropy.Layers.fixed_optimum
#print axioms SmithEntropy.Layers.fixed_optimum
#check SmithEntropy.Layers.primes_size
#print axioms SmithEntropy.Layers.primes_size
#print SmithEntropy.Flag.Label
#print axioms SmithEntropy.Flag.Label
#print SmithEntropy.Flag.vector
#print axioms SmithEntropy.Flag.vector
#print SmithEntropy.Flag.rat
#print axioms SmithEntropy.Flag.rat
#print SmithEntropy.Flag.col
#print axioms SmithEntropy.Flag.col
#check SmithEntropy.Flag.axis
#print axioms SmithEntropy.Flag.axis
#print SmithEntropy.Flag.prior
#print axioms SmithEntropy.Flag.prior
#print SmithEntropy.Flag.space
#print axioms SmithEntropy.Flag.space
#print SmithEntropy.Flag.active
#print axioms SmithEntropy.Flag.active
#print SmithEntropy.Flag.chosen
#print axioms SmithEntropy.Flag.chosen
#print SmithEntropy.Flag.complete
#print axioms SmithEntropy.Flag.complete
#check SmithEntropy.Flag.prior_step
#print axioms SmithEntropy.Flag.prior_step
#check SmithEntropy.Flag.chosen_step
#print axioms SmithEntropy.Flag.chosen_step
#check SmithEntropy.Flag.space_step
#print axioms SmithEntropy.Flag.space_step
#check SmithEntropy.Flag.same_span
#print axioms SmithEntropy.Flag.same_span
#check SmithEntropy.Flag.independent
#print axioms SmithEntropy.Flag.independent
#check SmithEntropy.Flag.rank_chosen
#print axioms SmithEntropy.Flag.rank_chosen
#check SmithEntropy.Flag.gain
#print axioms SmithEntropy.Flag.gain
#check SmithEntropy.Flag.chosen_range
#print axioms SmithEntropy.Flag.chosen_range
#check SmithEntropy.Flag.full_of_more
#print axioms SmithEntropy.Flag.full_of_more
#check SmithEntropy.Flag.lift_active
#print axioms SmithEntropy.Flag.lift_active
#print SmithEntropy.Ambient
#print axioms SmithEntropy.Ambient
#print SmithEntropy.ArraySpace
#print axioms SmithEntropy.ArraySpace
#print SmithEntropy.Gluing
#print axioms SmithEntropy.Gluing
#print SmithEntropy.Gluing.difference
#print axioms SmithEntropy.Gluing.difference
#print SmithEntropy.Gluing.lattice
#print axioms SmithEntropy.Gluing.lattice
#check SmithEntropy.Gluing.aligned
#print axioms SmithEntropy.Gluing.aligned
#check SmithEntropy.Gluing.onto
#print axioms SmithEntropy.Gluing.onto
#check SmithEntropy.Gluing.index
#print axioms SmithEntropy.Gluing.index
#print SmithEntropy.Gluing.common
#print axioms SmithEntropy.Gluing.common
#check SmithEntropy.Gluing.common_onto
#print axioms SmithEntropy.Gluing.common_onto
#check SmithEntropy.Gluing.two_axes
#print axioms SmithEntropy.Gluing.two_axes
#print SmithEntropy.Gluing.defect
#print axioms SmithEntropy.Gluing.defect
#check SmithEntropy.Gluing.defect_size
#print axioms SmithEntropy.Gluing.defect_size
#print SmithEntropy.Gluing.readRow
#print axioms SmithEntropy.Gluing.readRow
#print SmithEntropy.Gluing.rows
#print axioms SmithEntropy.Gluing.rows
#print SmithEntropy.Gluing.integral
#print axioms SmithEntropy.Gluing.integral
#check SmithEntropy.Gluing.integral_iff
#print axioms SmithEntropy.Gluing.integral_iff
#check SmithEntropy.Gluing.onto_rows
#print axioms SmithEntropy.Gluing.onto_rows
#check SmithEntropy.Gluing.global_index
#print axioms SmithEntropy.Gluing.global_index
#check SmithEntropy.Index.enlarge
#print axioms SmithEntropy.Index.enlarge
#check SmithEntropy.Index.addition
#print axioms SmithEntropy.Index.addition
#print SmithEntropy.Index.copies
#print axioms SmithEntropy.Index.copies
#check SmithEntropy.Index.mem_copies
#print axioms SmithEntropy.Index.mem_copies
#check SmithEntropy.Index.power
#print axioms SmithEntropy.Index.power
#check SmithEntropy.Index.pair
#print axioms SmithEntropy.Index.pair
#check SmithEntropy.Layers.value_cost
#print axioms SmithEntropy.Layers.value_cost
#check SmithEntropy.Layers.takes_card
#print axioms SmithEntropy.Layers.takes_card
#check SmithEntropy.Layers.value_levels
#print axioms SmithEntropy.Layers.value_levels
#check SmithEntropy.Layers.expense
#print axioms SmithEntropy.Layers.expense
#check SmithEntropy.Layers.within
#print axioms SmithEntropy.Layers.within
#check SmithEntropy.Layers.attained
#print axioms SmithEntropy.Layers.attained
#print SmithEntropy.Escape.seen
#print axioms SmithEntropy.Escape.seen
#print SmithEntropy.Escape.whole
#print axioms SmithEntropy.Escape.whole
#print SmithEntropy.Escape.Record
#print axioms SmithEntropy.Escape.Record
#check SmithEntropy.Escape.fixed_depth
#print axioms SmithEntropy.Escape.fixed_depth
#check SmithEntropy.Escape.charges
#print axioms SmithEntropy.Escape.charges
#check SmithEntropy.Escape.necessary
#print axioms SmithEntropy.Escape.necessary
#check SmithEntropy.Escape.squeeze
#print axioms SmithEntropy.Escape.squeeze
#check SmithEntropy.Escape.sufficient
#print axioms SmithEntropy.Escape.sufficient
#check SmithEntropy.Escape.limit_region
#print axioms SmithEntropy.Escape.limit_region
#print SmithEntropy.term
#print axioms SmithEntropy.term
#check SmithEntropy.term_zero
#print axioms SmithEntropy.term_zero
#print SmithEntropy.Matching.mass
#print axioms SmithEntropy.Matching.mass
#print SmithEntropy.Matching.normalizer
#print axioms SmithEntropy.Matching.normalizer
#print SmithEntropy.Matching.prob
#print axioms SmithEntropy.Matching.prob
#print SmithEntropy.Matching.marginal
#print axioms SmithEntropy.Matching.marginal
#check SmithEntropy.Matching.lower
#print axioms SmithEntropy.Matching.lower
#check SmithEntropy.Matching.positive
#print axioms SmithEntropy.Matching.positive
#check SmithEntropy.Matching.mass_nonneg
#print axioms SmithEntropy.Matching.mass_nonneg
#check SmithEntropy.Matching.prob_nonneg
#print axioms SmithEntropy.Matching.prob_nonneg
#check SmithEntropy.Matching.total
#print axioms SmithEntropy.Matching.total
#check SmithEntropy.Matching.marg_nonneg
#print axioms SmithEntropy.Matching.marg_nonneg
#check SmithEntropy.Matching.supported
#print axioms SmithEntropy.Matching.supported
#check SmithEntropy.Matching.assigned
#print axioms SmithEntropy.Matching.assigned
#check SmithEntropy.Matching.row
#print axioms SmithEntropy.Matching.row
#check SmithEntropy.Matching.column
#print axioms SmithEntropy.Matching.column
#check SmithEntropy.Matching.product_bound
#print axioms SmithEntropy.Matching.product_bound
#print SmithEntropy.input
#print axioms SmithEntropy.input
#print SmithEntropy.rankAt
#print axioms SmithEntropy.rankAt
#print SmithEntropy.increment
#print axioms SmithEntropy.increment
#print SmithEntropy.blend
#print axioms SmithEntropy.blend
#print SmithEntropy.bill
#print axioms SmithEntropy.bill
#check SmithEntropy.scaled_term
#print axioms SmithEntropy.scaled_term
#check SmithEntropy.concave_term
#print axioms SmithEntropy.concave_term
#print SmithEntropy.BudgetPlan
#print axioms SmithEntropy.BudgetPlan
#print SmithEntropy.price
#print axioms SmithEntropy.price
#check SmithEntropy.upgrade
#print axioms SmithEntropy.upgrade
#check SmithEntropy.blended_plan
#print axioms SmithEntropy.blended_plan
#check SmithEntropy.silent
#print axioms SmithEntropy.silent
#print SmithEntropy.single
#print axioms SmithEntropy.single
#check SmithEntropy.surplus
#print axioms SmithEntropy.surplus
#print SmithEntropy.ArithmeticTest.up
#print axioms SmithEntropy.ArithmeticTest.up
#print SmithEntropy.ArithmeticTest.down
#print axioms SmithEntropy.ArithmeticTest.down
#check SmithEntropy.ArithmeticTest.up_finite
#print axioms SmithEntropy.ArithmeticTest.up_finite
#check SmithEntropy.ArithmeticTest.down_finite
#print axioms SmithEntropy.ArithmeticTest.down_finite
#print SmithEntropy.ArithmeticTest.bit
#print axioms SmithEntropy.ArithmeticTest.bit
#check SmithEntropy.ArithmeticTest.binary_active
#print axioms SmithEntropy.ArithmeticTest.binary_active
#check SmithEntropy.ArithmeticTest.law
#print axioms SmithEntropy.ArithmeticTest.law
#check SmithEntropy.ArithmeticTest.complementary
#print axioms SmithEntropy.ArithmeticTest.complementary
#check SmithEntropy.ArithmeticTest.same_law
#print axioms SmithEntropy.ArithmeticTest.same_law
#check SmithEntropy.ArithmeticTest.halves
#print axioms SmithEntropy.ArithmeticTest.halves
#print SmithEntropy.both
#print axioms SmithEntropy.both
#print SmithEntropy.Gluing.restricted
#print axioms SmithEntropy.Gluing.restricted
#print SmithEntropy.Gluing.jump
#print axioms SmithEntropy.Gluing.jump
#print SmithEntropy.Gluing.change
#print axioms SmithEntropy.Gluing.change
#check SmithEntropy.Gluing.change_pos
#print axioms SmithEntropy.Gluing.change_pos
#check SmithEntropy.Gluing.both_kernel
#print axioms SmithEntropy.Gluing.both_kernel
#check SmithEntropy.Gluing.other_kernel
#print axioms SmithEntropy.Gluing.other_kernel
#check SmithEntropy.Gluing.shift
#print axioms SmithEntropy.Gluing.shift
#check SmithEntropy.Gluing.update
#print axioms SmithEntropy.Gluing.update
#print SmithEntropy.Flag.Order.weight
#print axioms SmithEntropy.Flag.Order.weight
#print SmithEntropy.Flag.Order.plan
#print axioms SmithEntropy.Flag.Order.plan
#check SmithEntropy.Flag.Order.inside
#print axioms SmithEntropy.Flag.Order.inside
#check SmithEntropy.Flag.Order.outside
#print axioms SmithEntropy.Flag.Order.outside
#check SmithEntropy.Flag.Order.allowed
#print axioms SmithEntropy.Flag.Order.allowed
#check SmithEntropy.Flag.Order.possible
#print axioms SmithEntropy.Flag.Order.possible
#check SmithEntropy.Flag.Order.nonnegative
#print axioms SmithEntropy.Flag.Order.nonnegative
#check SmithEntropy.Flag.Order.column
#print axioms SmithEntropy.Flag.Order.column
#check SmithEntropy.Flag.Order.gain_column
#print axioms SmithEntropy.Flag.Order.gain_column
#check SmithEntropy.Flag.Order.identity
#print axioms SmithEntropy.Flag.Order.identity
#check SmithEntropy.Flag.Order.pad_sum
#print axioms SmithEntropy.Flag.Order.pad_sum
#check SmithEntropy.Flag.Order.row
#print axioms SmithEntropy.Flag.Order.row
#check SmithEntropy.Flag.Order.cost
#print axioms SmithEntropy.Flag.Order.cost
#print SmithEntropy.Layers.shift
#print axioms SmithEntropy.Layers.shift
#print SmithEntropy.Layers.put
#print axioms SmithEntropy.Layers.put
#check SmithEntropy.Layers.restore
#print axioms SmithEntropy.Layers.restore
#check SmithEntropy.Layers.one_to_one
#print axioms SmithEntropy.Layers.one_to_one
#check SmithEntropy.Layers.fresh
#print axioms SmithEntropy.Layers.fresh
#check SmithEntropy.Layers.peel
#print axioms SmithEntropy.Layers.peel
#check SmithEntropy.Layers.affordable
#print axioms SmithEntropy.Layers.affordable
#print SmithEntropy.Layers.From
#print axioms SmithEntropy.Layers.From
#print SmithEntropy.Layers.pool
#print axioms SmithEntropy.Layers.pool
#check SmithEntropy.Layers.in_pool
#print axioms SmithEntropy.Layers.in_pool
#check SmithEntropy.Layers.Valid.in_pool_of_pos
#print axioms SmithEntropy.Layers.Valid.in_pool_of_pos
#print SmithEntropy.Layers.advance
#print axioms SmithEntropy.Layers.advance
#check SmithEntropy.Layers.lower_after
#print axioms SmithEntropy.Layers.lower_after
#print SmithEntropy.Flag.Order
#print axioms SmithEntropy.Flag.Order
#print SmithEntropy.Flag.Order.block
#print axioms SmithEntropy.Flag.Order.block
#check SmithEntropy.Flag.ordered
#print axioms SmithEntropy.Flag.ordered
#check SmithEntropy.Flag.Order.li
#print axioms SmithEntropy.Flag.Order.li
#check SmithEntropy.Flag.Order.int_li
#print axioms SmithEntropy.Flag.Order.int_li
#check SmithEntropy.Flag.Order.nonsingular
#print axioms SmithEntropy.Flag.Order.nonsingular
#check SmithEntropy.Flag.Order.det_product
#print axioms SmithEntropy.Flag.Order.det_product
#check SmithEntropy.Flag.steps_pos
#print axioms SmithEntropy.Flag.steps_pos
#print SmithEntropy.Escape.withOrder
#print axioms SmithEntropy.Escape.withOrder
#check SmithEntropy.Escape.prescribe
#print axioms SmithEntropy.Escape.prescribe
#print SmithEntropy.Layers.orderAt
#print axioms SmithEntropy.Layers.orderAt
#check SmithEntropy.Layers.primaries
#print axioms SmithEntropy.Layers.primaries
#check SmithEntropy.Layers.primary_count
#print axioms SmithEntropy.Layers.primary_count
#check SmithEntropy.Layers.exact_factors
#print axioms SmithEntropy.Layers.exact_factors
#print SmithEntropy.Escape.support
#print axioms SmithEntropy.Escape.support
#print SmithEntropy.Escape.localLog
#print axioms SmithEntropy.Escape.localLog
#check SmithEntropy.Escape.log_prime
#print axioms SmithEntropy.Escape.log_prime
#check SmithEntropy.Escape.total_log
#print axioms SmithEntropy.Escape.total_log
#check SmithEntropy.Escape.partial_log
#print axioms SmithEntropy.Escape.partial_log
#check SmithEntropy.Escape.all_steps
#print axioms SmithEntropy.Escape.all_steps
#check SmithEntropy.Escape.partial_depth
#print axioms SmithEntropy.Escape.partial_depth
#check SmithEntropy.Escape.complete_depth
#print axioms SmithEntropy.Escape.complete_depth
#print SmithEntropy.Probe.columns
#print axioms SmithEntropy.Probe.columns
#print SmithEntropy.Probe.left
#print axioms SmithEntropy.Probe.left
#print SmithEntropy.Probe.right
#print axioms SmithEntropy.Probe.right
#check SmithEntropy.Probe.basis0
#print axioms SmithEntropy.Probe.basis0
#check SmithEntropy.Probe.first
#print axioms SmithEntropy.Probe.first
#check SmithEntropy.Probe.finish
#print axioms SmithEntropy.Probe.finish
#check SmithEntropy.Probe.full
#print axioms SmithEntropy.Probe.full
#check SmithEntropy.Probe.unit_steps
#print axioms SmithEntropy.Probe.unit_steps
#check SmithEntropy.Probe.grows
#print axioms SmithEntropy.Probe.grows
#check SmithEntropy.Probe.counts
#print axioms SmithEntropy.Probe.counts
#check SmithEntropy.Probe.two_indices
#print axioms SmithEntropy.Probe.two_indices
#check SmithEntropy.Probe.second_index
#print axioms SmithEntropy.Probe.second_index
#check SmithEntropy.telescoping
#print axioms SmithEntropy.telescoping
#print SmithEntropy.zeros
#print axioms SmithEntropy.zeros
#print SmithEntropy.joints
#print axioms SmithEntropy.joints
#print SmithEntropy.Gluing.totalIndex
#print axioms SmithEntropy.Gluing.totalIndex
#check SmithEntropy.Gluing.count_formula
#print axioms SmithEntropy.Gluing.count_formula
#check SmithEntropy.Gluing.total_pos
#print axioms SmithEntropy.Gluing.total_pos
#check SmithEntropy.Gluing.step_pos
#print axioms SmithEntropy.Gluing.step_pos
#check SmithEntropy.Gluing.product_identity
#print axioms SmithEntropy.Gluing.product_identity
#print SmithEntropy.Layers.Prime
#print axioms SmithEntropy.Layers.Prime
#print SmithEntropy.Layers.Query
#print axioms SmithEntropy.Layers.Query
#print SmithEntropy.Layers.Profile
#print axioms SmithEntropy.Layers.Profile
#print SmithEntropy.Layers.charge
#print axioms SmithEntropy.Layers.charge
#print SmithEntropy.Layers.cost
#print axioms SmithEntropy.Layers.cost
#print SmithEntropy.Layers.Valid
#print axioms SmithEntropy.Layers.Valid
#print SmithEntropy.Layers.primes
#print axioms SmithEntropy.Layers.primes
#print SmithEntropy.Layers.grid
#print axioms SmithEntropy.Layers.grid
#print SmithEntropy.Layers.takes
#print axioms SmithEntropy.Layers.takes
#print SmithEntropy.Layers.declared
#print axioms SmithEntropy.Layers.declared
#check SmithEntropy.Layers.charge_pos
#print axioms SmithEntropy.Layers.charge_pos
#check SmithEntropy.Layers.cost_pos
#print axioms SmithEntropy.Layers.cost_pos
#check SmithEntropy.Layers.cost_mono
#print axioms SmithEntropy.Layers.cost_mono
#check SmithEntropy.Layers.order_of_support
#print axioms SmithEntropy.Layers.order_of_support
#check SmithEntropy.Layers.mem_primes
#print axioms SmithEntropy.Layers.mem_primes
#check SmithEntropy.Layers.one_layer
#print axioms SmithEntropy.Layers.one_layer
#check SmithEntropy.Layers.mem_grid
#print axioms SmithEntropy.Layers.mem_grid
#check SmithEntropy.Layers.mem_takes
#print axioms SmithEntropy.Layers.mem_takes
#check SmithEntropy.Layers.first_cost
#print axioms SmithEntropy.Layers.first_cost
#check SmithEntropy.Layers.cyclic
#print axioms SmithEntropy.Layers.cyclic
#check SmithEntropy.Layers.trivial_case
#print axioms SmithEntropy.Layers.trivial_case
#check SmithEntropy.Layers.Valid.visible
#print axioms SmithEntropy.Layers.Valid.visible
#check SmithEntropy.Layers.Valid.outside
#print axioms SmithEntropy.Layers.Valid.outside
#print SmithEntropy.Layers.order
#print axioms SmithEntropy.Layers.order
#check SmithEntropy.Probe.image
#print axioms SmithEntropy.Probe.image
#check SmithEntropy.Probe.first_index
#print axioms SmithEntropy.Probe.first_index
#print SmithEntropy.Probe.reading
#print axioms SmithEntropy.Probe.reading
#check SmithEntropy.Probe.observable
#print axioms SmithEntropy.Probe.observable
#check SmithEntropy.Layers.from_quotient
#print axioms SmithEntropy.Layers.from_quotient
#print SmithEntropy.Layers.reduce
#print axioms SmithEntropy.Layers.reduce
#check SmithEntropy.Layers.onto_reduce
#print axioms SmithEntropy.Layers.onto_reduce
#print SmithEntropy.Layers.glue
#print axioms SmithEntropy.Layers.glue
#print SmithEntropy.Layers.width
#print axioms SmithEntropy.Layers.width
#print SmithEntropy.Layers.limit
#print axioms SmithEntropy.Layers.limit
#check SmithEntropy.Layers.actual
#print axioms SmithEntropy.Layers.actual
#print SmithEntropy.Layers.Realizable
#print axioms SmithEntropy.Layers.Realizable
#check SmithEntropy.Layers.attainable
#print axioms SmithEntropy.Layers.attainable
#print SmithEntropy.Escape.theta
#print axioms SmithEntropy.Escape.theta
#print SmithEntropy.Escape.rho
#print axioms SmithEntropy.Escape.rho
#print SmithEntropy.Escape.Region
#print axioms SmithEntropy.Escape.Region
#check SmithEntropy.Escape.Region.positive
#print axioms SmithEntropy.Escape.Region.positive
#print SmithEntropy.Escape.target
#print axioms SmithEntropy.Escape.target
#print SmithEntropy.Escape.base
#print axioms SmithEntropy.Escape.base
#print SmithEntropy.Escape.solve
#print axioms SmithEntropy.Escape.solve
#check SmithEntropy.Escape.Region.base_down
#print axioms SmithEntropy.Escape.Region.base_down
#check SmithEntropy.Escape.Region.base_budget
#print axioms SmithEntropy.Escape.Region.base_budget
#check SmithEntropy.Escape.Region.close_at
#print axioms SmithEntropy.Escape.Region.close_at
#check SmithEntropy.Escape.Region.close_layer
#print axioms SmithEntropy.Escape.Region.close_layer
#check SmithEntropy.Escape.Region.fit
#print axioms SmithEntropy.Escape.Region.fit
#check SmithEntropy.Escape.Region.local_sum_bound
#print axioms SmithEntropy.Escape.Region.local_sum_bound
#check SmithEntropy.Escape.Region.weight_le
#print axioms SmithEntropy.Escape.Region.weight_le
#check SmithEntropy.Escape.Region.budget_on
#print axioms SmithEntropy.Escape.Region.budget_on
#check SmithEntropy.Escape.Region.value
#print axioms SmithEntropy.Escape.Region.value
#print SmithEntropy.sideRows
#print axioms SmithEntropy.sideRows
#check SmithEntropy.count_single
#print axioms SmithEntropy.count_single
#check SmithEntropy.row_credit
#print axioms SmithEntropy.row_credit
#check SmithEntropy.paid
#print axioms SmithEntropy.paid
#print SmithEntropy.size
#print axioms SmithEntropy.size
#print SmithEntropy.share
#print axioms SmithEntropy.share
#check SmithEntropy.size_pos
#print axioms SmithEntropy.size_pos
#check SmithEntropy.rest
#print axioms SmithEntropy.rest
#check SmithEntropy.share_range
#print axioms SmithEntropy.share_range
#print SmithEntropy.Gluing.charge
#print axioms SmithEntropy.Gluing.charge
#print SmithEntropy.Gluing.loss
#print axioms SmithEntropy.Gluing.loss
#print SmithEntropy.Gluing.reserve
#print axioms SmithEntropy.Gluing.reserve
#check SmithEntropy.Gluing.charge_nonneg
#print axioms SmithEntropy.Gluing.charge_nonneg
#check SmithEntropy.Gluing.log_formula
#print axioms SmithEntropy.Gluing.log_formula
#print SmithEntropy.Flag.sat
#print axioms SmithEntropy.Flag.sat
#print SmithEntropy.Flag.raw
#print axioms SmithEntropy.Flag.raw
#print SmithEntropy.Flag.axisMap
#print axioms SmithEntropy.Flag.axisMap
#print SmithEntropy.Flag.den
#print axioms SmithEntropy.Flag.den
#print SmithEntropy.Flag.step
#print axioms SmithEntropy.Flag.step
#check SmithEntropy.Flag.mem_sat
#print axioms SmithEntropy.Flag.mem_sat
#check SmithEntropy.Flag.raw_le
#print axioms SmithEntropy.Flag.raw_le
#check SmithEntropy.Flag.step_le
#print axioms SmithEntropy.Flag.step_le
#check SmithEntropy.Flag.active_kernel
#print axioms SmithEntropy.Flag.active_kernel
#check SmithEntropy.Flag.passive
#print axioms SmithEntropy.Flag.passive
#check SmithEntropy.Flag.raw_pivot
#print axioms SmithEntropy.Flag.raw_pivot
#check SmithEntropy.Flag.scalar_update
#print axioms SmithEntropy.Flag.scalar_update
#check SmithEntropy.Flag.initial
#print axioms SmithEntropy.Flag.initial
#check SmithEntropy.Flag.at_zero
#print axioms SmithEntropy.Flag.at_zero
#check SmithEntropy.Flag.at_end
#print axioms SmithEntropy.Flag.at_end
#check SmithEntropy.Flag.step_product
#print axioms SmithEntropy.Flag.step_product
#print SmithEntropy.Escape.rank
#print axioms SmithEntropy.Escape.rank
#print SmithEntropy.Escape.room
#print axioms SmithEntropy.Escape.room
#print SmithEntropy.Escape.bound
#print axioms SmithEntropy.Escape.bound
#check SmithEntropy.Escape.rank_pos
#print axioms SmithEntropy.Escape.rank_pos
#check SmithEntropy.Escape.rank_cast
#print axioms SmithEntropy.Escape.rank_cast
#check SmithEntropy.Escape.scale_theta
#print axioms SmithEntropy.Escape.scale_theta
#check SmithEntropy.Escape.scale_rho
#print axioms SmithEntropy.Escape.scale_rho
#check SmithEntropy.Escape.scaled_cap
#print axioms SmithEntropy.Escape.scaled_cap
#check SmithEntropy.Escape.schedule
#print axioms SmithEntropy.Escape.schedule
#check SmithEntropy.Escape.finite_accuracy
#print axioms SmithEntropy.Escape.finite_accuracy
#print SmithEntropy.Gluing.Passes
#print axioms SmithEntropy.Gluing.Passes
#check SmithEntropy.Gluing.zero_slack
#print axioms SmithEntropy.Gluing.zero_slack
#check SmithEntropy.Gluing.sharp
#print axioms SmithEntropy.Gluing.sharp
#check SmithEntropy.Gluing.maximum
#print axioms SmithEntropy.Gluing.maximum
#check SmithEntropy.Gluing.criterion
#print axioms SmithEntropy.Gluing.criterion
#print SmithEntropy.Probe.latent
#print axioms SmithEntropy.Probe.latent
#print SmithEntropy.Probe.measure
#print axioms SmithEntropy.Probe.measure
#check SmithEntropy.Probe.law
#print axioms SmithEntropy.Probe.law
#check SmithEntropy.Probe.old
#print axioms SmithEntropy.Probe.old
#check SmithEntropy.Probe.read_column
#print axioms SmithEntropy.Probe.read_column
#print SmithEntropy.Probe.initial_plus
#print axioms SmithEntropy.Probe.initial_plus
#check SmithEntropy.Probe.kernel
#print axioms SmithEntropy.Probe.kernel
#print SmithEntropy.Layers.strip
#print axioms SmithEntropy.Layers.strip
#print SmithEntropy.Layers.factor
#print axioms SmithEntropy.Layers.factor
#print SmithEntropy.Layers.factors
#print axioms SmithEntropy.Layers.factors
#check SmithEntropy.Layers.factors_pos
#print axioms SmithEntropy.Layers.factors_pos
#check SmithEntropy.Layers.divisibility
#print axioms SmithEntropy.Layers.divisibility
#check SmithEntropy.Layers.count_initial
#print axioms SmithEntropy.Layers.count_initial
#check SmithEntropy.Layers.total_factors
#print axioms SmithEntropy.Layers.total_factors
#print SmithEntropy.Layers.cells
#print axioms SmithEntropy.Layers.cells
#check SmithEntropy.Layers.value_factor
#print axioms SmithEntropy.Layers.value_factor
#check SmithEntropy.Layers.reached
#print axioms SmithEntropy.Layers.reached
#check SmithEntropy.Layers.synthesized
#print axioms SmithEntropy.Layers.synthesized
#check SmithEntropy.Layers.recover_group
#print axioms SmithEntropy.Layers.recover_group
#check SmithEntropy.Escape.Record.pair
#print axioms SmithEntropy.Escape.Record.pair
#print SmithEntropy.Escape.mass
#print axioms SmithEntropy.Escape.mass
#print SmithEntropy.Escape.hidden
#print axioms SmithEntropy.Escape.hidden
#check SmithEntropy.Escape.visible_bounds
#print axioms SmithEntropy.Escape.visible_bounds
#check SmithEntropy.Escape.loss_only
#print axioms SmithEntropy.Escape.loss_only
#print SmithEntropy.Escape.two
#print axioms SmithEntropy.Escape.two
#check SmithEntropy.Escape.ceiling
#print axioms SmithEntropy.Escape.ceiling
#print SmithEntropy.Escape.extreme
#print axioms SmithEntropy.Escape.extreme
#check SmithEntropy.Escape.boundary
#print axioms SmithEntropy.Escape.boundary
#check SmithEntropy.Escape.sharp
#print axioms SmithEntropy.Escape.sharp
#check SmithEntropy.Escape.grows
#print axioms SmithEntropy.Escape.grows
#check SmithEntropy.Escape.log_error
#print axioms SmithEntropy.Escape.log_error
#check SmithEntropy.Escape.fixed_prime
#print axioms SmithEntropy.Escape.fixed_prime
#check SmithEntropy.Escape.realize_all
#print axioms SmithEntropy.Escape.realize_all
#check SmithEntropy.Escape.three_limits
#print axioms SmithEntropy.Escape.three_limits
#check SmithEntropy.Escape.no_fixed_trace
#print axioms SmithEntropy.Escape.no_fixed_trace
#print SmithEntropy.Layers.killed
#print axioms SmithEntropy.Layers.killed
#print SmithEntropy.Layers.lengthAt
#print axioms SmithEntropy.Layers.lengthAt
#print SmithEntropy.Layers.layer
#print axioms SmithEntropy.Layers.layer
#check SmithEntropy.Layers.intrinsic
#print axioms SmithEntropy.Layers.intrinsic
#check SmithEntropy.Layers.invariant
#print axioms SmithEntropy.Layers.invariant
#print SmithEntropy.Layers.GroupOf
#print axioms SmithEntropy.Layers.GroupOf
#check SmithEntropy.Layers.size_of_group
#print axioms SmithEntropy.Layers.size_of_group
#check SmithEntropy.Layers.split_kernel
#print axioms SmithEntropy.Layers.split_kernel
#check SmithEntropy.Layers.depth
#print axioms SmithEntropy.Layers.depth
#print SmithEntropy.Layers.levels
#print axioms SmithEntropy.Layers.levels
#check SmithEntropy.Layers.read_levels
#print axioms SmithEntropy.Layers.read_levels
#check SmithEntropy.Layers.presentation
#print axioms SmithEntropy.Layers.presentation
#print SmithEntropy.Layers.Transcript
#print axioms SmithEntropy.Layers.Transcript
#print SmithEntropy.Layers.Reads
#print axioms SmithEntropy.Layers.Reads
#print SmithEntropy.Layers.entries
#print axioms SmithEntropy.Layers.entries
#print SmithEntropy.Layers.covered
#print axioms SmithEntropy.Layers.covered
#print SmithEntropy.Layers.extendsTo
#print axioms SmithEntropy.Layers.extendsTo
#print SmithEntropy.Layers.minimum
#print axioms SmithEntropy.Layers.minimum
#print SmithEntropy.Layers.Accept
#print axioms SmithEntropy.Layers.Accept
#check SmithEntropy.Layers.Reads.agrees
#print axioms SmithEntropy.Layers.Reads.agrees
#check SmithEntropy.Layers.envelope_down
#print axioms SmithEntropy.Layers.envelope_down
#check SmithEntropy.Layers.envelope_le
#print axioms SmithEntropy.Layers.envelope_le
#check SmithEntropy.Layers.finite_envelope
#print axioms SmithEntropy.Layers.finite_envelope
#check SmithEntropy.Layers.Accept.valid
#print axioms SmithEntropy.Layers.Accept.valid
#check SmithEntropy.Layers.accept_iff
#print axioms SmithEntropy.Layers.accept_iff
#check SmithEntropy.Layers.unique_iff
#print axioms SmithEntropy.Layers.unique_iff
#print SmithEntropy.Matching.joint
#print axioms SmithEntropy.Matching.joint
#print SmithEntropy.Matching.score
#print axioms SmithEntropy.Matching.score
#check SmithEntropy.Matching.compare_prob
#print axioms SmithEntropy.Matching.compare_prob
#check SmithEntropy.Matching.one_permutation
#print axioms SmithEntropy.Matching.one_permutation
#check SmithEntropy.Matching.one_row
#print axioms SmithEntropy.Matching.one_row
#check SmithEntropy.Matching.entropy_bound
#print axioms SmithEntropy.Matching.entropy_bound
#print SmithEntropy.Escape.overall
#print axioms SmithEntropy.Escape.overall
#print SmithEntropy.Escape.Triple
#print axioms SmithEntropy.Escape.Triple
#check SmithEntropy.Escape.base_log
#print axioms SmithEntropy.Escape.base_log
#print SmithEntropy.Escape.enlarge
#print axioms SmithEntropy.Escape.enlarge
#check SmithEntropy.Escape.enlarge_price
#print axioms SmithEntropy.Escape.enlarge_price
#check SmithEntropy.Escape.enlarge_factors
#print axioms SmithEntropy.Escape.enlarge_factors
#print SmithEntropy.Escape.Approx
#print axioms SmithEntropy.Escape.Approx
#check SmithEntropy.Escape.one_prime
#print axioms SmithEntropy.Escape.one_prime
#print SmithEntropy.Layers.Tree
#print axioms SmithEntropy.Layers.Tree
#print SmithEntropy.Layers.Tree.run
#print axioms SmithEntropy.Layers.Tree.run
#print SmithEntropy.Layers.Tree.path
#print axioms SmithEntropy.Layers.Tree.path
#check SmithEntropy.Layers.Tree.path_le
#print axioms SmithEntropy.Layers.Tree.path_le
#check SmithEntropy.Layers.Tree.replay
#print axioms SmithEntropy.Layers.Tree.replay
#print SmithEntropy.Layers.Tree.translate
#print axioms SmithEntropy.Layers.Tree.translate
#check SmithEntropy.Layers.Tree.translation
#print axioms SmithEntropy.Layers.Tree.translation
#print SmithEntropy.Layers.Tree.recovers
#print axioms SmithEntropy.Layers.Tree.recovers
#check SmithEntropy.Layers.Tree.all_first
#print axioms SmithEntropy.Layers.Tree.all_first
#check SmithEntropy.Layers.Tree.lower
#print axioms SmithEntropy.Layers.Tree.lower
#check SmithEntropy.Escape.unweighted
#print axioms SmithEntropy.Escape.unweighted
#check SmithEntropy.Escape.vanishing
#print axioms SmithEntropy.Escape.vanishing
#print SmithEntropy.ArithmeticTest.cuts
#print axioms SmithEntropy.ArithmeticTest.cuts
#check SmithEntropy.ArithmeticTest.named
#print axioms SmithEntropy.ArithmeticTest.named
#check SmithEntropy.ArithmeticTest.sizes
#print axioms SmithEntropy.ArithmeticTest.sizes
#check SmithEntropy.ArithmeticTest.named_pair
#print axioms SmithEntropy.ArithmeticTest.named_pair
#check SmithEntropy.ArithmeticTest.on_bit
#print axioms SmithEntropy.ArithmeticTest.on_bit
