import CacheBarriers

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#check @CacheBarriers.choose_mul_eq
#print axioms CacheBarriers.choose_mul_eq
#check @CacheBarriers.row_jump
#print axioms CacheBarriers.row_jump
#check @CacheBarriers.gcdPrefix
#print axioms CacheBarriers.gcdPrefix
#check @CacheBarriers.content_dvd
#print axioms CacheBarriers.content_dvd
#check @CacheBarriers.content_before
#print axioms CacheBarriers.content_before
#check @CacheBarriers.prime_drop
#print axioms CacheBarriers.prime_drop
#check @CacheBarriers.content_bit
#print axioms CacheBarriers.content_bit
#check @CacheBarriers.at_root
#print axioms CacheBarriers.at_root
#check @CacheBarriers.windowProd
#print axioms CacheBarriers.windowProd
#check @CacheBarriers.window_double
#print axioms CacheBarriers.window_double
#check @CacheBarriers.window_safe
#print axioms CacheBarriers.window_safe
#check @CacheBarriers.window_hit
#print axioms CacheBarriers.window_hit
#check @CacheBarriers.window_iff
#print axioms CacheBarriers.window_iff
#check @CacheBarriers.scan
#print axioms CacheBarriers.scan
#check @CacheBarriers.walk_ok
#print axioms CacheBarriers.walk_ok
#check @CacheBarriers.end_prime
#print axioms CacheBarriers.end_prime
#check @CacheBarriers.scan_ok
#print axioms CacheBarriers.scan_ok
#check @CacheBarriers.blockWidth
#print axioms CacheBarriers.blockWidth
#check @CacheBarriers.firstFactor
#print axioms CacheBarriers.firstFactor
#check @CacheBarriers.first_ok
#print axioms CacheBarriers.first_ok
#check @CacheBarriers.size_mul_ge
#print axioms CacheBarriers.size_mul_ge
#check @CacheBarriers.peel
#print axioms CacheBarriers.peel
#check @CacheBarriers.solve
#print axioms CacheBarriers.solve
#check @CacheBarriers.peel_ok
#print axioms CacheBarriers.peel_ok
#check @CacheBarriers.complete_all
#print axioms CacheBarriers.complete_all
#check @CacheBarriers.linear_lift
#print axioms CacheBarriers.linear_lift
#check @CacheBarriers.scaled_choose
#print axioms CacheBarriers.scaled_choose
#check @CacheBarriers.folded
#print axioms CacheBarriers.folded
#check @CacheBarriers.twist_proj
#print axioms CacheBarriers.twist_proj
#check @CacheBarriers.lift_free
#print axioms CacheBarriers.lift_free
#check @CacheBarriers.twist_read
#print axioms CacheBarriers.twist_read
#check @CacheBarriers.unitFlag
#print axioms CacheBarriers.unitFlag
#check @CacheBarriers.shiftOrigin
#print axioms CacheBarriers.shiftOrigin
#check @CacheBarriers.shiftCoord
#print axioms CacheBarriers.shiftCoord
#check @CacheBarriers.shiftEntry
#print axioms CacheBarriers.shiftEntry
#check @CacheBarriers.shift_diagonal
#print axioms CacheBarriers.shift_diagonal
#check @CacheBarriers.shift_below_tri
#print axioms CacheBarriers.shift_below_tri
#check @CacheBarriers.blend
#print axioms CacheBarriers.blend
#check @CacheBarriers.isolate_ring
#print axioms CacheBarriers.isolate_ring
#check @CacheBarriers.independent_ring
#print axioms CacheBarriers.independent_ring
#check @CacheBarriers.blend_eq_fin_sum
#print axioms CacheBarriers.blend_eq_fin_sum
#check @CacheBarriers.rank_lower_bound_field
#print axioms CacheBarriers.rank_lower_bound_field
#check @CacheBarriers.dyadic_rank_lower_bound
#print axioms CacheBarriers.dyadic_rank_lower_bound
#check @CacheBarriers.falling
#print axioms CacheBarriers.falling
#check @CacheBarriers.falling_combine
#print axioms CacheBarriers.falling_combine
#check @CacheBarriers.falling_double
#print axioms CacheBarriers.falling_double
#check @CacheBarriers.falling_first
#print axioms CacheBarriers.falling_first
#check @CacheBarriers.falling_delta
#print axioms CacheBarriers.falling_delta
#check @CacheBarriers.diff
#print axioms CacheBarriers.diff
#check @CacheBarriers.diff_add
#print axioms CacheBarriers.diff_add
#check @CacheBarriers.diff_smul
#print axioms CacheBarriers.diff_smul
#check @CacheBarriers.diff_const
#print axioms CacheBarriers.diff_const
#check @CacheBarriers.higher_diff
#print axioms CacheBarriers.higher_diff
#check @CacheBarriers.falling_self_eq_factorial
#print axioms CacheBarriers.falling_self_eq_factorial
#check @CacheBarriers.full_diff
#print axioms CacheBarriers.full_diff
#check @CacheBarriers.diff_above_degree
#print axioms CacheBarriers.diff_above_degree
#check @CacheBarriers.newton_vanish_mod
#print axioms CacheBarriers.newton_vanish_mod
#check @CacheBarriers.orbit_pair
#print axioms CacheBarriers.orbit_pair
#check @CacheBarriers.exchange_rule
#print axioms CacheBarriers.exchange_rule
#check @CacheBarriers.shiftPoly
#print axioms CacheBarriers.shiftPoly
#check @CacheBarriers.shift_poly_eval
#print axioms CacheBarriers.shift_poly_eval
#check @CacheBarriers.shift_poly_monic
#print axioms CacheBarriers.shift_poly_monic
#check @CacheBarriers.shift_poly_nat_degree
#print axioms CacheBarriers.shift_poly_nat_degree
#check @CacheBarriers.falling_shift_diff
#print axioms CacheBarriers.falling_shift_diff
#check @CacheBarriers.field_rank_exact
#print axioms CacheBarriers.field_rank_exact
#check @CacheBarriers.block_fold_field
#print axioms CacheBarriers.block_fold_field
#check @CacheBarriers.block_fold_iterated
#print axioms CacheBarriers.block_fold_iterated
#check @CacheBarriers.noIsolatedOne
#print axioms CacheBarriers.noIsolatedOne
#check @CacheBarriers.edgeUnionMask
#print axioms CacheBarriers.edgeUnionMask
#check @CacheBarriers.cycle_edge_union_bijection
#print axioms CacheBarriers.cycle_edge_union_bijection
#check @CacheBarriers.disjoint_edges_lower_bound
#print axioms CacheBarriers.disjoint_edges_lower_bound
#check @CacheBarriers.beacon_edge_relabel
#print axioms CacheBarriers.beacon_edge_relabel
#check @CacheBarriers.badFlag
#print axioms CacheBarriers.badFlag
#check @CacheBarriers.badCount
#print axioms CacheBarriers.badCount
#check @CacheBarriers.slide_step
#print axioms CacheBarriers.slide_step
#check @CacheBarriers.units_iff_zero
#print axioms CacheBarriers.units_iff_zero
#check @CacheBarriers.coprime_window_iff_forall
#print axioms CacheBarriers.coprime_window_iff_forall
#check @CacheBarriers.counter_computes_unit_flag
#print axioms CacheBarriers.counter_computes_unit_flag
#check @CacheBarriers.corrRoot
#print axioms CacheBarriers.corrRoot
#check @CacheBarriers.trialCell
#print axioms CacheBarriers.trialCell
#check @CacheBarriers.corrGrid
#print axioms CacheBarriers.corrGrid
#check @CacheBarriers.selectDivisor
#print axioms CacheBarriers.selectDivisor
#check @CacheBarriers.fastCorridor
#print axioms CacheBarriers.fastCorridor
#check @CacheBarriers.select_honest
#print axioms CacheBarriers.select_honest
#check @CacheBarriers.select_picks
#print axioms CacheBarriers.select_picks
#check @CacheBarriers.grid_size
#print axioms CacheBarriers.grid_size
#check @CacheBarriers.corridor_found
#print axioms CacheBarriers.corridor_found
#check @CacheBarriers.square_hit
#print axioms CacheBarriers.square_hit
#check @CacheBarriers.corridor_geo
#print axioms CacheBarriers.corridor_geo
#check @CacheBarriers.pair_bound
#print axioms CacheBarriers.pair_bound
#check @CacheBarriers.corridor
#print axioms CacheBarriers.corridor
#check @CacheBarriers.hybrid
#print axioms CacheBarriers.hybrid
#check @CacheBarriers.hybrid_ok
#print axioms CacheBarriers.hybrid_ok
#check @CacheBarriers.semisplit
#print axioms CacheBarriers.semisplit
#check @CacheBarriers.two_primes
#print axioms CacheBarriers.two_primes
#check @CacheBarriers.residual
#print axioms CacheBarriers.residual
#check @CacheBarriers.residual_jump
#print axioms CacheBarriers.residual_jump
#check @CacheBarriers.residual_jump_pair
#print axioms CacheBarriers.residual_jump_pair
#check @CacheBarriers.bill_grid
#print axioms CacheBarriers.bill_grid
#check @CacheBarriers.near_floor
#print axioms CacheBarriers.near_floor
#check @CacheBarriers.bound_gap
#print axioms CacheBarriers.bound_gap
#check @CacheBarriers.strip
#print axioms CacheBarriers.strip
#check @CacheBarriers.diameter
#print axioms CacheBarriers.diameter
#check @CacheBarriers.gapBracket
#print axioms CacheBarriers.gapBracket
#check @CacheBarriers.refuse_cell
#print axioms CacheBarriers.refuse_cell
#check @CacheBarriers.verifyRow
#print axioms CacheBarriers.verifyRow
#check @CacheBarriers.valid_row
#print axioms CacheBarriers.valid_row
#check @CacheBarriers.rowOkay
#print axioms CacheBarriers.rowOkay
#check @CacheBarriers.certify_row
#print axioms CacheBarriers.certify_row
#check @CacheBarriers.blank_corridor
#print axioms CacheBarriers.blank_corridor
#check @CacheBarriers.roots
#print axioms CacheBarriers.roots
#check @CacheBarriers.roots_iff
#print axioms CacheBarriers.roots_iff
#check @CacheBarriers.window_width
#print axioms CacheBarriers.window_width
#check @CacheBarriers.addr
#print axioms CacheBarriers.addr
#check @CacheBarriers.exact_address
#print axioms CacheBarriers.exact_address
#check @CacheBarriers.decodeCenter
#print axioms CacheBarriers.decodeCenter
#check @CacheBarriers.treeFast
#print axioms CacheBarriers.treeFast
#check @CacheBarriers.tree_split
#print axioms CacheBarriers.tree_split
#check @CacheBarriers.cancel_two
#print axioms CacheBarriers.cancel_two
#check @CacheBarriers.fibre_signs_aux
#print axioms CacheBarriers.fibre_signs_aux
#check @CacheBarriers.fibre_signs
#print axioms CacheBarriers.fibre_signs
#check @CacheBarriers.fibre_relation
#print axioms CacheBarriers.fibre_relation
#check @CacheBarriers.newton_step
#print axioms CacheBarriers.newton_step
#check @CacheBarriers.newton_gain
#print axioms CacheBarriers.newton_gain
#check @CacheBarriers.curvature
#print axioms CacheBarriers.curvature
#check @CacheBarriers.screen_mod
#print axioms CacheBarriers.screen_mod
#check @CacheBarriers.mix_fermat
#print axioms CacheBarriers.mix_fermat
#check @CacheBarriers.lost_bit_reconciliation
#print axioms CacheBarriers.lost_bit_reconciliation
#check @CacheBarriers.center_square_mod
#print axioms CacheBarriers.center_square_mod
#check @CacheBarriers.center_square_period_shift
#print axioms CacheBarriers.center_square_period_shift
#check @CacheBarriers.parity_shifted_square
#print axioms CacheBarriers.parity_shifted_square
#check @CacheBarriers.reduced_layers
#print axioms CacheBarriers.reduced_layers
#check @CacheBarriers.layer_period
#print axioms CacheBarriers.layer_period
#check @CacheBarriers.primitive_sq_mod
#print axioms CacheBarriers.primitive_sq_mod
#check @CacheBarriers.period_shift
#print axioms CacheBarriers.period_shift
#check @CacheBarriers.split_clock
#print axioms CacheBarriers.split_clock
#check @CacheBarriers.crossed_identity
#print axioms CacheBarriers.crossed_identity
#check @CacheBarriers.dual_left
#print axioms CacheBarriers.dual_left
#check @CacheBarriers.dual_right
#print axioms CacheBarriers.dual_right
#check @CacheBarriers.signed_gap
#print axioms CacheBarriers.signed_gap
#check @CacheBarriers.one_of_two
#print axioms CacheBarriers.one_of_two
#check @CacheBarriers.inverse_phase
#print axioms CacheBarriers.inverse_phase
#check @CacheBarriers.conjugate_norm
#print axioms CacheBarriers.conjugate_norm
#check @CacheBarriers.norm_mul
#print axioms CacheBarriers.norm_mul
#check @CacheBarriers.norm_start
#print axioms CacheBarriers.norm_start
#check @CacheBarriers.gap_identity
#print axioms CacheBarriers.gap_identity
#check @CacheBarriers.trace_split
#print axioms CacheBarriers.trace_split
#check @CacheBarriers.mixed_necessary
#print axioms CacheBarriers.mixed_necessary
#check @CacheBarriers.mixed_construct
#print axioms CacheBarriers.mixed_construct
#check @CacheBarriers.mixed_gate
#print axioms CacheBarriers.mixed_gate
#check @CacheBarriers.half_sum_clock_exponent
#print axioms CacheBarriers.half_sum_clock_exponent
#check @CacheBarriers.local_clock_divisors
#print axioms CacheBarriers.local_clock_divisors
#check @CacheBarriers.return_degree
#print axioms CacheBarriers.return_degree
#check @CacheBarriers.orbit_bound
#print axioms CacheBarriers.orbit_bound
#check @CacheBarriers.frobenius_line_test
#print axioms CacheBarriers.frobenius_line_test
#check @CacheBarriers.frobenius_subspace_descent
#print axioms CacheBarriers.frobenius_subspace_descent
#check @CacheBarriers.scaled_mass
#print axioms CacheBarriers.scaled_mass
#check @CacheBarriers.orthogonal_detail
#print axioms CacheBarriers.orthogonal_detail
#check @CacheBarriers.pythagoras_detail
#print axioms CacheBarriers.pythagoras_detail
#check @CacheBarriers.energy_gain
#print axioms CacheBarriers.energy_gain
#check @CacheBarriers.sign_bound
#print axioms CacheBarriers.sign_bound
#check @CacheBarriers.corrected_mass
#print axioms CacheBarriers.corrected_mass
#check @CacheBarriers.unit_lift
#print axioms CacheBarriers.unit_lift
#check @CacheBarriers.lifted_three
#print axioms CacheBarriers.lifted_three
#check @CacheBarriers.lift_eight_even
#print axioms CacheBarriers.lift_eight_even
#check @CacheBarriers.lift_eight_odd
#print axioms CacheBarriers.lift_eight_odd
#check @CacheBarriers.square_odd
#print axioms CacheBarriers.square_odd
#check @CacheBarriers.square_even
#print axioms CacheBarriers.square_even
#check @CacheBarriers.visit_bound
#print axioms CacheBarriers.visit_bound
#check @CacheBarriers.band_representative
#print axioms CacheBarriers.band_representative
#check @CacheBarriers.difference_transport
#print axioms CacheBarriers.difference_transport
#check @CacheBarriers.two_children
#print axioms CacheBarriers.two_children
#check @CacheBarriers.lap_identity
#print axioms CacheBarriers.lap_identity
#check @CacheBarriers.montF
#print axioms CacheBarriers.montF
#check @CacheBarriers.montH
#print axioms CacheBarriers.montH
#check @CacheBarriers.montT
#print axioms CacheBarriers.montT
#check @CacheBarriers.xaddRaw
#print axioms CacheBarriers.xaddRaw
#check @CacheBarriers.xdblRaw
#print axioms CacheBarriers.xdblRaw
#check @CacheBarriers.biquadratic_discriminant
#print axioms CacheBarriers.biquadratic_discriminant
#check @CacheBarriers.chord_middle
#print axioms CacheBarriers.chord_middle
#check @CacheBarriers.xadd_rescale
#print axioms CacheBarriers.xadd_rescale
#check @CacheBarriers.xdbl_rescale
#print axioms CacheBarriers.xdbl_rescale
#check @CacheBarriers.fth_primitive_mod_maximal
#print axioms CacheBarriers.fth_primitive_mod_maximal
#check @CacheBarriers.xdbl_primitive_mod_maximal
#print axioms CacheBarriers.xdbl_primitive_mod_maximal
#check @CacheBarriers.LocalValuation
#print axioms CacheBarriers.LocalValuation
#check @CacheBarriers.pairContent
#print axioms CacheBarriers.pairContent
#check @CacheBarriers.pair_content_scale
#print axioms CacheBarriers.pair_content_scale
#check @CacheBarriers.pair_content_primitive
#print axioms CacheBarriers.pair_content_primitive
#check @CacheBarriers.lambda_is_unit_from_primitive
#print axioms CacheBarriers.lambda_is_unit_from_primitive
#check @CacheBarriers.content_xadd_valuation
#print axioms CacheBarriers.content_xadd_valuation
#check @CacheBarriers.content_xdbl_valuation
#print axioms CacheBarriers.content_xdbl_valuation
#check @CacheBarriers.MontChain
#print axioms CacheBarriers.MontChain
#check @CacheBarriers.chainContent
#print axioms CacheBarriers.chainContent
#check @CacheBarriers.chainWeightedSum
#print axioms CacheBarriers.chainWeightedSum
#check @CacheBarriers.dag_weight_propagation_aux
#print axioms CacheBarriers.dag_weight_propagation_aux
#check @CacheBarriers.dag_weight_propagation
#print axioms CacheBarriers.dag_weight_propagation
#check @CacheBarriers.selectFirst
#print axioms CacheBarriers.selectFirst
#check @CacheBarriers.select_first_length
#print axioms CacheBarriers.select_first_length
#check @CacheBarriers.select_first_mem
#print axioms CacheBarriers.select_first_mem
#check @CacheBarriers.foundIn
#print axioms CacheBarriers.foundIn
#check @CacheBarriers.horizon_invariance
#print axioms CacheBarriers.horizon_invariance
#check @CacheBarriers.rankOrEnd
#print axioms CacheBarriers.rankOrEnd
#check @CacheBarriers.skip_misses
#print axioms CacheBarriers.skip_misses
#check @CacheBarriers.unchanged_tail
#print axioms CacheBarriers.unchanged_tail
#check @CacheBarriers.marked_rank
#print axioms CacheBarriers.marked_rank
#check @CacheBarriers.shift_multiple
#print axioms CacheBarriers.shift_multiple
#check @CacheBarriers.quotient_fiber
#print axioms CacheBarriers.quotient_fiber
#check @CacheBarriers.remainder_fiber
#print axioms CacheBarriers.remainder_fiber
#check @CacheBarriers.admissible
#print axioms CacheBarriers.admissible
#check @CacheBarriers.orbit_flip
#print axioms CacheBarriers.orbit_flip
#check @CacheBarriers.orbit_forward
#print axioms CacheBarriers.orbit_forward
#check @CacheBarriers.orbit_admissible_iff
#print axioms CacheBarriers.orbit_admissible_iff
#check @CacheBarriers.one_bank_reduction
#print axioms CacheBarriers.one_bank_reduction
#check @CacheBarriers.orbit_compose
#print axioms CacheBarriers.orbit_compose
#check @CacheBarriers.log_chart_det
#print axioms CacheBarriers.log_chart_det
#check @CacheBarriers.dual_clock
#print axioms CacheBarriers.dual_clock
#check @CacheBarriers.reciprocal_identity
#print axioms CacheBarriers.reciprocal_identity
#check @CacheBarriers.bins_bound
#print axioms CacheBarriers.bins_bound
#check @CacheBarriers.bin_separation
#print axioms CacheBarriers.bin_separation
