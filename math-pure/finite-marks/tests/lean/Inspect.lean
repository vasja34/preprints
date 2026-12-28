module
import FiniteMarks

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print FiniteMarks.Cube
#print axioms FiniteMarks.Cube
#check FiniteMarks.across_cells
#print axioms FiniteMarks.across_cells
#print FiniteMarks.active
#print axioms FiniteMarks.active
#check FiniteMarks.at_prime
#print axioms FiniteMarks.at_prime
#check FiniteMarks.away
#print axioms FiniteMarks.away
#check FiniteMarks.band_small
#print axioms FiniteMarks.band_small
#print FiniteMarks.box
#print axioms FiniteMarks.box
#check FiniteMarks.box_closed
#print axioms FiniteMarks.box_closed
#check FiniteMarks.box_member
#print axioms FiniteMarks.box_member
#check FiniteMarks.box_smaller
#print axioms FiniteMarks.box_smaller
#print FiniteMarks.capped
#print axioms FiniteMarks.capped
#print FiniteMarks.charged
#print axioms FiniteMarks.charged
#check FiniteMarks.clipped_stability
#print axioms FiniteMarks.clipped_stability
#check FiniteMarks.code_injective
#print axioms FiniteMarks.code_injective
#check FiniteMarks.compact_tests
#print axioms FiniteMarks.compact_tests
#print FiniteMarks.confine
#print axioms FiniteMarks.confine
#check FiniteMarks.continuous_side
#print axioms FiniteMarks.continuous_side
#check FiniteMarks.contraction_iteration
#print axioms FiniteMarks.contraction_iteration
#print FiniteMarks.cost
#print axioms FiniteMarks.cost
#check FiniteMarks.cover_grid
#print axioms FiniteMarks.cover_grid
#check FiniteMarks.cube_start
#print axioms FiniteMarks.cube_start
#check FiniteMarks.divergent
#print axioms FiniteMarks.divergent
#print FiniteMarks.embedBox
#print axioms FiniteMarks.embedBox
#check FiniteMarks.endpoint
#print axioms FiniteMarks.endpoint
#print FiniteMarks.escapes
#print axioms FiniteMarks.escapes
#print FiniteMarks.essential
#print axioms FiniteMarks.essential
#check FiniteMarks.essential_nonempty
#print axioms FiniteMarks.essential_nonempty
#check FiniteMarks.expose_factor
#print axioms FiniteMarks.expose_factor
#print FiniteMarks.face
#print axioms FiniteMarks.face
#print FiniteMarks.fibre
#print axioms FiniteMarks.fibre
#print FiniteMarks.finiteFixedPoint
#print axioms FiniteMarks.finiteFixedPoint
#print FiniteMarks.finiteLight
#print axioms FiniteMarks.finiteLight
#check FiniteMarks.finite_obstructions
#print axioms FiniteMarks.finite_obstructions
#check FiniteMarks.fixed_interior
#print axioms FiniteMarks.fixed_interior
#print FiniteMarks.gap
#print axioms FiniteMarks.gap
#check FiniteMarks.global_stop
#print axioms FiniteMarks.global_stop
#print FiniteMarks.halts
#print axioms FiniteMarks.halts
#check FiniteMarks.impossible
#print axioms FiniteMarks.impossible
#check FiniteMarks.intersection_loss
#print axioms FiniteMarks.intersection_loss
#check FiniteMarks.join_distance
#print axioms FiniteMarks.join_distance
#check FiniteMarks.keep_separation
#print axioms FiniteMarks.keep_separation
#check FiniteMarks.keep_tail
#print axioms FiniteMarks.keep_tail
#check FiniteMarks.minimizing
#print axioms FiniteMarks.minimizing
#check FiniteMarks.modulus_limit
#print axioms FiniteMarks.modulus_limit
#check FiniteMarks.monotone_gain
#print axioms FiniteMarks.monotone_gain
#check FiniteMarks.net_bound
#print axioms FiniteMarks.net_bound
#check FiniteMarks.no_cap
#print axioms FiniteMarks.no_cap
#check FiniteMarks.no_growth
#print axioms FiniteMarks.no_growth
#check FiniteMarks.on_image
#print axioms FiniteMarks.on_image
#check FiniteMarks.opposite_answers
#print axioms FiniteMarks.opposite_answers
#check FiniteMarks.partition_estimate
#print axioms FiniteMarks.partition_estimate
#print FiniteMarks.patch
#print axioms FiniteMarks.patch
#check FiniteMarks.patch_core
#print axioms FiniteMarks.patch_core
#check FiniteMarks.patch_valid
#print axioms FiniteMarks.patch_valid
#check FiniteMarks.piece_gain
#print axioms FiniteMarks.piece_gain
#check FiniteMarks.preserve_global
#print axioms FiniteMarks.preserve_global
#check FiniteMarks.product_signal
#print axioms FiniteMarks.product_signal
#check FiniteMarks.projection
#print axioms FiniteMarks.projection
#print FiniteMarks.quiet
#print axioms FiniteMarks.quiet
#print FiniteMarks.reaches
#print axioms FiniteMarks.reaches
#print FiniteMarks.rejects
#print axioms FiniteMarks.rejects
#check FiniteMarks.restarts
#print axioms FiniteMarks.restarts
#print FiniteMarks.risk
#print axioms FiniteMarks.risk
#check FiniteMarks.segment_overlap
#print axioms FiniteMarks.segment_overlap
#print FiniteMarks.shade
#print axioms FiniteMarks.shade
#print FiniteMarks.side
#print axioms FiniteMarks.side
#check FiniteMarks.side_paid
#print axioms FiniteMarks.side_paid
#print FiniteMarks.simultaneous
#print axioms FiniteMarks.simultaneous
#check FiniteMarks.single_input
#print axioms FiniteMarks.single_input
#check FiniteMarks.small_often
#print axioms FiniteMarks.small_often
#check FiniteMarks.split_risk
#print axioms FiniteMarks.split_risk
#print FiniteMarks.squeeze
#print axioms FiniteMarks.squeeze
#check FiniteMarks.squeeze_valid
#print axioms FiniteMarks.squeeze_valid
#check FiniteMarks.stack_bound
#print axioms FiniteMarks.stack_bound
#check FiniteMarks.standard_faces
#print axioms FiniteMarks.standard_faces
#check FiniteMarks.stopping_mass
#print axioms FiniteMarks.stopping_mass
#check FiniteMarks.surviving_part
#print axioms FiniteMarks.surviving_part
#print FiniteMarks.tailFull
#print axioms FiniteMarks.tailFull
#check FiniteMarks.take_fixed_depth
#print axioms FiniteMarks.take_fixed_depth
#check FiniteMarks.tall_hat
#print axioms FiniteMarks.tall_hat
#print FiniteMarks.taper
#print axioms FiniteMarks.taper
#check FiniteMarks.taper_core
#print axioms FiniteMarks.taper_core
#check FiniteMarks.taper_other
#print axioms FiniteMarks.taper_other
#check FiniteMarks.terminal
#print axioms FiniteMarks.terminal
#check FiniteMarks.transmitted
#print axioms FiniteMarks.transmitted
#check FiniteMarks.two_bounds
#print axioms FiniteMarks.two_bounds
#check FiniteMarks.two_limits
#print axioms FiniteMarks.two_limits
#print FiniteMarks.uncovered
#print axioms FiniteMarks.uncovered
#check FiniteMarks.uncovered_open
#print axioms FiniteMarks.uncovered_open
#check FiniteMarks.uniform_block
#print axioms FiniteMarks.uniform_block
#print FiniteMarks.valid
#print axioms FiniteMarks.valid
