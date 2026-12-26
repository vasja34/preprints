module
import SmithLayers.All

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#check SmithLayers.Affine.leading_sum
#print axioms SmithLayers.Affine.leading_sum
#print SmithLayers.Affine.reading
#print axioms SmithLayers.Affine.reading
#check SmithLayers.Affine.threshold
#print axioms SmithLayers.Affine.threshold
#check SmithLayers.Affine.separate
#print axioms SmithLayers.Affine.separate
#print SmithLayers.Controls.rows
#print axioms SmithLayers.Controls.rows
#print SmithLayers.Controls.edge
#print axioms SmithLayers.Controls.edge
#print SmithLayers.Controls.adj
#print axioms SmithLayers.Controls.adj
#check SmithLayers.Controls.first_column
#print axioms SmithLayers.Controls.first_column
#check SmithLayers.Controls.near_columns
#print axioms SmithLayers.Controls.near_columns
#print SmithLayers.Controls.chosen
#print axioms SmithLayers.Controls.chosen
#print SmithLayers.Controls.modulus
#print axioms SmithLayers.Controls.modulus
#check SmithLayers.Controls.det_anchor
#print axioms SmithLayers.Controls.det_anchor
#print SmithLayers.Controls.residual
#print axioms SmithLayers.Controls.residual
#check SmithLayers.Controls.on_block
#print axioms SmithLayers.Controls.on_block
#check SmithLayers.Controls.on_remaining
#print axioms SmithLayers.Controls.on_remaining
#check SmithLayers.Controls.block_solved
#print axioms SmithLayers.Controls.block_solved
#check SmithLayers.Controls.multiplied
#print axioms SmithLayers.Controls.multiplied
#check SmithLayers.Controls.one_iff
#print axioms SmithLayers.Controls.one_iff
#check SmithLayers.Controls.divided_rank
#print axioms SmithLayers.Controls.divided_rank
#print SmithLayers.Controls.insertion
#print axioms SmithLayers.Controls.insertion
#check SmithLayers.Controls.insertion_bijective
#print axioms SmithLayers.Controls.insertion_bijective
#check SmithLayers.Controls.fix_count
#print axioms SmithLayers.Controls.fix_count
#check SmithLayers.Controls.beta_range
#print axioms SmithLayers.Controls.beta_range
#print SmithLayers.Weighted.Hand.singles
#print axioms SmithLayers.Weighted.Hand.singles
#print SmithLayers.Weighted.Hand.pairs
#print axioms SmithLayers.Weighted.Hand.pairs
#print SmithLayers.Weighted.Hand.one
#print axioms SmithLayers.Weighted.Hand.one
#print SmithLayers.Weighted.Hand.two
#print axioms SmithLayers.Weighted.Hand.two
#print SmithLayers.Weighted.Hand.coefficients
#print axioms SmithLayers.Weighted.Hand.coefficients
#print SmithLayers.Weighted.Hand.totalAt
#print axioms SmithLayers.Weighted.Hand.totalAt
#check SmithLayers.Weighted.Hand.sums
#print axioms SmithLayers.Weighted.Hand.sums
#check SmithLayers.Weighted.Hand.prescribed
#print axioms SmithLayers.Weighted.Hand.prescribed
#check SmithLayers.Weighted.Hand.recover
#print axioms SmithLayers.Weighted.Hand.recover
#print SmithLayers.Weighted.Hand.solution
#print axioms SmithLayers.Weighted.Hand.solution
#check SmithLayers.Weighted.Hand.heavy
#print axioms SmithLayers.Weighted.Hand.heavy
#check SmithLayers.Weighted.Hand.light
#print axioms SmithLayers.Weighted.Hand.light
#check SmithLayers.Weighted.Hand.table
#print axioms SmithLayers.Weighted.Hand.table
#check SmithLayers.Weighted.Hand.allowed
#print axioms SmithLayers.Weighted.Hand.allowed
#check SmithLayers.Weighted.Hand.test
#print axioms SmithLayers.Weighted.Hand.test
#check SmithLayers.Weighted.Hand.exact_test
#print axioms SmithLayers.Weighted.Hand.exact_test
#check SmithLayers.Weighted.Hand.repair
#print axioms SmithLayers.Weighted.Hand.repair
#print SmithLayers.Controls.down
#print axioms SmithLayers.Controls.down
#check SmithLayers.Controls.down_on
#print axioms SmithLayers.Controls.down_on
#print SmithLayers.Controls.projection
#print axioms SmithLayers.Controls.projection
#check SmithLayers.Controls.exact_lift
#print axioms SmithLayers.Controls.exact_lift
#check SmithLayers.Controls.shift
#print axioms SmithLayers.Controls.shift
#check SmithLayers.Controls.shift_zero
#print axioms SmithLayers.Controls.shift_zero
#print SmithLayers.Controls.divided
#print axioms SmithLayers.Controls.divided
#check SmithLayers.Controls.divided_mul
#print axioms SmithLayers.Controls.divided_mul
#print SmithLayers.Controls.obstruction
#print axioms SmithLayers.Controls.obstruction
#check SmithLayers.Controls.obstruction_on
#print axioms SmithLayers.Controls.obstruction_on
#print SmithLayers.Controls.beta
#print axioms SmithLayers.Controls.beta
#check SmithLayers.Controls.beta_zero
#print axioms SmithLayers.Controls.beta_zero
#print SmithLayers.Pins.Fixture.Space
#print axioms SmithLayers.Pins.Fixture.Space
#print SmithLayers.Pins.Fixture.eqn
#print axioms SmithLayers.Pins.Fixture.eqn
#print SmithLayers.Pins.Fixture.A
#print axioms SmithLayers.Pins.Fixture.A
#print SmithLayers.Pins.Fixture.B
#print axioms SmithLayers.Pins.Fixture.B
#print SmithLayers.Pins.Fixture.C
#print axioms SmithLayers.Pins.Fixture.C
#check SmithLayers.Pins.Fixture.a_iff
#print axioms SmithLayers.Pins.Fixture.a_iff
#check SmithLayers.Pins.Fixture.b_iff
#print axioms SmithLayers.Pins.Fixture.b_iff
#check SmithLayers.Pins.Fixture.c_iff
#print axioms SmithLayers.Pins.Fixture.c_iff
#check SmithLayers.Pins.Fixture.frames
#print axioms SmithLayers.Pins.Fixture.frames
#check SmithLayers.Pins.Fixture.intersections
#print axioms SmithLayers.Pins.Fixture.intersections
#check SmithLayers.Pins.Fixture.all
#print axioms SmithLayers.Pins.Fixture.all
#check SmithLayers.Pins.Fixture.lower
#print axioms SmithLayers.Pins.Fixture.lower
#print SmithLayers.Pins.Fixture.second
#print axioms SmithLayers.Pins.Fixture.second
#check SmithLayers.Pins.Fixture.ker_second
#print axioms SmithLayers.Pins.Fixture.ker_second
#print SmithLayers.Pins.Fixture.cyclic
#print axioms SmithLayers.Pins.Fixture.cyclic
#check SmithLayers.Pins.Fixture.predicted
#print axioms SmithLayers.Pins.Fixture.predicted
#check SmithLayers.Pins.Fixture.examples
#print axioms SmithLayers.Pins.Fixture.examples
#check SmithLayers.Controls.bound_ne
#print axioms SmithLayers.Controls.bound_ne
#print SmithLayers.Controls.primePart
#print axioms SmithLayers.Controls.primePart
#check SmithLayers.Controls.separate_tests
#print axioms SmithLayers.Controls.separate_tests
#check SmithLayers.Controls.on_divided
#print axioms SmithLayers.Controls.on_divided
#check SmithLayers.Controls.divided_zero
#print axioms SmithLayers.Controls.divided_zero
#check SmithLayers.Controls.lift_fibre
#print axioms SmithLayers.Controls.lift_fibre
#print SmithLayers.Controls.Fix
#print axioms SmithLayers.Controls.Fix
#print SmithLayers.Controls.reduce
#print axioms SmithLayers.Controls.reduce
#print SmithLayers.Controls.reps
#print axioms SmithLayers.Controls.reps
#check SmithLayers.Controls.rep
#print axioms SmithLayers.Controls.rep
#check SmithLayers.Controls.vanishes
#print axioms SmithLayers.Controls.vanishes
#check SmithLayers.Controls.sum_red
#print axioms SmithLayers.Controls.sum_red
#check SmithLayers.Controls.agree
#print axioms SmithLayers.Controls.agree
#check SmithLayers.Controls.reduction_action
#print axioms SmithLayers.Controls.reduction_action
#check SmithLayers.Controls.divide_eq
#print axioms SmithLayers.Controls.divide_eq
#check SmithLayers.Controls.cancel_p
#print axioms SmithLayers.Controls.cancel_p
#check SmithLayers.Controls.full_minor
#print axioms SmithLayers.Controls.full_minor
#check SmithLayers.Controls.recover
#print axioms SmithLayers.Controls.recover
#print SmithLayers.Signed.seven
#print axioms SmithLayers.Signed.seven
#print SmithLayers.Signed.digits
#print axioms SmithLayers.Signed.digits
#print SmithLayers.Signed.weights
#print axioms SmithLayers.Signed.weights
#print SmithLayers.Signed.stack
#print axioms SmithLayers.Signed.stack
#print SmithLayers.Signed.test
#print axioms SmithLayers.Signed.test
#check SmithLayers.Signed.decode
#print axioms SmithLayers.Signed.decode
#print SmithLayers.Signed.V
#print axioms SmithLayers.Signed.V
#print SmithLayers.Signed.W
#print axioms SmithLayers.Signed.W
#print SmithLayers.Signed.X
#print axioms SmithLayers.Signed.X
#print SmithLayers.Signed.Y
#print axioms SmithLayers.Signed.Y
#print SmithLayers.Signed.factors
#print axioms SmithLayers.Signed.factors
#check SmithLayers.Signed.changes
#print axioms SmithLayers.Signed.changes
#check SmithLayers.Signed.ordered
#print axioms SmithLayers.Signed.ordered
#check SmithLayers.Signed.smith
#print axioms SmithLayers.Signed.smith
#check SmithLayers.Signed.divisors
#print axioms SmithLayers.Signed.divisors
#check SmithLayers.Signed.loss
#print axioms SmithLayers.Signed.loss
#check SmithLayers.Signed.depth_two
#print axioms SmithLayers.Signed.depth_two
#print SmithLayers.Controls.change
#print axioms SmithLayers.Controls.change
#check SmithLayers.Controls.solve_exists
#print axioms SmithLayers.Controls.solve_exists
#check SmithLayers.Controls.all_inputs
#print axioms SmithLayers.Controls.all_inputs
#check SmithLayers.Controls.killed_part
#print axioms SmithLayers.Controls.killed_part
#check SmithLayers.Controls.transport
#print axioms SmithLayers.Controls.transport
#print SmithLayers.Controls.solved
#print axioms SmithLayers.Controls.solved
#check SmithLayers.Controls.solved_kernels
#print axioms SmithLayers.Controls.solved_kernels
#check SmithLayers.Controls.rank_after_clearing
#print axioms SmithLayers.Controls.rank_after_clearing
#print SmithLayers.Controls.Cleared
#print axioms SmithLayers.Controls.Cleared
#check SmithLayers.Controls.cleared_count
#print axioms SmithLayers.Controls.cleared_count
#check SmithLayers.Controls.counting
#print axioms SmithLayers.Controls.counting
#check SmithLayers.Controls.unit_clear
#print axioms SmithLayers.Controls.unit_clear
#print SmithLayers.Controls.pivoting
#print axioms SmithLayers.Controls.pivoting
#print SmithLayers.Controls.UnitsAt
#print axioms SmithLayers.Controls.UnitsAt
#print SmithLayers.Controls.LeftAt
#print axioms SmithLayers.Controls.LeftAt
#print SmithLayers.Controls.UnitsOut
#print axioms SmithLayers.Controls.UnitsOut
#print SmithLayers.Controls.LeftOut
#print axioms SmithLayers.Controls.LeftOut
#check SmithLayers.Controls.nonzero
#print axioms SmithLayers.Controls.nonzero
#print SmithLayers.Controls.unitMatch
#print axioms SmithLayers.Controls.unitMatch
#print SmithLayers.Controls.AtTwo
#print axioms SmithLayers.Controls.AtTwo
#print SmithLayers.Controls.partition
#print axioms SmithLayers.Controls.partition
#check SmithLayers.Controls.is_unit
#print axioms SmithLayers.Controls.is_unit
#print SmithLayers.Controls.rescale
#print axioms SmithLayers.Controls.rescale
#print SmithLayers.Controls.inputAt
#print axioms SmithLayers.Controls.inputAt
#print SmithLayers.Controls.outputAt
#print axioms SmithLayers.Controls.outputAt
