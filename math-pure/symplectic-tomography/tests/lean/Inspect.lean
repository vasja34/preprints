import SymplecticTomography

/-! Statement signatures with explicit arguments, then every foundation report. -/
set_option pp.universes true
set_option pp.funBinderTypes true
set_option format.width 124

#print propext
#print Classical.choice
#print Quot.sound

#check @SymplecticTomography.Axes.Query
#print axioms SymplecticTomography.Axes.Query
#check @SymplecticTomography.Axes.design
#print axioms SymplecticTomography.Axes.design
#check @SymplecticTomography.Axes.fixed
#print axioms SymplecticTomography.Axes.fixed
#check @SymplecticTomography.Axes.label
#print axioms SymplecticTomography.Axes.label
#check @SymplecticTomography.Axes.left
#print axioms SymplecticTomography.Axes.left
#check @SymplecticTomography.Axes.length_eq
#print axioms SymplecticTomography.Axes.length_eq
#check @SymplecticTomography.Axes.marked
#print axioms SymplecticTomography.Axes.marked
#check @SymplecticTomography.Axes.observe
#print axioms SymplecticTomography.Axes.observe
#check @SymplecticTomography.Axes.optimal
#print axioms SymplecticTomography.Axes.optimal
#check @SymplecticTomography.Axes.right
#print axioms SymplecticTomography.Axes.right
#check @SymplecticTomography.Certificate.B
#print axioms SymplecticTomography.Certificate.B
#check @SymplecticTomography.Certificate.B_add
#print axioms SymplecticTomography.Certificate.B_add
#check @SymplecticTomography.Certificate.B_comm
#print axioms SymplecticTomography.Certificate.B_comm
#check @SymplecticTomography.Certificate.B_self_turn
#print axioms SymplecticTomography.Certificate.B_self_turn
#check @SymplecticTomography.Certificate.B_smul
#print axioms SymplecticTomography.Certificate.B_smul
#check @SymplecticTomography.Certificate.B_sub
#print axioms SymplecticTomography.Certificate.B_sub
#check @SymplecticTomography.Certificate.froSq
#print axioms SymplecticTomography.Certificate.froSq
#check @SymplecticTomography.Certificate.fro_eq
#print axioms SymplecticTomography.Certificate.fro_eq
#check @SymplecticTomography.Certificate.fro_nonneg
#print axioms SymplecticTomography.Certificate.fro_nonneg
#check @SymplecticTomography.Certificate.fro_sum
#print axioms SymplecticTomography.Certificate.fro_sum
#check @SymplecticTomography.Certificate.fro_turn
#print axioms SymplecticTomography.Certificate.fro_turn
#check @SymplecticTomography.Certificate.secant
#print axioms SymplecticTomography.Certificate.secant
#check @SymplecticTomography.Certificate.strict_trace
#print axioms SymplecticTomography.Certificate.strict_trace
#check @SymplecticTomography.Certificate.turn
#print axioms SymplecticTomography.Certificate.turn
#check @SymplecticTomography.Certificate.turn_inv
#print axioms SymplecticTomography.Certificate.turn_inv
#check @SymplecticTomography.Certificate.turn_symm
#print axioms SymplecticTomography.Certificate.turn_symm
#check @SymplecticTomography.Certificate.turn_twice
#print axioms SymplecticTomography.Certificate.turn_twice
#check @SymplecticTomography.Consistent
#print axioms SymplecticTomography.Consistent
#check @SymplecticTomography.Fixed
#print axioms SymplecticTomography.Fixed
#check @SymplecticTomography.Fixed.map
#print axioms SymplecticTomography.Fixed.map
#check @SymplecticTomography.Fixed.solves
#print axioms SymplecticTomography.Fixed.solves
#check @SymplecticTomography.Form
#print axioms SymplecticTomography.Form
#check @SymplecticTomography.Frame
#print axioms SymplecticTomography.Frame
#check @SymplecticTomography.Grid
#print axioms SymplecticTomography.Grid
#check @SymplecticTomography.Label
#print axioms SymplecticTomography.Label
#check @SymplecticTomography.Last.Fibre
#print axioms SymplecticTomography.Last.Fibre
#check @SymplecticTomography.Last.Fibre.step
#print axioms SymplecticTomography.Last.Fibre.step
#check @SymplecticTomography.Last.coercive
#print axioms SymplecticTomography.Last.coercive
#check @SymplecticTomography.Last.cost
#print axioms SymplecticTomography.Last.cost
#check @SymplecticTomography.Last.cost_cont
#print axioms SymplecticTomography.Last.cost_cont
#check @SymplecticTomography.Last.cost_smul
#print axioms SymplecticTomography.Last.cost_smul
#check @SymplecticTomography.Last.fails
#print axioms SymplecticTomography.Last.fails
#check @SymplecticTomography.Last.move
#print axioms SymplecticTomography.Last.move
#check @SymplecticTomography.Last.move_apply
#print axioms SymplecticTomography.Last.move_apply
#check @SymplecticTomography.Last.move_changes
#print axioms SymplecticTomography.Last.move_changes
#check @SymplecticTomography.Last.move_mem
#print axioms SymplecticTomography.Last.move_mem
#check @SymplecticTomography.Marking
#print axioms SymplecticTomography.Marking
#check @SymplecticTomography.Marking.calibration
#print axioms SymplecticTomography.Marking.calibration
#check @SymplecticTomography.Marking.cuts
#print axioms SymplecticTomography.Marking.cuts
#check @SymplecticTomography.Marking.fixed
#print axioms SymplecticTomography.Marking.fixed
#check @SymplecticTomography.Marking.mixed
#print axioms SymplecticTomography.Marking.mixed
#check @SymplecticTomography.Marking.original
#print axioms SymplecticTomography.Marking.original
#check @SymplecticTomography.Marking.reply
#print axioms SymplecticTomography.Marking.reply
#check @SymplecticTomography.Marking.sums
#print axioms SymplecticTomography.Marking.sums
#check @SymplecticTomography.Marking.transfer
#print axioms SymplecticTomography.Marking.transfer
#check @SymplecticTomography.Mixed.analytic_axis
#print axioms SymplecticTomography.Mixed.analytic_axis
#check @SymplecticTomography.Mixed.analytic_block
#print axioms SymplecticTomography.Mixed.analytic_block
#check @SymplecticTomography.Mixed.analytic_collect
#print axioms SymplecticTomography.Mixed.analytic_collect
#check @SymplecticTomography.Mixed.analytic_convert
#print axioms SymplecticTomography.Mixed.analytic_convert
#check @SymplecticTomography.Mixed.analytic_data
#print axioms SymplecticTomography.Mixed.analytic_data
#check @SymplecticTomography.Mixed.analytic_decode
#print axioms SymplecticTomography.Mixed.analytic_decode
#check @SymplecticTomography.Mixed.analytic_recover
#print axioms SymplecticTomography.Mixed.analytic_recover
#check @SymplecticTomography.Mixed.axis_sector
#print axioms SymplecticTomography.Mixed.axis_sector
#check @SymplecticTomography.Mixed.collect
#print axioms SymplecticTomography.Mixed.collect
#check @SymplecticTomography.Mixed.collect_mem
#print axioms SymplecticTomography.Mixed.collect_mem
#check @SymplecticTomography.Mixed.collect_raw
#print axioms SymplecticTomography.Mixed.collect_raw
#check @SymplecticTomography.Mixed.cols
#print axioms SymplecticTomography.Mixed.cols
#check @SymplecticTomography.Mixed.convert
#print axioms SymplecticTomography.Mixed.convert
#check @SymplecticTomography.Mixed.convert_collect
#print axioms SymplecticTomography.Mixed.convert_collect
#check @SymplecticTomography.Mixed.convert_injective
#print axioms SymplecticTomography.Mixed.convert_injective
#check @SymplecticTomography.Mixed.decode
#print axioms SymplecticTomography.Mixed.decode
#check @SymplecticTomography.Mixed.decode_left_raw
#print axioms SymplecticTomography.Mixed.decode_left_raw
#check @SymplecticTomography.Mixed.decode_right_raw
#print axioms SymplecticTomography.Mixed.decode_right_raw
#check @SymplecticTomography.Mixed.design
#print axioms SymplecticTomography.Mixed.design
#check @SymplecticTomography.Mixed.design_length
#print axioms SymplecticTomography.Mixed.design_length
#check @SymplecticTomography.Mixed.diag
#print axioms SymplecticTomography.Mixed.diag
#check @SymplecticTomography.Mixed.diag_collect
#print axioms SymplecticTomography.Mixed.diag_collect
#check @SymplecticTomography.Mixed.dict
#print axioms SymplecticTomography.Mixed.dict
#check @SymplecticTomography.Mixed.dict_iff
#print axioms SymplecticTomography.Mixed.dict_iff
#check @SymplecticTomography.Mixed.dict_image
#print axioms SymplecticTomography.Mixed.dict_image
#check @SymplecticTomography.Mixed.dict_mem
#print axioms SymplecticTomography.Mixed.dict_mem
#check @SymplecticTomography.Mixed.domain
#print axioms SymplecticTomography.Mixed.domain
#check @SymplecticTomography.Mixed.domain_open
#print axioms SymplecticTomography.Mixed.domain_open
#check @SymplecticTomography.Mixed.fixed
#print axioms SymplecticTomography.Mixed.fixed
#check @SymplecticTomography.Mixed.global_coordinates
#print axioms SymplecticTomography.Mixed.global_coordinates
#check @SymplecticTomography.Mixed.left
#print axioms SymplecticTomography.Mixed.left
#check @SymplecticTomography.Mixed.ordered_eq
#print axioms SymplecticTomography.Mixed.ordered_eq
#check @SymplecticTomography.Mixed.rawBox
#print axioms SymplecticTomography.Mixed.rawBox
#check @SymplecticTomography.Mixed.rawBox_open
#print axioms SymplecticTomography.Mixed.rawBox_open
#check @SymplecticTomography.Mixed.rawDomain
#print axioms SymplecticTomography.Mixed.rawDomain
#check @SymplecticTomography.Mixed.raw_image
#print axioms SymplecticTomography.Mixed.raw_image
#check @SymplecticTomography.Mixed.raw_open
#print axioms SymplecticTomography.Mixed.raw_open
#check @SymplecticTomography.Mixed.recover
#print axioms SymplecticTomography.Mixed.recover
#check @SymplecticTomography.Mixed.recover_dict
#print axioms SymplecticTomography.Mixed.recover_dict
#check @SymplecticTomography.Mixed.recover_spec
#print axioms SymplecticTomography.Mixed.recover_spec
#check @SymplecticTomography.Mixed.right
#print axioms SymplecticTomography.Mixed.right
#check @SymplecticTomography.Mixed.solution
#print axioms SymplecticTomography.Mixed.solution
#check @SymplecticTomography.Mixed.solution_columns
#print axioms SymplecticTomography.Mixed.solution_columns
#check @SymplecticTomography.Mixed.solution_spec
#print axioms SymplecticTomography.Mixed.solution_spec
#check @SymplecticTomography.Mixed.solution_step
#print axioms SymplecticTomography.Mixed.solution_step
#check @SymplecticTomography.Mixed.tailAt
#print axioms SymplecticTomography.Mixed.tailAt
#check @SymplecticTomography.Original.Query
#print axioms SymplecticTomography.Original.Query
#check @SymplecticTomography.Original.append_lengths
#print axioms SymplecticTomography.Original.append_lengths
#check @SymplecticTomography.Original.design
#print axioms SymplecticTomography.Original.design
#check @SymplecticTomography.Original.design_iff
#print axioms SymplecticTomography.Original.design_iff
#check @SymplecticTomography.Original.design_length
#print axioms SymplecticTomography.Original.design_length
#check @SymplecticTomography.Original.extra
#print axioms SymplecticTomography.Original.extra
#check @SymplecticTomography.Original.fixed
#print axioms SymplecticTomography.Original.fixed
#check @SymplecticTomography.Original.left
#print axioms SymplecticTomography.Original.left
#check @SymplecticTomography.Original.measured
#print axioms SymplecticTomography.Original.measured
#check @SymplecticTomography.Original.observe
#print axioms SymplecticTomography.Original.observe
#check @SymplecticTomography.Original.right
#print axioms SymplecticTomography.Original.right
#check @SymplecticTomography.Parameters
#print axioms SymplecticTomography.Parameters
#check @SymplecticTomography.Phase
#print axioms SymplecticTomography.Phase
#check @SymplecticTomography.Phi
#print axioms SymplecticTomography.Phi
#check @SymplecticTomography.Phi_continuous
#print axioms SymplecticTomography.Phi_continuous
#check @SymplecticTomography.Phi_derivative
#print axioms SymplecticTomography.Phi_derivative
#check @SymplecticTomography.Phi_integral
#print axioms SymplecticTomography.Phi_integral
#check @SymplecticTomography.Phi_regular
#print axioms SymplecticTomography.Phi_regular
#check @SymplecticTomography.Phi_strict
#print axioms SymplecticTomography.Phi_strict
#check @SymplecticTomography.Phi_zero
#print axioms SymplecticTomography.Phi_zero
#check @SymplecticTomography.Probe
#print axioms SymplecticTomography.Probe
#check @SymplecticTomography.Quadratic.Ix
#print axioms SymplecticTomography.Quadratic.Ix
#check @SymplecticTomography.Quadratic.Iy
#print axioms SymplecticTomography.Quadratic.Iy
#check @SymplecticTomography.Quadratic.attained
#print axioms SymplecticTomography.Quadratic.attained
#check @SymplecticTomography.Quadratic.bits
#print axioms SymplecticTomography.Quadratic.bits
#check @SymplecticTomography.Quadratic.exampleFamily
#print axioms SymplecticTomography.Quadratic.exampleFamily
#check @SymplecticTomography.Quadratic.family_consistent
#print axioms SymplecticTomography.Quadratic.family_consistent
#check @SymplecticTomography.Quadratic.family_injective
#print axioms SymplecticTomography.Quadratic.family_injective
#check @SymplecticTomography.Quadratic.family_mem
#print axioms SymplecticTomography.Quadratic.family_mem
#check @SymplecticTomography.Quadratic.fibre
#print axioms SymplecticTomography.Quadratic.fibre
#check @SymplecticTomography.Quadratic.fibre_bound
#print axioms SymplecticTomography.Quadratic.fibre_bound
#check @SymplecticTomography.Quadratic.first
#print axioms SymplecticTomography.Quadratic.first
#check @SymplecticTomography.Quadratic.initial
#print axioms SymplecticTomography.Quadratic.initial
#check @SymplecticTomography.Quadratic.initial_data
#print axioms SymplecticTomography.Quadratic.initial_data
#check @SymplecticTomography.Quadratic.initial_iff
#print axioms SymplecticTomography.Quadratic.initial_iff
#check @SymplecticTomography.Quadratic.initial_length
#print axioms SymplecticTomography.Quadratic.initial_length
#check @SymplecticTomography.Quadratic.longer
#print axioms SymplecticTomography.Quadratic.longer
#check @SymplecticTomography.Quadratic.longer_cuts
#print axioms SymplecticTomography.Quadratic.longer_cuts
#check @SymplecticTomography.Quadratic.longer_fixed
#print axioms SymplecticTomography.Quadratic.longer_fixed
#check @SymplecticTomography.Quadratic.longer_length
#print axioms SymplecticTomography.Quadratic.longer_length
#check @SymplecticTomography.Quadratic.partners
#print axioms SymplecticTomography.Quadratic.partners
#check @SymplecticTomography.Quadratic.recover_bits
#print axioms SymplecticTomography.Quadratic.recover_bits
#check @SymplecticTomography.Quadratic.remaining
#print axioms SymplecticTomography.Quadratic.remaining
#check @SymplecticTomography.Quadratic.second
#print axioms SymplecticTomography.Quadratic.second
#check @SymplecticTomography.Quadratic.signs
#print axioms SymplecticTomography.Quadratic.signs
#check @SymplecticTomography.Regular.Chart
#print axioms SymplecticTomography.Regular.Chart
#check @SymplecticTomography.Regular.Chart.center
#print axioms SymplecticTomography.Regular.Chart.center
#check @SymplecticTomography.Regular.Chart.cut
#print axioms SymplecticTomography.Regular.Chart.cut
#check @SymplecticTomography.Regular.Chart.near
#print axioms SymplecticTomography.Regular.Chart.near
#check @SymplecticTomography.Regular.Patch
#print axioms SymplecticTomography.Regular.Patch
#check @SymplecticTomography.Regular.Patch.no_min
#print axioms SymplecticTomography.Regular.Patch.no_min
#check @SymplecticTomography.Regular.Rich
#print axioms SymplecticTomography.Regular.Rich
#check @SymplecticTomography.Regular.Rich.not_singleton
#print axioms SymplecticTomography.Regular.Rich.not_singleton
#check @SymplecticTomography.Regular.analytic_iterate
#print axioms SymplecticTomography.Regular.analytic_iterate
#check @SymplecticTomography.Regular.bad_countable
#print axioms SymplecticTomography.Regular.bad_countable
#check @SymplecticTomography.Regular.countable_local
#print axioms SymplecticTomography.Regular.countable_local
#check @SymplecticTomography.Regular.critical
#print axioms SymplecticTomography.Regular.critical
#check @SymplecticTomography.Regular.critical_comp
#print axioms SymplecticTomography.Regular.critical_comp
#check @SymplecticTomography.Regular.critical_values
#print axioms SymplecticTomography.Regular.critical_values
#check @SymplecticTomography.Regular.dimension_bound
#print axioms SymplecticTomography.Regular.dimension_bound
#check @SymplecticTomography.Regular.flat
#print axioms SymplecticTomography.Regular.flat
#check @SymplecticTomography.Regular.last_bound
#print axioms SymplecticTomography.Regular.last_bound
#check @SymplecticTomography.Regular.level_chart
#print axioms SymplecticTomography.Regular.level_chart
#check @SymplecticTomography.Regular.scalar_slice
#print axioms SymplecticTomography.Regular.scalar_slice
#check @SymplecticTomography.Regular.select_level
#print axioms SymplecticTomography.Regular.select_level
#check @SymplecticTomography.Solves
#print axioms SymplecticTomography.Solves
#check @SymplecticTomography.Solves.extend
#print axioms SymplecticTomography.Solves.extend
#check @SymplecticTomography.Solves.follow
#print axioms SymplecticTomography.Solves.follow
#check @SymplecticTomography.Solves.onto
#print axioms SymplecticTomography.Solves.onto
#check @SymplecticTomography.Solves.pullback
#print axioms SymplecticTomography.Solves.pullback
#check @SymplecticTomography.Solves.restrict
#print axioms SymplecticTomography.Solves.restrict
#check @SymplecticTomography.Solves.simulate
#print axioms SymplecticTomography.Solves.simulate
#check @SymplecticTomography.Sq
#print axioms SymplecticTomography.Sq
#check @SymplecticTomography.Strict
#print axioms SymplecticTomography.Strict
#check @SymplecticTomography.Triangle
#print axioms SymplecticTomography.Triangle
#check @SymplecticTomography.Up
#print axioms SymplecticTomography.Up
#check @SymplecticTomography.Vec
#print axioms SymplecticTomography.Vec
#check @SymplecticTomography.WithSums.Name
#print axioms SymplecticTomography.WithSums.Name
#check @SymplecticTomography.WithSums.Query
#print axioms SymplecticTomography.WithSums.Query
#check @SymplecticTomography.WithSums.design
#print axioms SymplecticTomography.WithSums.design
#check @SymplecticTomography.WithSums.design_length
#print axioms SymplecticTomography.WithSums.design_length
#check @SymplecticTomography.WithSums.extra
#print axioms SymplecticTomography.WithSums.extra
#check @SymplecticTomography.WithSums.fixed
#print axioms SymplecticTomography.WithSums.fixed
#check @SymplecticTomography.WithSums.includeAxes
#print axioms SymplecticTomography.WithSums.includeAxes
#check @SymplecticTomography.WithSums.label
#print axioms SymplecticTomography.WithSums.label
#check @SymplecticTomography.WithSums.observe
#print axioms SymplecticTomography.WithSums.observe
#check @SymplecticTomography.admissible
#print axioms SymplecticTomography.admissible
#check @SymplecticTomography.all_angles
#print axioms SymplecticTomography.all_angles
#check @SymplecticTomography.along
#print axioms SymplecticTomography.along
#check @SymplecticTomography.alongPoly
#print axioms SymplecticTomography.alongPoly
#check @SymplecticTomography.along_eval
#print axioms SymplecticTomography.along_eval
#check @SymplecticTomography.analytic_apply
#print axioms SymplecticTomography.analytic_apply
#check @SymplecticTomography.analytic_column
#print axioms SymplecticTomography.analytic_column
#check @SymplecticTomography.analytic_coordinates
#print axioms SymplecticTomography.analytic_coordinates
#check @SymplecticTomography.analytic_dot
#print axioms SymplecticTomography.analytic_dot
#check @SymplecticTomography.analytic_energy
#print axioms SymplecticTomography.analytic_energy
#check @SymplecticTomography.analytic_inverse
#print axioms SymplecticTomography.analytic_inverse
#check @SymplecticTomography.analytic_leading
#print axioms SymplecticTomography.analytic_leading
#check @SymplecticTomography.analytic_lift
#print axioms SymplecticTomography.analytic_lift
#check @SymplecticTomography.analytic_lower
#print axioms SymplecticTomography.analytic_lower
#check @SymplecticTomography.analytic_pair
#print axioms SymplecticTomography.analytic_pair
#check @SymplecticTomography.analytic_parameterize
#print axioms SymplecticTomography.analytic_parameterize
#check @SymplecticTomography.analytic_principal
#print axioms SymplecticTomography.analytic_principal
#check @SymplecticTomography.analytic_radius
#print axioms SymplecticTomography.analytic_radius
#check @SymplecticTomography.analytic_restriction
#print axioms SymplecticTomography.analytic_restriction
#check @SymplecticTomography.analytic_shear
#print axioms SymplecticTomography.analytic_shear
#check @SymplecticTomography.angleMatch
#print axioms SymplecticTomography.angleMatch
#check @SymplecticTomography.arbitrary_entries
#print axioms SymplecticTomography.arbitrary_entries
#check @SymplecticTomography.assemble
#print axioms SymplecticTomography.assemble
#check @SymplecticTomography.assemble_model
#print axioms SymplecticTomography.assemble_model
#check @SymplecticTomography.assembled_code
#print axioms SymplecticTomography.assembled_code
#check @SymplecticTomography.at_entry
#print axioms SymplecticTomography.at_entry
#check @SymplecticTomography.at_index
#print axioms SymplecticTomography.at_index
#check @SymplecticTomography.avoids_collision
#print axioms SymplecticTomography.avoids_collision
#check @SymplecticTomography.axes_insufficient
#print axioms SymplecticTomography.axes_insufficient
#check @SymplecticTomography.axis
#print axioms SymplecticTomography.axis
#check @SymplecticTomography.axisMeet
#print axioms SymplecticTomography.axisMeet
#check @SymplecticTomography.axis_apply
#print axioms SymplecticTomography.axis_apply
#check @SymplecticTomography.axis_corr
#print axioms SymplecticTomography.axis_corr
#check @SymplecticTomography.axis_corr_strict
#print axioms SymplecticTomography.axis_corr_strict
#check @SymplecticTomography.axis_ne
#print axioms SymplecticTomography.axis_ne
#check @SymplecticTomography.balance
#print axioms SymplecticTomography.balance
#check @SymplecticTomography.bearing_cut
#print axioms SymplecticTomography.bearing_cut
#check @SymplecticTomography.bearings
#print axioms SymplecticTomography.bearings
#check @SymplecticTomography.branch
#print axioms SymplecticTomography.branch
#check @SymplecticTomography.budget
#print axioms SymplecticTomography.budget
#check @SymplecticTomography.budget_pos
#print axioms SymplecticTomography.budget_pos
#check @SymplecticTomography.budgets
#print axioms SymplecticTomography.budgets
#check @SymplecticTomography.code_corr
#print axioms SymplecticTomography.code_corr
#check @SymplecticTomography.code_necessary
#print axioms SymplecticTomography.code_necessary
#check @SymplecticTomography.code_sufficient
#print axioms SymplecticTomography.code_sufficient
#check @SymplecticTomography.code_unique
#print axioms SymplecticTomography.code_unique
#check @SymplecticTomography.columnCode
#print axioms SymplecticTomography.columnCode
#check @SymplecticTomography.column_energy
#print axioms SymplecticTomography.column_energy
#check @SymplecticTomography.column_split
#print axioms SymplecticTomography.column_split
#check @SymplecticTomography.common_scale
#print axioms SymplecticTomography.common_scale
#check @SymplecticTomography.compatible
#print axioms SymplecticTomography.compatible
#check @SymplecticTomography.complete_square
#print axioms SymplecticTomography.complete_square
#check @SymplecticTomography.congruence
#print axioms SymplecticTomography.congruence
#check @SymplecticTomography.coordinates
#print axioms SymplecticTomography.coordinates
#check @SymplecticTomography.coordinates_parameterize
#print axioms SymplecticTomography.coordinates_parameterize
#check @SymplecticTomography.corr
#print axioms SymplecticTomography.corr
#check @SymplecticTomography.corr_analytic
#print axioms SymplecticTomography.corr_analytic
#check @SymplecticTomography.corr_mem
#print axioms SymplecticTomography.corr_mem
#check @SymplecticTomography.corr_scale
#print axioms SymplecticTomography.corr_scale
#check @SymplecticTomography.corr_strict
#print axioms SymplecticTomography.corr_strict
#check @SymplecticTomography.count_split
#print axioms SymplecticTomography.count_split
#check @SymplecticTomography.decodeColumn
#print axioms SymplecticTomography.decodeColumn
#check @SymplecticTomography.decodeTail
#print axioms SymplecticTomography.decodeTail
#check @SymplecticTomography.decode_analytic
#print axioms SymplecticTomography.decode_analytic
#check @SymplecticTomography.decode_left
#print axioms SymplecticTomography.decode_left
#check @SymplecticTomography.decode_right
#print axioms SymplecticTomography.decode_right
#check @SymplecticTomography.decompose
#print axioms SymplecticTomography.decompose
#check @SymplecticTomography.det_unit
#print axioms SymplecticTomography.det_unit
#check @SymplecticTomography.determinant
#print axioms SymplecticTomography.determinant
#check @SymplecticTomography.diagonal_count
#print axioms SymplecticTomography.diagonal_count
#check @SymplecticTomography.diagonal_formula
#print axioms SymplecticTomography.diagonal_formula
#check @SymplecticTomography.dot_corr
#print axioms SymplecticTomography.dot_corr
#check @SymplecticTomography.ellipsoid_factor
#print axioms SymplecticTomography.ellipsoid_factor
#check @SymplecticTomography.energy
#print axioms SymplecticTomography.energy
#check @SymplecticTomography.energy_add
#print axioms SymplecticTomography.energy_add
#check @SymplecticTomography.energy_axis
#print axioms SymplecticTomography.energy_axis
#check @SymplecticTomography.energy_congr
#print axioms SymplecticTomography.energy_congr
#check @SymplecticTomography.energy_lower
#print axioms SymplecticTomography.energy_lower
#check @SymplecticTomography.energy_optimal
#print axioms SymplecticTomography.energy_optimal
#check @SymplecticTomography.energy_upper
#print axioms SymplecticTomography.energy_upper
#check @SymplecticTomography.entry_symm
#print axioms SymplecticTomography.entry_symm
#check @SymplecticTomography.exact_image
#print axioms SymplecticTomography.exact_image
#check @SymplecticTomography.extendVec
#print axioms SymplecticTomography.extendVec
#check @SymplecticTomography.extend_at
#print axioms SymplecticTomography.extend_at
#check @SymplecticTomography.extend_mulVec
#print axioms SymplecticTomography.extend_mulVec
#check @SymplecticTomography.extend_off
#print axioms SymplecticTomography.extend_off
#check @SymplecticTomography.factor_pos
#print axioms SymplecticTomography.factor_pos
#check @SymplecticTomography.factors
#print axioms SymplecticTomography.factors
#check @SymplecticTomography.fill
#print axioms SymplecticTomography.fill
#check @SymplecticTomography.fill_pack
#print axioms SymplecticTomography.fill_pack
#check @SymplecticTomography.fill_symm
#print axioms SymplecticTomography.fill_symm
#check @SymplecticTomography.fixed_bounds
#print axioms SymplecticTomography.fixed_bounds
#check @SymplecticTomography.flip
#print axioms SymplecticTomography.flip
#check @SymplecticTomography.formMatrix
#print axioms SymplecticTomography.formMatrix
#check @SymplecticTomography.form_sign
#print axioms SymplecticTomography.form_sign
#check @SymplecticTomography.frame_convention
#print axioms SymplecticTomography.frame_convention
#check @SymplecticTomography.frame_iff
#print axioms SymplecticTomography.frame_iff
#check @SymplecticTomography.frequency
#print axioms SymplecticTomography.frequency
#check @SymplecticTomography.frequency_recovery
#print axioms SymplecticTomography.frequency_recovery
#check @SymplecticTomography.gram
#print axioms SymplecticTomography.gram
#check @SymplecticTomography.gram_energy
#print axioms SymplecticTomography.gram_energy
#check @SymplecticTomography.gram_factor
#print axioms SymplecticTomography.gram_factor
#check @SymplecticTomography.gram_identity
#print axioms SymplecticTomography.gram_identity
#check @SymplecticTomography.gram_iff
#print axioms SymplecticTomography.gram_iff
#check @SymplecticTomography.gram_mem
#print axioms SymplecticTomography.gram_mem
#check @SymplecticTomography.gram_pair
#print axioms SymplecticTomography.gram_pair
#check @SymplecticTomography.gram_range
#print axioms SymplecticTomography.gram_range
#check @SymplecticTomography.headSet
#print axioms SymplecticTomography.headSet
#check @SymplecticTomography.in_schedule
#print axioms SymplecticTomography.in_schedule
#check @SymplecticTomography.integerEnergy
#print axioms SymplecticTomography.integerEnergy
#check @SymplecticTomography.integer_direction
#print axioms SymplecticTomography.integer_direction
#check @SymplecticTomography.integer_separator
#print axioms SymplecticTomography.integer_separator
#check @SymplecticTomography.leading_pos
#print axioms SymplecticTomography.leading_pos
#check @SymplecticTomography.lengthMatch
#print axioms SymplecticTomography.lengthMatch
#check @SymplecticTomography.lengthOf
#print axioms SymplecticTomography.lengthOf
#check @SymplecticTomography.length_pos
#print axioms SymplecticTomography.length_pos
#check @SymplecticTomography.length_scale
#print axioms SymplecticTomography.length_scale
#check @SymplecticTomography.length_sq
#print axioms SymplecticTomography.length_sq
#check @SymplecticTomography.liftVec
#print axioms SymplecticTomography.liftVec
#check @SymplecticTomography.lift_energy
#print axioms SymplecticTomography.lift_energy
#check @SymplecticTomography.lift_read
#print axioms SymplecticTomography.lift_read
#check @SymplecticTomography.linear_analytic
#print axioms SymplecticTomography.linear_analytic
#check @SymplecticTomography.marked_budgets
#print axioms SymplecticTomography.marked_budgets
#check @SymplecticTomography.mem_head
#print axioms SymplecticTomography.mem_head
#check @SymplecticTomography.mixed_entry
#print axioms SymplecticTomography.mixed_entry
#check @SymplecticTomography.mixed_optimal
#print axioms SymplecticTomography.mixed_optimal
#check @SymplecticTomography.mixed_unique
#print axioms SymplecticTomography.mixed_unique
#check @SymplecticTomography.model
#print axioms SymplecticTomography.model
#check @SymplecticTomography.model_cases
#print axioms SymplecticTomography.model_cases
#check @SymplecticTomography.model_chart
#print axioms SymplecticTomography.model_chart
#check @SymplecticTomography.model_closed
#print axioms SymplecticTomography.model_closed
#check @SymplecticTomography.model_convention
#print axioms SymplecticTomography.model_convention
#check @SymplecticTomography.model_iff
#print axioms SymplecticTomography.model_iff
#check @SymplecticTomography.model_one
#print axioms SymplecticTomography.model_one
#check @SymplecticTomography.model_pair
#print axioms SymplecticTomography.model_pair
#check @SymplecticTomography.model_rich
#print axioms SymplecticTomography.model_rich
#check @SymplecticTomography.move_gap
#print axioms SymplecticTomography.move_gap
#check @SymplecticTomography.near_positive
#print axioms SymplecticTomography.near_positive
#check @SymplecticTomography.normal
#print axioms SymplecticTomography.normal
#check @SymplecticTomography.normalNull
#print axioms SymplecticTomography.normalNull
#check @SymplecticTomography.normalProbability
#print axioms SymplecticTomography.normalProbability
#check @SymplecticTomography.normal_cut
#print axioms SymplecticTomography.normal_cut
#check @SymplecticTomography.normalizeBy
#print axioms SymplecticTomography.normalizeBy
#check @SymplecticTomography.normalize_pos
#print axioms SymplecticTomography.normalize_pos
#check @SymplecticTomography.normalized
#print axioms SymplecticTomography.normalized
#check @SymplecticTomography.normalized_angles
#print axioms SymplecticTomography.normalized_angles
#check @SymplecticTomography.normalized_diag
#print axioms SymplecticTomography.normalized_diag
#check @SymplecticTomography.normalized_eq
#print axioms SymplecticTomography.normalized_eq
#check @SymplecticTomography.normalized_model
#print axioms SymplecticTomography.normalized_model
#check @SymplecticTomography.normalized_unique
#print axioms SymplecticTomography.normalized_unique
#check @SymplecticTomography.numerator
#print axioms SymplecticTomography.numerator
#check @SymplecticTomography.numerator_pos
#print axioms SymplecticTomography.numerator_pos
#check @SymplecticTomography.one_branch
#print axioms SymplecticTomography.one_branch
#check @SymplecticTomography.orbit_iff
#print axioms SymplecticTomography.orbit_iff
#check @SymplecticTomography.ordered
#print axioms SymplecticTomography.ordered
#check @SymplecticTomography.original_optimal
#print axioms SymplecticTomography.original_optimal
#check @SymplecticTomography.overlap
#print axioms SymplecticTomography.overlap
#check @SymplecticTomography.overlap_eq
#print axioms SymplecticTomography.overlap_eq
#check @SymplecticTomography.pack
#print axioms SymplecticTomography.pack
#check @SymplecticTomography.pack_fill
#print axioms SymplecticTomography.pack_fill
#check @SymplecticTomography.pair
#print axioms SymplecticTomography.pair
#check @SymplecticTomography.pair_add_l
#print axioms SymplecticTomography.pair_add_l
#check @SymplecticTomography.pair_add_r
#print axioms SymplecticTomography.pair_add_r
#check @SymplecticTomography.pair_axis
#print axioms SymplecticTomography.pair_axis
#check @SymplecticTomography.pair_comm
#print axioms SymplecticTomography.pair_comm
#check @SymplecticTomography.pair_nonneg
#print axioms SymplecticTomography.pair_nonneg
#check @SymplecticTomography.pair_on_last
#print axioms SymplecticTomography.pair_on_last
#check @SymplecticTomography.pair_pos
#print axioms SymplecticTomography.pair_pos
#check @SymplecticTomography.pair_smul_l
#print axioms SymplecticTomography.pair_smul_l
#check @SymplecticTomography.pair_smul_r
#print axioms SymplecticTomography.pair_smul_r
#check @SymplecticTomography.pair_sub_l
#print axioms SymplecticTomography.pair_sub_l
#check @SymplecticTomography.pair_sub_r
#print axioms SymplecticTomography.pair_sub_r
#check @SymplecticTomography.paired
#print axioms SymplecticTomography.paired
#check @SymplecticTomography.parameterize
#print axioms SymplecticTomography.parameterize
#check @SymplecticTomography.parameterize_coordinates
#print axioms SymplecticTomography.parameterize_coordinates
#check @SymplecticTomography.plane_angles
#print axioms SymplecticTomography.plane_angles
#check @SymplecticTomography.positive_scaled
#print axioms SymplecticTomography.positive_scaled
#check @SymplecticTomography.principal
#print axioms SymplecticTomography.principal
#check @SymplecticTomography.principal_pos
#print axioms SymplecticTomography.principal_pos
#check @SymplecticTomography.principal_unique
#print axioms SymplecticTomography.principal_unique
#check @SymplecticTomography.probeNonempty
#print axioms SymplecticTomography.probeNonempty
#check @SymplecticTomography.proxy
#print axioms SymplecticTomography.proxy
#check @SymplecticTomography.proxy_analytic
#print axioms SymplecticTomography.proxy_analytic
#check @SymplecticTomography.radiusSq
#print axioms SymplecticTomography.radiusSq
#check @SymplecticTomography.rank_lower
#print axioms SymplecticTomography.rank_lower
#check @SymplecticTomography.rank_of_proxy
#print axioms SymplecticTomography.rank_of_proxy
#check @SymplecticTomography.ratio
#print axioms SymplecticTomography.ratio
#check @SymplecticTomography.ratio_eq
#print axioms SymplecticTomography.ratio_eq
#check @SymplecticTomography.readRank
#print axioms SymplecticTomography.readRank
#check @SymplecticTomography.reads
#print axioms SymplecticTomography.reads
#check @SymplecticTomography.realLabel
#print axioms SymplecticTomography.realLabel
#check @SymplecticTomography.real_add
#print axioms SymplecticTomography.real_add
#check @SymplecticTomography.real_along
#print axioms SymplecticTomography.real_along
#check @SymplecticTomography.real_cut_optimal
#print axioms SymplecticTomography.real_cut_optimal
#check @SymplecticTomography.real_optimal
#print axioms SymplecticTomography.real_optimal
#check @SymplecticTomography.real_unit
#print axioms SymplecticTomography.real_unit
#check @SymplecticTomography.realize
#print axioms SymplecticTomography.realize
#check @SymplecticTomography.recover_diagonal
#print axioms SymplecticTomography.recover_diagonal
#check @SymplecticTomography.recover_pair
#print axioms SymplecticTomography.recover_pair
#check @SymplecticTomography.recoveredScale
#print axioms SymplecticTomography.recoveredScale
#check @SymplecticTomography.reflection
#print axioms SymplecticTomography.reflection
#check @SymplecticTomography.represents
#print axioms SymplecticTomography.represents
#check @SymplecticTomography.residual
#print axioms SymplecticTomography.residual
#check @SymplecticTomography.residual_eq
#print axioms SymplecticTomography.residual_eq
#check @SymplecticTomography.residual_off
#print axioms SymplecticTomography.residual_off
#check @SymplecticTomography.residual_read
#print axioms SymplecticTomography.residual_read
#check @SymplecticTomography.restrictVec
#print axioms SymplecticTomography.restrictVec
#check @SymplecticTomography.scalar_equivalence
#print axioms SymplecticTomography.scalar_equivalence
#check @SymplecticTomography.scale
#print axioms SymplecticTomography.scale
#check @SymplecticTomography.scale_pos
#print axioms SymplecticTomography.scale_pos
#check @SymplecticTomography.scale_sq
#print axioms SymplecticTomography.scale_sq
#check @SymplecticTomography.schedule
#print axioms SymplecticTomography.schedule
#check @SymplecticTomography.schedule_length
#print axioms SymplecticTomography.schedule_length
#check @SymplecticTomography.scheduled
#print axioms SymplecticTomography.scheduled
#check @SymplecticTomography.sector
#print axioms SymplecticTomography.sector
#check @SymplecticTomography.sector_analytic
#print axioms SymplecticTomography.sector_analytic
#check @SymplecticTomography.sector_left
#print axioms SymplecticTomography.sector_left
#check @SymplecticTomography.sector_open
#print axioms SymplecticTomography.sector_open
#check @SymplecticTomography.sector_right
#print axioms SymplecticTomography.sector_right
#check @SymplecticTomography.shear
#print axioms SymplecticTomography.shear
#check @SymplecticTomography.shear_assemble
#print axioms SymplecticTomography.shear_assemble
#check @SymplecticTomography.sheet_pairing
#print axioms SymplecticTomography.sheet_pairing
#check @SymplecticTomography.simultaneous
#print axioms SymplecticTomography.simultaneous
#check @SymplecticTomography.singleRank
#print axioms SymplecticTomography.singleRank
#check @SymplecticTomography.single_optimal
#print axioms SymplecticTomography.single_optimal
#check @SymplecticTomography.split_energy
#print axioms SymplecticTomography.split_energy
#check @SymplecticTomography.sqrt_analytic
#print axioms SymplecticTomography.sqrt_analytic
#check @SymplecticTomography.stretch
#print axioms SymplecticTomography.stretch
#check @SymplecticTomography.stretch_angles
#print axioms SymplecticTomography.stretch_angles
#check @SymplecticTomography.stretch_cancel
#print axioms SymplecticTomography.stretch_cancel
#check @SymplecticTomography.stretch_comp
#print axioms SymplecticTomography.stretch_comp
#check @SymplecticTomography.stretch_entry
#print axioms SymplecticTomography.stretch_entry
#check @SymplecticTomography.stretch_length
#print axioms SymplecticTomography.stretch_length
#check @SymplecticTomography.stretch_mem
#print axioms SymplecticTomography.stretch_mem
#check @SymplecticTomography.stretch_model
#print axioms SymplecticTomography.stretch_model
#check @SymplecticTomography.sum_extend
#print axioms SymplecticTomography.sum_extend
#check @SymplecticTomography.sum_ne
#print axioms SymplecticTomography.sum_ne
#check @SymplecticTomography.sum_optimal
#print axioms SymplecticTomography.sum_optimal
#check @SymplecticTomography.supported_orthogonal
#print axioms SymplecticTomography.supported_orthogonal
#check @SymplecticTomography.symbolic_oracle
#print axioms SymplecticTomography.symbolic_oracle
#check @SymplecticTomography.symmetric
#print axioms SymplecticTomography.symmetric
#check @SymplecticTomography.symmetric_agree
#print axioms SymplecticTomography.symmetric_agree
#check @SymplecticTomography.symmetric_assembly
#print axioms SymplecticTomography.symmetric_assembly
#check @SymplecticTomography.tailRank
#print axioms SymplecticTomography.tailRank
#check @SymplecticTomography.tail_analytic
#print axioms SymplecticTomography.tail_analytic
#check @SymplecticTomography.tail_inj
#print axioms SymplecticTomography.tail_inj
#check @SymplecticTomography.tail_left
#print axioms SymplecticTomography.tail_left
#check @SymplecticTomography.tail_open
#print axioms SymplecticTomography.tail_open
#check @SymplecticTomography.tail_right
#print axioms SymplecticTomography.tail_right
#check @SymplecticTomography.triangle
#print axioms SymplecticTomography.triangle
#check @SymplecticTomography.unary_lower
#print axioms SymplecticTomography.unary_lower
#check @SymplecticTomography.unitLabel
#print axioms SymplecticTomography.unitLabel
#check @SymplecticTomography.unmarked
#print axioms SymplecticTomography.unmarked
#check @SymplecticTomography.unsector
#print axioms SymplecticTomography.unsector
#check @SymplecticTomography.unsector_analytic
#print axioms SymplecticTomography.unsector_analytic
#check @SymplecticTomography.up_card
#print axioms SymplecticTomography.up_card
#check @SymplecticTomography.upper_ext
#print axioms SymplecticTomography.upper_ext
#check @SymplecticTomography.vec_analytic
#print axioms SymplecticTomography.vec_analytic
#check @SymplecticTomography.wedge_length
#print axioms SymplecticTomography.wedge_length
