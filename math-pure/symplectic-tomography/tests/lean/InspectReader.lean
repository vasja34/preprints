import SymplecticTomography.All

/-! Statement signatures with explicit arguments, then every foundation report. -/
set_option pp.universes true
set_option pp.funBinderTypes true
set_option format.width 124

#print propext
#print Classical.choice
#print Quot.sound

#check @SymplecticTomography.Ambient.Space
#print axioms SymplecticTomography.Ambient.Space
#check @SymplecticTomography.Ambient.angular
#print axioms SymplecticTomography.Ambient.angular
#check @SymplecticTomography.Ambient.draw
#print axioms SymplecticTomography.Ambient.draw
#check @SymplecticTomography.Ambient.draw_characteristic
#print axioms SymplecticTomography.Ambient.draw_characteristic
#check @SymplecticTomography.Ambient.draw_measurable
#print axioms SymplecticTomography.Ambient.draw_measurable
#check @SymplecticTomography.Ambient.event_mass
#print axioms SymplecticTomography.Ambient.event_mass
#check @SymplecticTomography.Ambient.fixed_list
#print axioms SymplecticTomography.Ambient.fixed_list
#check @SymplecticTomography.Ambient.frame_mass
#print axioms SymplecticTomography.Ambient.frame_mass
#check @SymplecticTomography.Ambient.halfspace
#print axioms SymplecticTomography.Ambient.halfspace
#check @SymplecticTomography.Ambient.joint_mass
#print axioms SymplecticTomography.Ambient.joint_mass
#check @SymplecticTomography.Ambient.marking
#print axioms SymplecticTomography.Ambient.marking
#check @SymplecticTomography.Ambient.pair_law
#print axioms SymplecticTomography.Ambient.pair_law
#check @SymplecticTomography.Ambient.positive
#print axioms SymplecticTomography.Ambient.positive
#check @SymplecticTomography.Ambient.response
#print axioms SymplecticTomography.Ambient.response
#check @SymplecticTomography.Ambient.response_eq
#print axioms SymplecticTomography.Ambient.response_eq
#check @SymplecticTomography.Ambient.samplePair
#print axioms SymplecticTomography.Ambient.samplePair
#check @SymplecticTomography.Ambient.sample_characteristic
#print axioms SymplecticTomography.Ambient.sample_characteristic
#check @SymplecticTomography.Ambient.sample_measurable
#print axioms SymplecticTomography.Ambient.sample_measurable
#check @SymplecticTomography.Ambient.sharp
#print axioms SymplecticTomography.Ambient.sharp
#check @SymplecticTomography.Ambient.split_dual
#print axioms SymplecticTomography.Ambient.split_dual
#check @SymplecticTomography.Certificate.B_expansion
#print axioms SymplecticTomography.Certificate.B_expansion
#check @SymplecticTomography.Certificate.B_generators
#print axioms SymplecticTomography.Certificate.B_generators
#check @SymplecticTomography.Certificate.B_outer
#print axioms SymplecticTomography.Certificate.B_outer
#check @SymplecticTomography.Certificate.B_syn
#print axioms SymplecticTomography.Certificate.B_syn
#check @SymplecticTomography.Certificate.B_syn_syn
#print axioms SymplecticTomography.Certificate.B_syn_syn
#check @SymplecticTomography.Certificate.Design1.checked
#print axioms SymplecticTomography.Certificate.Design1.checked
#check @SymplecticTomography.Certificate.Design1.data
#print axioms SymplecticTomography.Certificate.Design1.data
#check @SymplecticTomography.Certificate.Design1.result
#print axioms SymplecticTomography.Certificate.Design1.result
#check @SymplecticTomography.Certificate.Design1.vectors
#print axioms SymplecticTomography.Certificate.Design1.vectors
#check @SymplecticTomography.Certificate.Design2.checked
#print axioms SymplecticTomography.Certificate.Design2.checked
#check @SymplecticTomography.Certificate.Design2.data
#print axioms SymplecticTomography.Certificate.Design2.data
#check @SymplecticTomography.Certificate.Design2.result
#print axioms SymplecticTomography.Certificate.Design2.result
#check @SymplecticTomography.Certificate.Design2.vectors
#print axioms SymplecticTomography.Certificate.Design2.vectors
#check @SymplecticTomography.Certificate.Design3.checked
#print axioms SymplecticTomography.Certificate.Design3.checked
#check @SymplecticTomography.Certificate.Design3.data
#print axioms SymplecticTomography.Certificate.Design3.data
#check @SymplecticTomography.Certificate.Design3.result
#print axioms SymplecticTomography.Certificate.Design3.result
#check @SymplecticTomography.Certificate.Design3.vectors
#print axioms SymplecticTomography.Certificate.Design3.vectors
#check @SymplecticTomography.Certificate.Design4.checked
#print axioms SymplecticTomography.Certificate.Design4.checked
#check @SymplecticTomography.Certificate.Design4.data
#print axioms SymplecticTomography.Certificate.Design4.data
#check @SymplecticTomography.Certificate.Design4.result
#print axioms SymplecticTomography.Certificate.Design4.result
#check @SymplecticTomography.Certificate.Design4.vectors
#print axioms SymplecticTomography.Certificate.Design4.vectors
#check @SymplecticTomography.Certificate.IntegerTest.Data
#print axioms SymplecticTomography.Certificate.IntegerTest.Data
#check @SymplecticTomography.Certificate.IntegerTest.Rounding
#print axioms SymplecticTomography.Certificate.IntegerTest.Rounding
#check @SymplecticTomography.Certificate.IntegerTest.Row
#print axioms SymplecticTomography.Certificate.IntegerTest.Row
#check @SymplecticTomography.Certificate.IntegerTest.Table
#print axioms SymplecticTomography.Certificate.IntegerTest.Table
#check @SymplecticTomography.Certificate.IntegerTest.allFin
#print axioms SymplecticTomography.Certificate.IntegerTest.allFin
#check @SymplecticTomography.Certificate.IntegerTest.all_iff
#print axioms SymplecticTomography.Certificate.IntegerTest.all_iff
#check @SymplecticTomography.Certificate.IntegerTest.cap
#print axioms SymplecticTomography.Certificate.IntegerTest.cap
#check @SymplecticTomography.Certificate.IntegerTest.certified
#print axioms SymplecticTomography.Certificate.IntegerTest.certified
#check @SymplecticTomography.Certificate.IntegerTest.check
#print axioms SymplecticTomography.Certificate.IntegerTest.check
#check @SymplecticTomography.Certificate.IntegerTest.design
#print axioms SymplecticTomography.Certificate.IntegerTest.design
#check @SymplecticTomography.Certificate.IntegerTest.entry
#print axioms SymplecticTomography.Certificate.IntegerTest.entry
#check @SymplecticTomography.Certificate.IntegerTest.grid
#print axioms SymplecticTomography.Certificate.IntegerTest.grid
#check @SymplecticTomography.Certificate.IntegerTest.integer_alpha
#print axioms SymplecticTomography.Certificate.IntegerTest.integer_alpha
#check @SymplecticTomography.Certificate.IntegerTest.integer_beta
#print axioms SymplecticTomography.Certificate.IntegerTest.integer_beta
#check @SymplecticTomography.Certificate.IntegerTest.integer_rho
#print axioms SymplecticTomography.Certificate.IntegerTest.integer_rho
#check @SymplecticTomography.Certificate.IntegerTest.inverse_sound
#print axioms SymplecticTomography.Certificate.IntegerTest.inverse_sound
#check @SymplecticTomography.Certificate.IntegerTest.liftRow
#print axioms SymplecticTomography.Certificate.IntegerTest.liftRow
#check @SymplecticTomography.Certificate.IntegerTest.liftZ
#print axioms SymplecticTomography.Certificate.IntegerTest.liftZ
#check @SymplecticTomography.Certificate.IntegerTest.mul
#print axioms SymplecticTomography.Certificate.IntegerTest.mul
#check @SymplecticTomography.Certificate.IntegerTest.mul_eq
#print axioms SymplecticTomography.Certificate.IntegerTest.mul_eq
#check @SymplecticTomography.Certificate.IntegerTest.negDiag
#print axioms SymplecticTomography.Certificate.IntegerTest.negDiag
#check @SymplecticTomography.Certificate.IntegerTest.neg_sound
#print axioms SymplecticTomography.Certificate.IntegerTest.neg_sound
#check @SymplecticTomography.Certificate.IntegerTest.plain
#print axioms SymplecticTomography.Certificate.IntegerTest.plain
#check @SymplecticTomography.Certificate.IntegerTest.plain_eq
#print axioms SymplecticTomography.Certificate.IntegerTest.plain_eq
#check @SymplecticTomography.Certificate.IntegerTest.raw_sound
#print axioms SymplecticTomography.Certificate.IntegerTest.raw_sound
#check @SymplecticTomography.Certificate.IntegerTest.rounding
#print axioms SymplecticTomography.Certificate.IntegerTest.rounding
#check @SymplecticTomography.Certificate.IntegerTest.rounding_sound
#print axioms SymplecticTomography.Certificate.IntegerTest.rounding_sound
#check @SymplecticTomography.Certificate.IntegerTest.same
#print axioms SymplecticTomography.Certificate.IntegerTest.same
#check @SymplecticTomography.Certificate.IntegerTest.same_iff
#print axioms SymplecticTomography.Certificate.IntegerTest.same_iff
#check @SymplecticTomography.Certificate.IntegerTest.shape
#print axioms SymplecticTomography.Certificate.IntegerTest.shape
#check @SymplecticTomography.Certificate.IntegerTest.skew
#print axioms SymplecticTomography.Certificate.IntegerTest.skew
#check @SymplecticTomography.Certificate.IntegerTest.skew_eq
#print axioms SymplecticTomography.Certificate.IntegerTest.skew_eq
#check @SymplecticTomography.Certificate.IntegerTest.sound
#print axioms SymplecticTomography.Certificate.IntegerTest.sound
#check @SymplecticTomography.Certificate.IntegerTest.squares_eq
#print axioms SymplecticTomography.Certificate.IntegerTest.squares_eq
#check @SymplecticTomography.Certificate.IntegerTest.table
#print axioms SymplecticTomography.Certificate.IntegerTest.table
#check @SymplecticTomography.Certificate.IntegerTest.trace_eq
#print axioms SymplecticTomography.Certificate.IntegerTest.trace_eq
#check @SymplecticTomography.Certificate.IntegerTest.unit_sound
#print axioms SymplecticTomography.Certificate.IntegerTest.unit_sound
#check @SymplecticTomography.Certificate.IntegerTest.w_eq
#print axioms SymplecticTomography.Certificate.IntegerTest.w_eq
#check @SymplecticTomography.Certificate.IntegerTest.weight
#print axioms SymplecticTomography.Certificate.IntegerTest.weight
#check @SymplecticTomography.Certificate.IntegerTest.weighted_mul
#print axioms SymplecticTomography.Certificate.IntegerTest.weighted_mul
#check @SymplecticTomography.Certificate.IntegerTest.witness_sound
#print axioms SymplecticTomography.Certificate.IntegerTest.witness_sound
#check @SymplecticTomography.Certificate.IntegerTest.zsquares
#print axioms SymplecticTomography.Certificate.IntegerTest.zsquares
#check @SymplecticTomography.Certificate.IntegerTest.zsum
#print axioms SymplecticTomography.Certificate.IntegerTest.zsum
#check @SymplecticTomography.Certificate.IntegerTest.ztrace
#print axioms SymplecticTomography.Certificate.IntegerTest.ztrace
#check @SymplecticTomography.Certificate.IntegerTest.zweight
#print axioms SymplecticTomography.Certificate.IntegerTest.zweight
#check @SymplecticTomography.Certificate.IntegerTest.zweight_eq
#print axioms SymplecticTomography.Certificate.IntegerTest.zweight_eq
#check @SymplecticTomography.Certificate.M
#print axioms SymplecticTomography.Certificate.M
#check @SymplecticTomography.Certificate.M_normal
#print axioms SymplecticTomography.Certificate.M_normal
#check @SymplecticTomography.Certificate.M_symm
#print axioms SymplecticTomography.Certificate.M_symm
#check @SymplecticTomography.Certificate.N
#print axioms SymplecticTomography.Certificate.N
#check @SymplecticTomography.Certificate.N_normal
#print axioms SymplecticTomography.Certificate.N_normal
#check @SymplecticTomography.Certificate.bilinear_bound
#print axioms SymplecticTomography.Certificate.bilinear_bound
#check @SymplecticTomography.Certificate.bounds
#print axioms SymplecticTomography.Certificate.bounds
#check @SymplecticTomography.Certificate.correction
#print axioms SymplecticTomography.Certificate.correction
#check @SymplecticTomography.Certificate.correction_bound
#print axioms SymplecticTomography.Certificate.correction_bound
#check @SymplecticTomography.Certificate.correction_trace
#print axioms SymplecticTomography.Certificate.correction_trace
#check @SymplecticTomography.Certificate.diag_cancel
#print axioms SymplecticTomography.Certificate.diag_cancel
#check @SymplecticTomography.Certificate.discriminant
#print axioms SymplecticTomography.Certificate.discriminant
#check @SymplecticTomography.Certificate.dot_bound
#print axioms SymplecticTomography.Certificate.dot_bound
#check @SymplecticTomography.Certificate.estimate
#print axioms SymplecticTomography.Certificate.estimate
#check @SymplecticTomography.Certificate.fro_triangle
#print axioms SymplecticTomography.Certificate.fro_triangle
#check @SymplecticTomography.Certificate.kernel_nonneg
#print axioms SymplecticTomography.Certificate.kernel_nonneg
#check @SymplecticTomography.Certificate.minusPart
#print axioms SymplecticTomography.Certificate.minusPart
#check @SymplecticTomography.Certificate.minus_kernel
#print axioms SymplecticTomography.Certificate.minus_kernel
#check @SymplecticTomography.Certificate.negative_dimension
#print axioms SymplecticTomography.Certificate.negative_dimension
#check @SymplecticTomography.Certificate.normSq
#print axioms SymplecticTomography.Certificate.normSq
#check @SymplecticTomography.Certificate.norm_nonneg
#print axioms SymplecticTomography.Certificate.norm_nonneg
#check @SymplecticTomography.Certificate.norm_units
#print axioms SymplecticTomography.Certificate.norm_units
#check @SymplecticTomography.Certificate.outer
#print axioms SymplecticTomography.Certificate.outer
#check @SymplecticTomography.Certificate.products
#print axioms SymplecticTomography.Certificate.products
#check @SymplecticTomography.Certificate.products_dot
#print axioms SymplecticTomography.Certificate.products_dot
#check @SymplecticTomography.Certificate.products_sum
#print axioms SymplecticTomography.Certificate.products_sum
#check @SymplecticTomography.Certificate.projection
#print axioms SymplecticTomography.Certificate.projection
#check @SymplecticTomography.Certificate.residualForm
#print axioms SymplecticTomography.Certificate.residualForm
#check @SymplecticTomography.Certificate.residual_bound
#print axioms SymplecticTomography.Certificate.residual_bound
#check @SymplecticTomography.Certificate.residual_cauchy
#print axioms SymplecticTomography.Certificate.residual_cauchy
#check @SymplecticTomography.Certificate.residual_entry
#print axioms SymplecticTomography.Certificate.residual_entry
#check @SymplecticTomography.Certificate.residual_expansion
#print axioms SymplecticTomography.Certificate.residual_expansion
#check @SymplecticTomography.Certificate.residual_pos
#print axioms SymplecticTomography.Certificate.residual_pos
#check @SymplecticTomography.Certificate.residual_symm
#print axioms SymplecticTomography.Certificate.residual_symm
#check @SymplecticTomography.Certificate.residual_trace
#print axioms SymplecticTomography.Certificate.residual_trace
#check @SymplecticTomography.Certificate.rho
#print axioms SymplecticTomography.Certificate.rho
#check @SymplecticTomography.Certificate.rho_nonneg
#print axioms SymplecticTomography.Certificate.rho_nonneg
#check @SymplecticTomography.Certificate.separates
#print axioms SymplecticTomography.Certificate.separates
#check @SymplecticTomography.Certificate.stability
#print axioms SymplecticTomography.Certificate.stability
#check @SymplecticTomography.Certificate.stability_exact
#print axioms SymplecticTomography.Certificate.stability_exact
#check @SymplecticTomography.Certificate.stable
#print axioms SymplecticTomography.Certificate.stable
#check @SymplecticTomography.Certificate.stable_of_invertible
#print axioms SymplecticTomography.Certificate.stable_of_invertible
#check @SymplecticTomography.Certificate.syn
#print axioms SymplecticTomography.Certificate.syn
#check @SymplecticTomography.Certificate.syn_add
#print axioms SymplecticTomography.Certificate.syn_add
#check @SymplecticTomography.Certificate.syn_fro
#print axioms SymplecticTomography.Certificate.syn_fro
#check @SymplecticTomography.Certificate.syn_linear
#print axioms SymplecticTomography.Certificate.syn_linear
#check @SymplecticTomography.Certificate.syn_pair
#print axioms SymplecticTomography.Certificate.syn_pair
#check @SymplecticTomography.Certificate.syn_smul
#print axioms SymplecticTomography.Certificate.syn_smul
#check @SymplecticTomography.Certificate.syn_symm
#print axioms SymplecticTomography.Certificate.syn_symm
#check @SymplecticTomography.Certificate.unitDirections
#print axioms SymplecticTomography.Certificate.unitDirections
#check @SymplecticTomography.Certificate.unitTest
#print axioms SymplecticTomography.Certificate.unitTest
#check @SymplecticTomography.Certificate.unit_B
#print axioms SymplecticTomography.Certificate.unit_B
#check @SymplecticTomography.Certificate.unit_alpha
#print axioms SymplecticTomography.Certificate.unit_alpha
#check @SymplecticTomography.Certificate.unit_inverse
#print axioms SymplecticTomography.Certificate.unit_inverse
#check @SymplecticTomography.Certificate.unit_rho
#print axioms SymplecticTomography.Certificate.unit_rho
#check @SymplecticTomography.Certificate.unit_symm
#print axioms SymplecticTomography.Certificate.unit_symm
#check @SymplecticTomography.Certificate.unit_trace
#print axioms SymplecticTomography.Certificate.unit_trace
#check @SymplecticTomography.Certificate.unit_trace_id
#print axioms SymplecticTomography.Certificate.unit_trace_id
#check @SymplecticTomography.Certificate.unit_witness
#print axioms SymplecticTomography.Certificate.unit_witness
#check @SymplecticTomography.Certificate.units_sum
#print axioms SymplecticTomography.Certificate.units_sum
#check @SymplecticTomography.Certificate.values
#print axioms SymplecticTomography.Certificate.values
#check @SymplecticTomography.Certificate.values_N
#print axioms SymplecticTomography.Certificate.values_N
#check @SymplecticTomography.Certificate.values_add
#print axioms SymplecticTomography.Certificate.values_add
#check @SymplecticTomography.Certificate.values_sub
#print axioms SymplecticTomography.Certificate.values_sub
#check @SymplecticTomography.Certificate.values_syn
#print axioms SymplecticTomography.Certificate.values_syn
#check @SymplecticTomography.Certificate.values_unit
#print axioms SymplecticTomography.Certificate.values_unit
#check @SymplecticTomography.Certificate.values_unitDirections
#print axioms SymplecticTomography.Certificate.values_unitDirections
#check @SymplecticTomography.Certificate.weighted
#print axioms SymplecticTomography.Certificate.weighted
#check @SymplecticTomography.Certificate.weighted_symm
#print axioms SymplecticTomography.Certificate.weighted_symm
#check @SymplecticTomography.Certificate.witness
#print axioms SymplecticTomography.Certificate.witness
#check @SymplecticTomography.Four.I
#print axioms SymplecticTomography.Four.I
#check @SymplecticTomography.Four.S
#print axioms SymplecticTomography.Four.S
#check @SymplecticTomography.Four.axes
#print axioms SymplecticTomography.Four.axes
#check @SymplecticTomography.Four.axes_pos
#print axioms SymplecticTomography.Four.axes_pos
#check @SymplecticTomography.Four.axes_radii
#print axioms SymplecticTomography.Four.axes_radii
#check @SymplecticTomography.Four.candidates
#print axioms SymplecticTomography.Four.candidates
#check @SymplecticTomography.Four.changed_fibre
#print axioms SymplecticTomography.Four.changed_fibre
#check @SymplecticTomography.Four.changed_values
#print axioms SymplecticTomography.Four.changed_values
#check @SymplecticTomography.Four.clues
#print axioms SymplecticTomography.Four.clues
#check @SymplecticTomography.Four.disk
#print axioms SymplecticTomography.Four.disk
#check @SymplecticTomography.Four.endpoint
#print axioms SymplecticTomography.Four.endpoint
#check @SymplecticTomography.Four.entries
#print axioms SymplecticTomography.Four.entries
#check @SymplecticTomography.Four.envelope
#print axioms SymplecticTomography.Four.envelope
#check @SymplecticTomography.Four.equalSizes
#print axioms SymplecticTomography.Four.equalSizes
#check @SymplecticTomography.Four.exactly_four
#print axioms SymplecticTomography.Four.exactly_four
#check @SymplecticTomography.Four.hemisphere
#print axioms SymplecticTomography.Four.hemisphere
#check @SymplecticTomography.Four.inside
#print axioms SymplecticTomography.Four.inside
#check @SymplecticTomography.Four.matrix
#print axioms SymplecticTomography.Four.matrix
#check @SymplecticTomography.Four.mem
#print axioms SymplecticTomography.Four.mem
#check @SymplecticTomography.Four.message
#print axioms SymplecticTomography.Four.message
#check @SymplecticTomography.Four.message_iff
#print axioms SymplecticTomography.Four.message_iff
#check @SymplecticTomography.Four.message_unique
#print axioms SymplecticTomography.Four.message_unique
#check @SymplecticTomography.Four.mixed_data
#print axioms SymplecticTomography.Four.mixed_data
#check @SymplecticTomography.Four.movable
#print axioms SymplecticTomography.Four.movable
#check @SymplecticTomography.Four.outside
#print axioms SymplecticTomography.Four.outside
#check @SymplecticTomography.Four.projected
#print axioms SymplecticTomography.Four.projected
#check @SymplecticTomography.Four.radii
#print axioms SymplecticTomography.Four.radii
#check @SymplecticTomography.Four.readings
#print axioms SymplecticTomography.Four.readings
#check @SymplecticTomography.Four.recovered
#print axioms SymplecticTomography.Four.recovered
#check @SymplecticTomography.Four.rim
#print axioms SymplecticTomography.Four.rim
#check @SymplecticTomography.Four.same_six
#print axioms SymplecticTomography.Four.same_six
#check @SymplecticTomography.Four.separates
#print axioms SymplecticTomography.Four.separates
#check @SymplecticTomography.Four.seventh
#print axioms SymplecticTomography.Four.seventh
#check @SymplecticTomography.Four.seventh_values
#print axioms SymplecticTomography.Four.seventh_values
#check @SymplecticTomography.Four.signed_area
#print axioms SymplecticTomography.Four.signed_area
#check @SymplecticTomography.Four.slice
#print axioms SymplecticTomography.Four.slice
#check @SymplecticTomography.Four.tail_term
#print axioms SymplecticTomography.Four.tail_term
#check @SymplecticTomography.Four.tilted
#print axioms SymplecticTomography.Four.tilted
#check @SymplecticTomography.Four.tilted_examples
#print axioms SymplecticTomography.Four.tilted_examples
#check @SymplecticTomography.Four.tilted_grid
#print axioms SymplecticTomography.Four.tilted_grid
#check @SymplecticTomography.Four.tilted_scores
#print axioms SymplecticTomography.Four.tilted_scores
#check @SymplecticTomography.Four.walk
#print axioms SymplecticTomography.Four.walk
#check @SymplecticTomography.Four.walk_one
#print axioms SymplecticTomography.Four.walk_one
#check @SymplecticTomography.Four.walk_prefix
#print axioms SymplecticTomography.Four.walk_prefix
#check @SymplecticTomography.Four.walk_value
#print axioms SymplecticTomography.Four.walk_value
#check @SymplecticTomography.Four.x
#print axioms SymplecticTomography.Four.x
#check @SymplecticTomography.Four.y
#print axioms SymplecticTomography.Four.y
#check @SymplecticTomography.Last.coercive_image
#print axioms SymplecticTomography.Last.coercive_image
#check @SymplecticTomography.Local.Family
#print axioms SymplecticTomography.Local.Family
#check @SymplecticTomography.Local.bound
#print axioms SymplecticTomography.Local.bound
#check @SymplecticTomography.Local.level
#print axioms SymplecticTomography.Local.level
#check @SymplecticTomography.Local.shrink
#print axioms SymplecticTomography.Local.shrink
#check @SymplecticTomography.Local.smooth_lower
#print axioms SymplecticTomography.Local.smooth_lower
#check @SymplecticTomography.MarkedPaths.Block
#print axioms SymplecticTomography.MarkedPaths.Block
#check @SymplecticTomography.MarkedPaths.Blocks
#print axioms SymplecticTomography.MarkedPaths.Blocks
#check @SymplecticTomography.MarkedPaths.Marked
#print axioms SymplecticTomography.MarkedPaths.Marked
#check @SymplecticTomography.MarkedPaths.PathData
#print axioms SymplecticTomography.MarkedPaths.PathData
#check @SymplecticTomography.MarkedPaths.Supported
#print axioms SymplecticTomography.MarkedPaths.Supported
#check @SymplecticTomography.MarkedPaths.axes
#print axioms SymplecticTomography.MarkedPaths.axes
#check @SymplecticTomography.MarkedPaths.backward
#print axioms SymplecticTomography.MarkedPaths.backward
#check @SymplecticTomography.MarkedPaths.backward_on
#print axioms SymplecticTomography.MarkedPaths.backward_on
#check @SymplecticTomography.MarkedPaths.binary
#print axioms SymplecticTomography.MarkedPaths.binary
#check @SymplecticTomography.MarkedPaths.down
#print axioms SymplecticTomography.MarkedPaths.down
#check @SymplecticTomography.MarkedPaths.factor
#print axioms SymplecticTomography.MarkedPaths.factor
#check @SymplecticTomography.MarkedPaths.forward
#print axioms SymplecticTomography.MarkedPaths.forward
#check @SymplecticTomography.MarkedPaths.forward_on
#print axioms SymplecticTomography.MarkedPaths.forward_on
#check @SymplecticTomography.MarkedPaths.genuine
#print axioms SymplecticTomography.MarkedPaths.genuine
#check @SymplecticTomography.MarkedPaths.join
#print axioms SymplecticTomography.MarkedPaths.join
#check @SymplecticTomography.MarkedPaths.one_site
#print axioms SymplecticTomography.MarkedPaths.one_site
#check @SymplecticTomography.MarkedPaths.opposite
#print axioms SymplecticTomography.MarkedPaths.opposite
#check @SymplecticTomography.MarkedPaths.origin
#print axioms SymplecticTomography.MarkedPaths.origin
#check @SymplecticTomography.MarkedPaths.positive
#print axioms SymplecticTomography.MarkedPaths.positive
#check @SymplecticTomography.MarkedPaths.stretch
#print axioms SymplecticTomography.MarkedPaths.stretch
#check @SymplecticTomography.MarkedPaths.unit
#print axioms SymplecticTomography.MarkedPaths.unit
#check @SymplecticTomography.MarkedPaths.up
#print axioms SymplecticTomography.MarkedPaths.up
#check @SymplecticTomography.Marking.fixed_iff
#print axioms SymplecticTomography.Marking.fixed_iff
#check @SymplecticTomography.Plane.I
#print axioms SymplecticTomography.Plane.I
#check @SymplecticTomography.Plane.align_nonzero
#print axioms SymplecticTomography.Plane.align_nonzero
#check @SymplecticTomography.Plane.aligned
#print axioms SymplecticTomography.Plane.aligned
#check @SymplecticTomography.Plane.aligner
#print axioms SymplecticTomography.Plane.aligner
#check @SymplecticTomography.Plane.area
#print axioms SymplecticTomography.Plane.area
#check @SymplecticTomography.Plane.basis
#print axioms SymplecticTomography.Plane.basis
#check @SymplecticTomography.Plane.boundary
#print axioms SymplecticTomography.Plane.boundary
#check @SymplecticTomography.Plane.companion_steps
#print axioms SymplecticTomography.Plane.companion_steps
#check @SymplecticTomography.Plane.cross
#print axioms SymplecticTomography.Plane.cross
#check @SymplecticTomography.Plane.decimal_collision
#print axioms SymplecticTomography.Plane.decimal_collision
#check @SymplecticTomography.Plane.dial_arrows
#print axioms SymplecticTomography.Plane.dial_arrows
#check @SymplecticTomography.Plane.dial_count
#print axioms SymplecticTomography.Plane.dial_count
#check @SymplecticTomography.Plane.dial_slot
#print axioms SymplecticTomography.Plane.dial_slot
#check @SymplecticTomography.Plane.first
#print axioms SymplecticTomography.Plane.first
#check @SymplecticTomography.Plane.many_pairs
#print axioms SymplecticTomography.Plane.many_pairs
#check @SymplecticTomography.Plane.near_parallel
#print axioms SymplecticTomography.Plane.near_parallel
#check @SymplecticTomography.Plane.one_decode
#print axioms SymplecticTomography.Plane.one_decode
#check @SymplecticTomography.Plane.parabola
#print axioms SymplecticTomography.Plane.parabola
#check @SymplecticTomography.Plane.plane_family
#print axioms SymplecticTomography.Plane.plane_family
#check @SymplecticTomography.Plane.reflected_endpoints
#print axioms SymplecticTomography.Plane.reflected_endpoints
#check @SymplecticTomography.Plane.reflecting
#print axioms SymplecticTomography.Plane.reflecting
#check @SymplecticTomography.Plane.sample
#print axioms SymplecticTomography.Plane.sample
#check @SymplecticTomography.Plane.sample_corr
#print axioms SymplecticTomography.Plane.sample_corr
#check @SymplecticTomography.Plane.sample_mem
#print axioms SymplecticTomography.Plane.sample_mem
#check @SymplecticTomography.Plane.sample_rank
#print axioms SymplecticTomography.Plane.sample_rank
#check @SymplecticTomography.Plane.scale_example
#print axioms SymplecticTomography.Plane.scale_example
#check @SymplecticTomography.Plane.scaled
#print axioms SymplecticTomography.Plane.scaled
#check @SymplecticTomography.Plane.scaled_entries
#print axioms SymplecticTomography.Plane.scaled_entries
#check @SymplecticTomography.Plane.scaled_mem
#print axioms SymplecticTomography.Plane.scaled_mem
#check @SymplecticTomography.Plane.scaled_rank
#print axioms SymplecticTomography.Plane.scaled_rank
#check @SymplecticTomography.Plane.second
#print axioms SymplecticTomography.Plane.second
#check @SymplecticTomography.Plane.sign_example
#print axioms SymplecticTomography.Plane.sign_example
#check @SymplecticTomography.Plane.slip
#print axioms SymplecticTomography.Plane.slip
#check @SymplecticTomography.Plane.slope
#print axioms SymplecticTomography.Plane.slope
#check @SymplecticTomography.Plane.sum_corr
#print axioms SymplecticTomography.Plane.sum_corr
#check @SymplecticTomography.Plane.sum_increases
#print axioms SymplecticTomography.Plane.sum_increases
#check @SymplecticTomography.Plane.sum_length
#print axioms SymplecticTomography.Plane.sum_length
#check @SymplecticTomography.Plane.sum_rank
#print axioms SymplecticTomography.Plane.sum_rank
#check @SymplecticTomography.Plane.sum_tie
#print axioms SymplecticTomography.Plane.sum_tie
#check @SymplecticTomography.Plane.two_answers
#print axioms SymplecticTomography.Plane.two_answers
#check @SymplecticTomography.Plane.x
#print axioms SymplecticTomography.Plane.x
#check @SymplecticTomography.Plane.y
#print axioms SymplecticTomography.Plane.y
#check @SymplecticTomography.Quadrant.Phi_C1
#print axioms SymplecticTomography.Quadrant.Phi_C1
#check @SymplecticTomography.Quadrant.Phi_norm
#print axioms SymplecticTomography.Quadrant.Phi_norm
#check @SymplecticTomography.Quadrant.R2
#print axioms SymplecticTomography.Quadrant.R2
#check @SymplecticTomography.Quadrant.R3
#print axioms SymplecticTomography.Quadrant.R3
#check @SymplecticTomography.Quadrant.Request
#print axioms SymplecticTomography.Quadrant.Request
#check @SymplecticTomography.Quadrant.across
#print axioms SymplecticTomography.Quadrant.across
#check @SymplecticTomography.Quadrant.across_pos
#print axioms SymplecticTomography.Quadrant.across_pos
#check @SymplecticTomography.Quadrant.along
#print axioms SymplecticTomography.Quadrant.along
#check @SymplecticTomography.Quadrant.arg
#print axioms SymplecticTomography.Quadrant.arg
#check @SymplecticTomography.Quadrant.density
#print axioms SymplecticTomography.Quadrant.density
#check @SymplecticTomography.Quadrant.density_C1
#print axioms SymplecticTomography.Quadrant.density_C1
#check @SymplecticTomography.Quadrant.dependent
#print axioms SymplecticTomography.Quadrant.dependent
#check @SymplecticTomography.Quadrant.encode
#print axioms SymplecticTomography.Quadrant.encode
#check @SymplecticTomography.Quadrant.event
#print axioms SymplecticTomography.Quadrant.event
#check @SymplecticTomography.Quadrant.first_only
#print axioms SymplecticTomography.Quadrant.first_only
#check @SymplecticTomography.Quadrant.fixed
#print axioms SymplecticTomography.Quadrant.fixed
#check @SymplecticTomography.Quadrant.fixed_limit
#print axioms SymplecticTomography.Quadrant.fixed_limit
#check @SymplecticTomography.Quadrant.half_line
#print axioms SymplecticTomography.Quadrant.half_line
#check @SymplecticTomography.Quadrant.independent
#print axioms SymplecticTomography.Quadrant.independent
#check @SymplecticTomography.Quadrant.integrated
#print axioms SymplecticTomography.Quadrant.integrated
#check @SymplecticTomography.Quadrant.joint
#print axioms SymplecticTomography.Quadrant.joint
#check @SymplecticTomography.Quadrant.joint_C1
#print axioms SymplecticTomography.Quadrant.joint_C1
#check @SymplecticTomography.Quadrant.lower
#print axioms SymplecticTomography.Quadrant.lower
#check @SymplecticTomography.Quadrant.mass
#print axioms SymplecticTomography.Quadrant.mass
#check @SymplecticTomography.Quadrant.mass_C1
#print axioms SymplecticTomography.Quadrant.mass_C1
#check @SymplecticTomography.Quadrant.matches_rank
#print axioms SymplecticTomography.Quadrant.matches_rank
#check @SymplecticTomography.Quadrant.mul_le_zero
#print axioms SymplecticTomography.Quadrant.mul_le_zero
#check @SymplecticTomography.Quadrant.optimal
#print axioms SymplecticTomography.Quadrant.optimal
#check @SymplecticTomography.Quadrant.phi_int
#print axioms SymplecticTomography.Quadrant.phi_int
#check @SymplecticTomography.Quadrant.prob
#print axioms SymplecticTomography.Quadrant.prob
#check @SymplecticTomography.Quadrant.probability
#print axioms SymplecticTomography.Quadrant.probability
#check @SymplecticTomography.Quadrant.quadrant_angle
#print axioms SymplecticTomography.Quadrant.quadrant_angle
#check @SymplecticTomography.Quadrant.query
#print axioms SymplecticTomography.Quadrant.query
#check @SymplecticTomography.Quadrant.radial
#print axioms SymplecticTomography.Quadrant.radial
#check @SymplecticTomography.Quadrant.regular
#print axioms SymplecticTomography.Quadrant.regular
#check @SymplecticTomography.Quadrant.representative
#print axioms SymplecticTomography.Quadrant.representative
#check @SymplecticTomography.Quadrant.rows
#print axioms SymplecticTomography.Quadrant.rows
#check @SymplecticTomography.Quadrant.simulate
#print axioms SymplecticTomography.Quadrant.simulate
#check @SymplecticTomography.Quadrant.slope_derivative
#print axioms SymplecticTomography.Quadrant.slope_derivative
#check @SymplecticTomography.Quadrant.split_mass
#print axioms SymplecticTomography.Quadrant.split_mass
#check @SymplecticTomography.Quadrant.zero_pair
#print axioms SymplecticTomography.Quadrant.zero_pair
#check @SymplecticTomography.Quadrant.zero_slope
#print axioms SymplecticTomography.Quadrant.zero_slope
#check @SymplecticTomography.Regular.closed_level
#print axioms SymplecticTomography.Regular.closed_level
#check @SymplecticTomography.Shtuka.Columns
#print axioms SymplecticTomography.Shtuka.Columns
#check @SymplecticTomography.Shtuka.absolute
#print axioms SymplecticTomography.Shtuka.absolute
#check @SymplecticTomography.Shtuka.all_marginals
#print axioms SymplecticTomography.Shtuka.all_marginals
#check @SymplecticTomography.Shtuka.angular_rank
#print axioms SymplecticTomography.Shtuka.angular_rank
#check @SymplecticTomography.Shtuka.at_any_prime
#print axioms SymplecticTomography.Shtuka.at_any_prime
#check @SymplecticTomography.Shtuka.binary_size
#print axioms SymplecticTomography.Shtuka.binary_size
#check @SymplecticTomography.Shtuka.budgets
#print axioms SymplecticTomography.Shtuka.budgets
#check @SymplecticTomography.Shtuka.build
#print axioms SymplecticTomography.Shtuka.build
#check @SymplecticTomography.Shtuka.build_axis
#print axioms SymplecticTomography.Shtuka.build_axis
#check @SymplecticTomography.Shtuka.build_hide
#print axioms SymplecticTomography.Shtuka.build_hide
#check @SymplecticTomography.Shtuka.build_marked
#print axioms SymplecticTomography.Shtuka.build_marked
#check @SymplecticTomography.Shtuka.build_sum
#print axioms SymplecticTomography.Shtuka.build_sum
#check @SymplecticTomography.Shtuka.chart
#print axioms SymplecticTomography.Shtuka.chart
#check @SymplecticTomography.Shtuka.curve
#print axioms SymplecticTomography.Shtuka.curve
#check @SymplecticTomography.Shtuka.designs
#print axioms SymplecticTomography.Shtuka.designs
#check @SymplecticTomography.Shtuka.evaluate
#print axioms SymplecticTomography.Shtuka.evaluate
#check @SymplecticTomography.Shtuka.falling
#print axioms SymplecticTomography.Shtuka.falling
#check @SymplecticTomography.Shtuka.finite_layer
#print axioms SymplecticTomography.Shtuka.finite_layer
#check @SymplecticTomography.Shtuka.fixed_iff
#print axioms SymplecticTomography.Shtuka.fixed_iff
#check @SymplecticTomography.Shtuka.fixed_pairs
#print axioms SymplecticTomography.Shtuka.fixed_pairs
#check @SymplecticTomography.Shtuka.hide
#print axioms SymplecticTomography.Shtuka.hide
#check @SymplecticTomography.Shtuka.image
#print axioms SymplecticTomography.Shtuka.image
#check @SymplecticTomography.Shtuka.inputs
#print axioms SymplecticTomography.Shtuka.inputs
#check @SymplecticTomography.Shtuka.joint_rank
#print axioms SymplecticTomography.Shtuka.joint_rank
#check @SymplecticTomography.Shtuka.layer
#print axioms SymplecticTomography.Shtuka.layer
#check @SymplecticTomography.Shtuka.layer_rank
#print axioms SymplecticTomography.Shtuka.layer_rank
#check @SymplecticTomography.Shtuka.marginal
#print axioms SymplecticTomography.Shtuka.marginal
#check @SymplecticTomography.Shtuka.marked
#print axioms SymplecticTomography.Shtuka.marked
#check @SymplecticTomography.Shtuka.marking
#print axioms SymplecticTomography.Shtuka.marking
#check @SymplecticTomography.Shtuka.mixed
#print axioms SymplecticTomography.Shtuka.mixed
#check @SymplecticTomography.Shtuka.moments
#print axioms SymplecticTomography.Shtuka.moments
#check @SymplecticTomography.Shtuka.no_decoder
#print axioms SymplecticTomography.Shtuka.no_decoder
#check @SymplecticTomography.Shtuka.observe
#print axioms SymplecticTomography.Shtuka.observe
#check @SymplecticTomography.Shtuka.on_frame
#print axioms SymplecticTomography.Shtuka.on_frame
#check @SymplecticTomography.Shtuka.original
#print axioms SymplecticTomography.Shtuka.original
#check @SymplecticTomography.Shtuka.positive_rank
#print axioms SymplecticTomography.Shtuka.positive_rank
#check @SymplecticTomography.Shtuka.prime_independent
#print axioms SymplecticTomography.Shtuka.prime_independent
#check @SymplecticTomography.Shtuka.read_pair
#print axioms SymplecticTomography.Shtuka.read_pair
#check @SymplecticTomography.Shtuka.same_place_value
#print axioms SymplecticTomography.Shtuka.same_place_value
#check @SymplecticTomography.Shtuka.sign_convention
#print axioms SymplecticTomography.Shtuka.sign_convention
#check @SymplecticTomography.Shtuka.sums
#print axioms SymplecticTomography.Shtuka.sums
#check @SymplecticTomography.Shtuka.target
#print axioms SymplecticTomography.Shtuka.target
#check @SymplecticTomography.Shtuka.target_hide
#print axioms SymplecticTomography.Shtuka.target_hide
#check @SymplecticTomography.Shtuka.threshold_frame
#print axioms SymplecticTomography.Shtuka.threshold_frame
#check @SymplecticTomography.Shtuka.threshold_places
#print axioms SymplecticTomography.Shtuka.threshold_places
#check @SymplecticTomography.Shtuka.threshold_transfer
#print axioms SymplecticTomography.Shtuka.threshold_transfer
#check @SymplecticTomography.Shtuka.thresholds
#print axioms SymplecticTomography.Shtuka.thresholds
#check @SymplecticTomography.Shtuka.transfer
#print axioms SymplecticTomography.Shtuka.transfer
#check @SymplecticTomography.Shtuka.two_curves
#print axioms SymplecticTomography.Shtuka.two_curves
#check @SymplecticTomography.Shtuka.two_tips
#print axioms SymplecticTomography.Shtuka.two_tips
#check @SymplecticTomography.Shtuka.unary
#print axioms SymplecticTomography.Shtuka.unary
#check @SymplecticTomography.Shtuka.unary_bounds
#print axioms SymplecticTomography.Shtuka.unary_bounds
#check @SymplecticTomography.Shtuka.unary_list
#print axioms SymplecticTomography.Shtuka.unary_list
#check @SymplecticTomography.Shtuka.unary_small
#print axioms SymplecticTomography.Shtuka.unary_small
#check @SymplecticTomography.Shtuka.unseen
#print axioms SymplecticTomography.Shtuka.unseen
#check @SymplecticTomography.Shtuka.zero_cut
#print axioms SymplecticTomography.Shtuka.zero_cut
#check @SymplecticTomography.SignedAxes
#print axioms SymplecticTomography.SignedAxes
#check @SymplecticTomography.SignedAxes.add_part
#print axioms SymplecticTomography.SignedAxes.add_part
#check @SymplecticTomography.SignedAxes.assemble
#print axioms SymplecticTomography.SignedAxes.assemble
#check @SymplecticTomography.SignedAxes.columns
#print axioms SymplecticTomography.SignedAxes.columns
#check @SymplecticTomography.SignedAxes.compatible
#print axioms SymplecticTomography.SignedAxes.compatible
#check @SymplecticTomography.SignedAxes.embed
#print axioms SymplecticTomography.SignedAxes.embed
#check @SymplecticTomography.SignedAxes.isometry
#print axioms SymplecticTomography.SignedAxes.isometry
#check @SymplecticTomography.SignedAxes.name
#print axioms SymplecticTomography.SignedAxes.name
#check @SymplecticTomography.SignedAxes.name_columns
#print axioms SymplecticTomography.SignedAxes.name_columns
#check @SymplecticTomography.SignedAxes.on_axis
#print axioms SymplecticTomography.SignedAxes.on_axis
#check @SymplecticTomography.SignedAxes.operations
#print axioms SymplecticTomography.SignedAxes.operations
#check @SymplecticTomography.SignedAxes.opposite_iff
#print axioms SymplecticTomography.SignedAxes.opposite_iff
#check @SymplecticTomography.SignedAxes.origin
#print axioms SymplecticTomography.SignedAxes.origin
#check @SymplecticTomography.SignedAxes.pairing
#print axioms SymplecticTomography.SignedAxes.pairing
#check @SymplecticTomography.SignedAxes.part
#print axioms SymplecticTomography.SignedAxes.part
#check @SymplecticTomography.SignedAxes.partner
#print axioms SymplecticTomography.SignedAxes.partner
#check @SymplecticTomography.SignedAxes.partner_point
#print axioms SymplecticTomography.SignedAxes.partner_point
#check @SymplecticTomography.SignedAxes.point
#print axioms SymplecticTomography.SignedAxes.point
#check @SymplecticTomography.SignedAxes.point_add
#print axioms SymplecticTomography.SignedAxes.point_add
#check @SymplecticTomography.SignedAxes.point_injective
#print axioms SymplecticTomography.SignedAxes.point_injective
#check @SymplecticTomography.SignedAxes.point_pair
#print axioms SymplecticTomography.SignedAxes.point_pair
#check @SymplecticTomography.SignedAxes.point_stretch
#print axioms SymplecticTomography.SignedAxes.point_stretch
#check @SymplecticTomography.SignedAxes.point_zero
#print axioms SymplecticTomography.SignedAxes.point_zero
#check @SymplecticTomography.SignedAxes.projection
#print axioms SymplecticTomography.SignedAxes.projection
#check @SymplecticTomography.SignedAxes.readback
#print axioms SymplecticTomography.SignedAxes.readback
#check @SymplecticTomography.SignedAxes.scale
#print axioms SymplecticTomography.SignedAxes.scale
#check @SymplecticTomography.SignedAxes.scale_point
#print axioms SymplecticTomography.SignedAxes.scale_point
#check @SymplecticTomography.SignedAxes.table
#print axioms SymplecticTomography.SignedAxes.table
#check @SymplecticTomography.SignedAxes.table_columns
#print axioms SymplecticTomography.SignedAxes.table_columns
#check @SymplecticTomography.SignedAxes.walk
#print axioms SymplecticTomography.SignedAxes.walk
#check @SymplecticTomography.SignedAxes.walk_point
#print axioms SymplecticTomography.SignedAxes.walk_point
#check @SymplecticTomography.Three.reconstruction
#print axioms SymplecticTomography.Three.reconstruction
#check @SymplecticTomography.Three.recover_order
#print axioms SymplecticTomography.Three.recover_order
#check @SymplecticTomography.Three.scores
#print axioms SymplecticTomography.Three.scores
#check @SymplecticTomography.Three.steps
#print axioms SymplecticTomography.Three.steps
#check @SymplecticTomography.along_degree
#print axioms SymplecticTomography.along_degree
#check @SymplecticTomography.ball_coordinates
#print axioms SymplecticTomography.ball_coordinates
#check @SymplecticTomography.collision_count
#print axioms SymplecticTomography.collision_count
#check @SymplecticTomography.crossBlock
#print axioms SymplecticTomography.crossBlock
#check @SymplecticTomography.example_counts
#print axioms SymplecticTomography.example_counts
#check @SymplecticTomography.last_tail
#print axioms SymplecticTomography.last_tail
#check @SymplecticTomography.lift_one
#print axioms SymplecticTomography.lift_one
#check @SymplecticTomography.schurBlock
#print axioms SymplecticTomography.schurBlock
#check @SymplecticTomography.schur_column
#print axioms SymplecticTomography.schur_column
#check @SymplecticTomography.schur_residual
#print axioms SymplecticTomography.schur_residual
#check @SymplecticTomography.shear_picture
#print axioms SymplecticTomography.shear_picture
#check @SymplecticTomography.small_design
#print axioms SymplecticTomography.small_design
#check @SymplecticTomography.small_optimal
#print axioms SymplecticTomography.small_optimal
#check @SymplecticTomography.solve_head
#print axioms SymplecticTomography.solve_head
#check @SymplecticTomography.split_dot
#print axioms SymplecticTomography.split_dot
#check @SymplecticTomography.split_read
#print axioms SymplecticTomography.split_read
#check @SymplecticTomography.split_tail
#print axioms SymplecticTomography.split_tail
