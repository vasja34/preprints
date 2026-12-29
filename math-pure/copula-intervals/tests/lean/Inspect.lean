import CopulaIntervals

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print Crossing.Joint
#print Crossing.Missing
#print Crossing.Tight
#print Crossing.UnitFamily
#check Crossing.activates
#check Crossing.integer_lift
#check Crossing.last_extrema
#check Crossing.possibilities
#check Crossing.split_extrema
#check Crossing.subsum_extrema
#print OrderFiftyFour.Pair
#print OrderFiftyFour.Readable
#print OrderFiftyFour.Whole
#check OrderFiftyFour.all_attained
#print OrderFiftyFour.band
#print OrderFiftyFour.board
#check OrderFiftyFour.board_within
#check OrderFiftyFour.both_perms
#check OrderFiftyFour.contained
#check OrderFiftyFour.each_board
#check OrderFiftyFour.each_pair
#check OrderFiftyFour.eighth_band
#check OrderFiftyFour.endpoints_exact
#check OrderFiftyFour.even_necessary
#check OrderFiftyFour.even_sufficient
#check OrderFiftyFour.exact_scales
#check OrderFiftyFour.extrema
#check OrderFiftyFour.fifth_band
#check OrderFiftyFour.final_band
#check OrderFiftyFour.first_band
#check OrderFiftyFour.fourth_band
#print OrderFiftyFour.good
#check OrderFiftyFour.hidden_halves
#print OrderFiftyFour.high
#check OrderFiftyFour.integer_limits
#check OrderFiftyFour.joint_pair
#print OrderFiftyFour.labels
#print OrderFiftyFour.limits
#print OrderFiftyFour.low
#print OrderFiftyFour.mass
#print OrderFiftyFour.massless
#check OrderFiftyFour.ninth_band
#check OrderFiftyFour.no_triple
#check OrderFiftyFour.on_band
#check OrderFiftyFour.on_grid
#check OrderFiftyFour.one_word
#check OrderFiftyFour.pinned
#print OrderFiftyFour.plans
#check OrderFiftyFour.rescale
#check OrderFiftyFour.second_band
#check OrderFiftyFour.seventh_band
#check OrderFiftyFour.sixth_band
#check OrderFiftyFour.size
#check OrderFiftyFour.tenth_band
#check OrderFiftyFour.third_band
#check OrderFiftyFour.width_one
#print OrderSeven.Allowed
#print OrderSeven.Encloses
#print OrderSeven.Fits
#print OrderSeven.HasPermutation
#print OrderSeven.IC2
#print OrderSeven.InSquare
#print OrderSeven.Margin
#print OrderSeven.Opens
#print OrderSeven.Pins
#print OrderSeven.Positive
#print OrderSeven.Retained
#print OrderSeven.Step
#print OrderSeven.Table
#print OrderSeven.WordCheck
#check OrderSeven.all_ic2
#check OrderSeven.box_classification
#check OrderSeven.cells_suffice
#check OrderSeven.closed_pins
#print OrderSeven.columns
#print OrderSeven.count
#print OrderSeven.counts
#check OrderSeven.doubled_margins
#check OrderSeven.doubled_positive
#check OrderSeven.encloses_iff
#check OrderSeven.even_scale
#check OrderSeven.every_real_value
#check OrderSeven.exact_scales
#check OrderSeven.exclude_permutation
#print OrderSeven.face
#check OrderSeven.face_copula
#check OrderSeven.face_pins
#check OrderSeven.feasible
#check OrderSeven.forced
#print OrderSeven.half
#check OrderSeven.half_inside
#check OrderSeven.half_is_copula
#print OrderSeven.hi
#check OrderSeven.inside_pinned
#print OrderSeven.lo
#check OrderSeven.no_integer
#check OrderSeven.obstruction
#check OrderSeven.parents_miss
#print OrderSeven.peak
#check OrderSeven.peak_coordinate
#check OrderSeven.perm_counts
#check OrderSeven.pinned_value
#check OrderSeven.remaining_parameters
#check OrderSeven.repair_test
#check OrderSeven.repair_words
#check OrderSeven.restrict_face
#check OrderSeven.retained_iff
#check OrderSeven.square_exact
#check OrderSeven.square_necessary
#print OrderSeven.twice
#check OrderSeven.unit_cells
#check OrderSeven.use_word
#check OrderSeven.valid_endpoints
#check OrderSeven.words_average
#print Prefix.Coherent
#print Prefix.Endpoints
#print Prefix.Grid
#print Prefix.RealCopula
#print Prefix.Step
#print Prefix.Within
#check Prefix.coherent_endpoints
#check Prefix.endpoint_step
#check Prefix.integral_peak
#check Prefix.inward
#check Prefix.round_rectangle
#check Prefix.round_step
#check Prefix.rounding
#check Prefix.two_readings
#check Prefix.unit_step

#print axioms Crossing.Joint
#print axioms Crossing.Missing
#print axioms Crossing.Tight
#print axioms Crossing.UnitFamily
#print axioms Crossing.activates
#print axioms Crossing.integer_lift
#print axioms Crossing.last_extrema
#print axioms Crossing.possibilities
#print axioms Crossing.split_extrema
#print axioms Crossing.subsum_extrema
#print axioms OrderFiftyFour.Pair
#print axioms OrderFiftyFour.Readable
#print axioms OrderFiftyFour.Whole
#print axioms OrderFiftyFour.all_attained
#print axioms OrderFiftyFour.band
#print axioms OrderFiftyFour.board
#print axioms OrderFiftyFour.board_within
#print axioms OrderFiftyFour.both_perms
#print axioms OrderFiftyFour.contained
#print axioms OrderFiftyFour.each_board
#print axioms OrderFiftyFour.each_pair
#print axioms OrderFiftyFour.eighth_band
#print axioms OrderFiftyFour.endpoints_exact
#print axioms OrderFiftyFour.even_necessary
#print axioms OrderFiftyFour.even_sufficient
#print axioms OrderFiftyFour.exact_scales
#print axioms OrderFiftyFour.extrema
#print axioms OrderFiftyFour.fifth_band
#print axioms OrderFiftyFour.final_band
#print axioms OrderFiftyFour.first_band
#print axioms OrderFiftyFour.fourth_band
#print axioms OrderFiftyFour.good
#print axioms OrderFiftyFour.hidden_halves
#print axioms OrderFiftyFour.high
#print axioms OrderFiftyFour.integer_limits
#print axioms OrderFiftyFour.joint_pair
#print axioms OrderFiftyFour.labels
#print axioms OrderFiftyFour.limits
#print axioms OrderFiftyFour.low
#print axioms OrderFiftyFour.mass
#print axioms OrderFiftyFour.massless
#print axioms OrderFiftyFour.ninth_band
#print axioms OrderFiftyFour.no_triple
#print axioms OrderFiftyFour.on_band
#print axioms OrderFiftyFour.on_grid
#print axioms OrderFiftyFour.one_word
#print axioms OrderFiftyFour.pinned
#print axioms OrderFiftyFour.plans
#print axioms OrderFiftyFour.rescale
#print axioms OrderFiftyFour.second_band
#print axioms OrderFiftyFour.seventh_band
#print axioms OrderFiftyFour.sixth_band
#print axioms OrderFiftyFour.size
#print axioms OrderFiftyFour.tenth_band
#print axioms OrderFiftyFour.third_band
#print axioms OrderFiftyFour.width_one
#print axioms OrderSeven.Allowed
#print axioms OrderSeven.Encloses
#print axioms OrderSeven.Fits
#print axioms OrderSeven.HasPermutation
#print axioms OrderSeven.IC2
#print axioms OrderSeven.InSquare
#print axioms OrderSeven.Margin
#print axioms OrderSeven.Opens
#print axioms OrderSeven.Pins
#print axioms OrderSeven.Positive
#print axioms OrderSeven.Retained
#print axioms OrderSeven.Step
#print axioms OrderSeven.Table
#print axioms OrderSeven.WordCheck
#print axioms OrderSeven.all_ic2
#print axioms OrderSeven.box_classification
#print axioms OrderSeven.cells_suffice
#print axioms OrderSeven.closed_pins
#print axioms OrderSeven.columns
#print axioms OrderSeven.count
#print axioms OrderSeven.counts
#print axioms OrderSeven.doubled_margins
#print axioms OrderSeven.doubled_positive
#print axioms OrderSeven.encloses_iff
#print axioms OrderSeven.even_scale
#print axioms OrderSeven.every_real_value
#print axioms OrderSeven.exact_scales
#print axioms OrderSeven.exclude_permutation
#print axioms OrderSeven.face
#print axioms OrderSeven.face_copula
#print axioms OrderSeven.face_pins
#print axioms OrderSeven.feasible
#print axioms OrderSeven.forced
#print axioms OrderSeven.half
#print axioms OrderSeven.half_inside
#print axioms OrderSeven.half_is_copula
#print axioms OrderSeven.hi
#print axioms OrderSeven.inside_pinned
#print axioms OrderSeven.lo
#print axioms OrderSeven.no_integer
#print axioms OrderSeven.obstruction
#print axioms OrderSeven.parents_miss
#print axioms OrderSeven.peak
#print axioms OrderSeven.peak_coordinate
#print axioms OrderSeven.perm_counts
#print axioms OrderSeven.pinned_value
#print axioms OrderSeven.remaining_parameters
#print axioms OrderSeven.repair_test
#print axioms OrderSeven.repair_words
#print axioms OrderSeven.restrict_face
#print axioms OrderSeven.retained_iff
#print axioms OrderSeven.square_exact
#print axioms OrderSeven.square_necessary
#print axioms OrderSeven.twice
#print axioms OrderSeven.unit_cells
#print axioms OrderSeven.use_word
#print axioms OrderSeven.valid_endpoints
#print axioms OrderSeven.words_average
#print axioms Prefix.Coherent
#print axioms Prefix.Endpoints
#print axioms Prefix.Grid
#print axioms Prefix.RealCopula
#print axioms Prefix.Step
#print axioms Prefix.Within
#print axioms Prefix.coherent_endpoints
#print axioms Prefix.endpoint_step
#print axioms Prefix.integral_peak
#print axioms Prefix.inward
#print axioms Prefix.round_rectangle
#print axioms Prefix.round_step
#print axioms Prefix.rounding
#print axioms Prefix.two_readings
#print axioms Prefix.unit_step
