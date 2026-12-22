import UnaryHeights.All

/-! Definitions at the boundary of the claims, then types and axiom dependencies. -/
set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print HeightTest.Exercise.directRows
#print HeightTest.Exercise.failure
#print HeightTest.Exercise.questions

#check @HeightTest.Counting.axes
#print axioms HeightTest.Counting.axes
#check @HeightTest.Counting.census
#print axioms HeightTest.Counting.census
#check @HeightTest.Counting.east
#print axioms HeightTest.Counting.east
#check @HeightTest.Counting.equation
#print axioms HeightTest.Counting.equation
#check @HeightTest.Counting.fibre
#print axioms HeightTest.Counting.fibre
#check @HeightTest.Counting.graph
#print axioms HeightTest.Counting.graph
#check @HeightTest.Counting.joined
#print axioms HeightTest.Counting.joined
#check @HeightTest.Counting.north
#print axioms HeightTest.Counting.north
#check @HeightTest.Counting.onto
#print axioms HeightTest.Counting.onto
#check @HeightTest.Counting.product
#print axioms HeightTest.Counting.product
#check @HeightTest.Counting.sumMap
#print axioms HeightTest.Counting.sumMap
#check @HeightTest.Depth.beyond
#print axioms HeightTest.Depth.beyond
#check @HeightTest.Depth.deep
#print axioms HeightTest.Depth.deep
#check @HeightTest.Depth.examples
#print axioms HeightTest.Depth.examples
#check @HeightTest.Depth.shallow
#print axioms HeightTest.Depth.shallow
#check @HeightTest.Exercise.Point
#print axioms HeightTest.Exercise.Point
#check @HeightTest.Exercise.Rows
#print axioms HeightTest.Exercise.Rows
#check @HeightTest.Exercise.aPlane
#print axioms HeightTest.Exercise.aPlane
#check @HeightTest.Exercise.apart
#print axioms HeightTest.Exercise.apart
#check @HeightTest.Exercise.bPlane
#print axioms HeightTest.Exercise.bPlane
#check @HeightTest.Exercise.before_reduction
#print axioms HeightTest.Exercise.before_reduction
#check @HeightTest.Exercise.bit
#print axioms HeightTest.Exercise.bit
#check @HeightTest.Exercise.change
#print axioms HeightTest.Exercise.change
#check @HeightTest.Exercise.containment
#print axioms HeightTest.Exercise.containment
#check @HeightTest.Exercise.coordinateFirst
#print axioms HeightTest.Exercise.coordinateFirst
#check @HeightTest.Exercise.cyclic_flags
#print axioms HeightTest.Exercise.cyclic_flags
#check @HeightTest.Exercise.different_parts
#print axioms HeightTest.Exercise.different_parts
#check @HeightTest.Exercise.directRows
#print axioms HeightTest.Exercise.directRows
#check @HeightTest.Exercise.divideRow
#print axioms HeightTest.Exercise.divideRow
#check @HeightTest.Exercise.failure
#print axioms HeightTest.Exercise.failure
#check @HeightTest.Exercise.firstRead
#print axioms HeightTest.Exercise.firstRead
#check @HeightTest.Exercise.gridRead
#print axioms HeightTest.Exercise.gridRead
#check @HeightTest.Exercise.height
#print axioms HeightTest.Exercise.height
#check @HeightTest.Exercise.inactive
#print axioms HeightTest.Exercise.inactive
#check @HeightTest.Exercise.keys
#print axioms HeightTest.Exercise.keys
#check @HeightTest.Exercise.layerFirst
#print axioms HeightTest.Exercise.layerFirst
#check @HeightTest.Exercise.length
#print axioms HeightTest.Exercise.length
#check @HeightTest.Exercise.levelFour
#print axioms HeightTest.Exercise.levelFour
#check @HeightTest.Exercise.measurements
#print axioms HeightTest.Exercise.measurements
#check @HeightTest.Exercise.middle
#print axioms HeightTest.Exercise.middle
#check @HeightTest.Exercise.miss
#print axioms HeightTest.Exercise.miss
#check @HeightTest.Exercise.offsets
#print axioms HeightTest.Exercise.offsets
#check @HeightTest.Exercise.parity
#print axioms HeightTest.Exercise.parity
#check @HeightTest.Exercise.planeKeys
#print axioms HeightTest.Exercise.planeKeys
#check @HeightTest.Exercise.primitive_line
#print axioms HeightTest.Exercise.primitive_line
#check @HeightTest.Exercise.profile
#print axioms HeightTest.Exercise.profile
#check @HeightTest.Exercise.questions
#print axioms HeightTest.Exercise.questions
#check @HeightTest.Exercise.readings
#print axioms HeightTest.Exercise.readings
#check @HeightTest.Exercise.reducedRows
#print axioms HeightTest.Exercise.reducedRows
#check @HeightTest.Exercise.refusal_table
#print axioms HeightTest.Exercise.refusal_table
#check @HeightTest.Exercise.residue_table
#print axioms HeightTest.Exercise.residue_table
#check @HeightTest.Exercise.row
#print axioms HeightTest.Exercise.row
#check @HeightTest.Exercise.rowCounts
#print axioms HeightTest.Exercise.rowCounts
#check @HeightTest.Exercise.rowMass
#print axioms HeightTest.Exercise.rowMass
#check @HeightTest.Exercise.rowPair
#print axioms HeightTest.Exercise.rowPair
#check @HeightTest.Exercise.same
#print axioms HeightTest.Exercise.same
#check @HeightTest.Exercise.search_steps
#print axioms HeightTest.Exercise.search_steps
#check @HeightTest.Exercise.slope
#print axioms HeightTest.Exercise.slope
#check @HeightTest.Exercise.sumKeys
#print axioms HeightTest.Exercise.sumKeys
#check @HeightTest.Exercise.twoLayers
#print axioms HeightTest.Exercise.twoLayers
#check @HeightTest.Exercise.two_rounds
#print axioms HeightTest.Exercise.two_rounds
#check @HeightTest.Exercise.u
#print axioms HeightTest.Exercise.u
#check @HeightTest.Exercise.uncertainty
#print axioms HeightTest.Exercise.uncertainty
#check @HeightTest.Level.close_labels
#print axioms HeightTest.Level.close_labels
#check @HeightTest.Level.erased_address
#print axioms HeightTest.Level.erased_address
#check @HeightTest.Level.forget
#print axioms HeightTest.Level.forget
#check @HeightTest.Level.markedLabel
#print axioms HeightTest.Level.markedLabel
#check @HeightTest.Level.mesh_cell
#print axioms HeightTest.Level.mesh_cell
#check @HeightTest.Level.probe
#print axioms HeightTest.Level.probe
#check @HeightTest.Level.probe_height
#print axioms HeightTest.Level.probe_height
#check @HeightTest.Level.probe_weight
#print axioms HeightTest.Level.probe_weight
#check @HeightTest.Level.rename
#print axioms HeightTest.Level.rename
#check @HeightTest.Level.twice
#print axioms HeightTest.Level.twice
#check @HeightTest.Picture.Line
#print axioms HeightTest.Picture.Line
#check @HeightTest.Picture.Plane
#print axioms HeightTest.Picture.Plane
#check @HeightTest.Picture.along
#print axioms HeightTest.Picture.along
#check @HeightTest.Picture.arrows
#print axioms HeightTest.Picture.arrows
#check @HeightTest.Picture.at_places
#print axioms HeightTest.Picture.at_places
#check @HeightTest.Picture.axesOnly
#print axioms HeightTest.Picture.axesOnly
#check @HeightTest.Picture.charge
#print axioms HeightTest.Picture.charge
#check @HeightTest.Picture.checks
#print axioms HeightTest.Picture.checks
#check @HeightTest.Picture.diagonal
#print axioms HeightTest.Picture.diagonal
#check @HeightTest.Picture.equalityLine
#print axioms HeightTest.Picture.equalityLine
#check @HeightTest.Picture.first
#print axioms HeightTest.Picture.first
#check @HeightTest.Picture.forget
#print axioms HeightTest.Picture.forget
#check @HeightTest.Picture.marked
#print axioms HeightTest.Picture.marked
#check @HeightTest.Picture.missed
#print axioms HeightTest.Picture.missed
#check @HeightTest.Picture.origin
#print axioms HeightTest.Picture.origin
#check @HeightTest.Picture.plane
#print axioms HeightTest.Picture.plane
#check @HeightTest.Picture.price
#print axioms HeightTest.Picture.price
#check @HeightTest.Picture.reflection
#print axioms HeightTest.Picture.reflection
#check @HeightTest.Picture.repeated
#print axioms HeightTest.Picture.repeated
#check @HeightTest.Picture.returns
#print axioms HeightTest.Picture.returns
#check @HeightTest.Picture.sizes
#print axioms HeightTest.Picture.sizes
#check @HeightTest.Picture.step
#print axioms HeightTest.Picture.step
#check @HeightTest.Picture.two_axes
#print axioms HeightTest.Picture.two_axes
#check @HeightTest.Picture.whole
#print axioms HeightTest.Picture.whole
#check @HeightTest.Scalar.combined
#print axioms HeightTest.Scalar.combined
#check @HeightTest.Scalar.fibre
#print axioms HeightTest.Scalar.fibre
#check @HeightTest.Scalar.fibre_value
#print axioms HeightTest.Scalar.fibre_value
#check @HeightTest.Scalar.insidePart
#print axioms HeightTest.Scalar.insidePart
#check @HeightTest.Scalar.joined
#print axioms HeightTest.Scalar.joined
#check @HeightTest.Scalar.joined_value
#print axioms HeightTest.Scalar.joined_value
#check @HeightTest.Scalar.negative_move
#print axioms HeightTest.Scalar.negative_move
#check @HeightTest.Scalar.outside
#print axioms HeightTest.Scalar.outside
#check @HeightTest.Scalar.pairList
#print axioms HeightTest.Scalar.pairList
#check @HeightTest.Scalar.pair_budget
#print axioms HeightTest.Scalar.pair_budget
#check @HeightTest.Scalar.pair_sum
#print axioms HeightTest.Scalar.pair_sum
#check @HeightTest.Scalar.replies
#print axioms HeightTest.Scalar.replies
#check @HeightTest.Scalar.simultaneous
#print axioms HeightTest.Scalar.simultaneous
#check @HeightTest.Scalar.source
#print axioms HeightTest.Scalar.source
#check @HeightTest.Scalar.t
#print axioms HeightTest.Scalar.t
#check @HeightTest.Scalar.target
#print axioms HeightTest.Scalar.target
#check @HeightTest.Scalar.three
#print axioms HeightTest.Scalar.three
#check @HeightTest.Scalar.two
#print axioms HeightTest.Scalar.two
#check @HeightTest.Scalar.two_three
#print axioms HeightTest.Scalar.two_three
#check @HeightTest.carriers
#print axioms HeightTest.carriers
#check @HeightTest.constructed
#print axioms HeightTest.constructed
#check @HeightTest.decisive
#print axioms HeightTest.decisive
#check @HeightTest.residual
#print axioms HeightTest.residual
#check @IntegralRealization.GaloisAction.GroupAt
#print axioms IntegralRealization.GaloisAction.GroupAt
#check @IntegralRealization.GaloisAction.act
#print axioms IntegralRealization.GaloisAction.act
#check @IntegralRealization.GaloisAction.at_query
#print axioms IntegralRealization.GaloisAction.at_query
#check @IntegralRealization.GaloisAction.column
#print axioms IntegralRealization.GaloisAction.column
#check @IntegralRealization.GaloisAction.comp_twist
#print axioms IntegralRealization.GaloisAction.comp_twist
#check @IntegralRealization.GaloisAction.continuity
#print axioms IntegralRealization.GaloisAction.continuity
#check @IntegralRealization.GaloisAction.distance
#print axioms IntegralRealization.GaloisAction.distance
#check @IntegralRealization.GaloisAction.extend
#print axioms IntegralRealization.GaloisAction.extend
#check @IntegralRealization.GaloisAction.faithful
#print axioms IntegralRealization.GaloisAction.faithful
#check @IntegralRealization.GaloisAction.frob
#print axioms IntegralRealization.GaloisAction.frob
#check @IntegralRealization.GaloisAction.inverse
#print axioms IntegralRealization.GaloisAction.inverse
#check @IntegralRealization.GaloisAction.iso
#print axioms IntegralRealization.GaloisAction.iso
#check @IntegralRealization.GaloisAction.line
#print axioms IntegralRealization.GaloisAction.line
#check @IntegralRealization.GaloisAction.line_action
#print axioms IntegralRealization.GaloisAction.line_action
#check @IntegralRealization.GaloisAction.line_injective
#print axioms IntegralRealization.GaloisAction.line_injective
#check @IntegralRealization.GaloisAction.matrix
#print axioms IntegralRealization.GaloisAction.matrix
#check @IntegralRealization.GaloisAction.mul
#print axioms IntegralRealization.GaloisAction.mul
#check @IntegralRealization.GaloisAction.on_matrix
#print axioms IntegralRealization.GaloisAction.on_matrix
#check @IntegralRealization.GaloisAction.ordered
#print axioms IntegralRealization.GaloisAction.ordered
#check @IntegralRealization.GaloisAction.pre
#print axioms IntegralRealization.GaloisAction.pre
#check @IntegralRealization.GaloisAction.rank
#print axioms IntegralRealization.GaloisAction.rank
#check @IntegralRealization.GaloisAction.reduction
#print axioms IntegralRealization.GaloisAction.reduction
#check @IntegralRealization.GaloisAction.support
#print axioms IntegralRealization.GaloisAction.support
#check @IntegralRealization.GaloisAction.twist
#print axioms IntegralRealization.GaloisAction.twist
#check @IntegralRealization.GaloisAction.unit
#print axioms IntegralRealization.GaloisAction.unit
