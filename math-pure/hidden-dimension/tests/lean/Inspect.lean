import HiddenDimension

set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print Atoms.Atom
#print Atoms.Counts
#print Atoms.Legal
#print Atoms.Space
#check Atoms.add_col
#check Atoms.admissible
#print Atoms.block
#check Atoms.block_dim
#check Atoms.block_le
#check Atoms.cap_block
#check Atoms.cells_iff
#check Atoms.drop_row
#print Atoms.gain
#check Atoms.invert
#print Atoms.lose
#check Atoms.prescribed
#print Atoms.readout
#check Atoms.realize
#check Atoms.required
#check Atoms.size
#check DoubleSpace.axes
#check DoubleSpace.chart
#print DoubleSpace.diagonal
#print DoubleSpace.dup
#print DoubleSpace.left
#check DoubleSpace.opposite_left
#check DoubleSpace.opposite_right
#check DoubleSpace.recorded
#print DoubleSpace.right
#print FlagRanks.Draw
#print FlagRanks.Draw.dim
#print FlagRanks.Draw.stat
#print FlagRanks.Exact
#print FlagRanks.Inputs
#print FlagRanks.Matching
#print FlagRanks.cell
#check FlagRanks.cell_nonnegative
#check FlagRanks.central_half
#check FlagRanks.col_capacity
#check FlagRanks.col_total
#check FlagRanks.common_step
#check FlagRanks.complement_ae
#check FlagRanks.diagonal
#print FlagRanks.event
#check FlagRanks.exact_ae
#check FlagRanks.horizontal
#check FlagRanks.mixed_positive
#check FlagRanks.normalized
#print FlagRanks.observation
#check FlagRanks.pair_bound
#check FlagRanks.pointwise
#check FlagRanks.probability_bound
#print FlagRanks.proportion
#print FlagRanks.rank
#check FlagRanks.rank_complement
#check FlagRanks.rank_ge
#check FlagRanks.rank_le
#check FlagRanks.rank_modular
#check FlagRanks.rank_univ
#print FlagRanks.reading
#check FlagRanks.reading_pairs
#check FlagRanks.reads_from_spaces
#check FlagRanks.recover
#check FlagRanks.row_total
#print FlagRanks.score
#print FlagRanks.table
#check FlagRanks.table_vanish
#check FlagRanks.terminal_column
#check FlagRanks.total_mass
#check FlagRanks.triangular
#check FlagRanks.triple_bound
#check FlagRanks.vertical
#print FullTable.Clears
#print FullTable.Denominator
#print FullTable.Feasible
#print FullTable.OneSpace
#print FullTable.RationalOn
#print FullTable.Sheet
#check FullTable.clear_multiple
#check FullTable.count_mass
#check FullTable.denominator_exists
#check FullTable.dimension_criterion
#check FullTable.divisor
#check FullTable.exact_dimensions
#check FullTable.legal_counts
#print FullTable.mass
#check FullTable.match_cells
#check FullTable.rational_clears
#print Hidden.Increasing2
#print Hidden.Table
#print Hidden.Vol
#check Hidden.center_shift
#check Hidden.compare_gate
#check Hidden.conflict
#check Hidden.copy_edge
#check Hidden.counted35
#check Hidden.empty_rectangle
#print Hidden.feed
#check Hidden.nodes
#check Hidden.pinned_seed
#print Hidden.readBits
#check Hidden.scale_cancellation
#check Hidden.transfer
#check Hidden.two_small_impossible
#print LastCut.Branch
#check LastCut.Branch.transfer
#print LastCut.Cells
#print LastCut.Count
#check LastCut.Count.add
#check LastCut.Count.sub
#check LastCut.Count.unit
#print LastCut.Done
#print LastCut.Family
#print LastCut.Fill
#print LastCut.Flow
#check LastCut.Flow.adjacent
#check LastCut.Flow.bud
#check LastCut.Flow.child
#check LastCut.Flow.choose
#check LastCut.Flow.cut_path
#check LastCut.Flow.decompose
#check LastCut.Flow.exists_root
#check LastCut.Flow.mark
#check LastCut.Flow.normal
#check LastCut.Flow.outgoing
#check LastCut.Flow.path
#check LastCut.Flow.peel
#check LastCut.Flow.price
#check LastCut.Flow.prices
#check LastCut.Flow.remainder
#check LastCut.Flow.resource
#check LastCut.Flow.room
#check LastCut.Flow.scale
#check LastCut.Flow.size_eq
#check LastCut.Flow.size_pos
#check LastCut.Flow.slots_eq
#check LastCut.Flow.split
#check LastCut.Flow.telescopes
#check LastCut.Flow.volume_eq
#print LastCut.Frame
#check LastCut.Frame.gauge_pos
#check LastCut.Frame.has_jump
#check LastCut.Frame.jumps_pos
#check LastCut.Frame.last_row
#check LastCut.Frame.local_prices
#check LastCut.Frame.missed_pos
#check LastCut.Frame.more
#check LastCut.Frame.remaining
#check LastCut.Frame.row_ge
#check LastCut.Frame.row_pos
#check LastCut.Frame.tight
#check LastCut.Frame.two_slots
#print LastCut.Grid
#print LastCut.Indecomposable
#print LastCut.Integral
#check LastCut.Integral.height_ge
#check LastCut.Integral.jumps
#print LastCut.Level
#print LastCut.Mark
#print LastCut.Mean
#check LastCut.Mean.scale
#check LastCut.Mean.sub
#print LastCut.Path
#check LastCut.Path.at_root
#check LastCut.Path.extreme
#check LastCut.Path.force
#check LastCut.Path.inherit
#check LastCut.Path.mask_pos
#check LastCut.Path.normal_data
#check LastCut.Path.on_column
#check LastCut.Path.order
#check LastCut.Path.reach
#check LastCut.Path.rigid
#check LastCut.Path.root_ne
#check LastCut.Path.same_mask
#check LastCut.Path.seen_mask
#print LastCut.Probe
#print LastCut.Record
#print LastCut.Split
#print LastCut.Stage
#check LastCut.Stage.active
#check LastCut.Stage.grow
#check LastCut.Stage.sign
#check LastCut.Stage.tree
#print LastCut.Tree
#check LastCut.Tree.counts
#check LastCut.Tree.nonzero
#check LastCut.Tree.price
#check LastCut.Tree.witness
#print LastCut.Unskipped
#print LastCut.above
#print LastCut.active
#print LastCut.budget
#check LastCut.budget_step
#check LastCut.build_route
#print LastCut.charge
#check LastCut.component
#print LastCut.contrast
#check LastCut.count_sum
#check LastCut.count_zero
#print LastCut.data
#check LastCut.diagonals
#check LastCut.divide_cells
#print LastCut.dyad
#check LastCut.dyad_gap
#check LastCut.dyad_mono
#check LastCut.dyad_one
#check LastCut.dyad_pos
#check LastCut.dyad_step
#check LastCut.equal_sheets
#check LastCut.exact_counts
#check LastCut.exact_formula
#check LastCut.exact_lottery
#check LastCut.feasible_iff
#check LastCut.fill_pile
#check LastCut.finite_law
#check LastCut.from_sheet
#check LastCut.full_sum
#print LastCut.gauge
#check LastCut.generating
#check LastCut.grow_tree
#print LastCut.headCell
#print LastCut.height
#check LastCut.height_contrast
#check LastCut.height_rest
#check LastCut.hilbert_basis
#print LastCut.inner
#check LastCut.integer_forest
#print LastCut.jumps
#print LastCut.localHeight
#print LastCut.lottery
#check LastCut.lottery_int
#check LastCut.lottery_mean
#check LastCut.lottery_prob
#check LastCut.lower_bound
#check LastCut.marginal
#print LastCut.mask
#check LastCut.mean_feasible
#check LastCut.mem_mask
#check LastCut.minimum
#print LastCut.missed
#check LastCut.no_first_jump
#print LastCut.nonadj
#print LastCut.normed
#check LastCut.normed_mask
#check LastCut.one_redirect
#print LastCut.pad
#check LastCut.pad_inside
#check LastCut.pad_left
#check LastCut.pad_mean
#check LastCut.pad_row
#check LastCut.pad_slack
#check LastCut.padded
#check LastCut.padded_counts
#print LastCut.pile
#check LastCut.pile_jumps
#check LastCut.pile_total
#print LastCut.plain
#print LastCut.polytope
#check LastCut.price_draw
#print LastCut.prices
#check LastCut.read_feasible
#print LastCut.reading
#check LastCut.realizable_mask
#print LastCut.rest
#print LastCut.rootCell
#print LastCut.rootMass
#print LastCut.row
#check LastCut.row_drop
#check LastCut.row_scale
#check LastCut.same_side
#check LastCut.score_mean
#check LastCut.second
#print LastCut.seen
#check LastCut.slot_order
#print LastCut.slots
#check LastCut.start
#check LastCut.subtract_tree
#check LastCut.sum_local
#check LastCut.sum_mean
#check LastCut.sum_roots
#check LastCut.sum_smaller
#check LastCut.supported_tree
#check LastCut.take_units
#print LastCut.tariff
#check LastCut.trace_one_le
#check LastCut.upper_bound
#check LastCut.vertex_bijection
#check LastCut.vertex_count
#check LastCut.vertices
#print LastCut.view
#check LastCut.view_mix
#print LastCut.volume
#check LastCut.volume_rest
#check LastCut.volume_scale
#print Opposite.Prescribed
#print Opposite.Realizes
#print Opposite.capacity
#check Opposite.descend
#check Opposite.fill
#check Opposite.glue
#check Opposite.growth
#check Opposite.kernel_compl
#check Opposite.map_with_kernel
#check Opposite.match_embeddings
#check Opposite.necessary
#check Opposite.relative_dimension
#check Opposite.simultaneous
#print Tail.Adjacent
#print Tail.Central
#print Tail.Pairs
#print Tail.Reads
#print Tail.Row
#check Tail.bound
#check Tail.center
#check Tail.cutoff
#check Tail.dyadic
#print Tail.signed
#check Tail.step
#print ThreeLevels.Chain
#print ThreeLevels.Fits
#check ThreeLevels.arbitrary_law
#check ThreeLevels.cost
#check ThreeLevels.counts_of_draw
#print ThreeLevels.dim
#check ThreeLevels.eight_lower
#check ThreeLevels.eight_upper
#print ThreeLevels.entry
#check ThreeLevels.formula
#print ThreeLevels.grid
#print ThreeLevels.intensity
#check ThreeLevels.legal_patterns
#print ThreeLevels.mixed
#check ThreeLevels.one_draw
#check ThreeLevels.pattern_dim
#print ThreeLevels.patterns
#check ThreeLevels.positive
#print ThreeLevels.prob
#print ThreeLevels.raw
#check ThreeLevels.total
#print ThreeLevels.units

#print axioms Atoms.Atom
#print axioms Atoms.Counts
#print axioms Atoms.Legal
#print axioms Atoms.Space
#print axioms Atoms.add_col
#print axioms Atoms.admissible
#print axioms Atoms.block
#print axioms Atoms.block_dim
#print axioms Atoms.block_le
#print axioms Atoms.cap_block
#print axioms Atoms.cells_iff
#print axioms Atoms.drop_row
#print axioms Atoms.gain
#print axioms Atoms.invert
#print axioms Atoms.lose
#print axioms Atoms.prescribed
#print axioms Atoms.readout
#print axioms Atoms.realize
#print axioms Atoms.required
#print axioms Atoms.size
#print axioms DoubleSpace.axes
#print axioms DoubleSpace.chart
#print axioms DoubleSpace.diagonal
#print axioms DoubleSpace.dup
#print axioms DoubleSpace.left
#print axioms DoubleSpace.opposite_left
#print axioms DoubleSpace.opposite_right
#print axioms DoubleSpace.recorded
#print axioms DoubleSpace.right
#print axioms FlagRanks.Draw
#print axioms FlagRanks.Draw.dim
#print axioms FlagRanks.Draw.stat
#print axioms FlagRanks.Exact
#print axioms FlagRanks.Inputs
#print axioms FlagRanks.Matching
#print axioms FlagRanks.cell
#print axioms FlagRanks.cell_nonnegative
#print axioms FlagRanks.central_half
#print axioms FlagRanks.col_capacity
#print axioms FlagRanks.col_total
#print axioms FlagRanks.common_step
#print axioms FlagRanks.complement_ae
#print axioms FlagRanks.diagonal
#print axioms FlagRanks.event
#print axioms FlagRanks.exact_ae
#print axioms FlagRanks.horizontal
#print axioms FlagRanks.mixed_positive
#print axioms FlagRanks.normalized
#print axioms FlagRanks.observation
#print axioms FlagRanks.pair_bound
#print axioms FlagRanks.pointwise
#print axioms FlagRanks.probability_bound
#print axioms FlagRanks.proportion
#print axioms FlagRanks.rank
#print axioms FlagRanks.rank_complement
#print axioms FlagRanks.rank_ge
#print axioms FlagRanks.rank_le
#print axioms FlagRanks.rank_modular
#print axioms FlagRanks.rank_univ
#print axioms FlagRanks.reading
#print axioms FlagRanks.reading_pairs
#print axioms FlagRanks.reads_from_spaces
#print axioms FlagRanks.recover
#print axioms FlagRanks.row_total
#print axioms FlagRanks.score
#print axioms FlagRanks.table
#print axioms FlagRanks.table_vanish
#print axioms FlagRanks.terminal_column
#print axioms FlagRanks.total_mass
#print axioms FlagRanks.triangular
#print axioms FlagRanks.triple_bound
#print axioms FlagRanks.vertical
#print axioms FullTable.Clears
#print axioms FullTable.Denominator
#print axioms FullTable.Feasible
#print axioms FullTable.OneSpace
#print axioms FullTable.RationalOn
#print axioms FullTable.Sheet
#print axioms FullTable.clear_multiple
#print axioms FullTable.count_mass
#print axioms FullTable.denominator_exists
#print axioms FullTable.dimension_criterion
#print axioms FullTable.divisor
#print axioms FullTable.exact_dimensions
#print axioms FullTable.legal_counts
#print axioms FullTable.mass
#print axioms FullTable.match_cells
#print axioms FullTable.rational_clears
#print axioms Hidden.Increasing2
#print axioms Hidden.Table
#print axioms Hidden.Vol
#print axioms Hidden.center_shift
#print axioms Hidden.compare_gate
#print axioms Hidden.conflict
#print axioms Hidden.copy_edge
#print axioms Hidden.counted35
#print axioms Hidden.empty_rectangle
#print axioms Hidden.feed
#print axioms Hidden.nodes
#print axioms Hidden.pinned_seed
#print axioms Hidden.readBits
#print axioms Hidden.scale_cancellation
#print axioms Hidden.transfer
#print axioms Hidden.two_small_impossible
#print axioms LastCut.Branch
#print axioms LastCut.Branch.transfer
#print axioms LastCut.Cells
#print axioms LastCut.Count
#print axioms LastCut.Count.add
#print axioms LastCut.Count.sub
#print axioms LastCut.Count.unit
#print axioms LastCut.Done
#print axioms LastCut.Family
#print axioms LastCut.Fill
#print axioms LastCut.Flow
#print axioms LastCut.Flow.adjacent
#print axioms LastCut.Flow.bud
#print axioms LastCut.Flow.child
#print axioms LastCut.Flow.choose
#print axioms LastCut.Flow.cut_path
#print axioms LastCut.Flow.decompose
#print axioms LastCut.Flow.exists_root
#print axioms LastCut.Flow.mark
#print axioms LastCut.Flow.normal
#print axioms LastCut.Flow.outgoing
#print axioms LastCut.Flow.path
#print axioms LastCut.Flow.peel
#print axioms LastCut.Flow.price
#print axioms LastCut.Flow.prices
#print axioms LastCut.Flow.remainder
#print axioms LastCut.Flow.resource
#print axioms LastCut.Flow.room
#print axioms LastCut.Flow.scale
#print axioms LastCut.Flow.size_eq
#print axioms LastCut.Flow.size_pos
#print axioms LastCut.Flow.slots_eq
#print axioms LastCut.Flow.split
#print axioms LastCut.Flow.telescopes
#print axioms LastCut.Flow.volume_eq
#print axioms LastCut.Frame
#print axioms LastCut.Frame.gauge_pos
#print axioms LastCut.Frame.has_jump
#print axioms LastCut.Frame.jumps_pos
#print axioms LastCut.Frame.last_row
#print axioms LastCut.Frame.local_prices
#print axioms LastCut.Frame.missed_pos
#print axioms LastCut.Frame.more
#print axioms LastCut.Frame.remaining
#print axioms LastCut.Frame.row_ge
#print axioms LastCut.Frame.row_pos
#print axioms LastCut.Frame.tight
#print axioms LastCut.Frame.two_slots
#print axioms LastCut.Grid
#print axioms LastCut.Indecomposable
#print axioms LastCut.Integral
#print axioms LastCut.Integral.height_ge
#print axioms LastCut.Integral.jumps
#print axioms LastCut.Level
#print axioms LastCut.Mark
#print axioms LastCut.Mean
#print axioms LastCut.Mean.scale
#print axioms LastCut.Mean.sub
#print axioms LastCut.Path
#print axioms LastCut.Path.at_root
#print axioms LastCut.Path.extreme
#print axioms LastCut.Path.force
#print axioms LastCut.Path.inherit
#print axioms LastCut.Path.mask_pos
#print axioms LastCut.Path.normal_data
#print axioms LastCut.Path.on_column
#print axioms LastCut.Path.order
#print axioms LastCut.Path.reach
#print axioms LastCut.Path.rigid
#print axioms LastCut.Path.root_ne
#print axioms LastCut.Path.same_mask
#print axioms LastCut.Path.seen_mask
#print axioms LastCut.Probe
#print axioms LastCut.Record
#print axioms LastCut.Split
#print axioms LastCut.Stage
#print axioms LastCut.Stage.active
#print axioms LastCut.Stage.grow
#print axioms LastCut.Stage.sign
#print axioms LastCut.Stage.tree
#print axioms LastCut.Tree
#print axioms LastCut.Tree.counts
#print axioms LastCut.Tree.nonzero
#print axioms LastCut.Tree.price
#print axioms LastCut.Tree.witness
#print axioms LastCut.Unskipped
#print axioms LastCut.above
#print axioms LastCut.active
#print axioms LastCut.budget
#print axioms LastCut.budget_step
#print axioms LastCut.build_route
#print axioms LastCut.charge
#print axioms LastCut.component
#print axioms LastCut.contrast
#print axioms LastCut.count_sum
#print axioms LastCut.count_zero
#print axioms LastCut.data
#print axioms LastCut.diagonals
#print axioms LastCut.divide_cells
#print axioms LastCut.dyad
#print axioms LastCut.dyad_gap
#print axioms LastCut.dyad_mono
#print axioms LastCut.dyad_one
#print axioms LastCut.dyad_pos
#print axioms LastCut.dyad_step
#print axioms LastCut.equal_sheets
#print axioms LastCut.exact_counts
#print axioms LastCut.exact_formula
#print axioms LastCut.exact_lottery
#print axioms LastCut.feasible_iff
#print axioms LastCut.fill_pile
#print axioms LastCut.finite_law
#print axioms LastCut.from_sheet
#print axioms LastCut.full_sum
#print axioms LastCut.gauge
#print axioms LastCut.generating
#print axioms LastCut.grow_tree
#print axioms LastCut.headCell
#print axioms LastCut.height
#print axioms LastCut.height_contrast
#print axioms LastCut.height_rest
#print axioms LastCut.hilbert_basis
#print axioms LastCut.inner
#print axioms LastCut.integer_forest
#print axioms LastCut.jumps
#print axioms LastCut.localHeight
#print axioms LastCut.lottery
#print axioms LastCut.lottery_int
#print axioms LastCut.lottery_mean
#print axioms LastCut.lottery_prob
#print axioms LastCut.lower_bound
#print axioms LastCut.marginal
#print axioms LastCut.mask
#print axioms LastCut.mean_feasible
#print axioms LastCut.mem_mask
#print axioms LastCut.minimum
#print axioms LastCut.missed
#print axioms LastCut.no_first_jump
#print axioms LastCut.nonadj
#print axioms LastCut.normed
#print axioms LastCut.normed_mask
#print axioms LastCut.one_redirect
#print axioms LastCut.pad
#print axioms LastCut.pad_inside
#print axioms LastCut.pad_left
#print axioms LastCut.pad_mean
#print axioms LastCut.pad_row
#print axioms LastCut.pad_slack
#print axioms LastCut.padded
#print axioms LastCut.padded_counts
#print axioms LastCut.pile
#print axioms LastCut.pile_jumps
#print axioms LastCut.pile_total
#print axioms LastCut.plain
#print axioms LastCut.polytope
#print axioms LastCut.price_draw
#print axioms LastCut.prices
#print axioms LastCut.read_feasible
#print axioms LastCut.reading
#print axioms LastCut.realizable_mask
#print axioms LastCut.rest
#print axioms LastCut.rootCell
#print axioms LastCut.rootMass
#print axioms LastCut.row
#print axioms LastCut.row_drop
#print axioms LastCut.row_scale
#print axioms LastCut.same_side
#print axioms LastCut.score_mean
#print axioms LastCut.second
#print axioms LastCut.seen
#print axioms LastCut.slot_order
#print axioms LastCut.slots
#print axioms LastCut.start
#print axioms LastCut.subtract_tree
#print axioms LastCut.sum_local
#print axioms LastCut.sum_mean
#print axioms LastCut.sum_roots
#print axioms LastCut.sum_smaller
#print axioms LastCut.supported_tree
#print axioms LastCut.take_units
#print axioms LastCut.tariff
#print axioms LastCut.trace_one_le
#print axioms LastCut.upper_bound
#print axioms LastCut.vertex_bijection
#print axioms LastCut.vertex_count
#print axioms LastCut.vertices
#print axioms LastCut.view
#print axioms LastCut.view_mix
#print axioms LastCut.volume
#print axioms LastCut.volume_rest
#print axioms LastCut.volume_scale
#print axioms Opposite.Prescribed
#print axioms Opposite.Realizes
#print axioms Opposite.capacity
#print axioms Opposite.descend
#print axioms Opposite.fill
#print axioms Opposite.glue
#print axioms Opposite.growth
#print axioms Opposite.kernel_compl
#print axioms Opposite.map_with_kernel
#print axioms Opposite.match_embeddings
#print axioms Opposite.necessary
#print axioms Opposite.relative_dimension
#print axioms Opposite.simultaneous
#print axioms Tail.Adjacent
#print axioms Tail.Central
#print axioms Tail.Pairs
#print axioms Tail.Reads
#print axioms Tail.Row
#print axioms Tail.bound
#print axioms Tail.center
#print axioms Tail.cutoff
#print axioms Tail.dyadic
#print axioms Tail.signed
#print axioms Tail.step
#print axioms ThreeLevels.Chain
#print axioms ThreeLevels.Fits
#print axioms ThreeLevels.arbitrary_law
#print axioms ThreeLevels.cost
#print axioms ThreeLevels.counts_of_draw
#print axioms ThreeLevels.dim
#print axioms ThreeLevels.eight_lower
#print axioms ThreeLevels.eight_upper
#print axioms ThreeLevels.entry
#print axioms ThreeLevels.formula
#print axioms ThreeLevels.grid
#print axioms ThreeLevels.intensity
#print axioms ThreeLevels.legal_patterns
#print axioms ThreeLevels.mixed
#print axioms ThreeLevels.one_draw
#print axioms ThreeLevels.pattern_dim
#print axioms ThreeLevels.patterns
#print axioms ThreeLevels.positive
#print axioms ThreeLevels.prob
#print axioms ThreeLevels.raw
#print axioms ThreeLevels.total
#print axioms ThreeLevels.units
