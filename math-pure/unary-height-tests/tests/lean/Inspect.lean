import UnaryHeights

/-! Definitions at the boundary of the claims, then types and axiom dependencies. -/
set_option pp.universes true
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option format.width 200

#print propext
#print Classical.choice
#print Quot.sound
#print CoveredGeometry.Balanced
#print CoveredGeometry.EquivalentAt
#print CoveredGeometry.rebuild
#print HeightTest.Blocks
#print HeightTest.FirstDepth.Extends
#print HeightTest.FirstDepth.Positive
#print HeightTest.FirstDepth.Presented
#print HeightTest.FirstDepth.Window
#print HeightTest.Level.Common
#print HeightTest.Level.Forward
#print HeightTest.Level.SameTable
#print HeightTest.Search.Bounded
#print HeightTest.Search.Preserved
#print HeightTest.Word
#print HeightTest.code
#print HeightTest.flag
#print HeightTest.partners
#print MinimalSystems.Embeds
#print MinimalSystems.Minimal
#print MinimalSystems.Smallest
#print MinimalSystems.Triple
#print RankComparison.Core
#print RankComparison.Entire

#check @CoveredGeometry.Balanced
#print axioms CoveredGeometry.Balanced
#check @CoveredGeometry.Base
#print axioms CoveredGeometry.Base
#check @CoveredGeometry.Base.Agrees
#print axioms CoveredGeometry.Base.Agrees
#check @CoveredGeometry.Base.Domain
#print axioms CoveredGeometry.Base.Domain
#check @CoveredGeometry.Base.Exact
#print axioms CoveredGeometry.Base.Exact
#check @CoveredGeometry.Base.Pull
#print axioms CoveredGeometry.Base.Pull
#check @CoveredGeometry.Base.Push
#print axioms CoveredGeometry.Base.Push
#check @CoveredGeometry.Base.Related
#print axioms CoveredGeometry.Base.Related
#check @CoveredGeometry.Base.Small
#print axioms CoveredGeometry.Base.Small
#check @CoveredGeometry.Base.SubU
#print axioms CoveredGeometry.Base.SubU
#check @CoveredGeometry.Base.V
#print axioms CoveredGeometry.Base.V
#check @CoveredGeometry.Base.View
#print axioms CoveredGeometry.Base.View
#check @CoveredGeometry.Base.absorb
#print axioms CoveredGeometry.Base.absorb
#check @CoveredGeometry.Base.adding
#print axioms CoveredGeometry.Base.adding
#check @CoveredGeometry.Base.admissible
#print axioms CoveredGeometry.Base.admissible
#check @CoveredGeometry.Base.automatic
#print axioms CoveredGeometry.Base.automatic
#check @CoveredGeometry.Base.backward
#print axioms CoveredGeometry.Base.backward
#check @CoveredGeometry.Base.balance
#print axioms CoveredGeometry.Base.balance
#check @CoveredGeometry.Base.bound
#print axioms CoveredGeometry.Base.bound
#check @CoveredGeometry.Base.bounded_target
#print axioms CoveredGeometry.Base.bounded_target
#check @CoveredGeometry.Base.cancel
#print axioms CoveredGeometry.Base.cancel
#check @CoveredGeometry.Base.chain
#print axioms CoveredGeometry.Base.chain
#check @CoveredGeometry.Base.charts
#print axioms CoveredGeometry.Base.charts
#check @CoveredGeometry.Base.clip
#print axioms CoveredGeometry.Base.clip
#check @CoveredGeometry.Base.closed
#print axioms CoveredGeometry.Base.closed
#check @CoveredGeometry.Base.closed_down
#print axioms CoveredGeometry.Base.closed_down
#check @CoveredGeometry.Base.closed_up
#print axioms CoveredGeometry.Base.closed_up
#check @CoveredGeometry.Base.coherent
#print axioms CoveredGeometry.Base.coherent
#check @CoveredGeometry.Base.common
#print axioms CoveredGeometry.Base.common
#check @CoveredGeometry.Base.commute
#print axioms CoveredGeometry.Base.commute
#check @CoveredGeometry.Base.contract
#print axioms CoveredGeometry.Base.contract
#check @CoveredGeometry.Base.cost
#print axioms CoveredGeometry.Base.cost
#check @CoveredGeometry.Base.cover_all
#print axioms CoveredGeometry.Base.cover_all
#check @CoveredGeometry.Base.cover_image
#print axioms CoveredGeometry.Base.cover_image
#check @CoveredGeometry.Base.covered
#print axioms CoveredGeometry.Base.covered
#check @CoveredGeometry.Base.covers
#print axioms CoveredGeometry.Base.covers
#check @CoveredGeometry.Base.den
#print axioms CoveredGeometry.Base.den
#check @CoveredGeometry.Base.direction
#print axioms CoveredGeometry.Base.direction
#check @CoveredGeometry.Base.divide
#print axioms CoveredGeometry.Base.divide
#check @CoveredGeometry.Base.down
#print axioms CoveredGeometry.Base.down
#check @CoveredGeometry.Base.enough
#print axioms CoveredGeometry.Base.enough
#check @CoveredGeometry.Base.eq
#print axioms CoveredGeometry.Base.eq
#check @CoveredGeometry.Base.escape
#print axioms CoveredGeometry.Base.escape
#check @CoveredGeometry.Base.evaluate
#print axioms CoveredGeometry.Base.evaluate
#check @CoveredGeometry.Base.exact_image
#print axioms CoveredGeometry.Base.exact_image
#check @CoveredGeometry.Base.exists_image
#print axioms CoveredGeometry.Base.exists_image
#check @CoveredGeometry.Base.extension
#print axioms CoveredGeometry.Base.extension
#check @CoveredGeometry.Base.finite_small
#print axioms CoveredGeometry.Base.finite_small
#check @CoveredGeometry.Base.forget
#print axioms CoveredGeometry.Base.forget
#check @CoveredGeometry.Base.forget_inj
#print axioms CoveredGeometry.Base.forget_inj
#check @CoveredGeometry.Base.form
#print axioms CoveredGeometry.Base.form
#check @CoveredGeometry.Base.forward
#print axioms CoveredGeometry.Base.forward
#check @CoveredGeometry.Base.frame
#print axioms CoveredGeometry.Base.frame
#check @CoveredGeometry.Base.free_kernel
#print axioms CoveredGeometry.Base.free_kernel
#check @CoveredGeometry.Base.free_range
#print axioms CoveredGeometry.Base.free_range
#check @CoveredGeometry.Base.full
#print axioms CoveredGeometry.Base.full
#check @CoveredGeometry.Base.full_send
#print axioms CoveredGeometry.Base.full_send
#check @CoveredGeometry.Base.hit
#print axioms CoveredGeometry.Base.hit
#check @CoveredGeometry.Base.image
#print axioms CoveredGeometry.Base.image
#check @CoveredGeometry.Base.image_test
#print axioms CoveredGeometry.Base.image_test
#check @CoveredGeometry.Base.increasing
#print axioms CoveredGeometry.Base.increasing
#check @CoveredGeometry.Base.initial
#print axioms CoveredGeometry.Base.initial
#check @CoveredGeometry.Base.inj
#print axioms CoveredGeometry.Base.inj
#check @CoveredGeometry.Base.inter
#print axioms CoveredGeometry.Base.inter
#check @CoveredGeometry.Base.inverse
#print axioms CoveredGeometry.Base.inverse
#check @CoveredGeometry.Base.isometry
#print axioms CoveredGeometry.Base.isometry
#check @CoveredGeometry.Base.join
#print axioms CoveredGeometry.Base.join
#check @CoveredGeometry.Base.joint
#print axioms CoveredGeometry.Base.joint
#check @CoveredGeometry.Base.le
#print axioms CoveredGeometry.Base.le
#check @CoveredGeometry.Base.lift
#print axioms CoveredGeometry.Base.lift
#check @CoveredGeometry.Base.liftable
#print axioms CoveredGeometry.Base.liftable
#check @CoveredGeometry.Base.linear
#print axioms CoveredGeometry.Base.linear
#check @CoveredGeometry.Base.lower
#print axioms CoveredGeometry.Base.lower
#check @CoveredGeometry.Base.mark
#print axioms CoveredGeometry.Base.mark
#check @CoveredGeometry.Base.mark_eq
#print axioms CoveredGeometry.Base.mark_eq
#check @CoveredGeometry.Base.measured
#print axioms CoveredGeometry.Base.measured
#check @CoveredGeometry.Base.meet
#print axioms CoveredGeometry.Base.meet
#check @CoveredGeometry.Base.minimal
#print axioms CoveredGeometry.Base.minimal
#check @CoveredGeometry.Base.model
#print axioms CoveredGeometry.Base.model
#check @CoveredGeometry.Base.mono
#print axioms CoveredGeometry.Base.mono
#check @CoveredGeometry.Base.no_escape
#print axioms CoveredGeometry.Base.no_escape
#check @CoveredGeometry.Base.normal
#print axioms CoveredGeometry.Base.normal
#check @CoveredGeometry.Base.old
#print axioms CoveredGeometry.Base.old
#check @CoveredGeometry.Base.old_cost
#print axioms CoveredGeometry.Base.old_cost
#check @CoveredGeometry.Base.on_mark
#print axioms CoveredGeometry.Base.on_mark
#check @CoveredGeometry.Base.on_pull
#print axioms CoveredGeometry.Base.on_pull
#check @CoveredGeometry.Base.on_push
#print axioms CoveredGeometry.Base.on_push
#check @CoveredGeometry.Base.one_step
#print axioms CoveredGeometry.Base.one_step
#check @CoveredGeometry.Base.onto
#print axioms CoveredGeometry.Base.onto
#check @CoveredGeometry.Base.op
#print axioms CoveredGeometry.Base.op
#check @CoveredGeometry.Base.ordered
#print axioms CoveredGeometry.Base.ordered
#check @CoveredGeometry.Base.oriented
#print axioms CoveredGeometry.Base.oriented
#check @CoveredGeometry.Base.pack
#print axioms CoveredGeometry.Base.pack
#check @CoveredGeometry.Base.part
#print axioms CoveredGeometry.Base.part
#check @CoveredGeometry.Base.part_inf
#print axioms CoveredGeometry.Base.part_inf
#check @CoveredGeometry.Base.part_le
#print axioms CoveredGeometry.Base.part_le
#check @CoveredGeometry.Base.part_mono
#print axioms CoveredGeometry.Base.part_mono
#check @CoveredGeometry.Base.part_small
#print axioms CoveredGeometry.Base.part_small
#check @CoveredGeometry.Base.plus
#print axioms CoveredGeometry.Base.plus
#check @CoveredGeometry.Base.presentation
#print axioms CoveredGeometry.Base.presentation
#check @CoveredGeometry.Base.price
#print axioms CoveredGeometry.Base.price
#check @CoveredGeometry.Base.probe
#print axioms CoveredGeometry.Base.probe
#check @CoveredGeometry.Base.product
#print axioms CoveredGeometry.Base.product
#check @CoveredGeometry.Base.project
#print axioms CoveredGeometry.Base.project
#check @CoveredGeometry.Base.project_mem
#print axioms CoveredGeometry.Base.project_mem
#check @CoveredGeometry.Base.pure
#print axioms CoveredGeometry.Base.pure
#check @CoveredGeometry.Base.read
#print axioms CoveredGeometry.Base.read
#check @CoveredGeometry.Base.read_from
#print axioms CoveredGeometry.Base.read_from
#check @CoveredGeometry.Base.read_ok
#print axioms CoveredGeometry.Base.read_ok
#check @CoveredGeometry.Base.read_small
#print axioms CoveredGeometry.Base.read_small
#check @CoveredGeometry.Base.read_towards
#print axioms CoveredGeometry.Base.read_towards
#check @CoveredGeometry.Base.regular
#print axioms CoveredGeometry.Base.regular
#check @CoveredGeometry.Base.related
#print axioms CoveredGeometry.Base.related
#check @CoveredGeometry.Base.restrict
#print axioms CoveredGeometry.Base.restrict
#check @CoveredGeometry.Base.scalar
#print axioms CoveredGeometry.Base.scalar
#check @CoveredGeometry.Base.sect
#print axioms CoveredGeometry.Base.sect
#check @CoveredGeometry.Base.seen
#print axioms CoveredGeometry.Base.seen
#check @CoveredGeometry.Base.send
#print axioms CoveredGeometry.Base.send
#check @CoveredGeometry.Base.send_zero
#print axioms CoveredGeometry.Base.send_zero
#check @CoveredGeometry.Base.sends
#print axioms CoveredGeometry.Base.sends
#check @CoveredGeometry.Base.sends_comap
#print axioms CoveredGeometry.Base.sends_comap
#check @CoveredGeometry.Base.sends_inf
#print axioms CoveredGeometry.Base.sends_inf
#check @CoveredGeometry.Base.sends_map
#print axioms CoveredGeometry.Base.sends_map
#check @CoveredGeometry.Base.sends_sup
#print axioms CoveredGeometry.Base.sends_sup
#check @CoveredGeometry.Base.show_back
#print axioms CoveredGeometry.Base.show_back
#check @CoveredGeometry.Base.show_project
#print axioms CoveredGeometry.Base.show_project
#check @CoveredGeometry.Base.slice_range
#print axioms CoveredGeometry.Base.slice_range
#check @CoveredGeometry.Base.small_image
#print axioms CoveredGeometry.Base.small_image
#check @CoveredGeometry.Base.small_join
#print axioms CoveredGeometry.Base.small_join
#check @CoveredGeometry.Base.small_meet
#print axioms CoveredGeometry.Base.small_meet
#check @CoveredGeometry.Base.small_proj
#print axioms CoveredGeometry.Base.small_proj
#check @CoveredGeometry.Base.small_pull
#print axioms CoveredGeometry.Base.small_pull
#check @CoveredGeometry.Base.solve
#print axioms CoveredGeometry.Base.solve
#check @CoveredGeometry.Base.space
#print axioms CoveredGeometry.Base.space
#check @CoveredGeometry.Base.strict
#print axioms CoveredGeometry.Base.strict
#check @CoveredGeometry.Base.subpart
#print axioms CoveredGeometry.Base.subpart
#check @CoveredGeometry.Base.test_cost
#print axioms CoveredGeometry.Base.test_cost
#check @CoveredGeometry.Base.tubes
#print axioms CoveredGeometry.Base.tubes
#check @CoveredGeometry.Base.uncut
#print axioms CoveredGeometry.Base.uncut
#check @CoveredGeometry.Base.uniform
#print axioms CoveredGeometry.Base.uniform
#check @CoveredGeometry.Base.unique_extension
#print axioms CoveredGeometry.Base.unique_extension
#check @CoveredGeometry.Base.uniqueness
#print axioms CoveredGeometry.Base.uniqueness
#check @CoveredGeometry.Base.universal
#print axioms CoveredGeometry.Base.universal
#check @CoveredGeometry.Base.up
#print axioms CoveredGeometry.Base.up
#check @CoveredGeometry.Base.val
#print axioms CoveredGeometry.Base.val
#check @CoveredGeometry.Base.vanish
#print axioms CoveredGeometry.Base.vanish
#check @CoveredGeometry.Base.zero
#print axioms CoveredGeometry.Base.zero
#check @CoveredGeometry.Copies.V
#print axioms CoveredGeometry.Copies.V
#check @CoveredGeometry.Copies.all
#print axioms CoveredGeometry.Copies.all
#check @CoveredGeometry.Copies.back
#print axioms CoveredGeometry.Copies.back
#check @CoveredGeometry.Copies.backward
#print axioms CoveredGeometry.Copies.backward
#check @CoveredGeometry.Copies.bigger
#print axioms CoveredGeometry.Copies.bigger
#check @CoveredGeometry.Copies.bottom
#print axioms CoveredGeometry.Copies.bottom
#check @CoveredGeometry.Copies.col
#print axioms CoveredGeometry.Copies.col
#check @CoveredGeometry.Copies.complete
#print axioms CoveredGeometry.Copies.complete
#check @CoveredGeometry.Copies.counterexample
#print axioms CoveredGeometry.Copies.counterexample
#check @CoveredGeometry.Copies.covered
#print axioms CoveredGeometry.Copies.covered
#check @CoveredGeometry.Copies.equiv
#print axioms CoveredGeometry.Copies.equiv
#check @CoveredGeometry.Copies.expand
#print axioms CoveredGeometry.Copies.expand
#check @CoveredGeometry.Copies.finite_cover
#print axioms CoveredGeometry.Copies.finite_cover
#check @CoveredGeometry.Copies.forward
#print axioms CoveredGeometry.Copies.forward
#check @CoveredGeometry.Copies.frame
#print axioms CoveredGeometry.Copies.frame
#check @CoveredGeometry.Copies.hom
#print axioms CoveredGeometry.Copies.hom
#check @CoveredGeometry.Copies.inter
#print axioms CoveredGeometry.Copies.inter
#check @CoveredGeometry.Copies.inverse
#print axioms CoveredGeometry.Copies.inverse
#check @CoveredGeometry.Copies.large
#print axioms CoveredGeometry.Copies.large
#check @CoveredGeometry.Copies.layers
#print axioms CoveredGeometry.Copies.layers
#check @CoveredGeometry.Copies.linear
#print axioms CoveredGeometry.Copies.linear
#check @CoveredGeometry.Copies.matrix
#print axioms CoveredGeometry.Copies.matrix
#check @CoveredGeometry.Copies.metric
#print axioms CoveredGeometry.Copies.metric
#check @CoveredGeometry.Copies.movable
#print axioms CoveredGeometry.Copies.movable
#check @CoveredGeometry.Copies.no_carrier
#print axioms CoveredGeometry.Copies.no_carrier
#check @CoveredGeometry.Copies.plus
#print axioms CoveredGeometry.Copies.plus
#check @CoveredGeometry.Copies.reflect
#print axioms CoveredGeometry.Copies.reflect
#check @CoveredGeometry.Copies.same
#print axioms CoveredGeometry.Copies.same
#check @CoveredGeometry.Copies.stitch
#print axioms CoveredGeometry.Copies.stitch
#check @CoveredGeometry.Copies.twin
#print axioms CoveredGeometry.Copies.twin
#check @CoveredGeometry.Copies.unbounded
#print axioms CoveredGeometry.Copies.unbounded
#check @CoveredGeometry.Data
#print axioms CoveredGeometry.Data
#check @CoveredGeometry.Data.Full
#print axioms CoveredGeometry.Data.Full
#check @CoveredGeometry.Data.agreed
#print axioms CoveredGeometry.Data.agreed
#check @CoveredGeometry.Data.atPrime
#print axioms CoveredGeometry.Data.atPrime
#check @CoveredGeometry.Data.bijective
#print axioms CoveredGeometry.Data.bijective
#check @CoveredGeometry.Data.descend
#print axioms CoveredGeometry.Data.descend
#check @CoveredGeometry.Data.embed
#print axioms CoveredGeometry.Data.embed
#check @CoveredGeometry.Data.forget
#print axioms CoveredGeometry.Data.forget
#check @CoveredGeometry.Data.inclusion
#print axioms CoveredGeometry.Data.inclusion
#check @CoveredGeometry.Data.inclusion_full
#print axioms CoveredGeometry.Data.inclusion_full
#check @CoveredGeometry.Data.lift
#print axioms CoveredGeometry.Data.lift
#check @CoveredGeometry.Data.lifted
#print axioms CoveredGeometry.Data.lifted
#check @CoveredGeometry.Data.lifted_full
#print axioms CoveredGeometry.Data.lifted_full
#check @CoveredGeometry.Data.metric
#print axioms CoveredGeometry.Data.metric
#check @CoveredGeometry.Data.necessary
#print axioms CoveredGeometry.Data.necessary
#check @CoveredGeometry.Data.read
#print axioms CoveredGeometry.Data.read
#check @CoveredGeometry.Data.recover
#print axioms CoveredGeometry.Data.recover
#check @CoveredGeometry.Data.recoverAt
#print axioms CoveredGeometry.Data.recoverAt
#check @CoveredGeometry.Data.respects_all
#print axioms CoveredGeometry.Data.respects_all
#check @CoveredGeometry.Data.self
#print axioms CoveredGeometry.Data.self
#check @CoveredGeometry.Data.total
#print axioms CoveredGeometry.Data.total
#check @CoveredGeometry.Divided
#print axioms CoveredGeometry.Divided
#check @CoveredGeometry.Divided.act
#print axioms CoveredGeometry.Divided.act
#check @CoveredGeometry.Divided.all_primes
#print axioms CoveredGeometry.Divided.all_primes
#check @CoveredGeometry.Divided.along
#print axioms CoveredGeometry.Divided.along
#check @CoveredGeometry.Divided.cols
#print axioms CoveredGeometry.Divided.cols
#check @CoveredGeometry.Divided.coords
#print axioms CoveredGeometry.Divided.coords
#check @CoveredGeometry.Divided.diff
#print axioms CoveredGeometry.Divided.diff
#check @CoveredGeometry.Divided.prime
#print axioms CoveredGeometry.Divided.prime
#check @CoveredGeometry.Divided.rows
#print axioms CoveredGeometry.Divided.rows
#check @CoveredGeometry.Divided.scale
#print axioms CoveredGeometry.Divided.scale
#check @CoveredGeometry.Divided.split
#print axioms CoveredGeometry.Divided.split
#check @CoveredGeometry.Divided.tests
#print axioms CoveredGeometry.Divided.tests
#check @CoveredGeometry.Divisible
#print axioms CoveredGeometry.Divisible
#check @CoveredGeometry.EquivalentAt
#print axioms CoveredGeometry.EquivalentAt
#check @CoveredGeometry.Exhaustive
#print axioms CoveredGeometry.Exhaustive
#check @CoveredGeometry.Internal
#print axioms CoveredGeometry.Internal
#check @CoveredGeometry.all_points
#print axioms CoveredGeometry.all_points
#check @CoveredGeometry.arithmetic
#print axioms CoveredGeometry.arithmetic
#check @CoveredGeometry.atlas
#print axioms CoveredGeometry.atlas
#check @CoveredGeometry.balance
#print axioms CoveredGeometry.balance
#check @CoveredGeometry.base
#print axioms CoveredGeometry.base
#check @CoveredGeometry.carrier
#print axioms CoveredGeometry.carrier
#check @CoveredGeometry.characterization
#print axioms CoveredGeometry.characterization
#check @CoveredGeometry.comparison
#print axioms CoveredGeometry.comparison
#check @CoveredGeometry.compatible
#print axioms CoveredGeometry.compatible
#check @CoveredGeometry.construction
#print axioms CoveredGeometry.construction
#check @CoveredGeometry.contrast
#print axioms CoveredGeometry.contrast
#check @CoveredGeometry.covers_internal
#print axioms CoveredGeometry.covers_internal
#check @CoveredGeometry.criterion
#print axioms CoveredGeometry.criterion
#check @CoveredGeometry.detects_all
#print axioms CoveredGeometry.detects_all
#check @CoveredGeometry.equivalence
#print axioms CoveredGeometry.equivalence
#check @CoveredGeometry.exact_boundary
#print axioms CoveredGeometry.exact_boundary
#check @CoveredGeometry.existence
#print axioms CoveredGeometry.existence
#check @CoveredGeometry.flat
#print axioms CoveredGeometry.flat
#check @CoveredGeometry.geometric
#print axioms CoveredGeometry.geometric
#check @CoveredGeometry.idempotent
#print axioms CoveredGeometry.idempotent
#check @CoveredGeometry.imageFamily
#print axioms CoveredGeometry.imageFamily
#check @CoveredGeometry.limit
#print axioms CoveredGeometry.limit
#check @CoveredGeometry.minimal
#print axioms CoveredGeometry.minimal
#check @CoveredGeometry.observable
#print axioms CoveredGeometry.observable
#check @CoveredGeometry.onto
#print axioms CoveredGeometry.onto
#check @CoveredGeometry.own
#print axioms CoveredGeometry.own
#check @CoveredGeometry.own_iff
#print axioms CoveredGeometry.own_iff
#check @CoveredGeometry.rational
#print axioms CoveredGeometry.rational
#check @CoveredGeometry.readings
#print axioms CoveredGeometry.readings
#check @CoveredGeometry.rebuild
#print axioms CoveredGeometry.rebuild
#check @CoveredGeometry.scalars
#print axioms CoveredGeometry.scalars
#check @CoveredGeometry.stable
#print axioms CoveredGeometry.stable
#check @CoveredGeometry.weights
#print axioms CoveredGeometry.weights
#check @CoveredGeometry.witness
#print axioms CoveredGeometry.witness
#check @CoveredGeometry.Ωᵤ
#print axioms CoveredGeometry.Ωᵤ
#check @GaussianModel.M
#print axioms GaussianModel.M
#check @GaussianModel.Marked.Frob
#print axioms GaussianModel.Marked.Frob
#check @GaussianModel.Marked.automorphism
#print axioms GaussianModel.Marked.automorphism
#check @GaussianModel.Marked.comp
#print axioms GaussianModel.Marked.comp
#check @GaussianModel.Marked.faithful
#print axioms GaussianModel.Marked.faithful
#check @GaussianModel.Marked.identity
#print axioms GaussianModel.Marked.identity
#check @GaussianModel.Marked.label
#print axioms GaussianModel.Marked.label
#check @GaussianModel.Marked.matrix
#print axioms GaussianModel.Marked.matrix
#check @GaussianModel.Marked.object
#print axioms GaussianModel.Marked.object
#check @GaussianModel.Marked.on_label
#print axioms GaussianModel.Marked.on_label
#check @GaussianModel.Marked.reduction
#print axioms GaussianModel.Marked.reduction
#check @GaussianModel.Marked.send
#print axioms GaussianModel.Marked.send
#check @GaussianModel.Marked.separates
#print axioms GaussianModel.Marked.separates
#check @GaussianModel.Marked.unique
#print axioms GaussianModel.Marked.unique
#check @GaussianModel.Mask
#print axioms GaussianModel.Mask
#check @GaussianModel.Operator
#print axioms GaussianModel.Operator
#check @GaussianModel.Packet
#print axioms GaussianModel.Packet
#check @GaussianModel.Pair
#print axioms GaussianModel.Pair
#check @GaussianModel.Presented
#print axioms GaussianModel.Presented
#check @GaussianModel.Profile
#print axioms GaussianModel.Profile
#check @GaussianModel.Spaces
#print axioms GaussianModel.Spaces
#check @GaussianModel.Strict
#print axioms GaussianModel.Strict
#check @GaussianModel.System
#print axioms GaussianModel.System
#check @GaussianModel.Target
#print axioms GaussianModel.Target
#check @GaussianModel.agree
#print axioms GaussianModel.agree
#check @GaussianModel.all_steps
#print axioms GaussianModel.all_steps
#check @GaussianModel.alternatives
#print axioms GaussianModel.alternatives
#check @GaussianModel.arrow
#print axioms GaussianModel.arrow
#check @GaussianModel.assemble
#print axioms GaussianModel.assemble
#check @GaussianModel.at_bit
#print axioms GaussianModel.at_bit
#check @GaussianModel.base
#print axioms GaussianModel.base
#check @GaussianModel.bijective
#print axioms GaussianModel.bijective
#check @GaussianModel.canonical
#print axioms GaussianModel.canonical
#check @GaussianModel.change
#print axioms GaussianModel.change
#check @GaussianModel.chart
#print axioms GaussianModel.chart
#check @GaussianModel.classify
#print axioms GaussianModel.classify
#check @GaussianModel.cmp
#print axioms GaussianModel.cmp
#check @GaussianModel.cmpEquiv
#print axioms GaussianModel.cmpEquiv
#check @GaussianModel.cmp_iso
#print axioms GaussianModel.cmp_iso
#check @GaussianModel.cmp_map
#print axioms GaussianModel.cmp_map
#check @GaussianModel.cmp_move
#print axioms GaussianModel.cmp_move
#check @GaussianModel.cmp_order
#print axioms GaussianModel.cmp_order
#check @GaussianModel.cmp_pre
#print axioms GaussianModel.cmp_pre
#check @GaussianModel.cmp_red
#print axioms GaussianModel.cmp_red
#check @GaussianModel.cmp_sur
#print axioms GaussianModel.cmp_sur
#check @GaussianModel.cmp_zero
#print axioms GaussianModel.cmp_zero
#check @GaussianModel.column_bound
#print axioms GaussianModel.column_bound
#check @GaussianModel.common
#print axioms GaussianModel.common
#check @GaussianModel.comparison
#print axioms GaussianModel.comparison
#check @GaussianModel.complete_arithmetic
#print axioms GaussianModel.complete_arithmetic
#check @GaussianModel.component
#print axioms GaussianModel.component
#check @GaussianModel.continuum
#print axioms GaussianModel.continuum
#check @GaussianModel.coordinates
#print axioms GaussianModel.coordinates
#check @GaussianModel.dist_zero
#print axioms GaussianModel.dist_zero
#check @GaussianModel.distinct
#print axioms GaussianModel.distinct
#check @GaussianModel.eliminate
#print axioms GaussianModel.eliminate
#check @GaussianModel.entropy_bound
#print axioms GaussianModel.entropy_bound
#check @GaussianModel.eval_query
#print axioms GaussianModel.eval_query
#check @GaussianModel.existence
#print axioms GaussianModel.existence
#check @GaussianModel.expand
#print axioms GaussianModel.expand
#check @GaussianModel.extend
#print axioms GaussianModel.extend
#check @GaussianModel.family
#print axioms GaussianModel.family
#check @GaussianModel.family_frobenius
#print axioms GaussianModel.family_frobenius
#check @GaussianModel.forced_weights
#print axioms GaussianModel.forced_weights
#check @GaussianModel.frobenius
#print axioms GaussianModel.frobenius
#check @GaussianModel.full_action
#print axioms GaussianModel.full_action
#check @GaussianModel.gaussian
#print axioms GaussianModel.gaussian
#check @GaussianModel.generated
#print axioms GaussianModel.generated
#check @GaussianModel.generated_iff
#print axioms GaussianModel.generated_iff
#check @GaussianModel.geometric
#print axioms GaussianModel.geometric
#check @GaussianModel.initial
#print axioms GaussianModel.initial
#check @GaussianModel.injective
#print axioms GaussianModel.injective
#check @GaussianModel.integralCarrier
#print axioms GaussianModel.integralCarrier
#check @GaussianModel.isometric
#print axioms GaussianModel.isometric
#check @GaussianModel.latticeFrob
#print axioms GaussianModel.latticeFrob
#check @GaussianModel.liftLimit
#print axioms GaussianModel.liftLimit
#check @GaussianModel.match_at
#print axioms GaussianModel.match_at
#check @GaussianModel.modAction
#print axioms GaussianModel.modAction
#check @GaussianModel.model
#print axioms GaussianModel.model
#check @GaussianModel.normalLimit
#print axioms GaussianModel.normalLimit
#check @GaussianModel.normalize
#print axioms GaussianModel.normalize
#check @GaussianModel.normalized_step
#print axioms GaussianModel.normalized_step
#check @GaussianModel.obstruction
#print axioms GaussianModel.obstruction
#check @GaussianModel.omega
#print axioms GaussianModel.omega
#check @GaussianModel.on_diagonal
#print axioms GaussianModel.on_diagonal
#check @GaussianModel.operator_iff
#print axioms GaussianModel.operator_iff
#check @GaussianModel.operator_unique
#print axioms GaussianModel.operator_unique
#check @GaussianModel.order_test
#print axioms GaussianModel.order_test
#check @GaussianModel.pairIso
#print axioms GaussianModel.pairIso
#check @GaussianModel.pairOf
#print axioms GaussianModel.pairOf
#check @GaussianModel.pair_order
#print axioms GaussianModel.pair_order
#check @GaussianModel.paired
#print axioms GaussianModel.paired
#check @GaussianModel.pairedOperator
#print axioms GaussianModel.pairedOperator
#check @GaussianModel.phi
#print axioms GaussianModel.phi
#check @GaussianModel.phi_dim
#print axioms GaussianModel.phi_dim
#check @GaussianModel.phi_map
#print axioms GaussianModel.phi_map
#check @GaussianModel.phi_move
#print axioms GaussianModel.phi_move
#check @GaussianModel.phi_order
#print axioms GaussianModel.phi_order
#check @GaussianModel.phi_pre
#print axioms GaussianModel.phi_pre
#check @GaussianModel.phi_query
#print axioms GaussianModel.phi_query
#check @GaussianModel.phi_red
#print axioms GaussianModel.phi_red
#check @GaussianModel.phi_step
#print axioms GaussianModel.phi_step
#check @GaussianModel.phi_zero
#print axioms GaussianModel.phi_zero
#check @GaussianModel.place
#print axioms GaussianModel.place
#check @GaussianModel.present_image
#print axioms GaussianModel.present_image
#check @GaussianModel.present_meet
#print axioms GaussianModel.present_meet
#check @GaussianModel.present_move
#print axioms GaussianModel.present_move
#check @GaussianModel.present_pre
#print axioms GaussianModel.present_pre
#check @GaussianModel.present_pull
#print axioms GaussianModel.present_pull
#check @GaussianModel.present_red
#print axioms GaussianModel.present_red
#check @GaussianModel.preserve_dim
#print axioms GaussianModel.preserve_dim
#check @GaussianModel.preserve_order
#print axioms GaussianModel.preserve_order
#check @GaussianModel.primeModel
#print axioms GaussianModel.primeModel
#check @GaussianModel.prime_frobenius
#print axioms GaussianModel.prime_frobenius
#check @GaussianModel.proj_pair
#print axioms GaussianModel.proj_pair
#check @GaussianModel.query_dense
#print axioms GaussianModel.query_dense
#check @GaussianModel.rank_extension
#print axioms GaussianModel.rank_extension
#check @GaussianModel.rational
#print axioms GaussianModel.rational
#check @GaussianModel.raw
#print axioms GaussianModel.raw
#check @GaussianModel.raw_frobenius
#print axioms GaussianModel.raw_frobenius
#check @GaussianModel.reconstruct
#print axioms GaussianModel.reconstruct
#check @GaussianModel.recover
#print axioms GaussianModel.recover
#check @GaussianModel.reductions
#print axioms GaussianModel.reductions
#check @GaussianModel.replaceCuts
#print axioms GaussianModel.replaceCuts
#check @GaussianModel.residueSpace
#print axioms GaussianModel.residueSpace
#check @GaussianModel.rotations
#print axioms GaussianModel.rotations
#check @GaussianModel.rotations_injective
#print axioms GaussianModel.rotations_injective
#check @GaussianModel.same_rank
#print axioms GaussianModel.same_rank
#check @GaussianModel.seed
#print axioms GaussianModel.seed
#check @GaussianModel.select
#print axioms GaussianModel.select
#check @GaussianModel.send
#print axioms GaussianModel.send
#check @GaussianModel.send_distance
#print axioms GaussianModel.send_distance
#check @GaussianModel.send_rank
#print axioms GaussianModel.send_rank
#check @GaussianModel.strict_arrow
#print axioms GaussianModel.strict_arrow
#check @GaussianModel.strict_bijection
#print axioms GaussianModel.strict_bijection
#check @GaussianModel.target_dense
#print axioms GaussianModel.target_dense
#check @GaussianModel.testRank
#print axioms GaussianModel.testRank
#check @GaussianModel.thick
#print axioms GaussianModel.thick
#check @GaussianModel.thin
#print axioms GaussianModel.thin
#check @GaussianModel.tor
#print axioms GaussianModel.tor
#check @GaussianModel.unique_generated
#print axioms GaussianModel.unique_generated
#check @HeightTest.Accept
#print axioms HeightTest.Accept
#check @HeightTest.Apart
#print axioms HeightTest.Apart
#check @HeightTest.Blocks
#print axioms HeightTest.Blocks
#check @HeightTest.Both
#print axioms HeightTest.Both
#check @HeightTest.Both.action
#print axioms HeightTest.Both.action
#check @HeightTest.Both.add
#print axioms HeightTest.Both.add
#check @HeightTest.Both.approx
#print axioms HeightTest.Both.approx
#check @HeightTest.Both.base
#print axioms HeightTest.Both.base
#check @HeightTest.Both.complete
#print axioms HeightTest.Both.complete
#check @HeightTest.Both.cut
#print axioms HeightTest.Both.cut
#check @HeightTest.Both.dist
#print axioms HeightTest.Both.dist
#check @HeightTest.Both.flip
#print axioms HeightTest.Both.flip
#check @HeightTest.Both.lat
#print axioms HeightTest.Both.lat
#check @HeightTest.Both.lim
#print axioms HeightTest.Both.lim
#check @HeightTest.Both.move
#print axioms HeightTest.Both.move
#check @HeightTest.Both.of_words
#print axioms HeightTest.Both.of_words
#check @HeightTest.Both.pair
#print axioms HeightTest.Both.pair
#check @HeightTest.Both.rel
#print axioms HeightTest.Both.rel
#check @HeightTest.Both.scale
#print axioms HeightTest.Both.scale
#check @HeightTest.Both.sup
#print axioms HeightTest.Both.sup
#check @HeightTest.Both.sup_lim
#print axioms HeightTest.Both.sup_lim
#check @HeightTest.Both.transport
#print axioms HeightTest.Both.transport
#check @HeightTest.Both.tube
#print axioms HeightTest.Both.tube
#check @HeightTest.Both.words
#print axioms HeightTest.Both.words
#check @HeightTest.Clash
#print axioms HeightTest.Clash
#check @HeightTest.Coordinate
#print axioms HeightTest.Coordinate
#check @HeightTest.Depth.Profile
#print axioms HeightTest.Depth.Profile
#check @HeightTest.Depth.above
#print axioms HeightTest.Depth.above
#check @HeightTest.Depth.add
#print axioms HeightTest.Depth.add
#check @HeightTest.Depth.after
#print axioms HeightTest.Depth.after
#check @HeightTest.Depth.audit
#print axioms HeightTest.Depth.audit
#check @HeightTest.Depth.augment
#print axioms HeightTest.Depth.augment
#check @HeightTest.Depth.bounded
#print axioms HeightTest.Depth.bounded
#check @HeightTest.Depth.certified
#print axioms HeightTest.Depth.certified
#check @HeightTest.Depth.chosen
#print axioms HeightTest.Depth.chosen
#check @HeightTest.Depth.classified
#print axioms HeightTest.Depth.classified
#check @HeightTest.Depth.comparison
#print axioms HeightTest.Depth.comparison
#check @HeightTest.Depth.costs
#print axioms HeightTest.Depth.costs
#check @HeightTest.Depth.finite
#print axioms HeightTest.Depth.finite
#check @HeightTest.Depth.finite_tests
#print axioms HeightTest.Depth.finite_tests
#check @HeightTest.Depth.forbidden
#print axioms HeightTest.Depth.forbidden
#check @HeightTest.Depth.formula
#print axioms HeightTest.Depth.formula
#check @HeightTest.Depth.injective
#print axioms HeightTest.Depth.injective
#check @HeightTest.Depth.invariant
#print axioms HeightTest.Depth.invariant
#check @HeightTest.Depth.keep
#print axioms HeightTest.Depth.keep
#check @HeightTest.Depth.layer
#print axioms HeightTest.Depth.layer
#check @HeightTest.Depth.length
#print axioms HeightTest.Depth.length
#check @HeightTest.Depth.loss
#print axioms HeightTest.Depth.loss
#check @HeightTest.Depth.mass
#print axioms HeightTest.Depth.mass
#check @HeightTest.Depth.model
#print axioms HeightTest.Depth.model
#check @HeightTest.Depth.mul
#print axioms HeightTest.Depth.mul
#check @HeightTest.Depth.nullity
#print axioms HeightTest.Depth.nullity
#check @HeightTest.Depth.powers
#print axioms HeightTest.Depth.powers
#check @HeightTest.Depth.price
#print axioms HeightTest.Depth.price
#check @HeightTest.Depth.primes
#print axioms HeightTest.Depth.primes
#check @HeightTest.Depth.readback
#print axioms HeightTest.Depth.readback
#check @HeightTest.Depth.realized
#print axioms HeightTest.Depth.realized
#check @HeightTest.Depth.record
#print axioms HeightTest.Depth.record
#check @HeightTest.Depth.same
#print axioms HeightTest.Depth.same
#check @HeightTest.Depth.scheme
#print axioms HeightTest.Depth.scheme
#check @HeightTest.Depth.truncate
#print axioms HeightTest.Depth.truncate
#check @HeightTest.Depth.vanishes
#print axioms HeightTest.Depth.vanishes
#check @HeightTest.Direct.agrees
#print axioms HeightTest.Direct.agrees
#check @HeightTest.Direct.embed
#print axioms HeightTest.Direct.embed
#check @HeightTest.Direct.full
#print axioms HeightTest.Direct.full
#check @HeightTest.Direct.laws
#print axioms HeightTest.Direct.laws
#check @HeightTest.Direct.metric
#print axioms HeightTest.Direct.metric
#check @HeightTest.Direct.self_bijective
#print axioms HeightTest.Direct.self_bijective
#check @HeightTest.Direct.transfer
#print axioms HeightTest.Direct.transfer
#check @HeightTest.Direct.triple
#print axioms HeightTest.Direct.triple
#check @HeightTest.Equal
#print axioms HeightTest.Equal
#check @HeightTest.Equal.flip
#print axioms HeightTest.Equal.flip
#check @HeightTest.Equal.rational
#print axioms HeightTest.Equal.rational
#check @HeightTest.Equal.read
#print axioms HeightTest.Equal.read
#check @HeightTest.Equal.rel
#print axioms HeightTest.Equal.rel
#check @HeightTest.FirstDepth.Agree
#print axioms HeightTest.FirstDepth.Agree
#check @HeightTest.FirstDepth.Agree.flip
#print axioms HeightTest.FirstDepth.Agree.flip
#check @HeightTest.FirstDepth.Agree.rel
#print axioms HeightTest.FirstDepth.Agree.rel
#check @HeightTest.FirstDepth.Extends
#print axioms HeightTest.FirstDepth.Extends
#check @HeightTest.FirstDepth.Joint
#print axioms HeightTest.FirstDepth.Joint
#check @HeightTest.FirstDepth.Joint.flip
#print axioms HeightTest.FirstDepth.Joint.flip
#check @HeightTest.FirstDepth.Joint.image
#print axioms HeightTest.FirstDepth.Joint.image
#check @HeightTest.FirstDepth.Joint.near
#print axioms HeightTest.FirstDepth.Joint.near
#check @HeightTest.FirstDepth.Joint.rel
#print axioms HeightTest.FirstDepth.Joint.rel
#check @HeightTest.FirstDepth.Joint.script
#print axioms HeightTest.FirstDepth.Joint.script
#check @HeightTest.FirstDepth.Joint.thicken
#print axioms HeightTest.FirstDepth.Joint.thicken
#check @HeightTest.FirstDepth.Joint.unique
#print axioms HeightTest.FirstDepth.Joint.unique
#check @HeightTest.FirstDepth.Near
#print axioms HeightTest.FirstDepth.Near
#check @HeightTest.FirstDepth.Near.lat
#print axioms HeightTest.FirstDepth.Near.lat
#check @HeightTest.FirstDepth.Near.other
#print axioms HeightTest.FirstDepth.Near.other
#check @HeightTest.FirstDepth.Positive
#print axioms HeightTest.FirstDepth.Positive
#check @HeightTest.FirstDepth.Presented
#print axioms HeightTest.FirstDepth.Presented
#check @HeightTest.FirstDepth.Relates
#print axioms HeightTest.FirstDepth.Relates
#check @HeightTest.FirstDepth.Script
#print axioms HeightTest.FirstDepth.Script
#check @HeightTest.FirstDepth.Sends
#print axioms HeightTest.FirstDepth.Sends
#check @HeightTest.FirstDepth.Window
#print axioms HeightTest.FirstDepth.Window
#check @HeightTest.FirstDepth.all_meshes
#print axioms HeightTest.FirstDepth.all_meshes
#check @HeightTest.FirstDepth.back
#print axioms HeightTest.FirstDepth.back
#check @HeightTest.FirstDepth.block
#print axioms HeightTest.FirstDepth.block
#check @HeightTest.FirstDepth.carries
#print axioms HeightTest.FirstDepth.carries
#check @HeightTest.FirstDepth.carries_level
#print axioms HeightTest.FirstDepth.carries_level
#check @HeightTest.FirstDepth.comparison
#print axioms HeightTest.FirstDepth.comparison
#check @HeightTest.FirstDepth.cost
#print axioms HeightTest.FirstDepth.cost
#check @HeightTest.FirstDepth.detected
#print axioms HeightTest.FirstDepth.detected
#check @HeightTest.FirstDepth.exactly
#print axioms HeightTest.FirstDepth.exactly
#check @HeightTest.FirstDepth.expand
#print axioms HeightTest.FirstDepth.expand
#check @HeightTest.FirstDepth.floorWord
#print axioms HeightTest.FirstDepth.floorWord
#check @HeightTest.FirstDepth.from_level
#print axioms HeightTest.FirstDepth.from_level
#check @HeightTest.FirstDepth.graph
#print axioms HeightTest.FirstDepth.graph
#check @HeightTest.FirstDepth.image_pair
#print axioms HeightTest.FirstDepth.image_pair
#check @HeightTest.FirstDepth.include_presentation
#print axioms HeightTest.FirstDepth.include_presentation
#check @HeightTest.FirstDepth.index
#print axioms HeightTest.FirstDepth.index
#check @HeightTest.FirstDepth.iso
#print axioms HeightTest.FirstDepth.iso
#check @HeightTest.FirstDepth.laws
#print axioms HeightTest.FirstDepth.laws
#check @HeightTest.FirstDepth.measured
#print axioms HeightTest.FirstDepth.measured
#check @HeightTest.FirstDepth.node
#print axioms HeightTest.FirstDepth.node
#check @HeightTest.FirstDepth.occurrence
#print axioms HeightTest.FirstDepth.occurrence
#check @HeightTest.FirstDepth.on_image
#print axioms HeightTest.FirstDepth.on_image
#check @HeightTest.FirstDepth.one_place
#print axioms HeightTest.FirstDepth.one_place
#check @HeightTest.FirstDepth.order
#print axioms HeightTest.FirstDepth.order
#check @HeightTest.FirstDepth.other
#print axioms HeightTest.FirstDepth.other
#check @HeightTest.FirstDepth.outward
#print axioms HeightTest.FirstDepth.outward
#check @HeightTest.FirstDepth.positions
#print axioms HeightTest.FirstDepth.positions
#check @HeightTest.FirstDepth.presented_bound
#print axioms HeightTest.FirstDepth.presented_bound
#check @HeightTest.FirstDepth.preserves
#print axioms HeightTest.FirstDepth.preserves
#check @HeightTest.FirstDepth.probes
#print axioms HeightTest.FirstDepth.probes
#check @HeightTest.FirstDepth.projection
#print axioms HeightTest.FirstDepth.projection
#check @HeightTest.FirstDepth.question
#print axioms HeightTest.FirstDepth.question
#check @HeightTest.FirstDepth.rational_pair
#print axioms HeightTest.FirstDepth.rational_pair
#check @HeightTest.FirstDepth.read_order
#print axioms HeightTest.FirstDepth.read_order
#check @HeightTest.FirstDepth.recognition
#print axioms HeightTest.FirstDepth.recognition
#check @HeightTest.FirstDepth.related
#print axioms HeightTest.FirstDepth.related
#check @HeightTest.FirstDepth.schedule
#print axioms HeightTest.FirstDepth.schedule
#check @HeightTest.FirstDepth.self_geometric
#print axioms HeightTest.FirstDepth.self_geometric
#check @HeightTest.FirstDepth.send
#print axioms HeightTest.FirstDepth.send
#check @HeightTest.FirstDepth.single
#print axioms HeightTest.FirstDepth.single
#check @HeightTest.FirstDepth.single_partner
#print axioms HeightTest.FirstDepth.single_partner
#check @HeightTest.FirstDepth.strictly_larger
#print axioms HeightTest.FirstDepth.strictly_larger
#check @HeightTest.FirstDepth.summed
#print axioms HeightTest.FirstDepth.summed
#check @HeightTest.FirstDepth.tables
#print axioms HeightTest.FirstDepth.tables
#check @HeightTest.FirstDepth.ticks
#print axioms HeightTest.FirstDepth.ticks
#check @HeightTest.FirstDepth.total
#print axioms HeightTest.FirstDepth.total
#check @HeightTest.FirstDepth.transfer
#print axioms HeightTest.FirstDepth.transfer
#check @HeightTest.FirstDepth.unique
#print axioms HeightTest.FirstDepth.unique
#check @HeightTest.FirstDepth.valAt
#print axioms HeightTest.FirstDepth.valAt
#check @HeightTest.FirstDepth.valid
#print axioms HeightTest.FirstDepth.valid
#check @HeightTest.FirstDepth.whole
#print axioms HeightTest.FirstDepth.whole
#check @HeightTest.FirstDepth.yes
#print axioms HeightTest.FirstDepth.yes
#check @HeightTest.Grid.bound
#print axioms HeightTest.Grid.bound
#check @HeightTest.Grid.cost
#print axioms HeightTest.Grid.cost
#check @HeightTest.Grid.covers
#print axioms HeightTest.Grid.covers
#check @HeightTest.Grid.hit
#print axioms HeightTest.Grid.hit
#check @HeightTest.Grid.schedule
#print axioms HeightTest.Grid.schedule
#check @HeightTest.Grid.size
#print axioms HeightTest.Grid.size
#check @HeightTest.Grid.ticks
#print axioms HeightTest.Grid.ticks
#check @HeightTest.Grid.vanish
#print axioms HeightTest.Grid.vanish
#check @HeightTest.GridTransfer
#print axioms HeightTest.GridTransfer
#check @HeightTest.Inverse.back
#print axioms HeightTest.Inverse.back
#check @HeightTest.Inverse.bijective
#print axioms HeightTest.Inverse.bijective
#check @HeightTest.Inverse.hom
#print axioms HeightTest.Inverse.hom
#check @HeightTest.Inverse.left
#print axioms HeightTest.Inverse.left
#check @HeightTest.Inverse.right
#print axioms HeightTest.Inverse.right
#check @HeightTest.Inverse.undo
#print axioms HeightTest.Inverse.undo
#check @HeightTest.Level.Common
#print axioms HeightTest.Level.Common
#check @HeightTest.Level.Formula
#print axioms HeightTest.Level.Formula
#check @HeightTest.Level.Forward
#print axioms HeightTest.Level.Forward
#check @HeightTest.Level.Q
#print axioms HeightTest.Level.Q
#check @HeightTest.Level.Represents
#print axioms HeightTest.Level.Represents
#check @HeightTest.Level.Represents.add
#print axioms HeightTest.Level.Represents.add
#check @HeightTest.Level.Represents.cut
#print axioms HeightTest.Level.Represents.cut
#check @HeightTest.Level.SameLevel
#print axioms HeightTest.Level.SameLevel
#check @HeightTest.Level.SameTable
#print axioms HeightTest.Level.SameTable
#check @HeightTest.Level.above
#print axioms HeightTest.Level.above
#check @HeightTest.Level.annihilated
#print axioms HeightTest.Level.annihilated
#check @HeightTest.Level.arbitrary
#print axioms HeightTest.Level.arbitrary
#check @HeightTest.Level.bad_names
#print axioms HeightTest.Level.bad_names
#check @HeightTest.Level.below
#print axioms HeightTest.Level.below
#check @HeightTest.Level.bottom
#print axioms HeightTest.Level.bottom
#check @HeightTest.Level.equation
#print axioms HeightTest.Level.equation
#check @HeightTest.Level.existential
#print axioms HeightTest.Level.existential
#check @HeightTest.Level.finite_level
#print axioms HeightTest.Level.finite_level
#check @HeightTest.Level.floor
#print axioms HeightTest.Level.floor
#check @HeightTest.Level.holds
#print axioms HeightTest.Level.holds
#check @HeightTest.Level.inclusion
#print axioms HeightTest.Level.inclusion
#check @HeightTest.Level.increasing
#print axioms HeightTest.Level.increasing
#check @HeightTest.Level.interval
#print axioms HeightTest.Level.interval
#check @HeightTest.Level.last
#print axioms HeightTest.Level.last
#check @HeightTest.Level.lift
#print axioms HeightTest.Level.lift
#check @HeightTest.Level.listAt
#print axioms HeightTest.Level.listAt
#check @HeightTest.Level.list_spec
#print axioms HeightTest.Level.list_spec
#check @HeightTest.Level.local_all
#print axioms HeightTest.Level.local_all
#check @HeightTest.Level.local_rise
#print axioms HeightTest.Level.local_rise
#check @HeightTest.Level.marginal
#print axioms HeightTest.Level.marginal
#check @HeightTest.Level.meaning
#print axioms HeightTest.Level.meaning
#check @HeightTest.Level.measured_pair
#print axioms HeightTest.Level.measured_pair
#check @HeightTest.Level.meet_lift
#print axioms HeightTest.Level.meet_lift
#check @HeightTest.Level.multiply
#print axioms HeightTest.Level.multiply
#check @HeightTest.Level.named
#print axioms HeightTest.Level.named
#check @HeightTest.Level.named_equal
#print axioms HeightTest.Level.named_equal
#check @HeightTest.Level.named_lift
#print axioms HeightTest.Level.named_lift
#check @HeightTest.Level.narrow
#print axioms HeightTest.Level.narrow
#check @HeightTest.Level.narrow_spec
#print axioms HeightTest.Level.narrow_spec
#check @HeightTest.Level.power_image
#print axioms HeightTest.Level.power_image
#check @HeightTest.Level.predicate
#print axioms HeightTest.Level.predicate
#check @HeightTest.Level.range
#print axioms HeightTest.Level.range
#check @HeightTest.Level.read
#print axioms HeightTest.Level.read
#check @HeightTest.Level.rest
#print axioms HeightTest.Level.rest
#check @HeightTest.Level.same_action
#print axioms HeightTest.Level.same_action
#check @HeightTest.Level.slices
#print axioms HeightTest.Level.slices
#check @HeightTest.Level.split
#print axioms HeightTest.Level.split
#check @HeightTest.Level.split_list
#print axioms HeightTest.Level.split_list
#check @HeightTest.Level.sum_lift
#print axioms HeightTest.Level.sum_lift
#check @HeightTest.Level.supplement
#print axioms HeightTest.Level.supplement
#check @HeightTest.Level.supplement_spec
#print axioms HeightTest.Level.supplement_spec
#check @HeightTest.Level.table_of_transfer
#print axioms HeightTest.Level.table_of_transfer
#check @HeightTest.Level.to_formula
#print axioms HeightTest.Level.to_formula
#check @HeightTest.Level.to_word
#print axioms HeightTest.Level.to_word
#check @HeightTest.Level.top_lift
#print axioms HeightTest.Level.top_lift
#check @HeightTest.Level.translation
#print axioms HeightTest.Level.translation
#check @HeightTest.Level.unary_table
#print axioms HeightTest.Level.unary_table
#check @HeightTest.Level.weight
#print axioms HeightTest.Level.weight
#check @HeightTest.Level.weight_height
#print axioms HeightTest.Level.weight_height
#check @HeightTest.Level.whole
#print axioms HeightTest.Level.whole
#check @HeightTest.Level.width_le
#print axioms HeightTest.Level.width_le
#check @HeightTest.Level.zero_table
#print axioms HeightTest.Level.zero_table
#check @HeightTest.Line
#print axioms HeightTest.Line
#check @HeightTest.LocalStep
#print axioms HeightTest.LocalStep
#check @HeightTest.MatchAt
#print axioms HeightTest.MatchAt
#check @HeightTest.MatchAt.action
#print axioms HeightTest.MatchAt.action
#check @HeightTest.MatchAt.both
#print axioms HeightTest.MatchAt.both
#check @HeightTest.MatchAt.direct
#print axioms HeightTest.MatchAt.direct
#check @HeightTest.MatchAt.ev
#print axioms HeightTest.MatchAt.ev
#check @HeightTest.MatchAt.flip
#print axioms HeightTest.MatchAt.flip
#check @HeightTest.MatchAt.lat
#print axioms HeightTest.MatchAt.lat
#check @HeightTest.MatchAt.limit
#print axioms HeightTest.MatchAt.limit
#check @HeightTest.MatchAt.map
#print axioms HeightTest.MatchAt.map
#check @HeightTest.MatchAt.meet
#print axioms HeightTest.MatchAt.meet
#check @HeightTest.MatchAt.order
#print axioms HeightTest.MatchAt.order
#check @HeightTest.MatchAt.point
#print axioms HeightTest.MatchAt.point
#check @HeightTest.MatchAt.pull
#print axioms HeightTest.MatchAt.pull
#check @HeightTest.MatchAt.real
#print axioms HeightTest.MatchAt.real
#check @HeightTest.MatchAt.rel
#print axioms HeightTest.MatchAt.rel
#check @HeightTest.MatchAt.scale
#print axioms HeightTest.MatchAt.scale
#check @HeightTest.MatchAt.split
#print axioms HeightTest.MatchAt.split
#check @HeightTest.MatchAt.sup
#print axioms HeightTest.MatchAt.sup
#check @HeightTest.MatchAt.unique
#print axioms HeightTest.MatchAt.unique
#check @HeightTest.MatchAt.zero
#print axioms HeightTest.MatchAt.zero
#check @HeightTest.Pass
#print axioms HeightTest.Pass
#check @HeightTest.Positive
#print axioms HeightTest.Positive
#check @HeightTest.Presentation
#print axioms HeightTest.Presentation
#check @HeightTest.Presentation.act
#print axioms HeightTest.Presentation.act
#check @HeightTest.Presentation.amount
#print axioms HeightTest.Presentation.amount
#check @HeightTest.Presentation.blank
#print axioms HeightTest.Presentation.blank
#check @HeightTest.Presentation.blank_zero
#print axioms HeightTest.Presentation.blank_zero
#check @HeightTest.Presentation.bounded
#print axioms HeightTest.Presentation.bounded
#check @HeightTest.Presentation.closed
#print axioms HeightTest.Presentation.closed
#check @HeightTest.Presentation.divide
#print axioms HeightTest.Presentation.divide
#check @HeightTest.Presentation.divided
#print axioms HeightTest.Presentation.divided
#check @HeightTest.Presentation.eval_pair
#print axioms HeightTest.Presentation.eval_pair
#check @HeightTest.Presentation.eval_relation
#print axioms HeightTest.Presentation.eval_relation
#check @HeightTest.Presentation.finite
#print axioms HeightTest.Presentation.finite
#check @HeightTest.Presentation.first
#print axioms HeightTest.Presentation.first
#check @HeightTest.Presentation.join
#print axioms HeightTest.Presentation.join
#check @HeightTest.Presentation.layers
#print axioms HeightTest.Presentation.layers
#check @HeightTest.Presentation.next
#print axioms HeightTest.Presentation.next
#check @HeightTest.Presentation.one_layer
#print axioms HeightTest.Presentation.one_layer
#check @HeightTest.Presentation.pair
#print axioms HeightTest.Presentation.pair
#check @HeightTest.Presentation.relation
#print axioms HeightTest.Presentation.relation
#check @HeightTest.Presentation.restrict
#print axioms HeightTest.Presentation.restrict
#check @HeightTest.Presentation.shifted
#print axioms HeightTest.Presentation.shifted
#check @HeightTest.Presentation.split
#print axioms HeightTest.Presentation.split
#check @HeightTest.Presentation.timesP
#print axioms HeightTest.Presentation.timesP
#check @HeightTest.Presentation.unit
#print axioms HeightTest.Presentation.unit
#check @HeightTest.Presentation.value
#print axioms HeightTest.Presentation.value
#check @HeightTest.Presentation.value_join
#print axioms HeightTest.Presentation.value_join
#check @HeightTest.Presentation.value_restrict
#print axioms HeightTest.Presentation.value_restrict
#check @HeightTest.Presentation.value_shifted
#print axioms HeightTest.Presentation.value_shifted
#check @HeightTest.Presentation.zero
#print axioms HeightTest.Presentation.zero
#check @HeightTest.Rises
#print axioms HeightTest.Rises
#check @HeightTest.Search.Bounded
#print axioms HeightTest.Search.Bounded
#check @HeightTest.Search.Preserved
#print axioms HeightTest.Search.Preserved
#check @HeightTest.Search.Trace
#print axioms HeightTest.Search.Trace
#check @HeightTest.Search.adaptive
#print axioms HeightTest.Search.adaptive
#check @HeightTest.Search.ask
#print axioms HeightTest.Search.ask
#check @HeightTest.Search.bisect
#print axioms HeightTest.Search.bisect
#check @HeightTest.Search.bracket
#print axioms HeightTest.Search.bracket
#check @HeightTest.Search.budget
#print axioms HeightTest.Search.budget
#check @HeightTest.Search.estimate
#print axioms HeightTest.Search.estimate
#check @HeightTest.Search.faithful
#print axioms HeightTest.Search.faithful
#check @HeightTest.Search.honest
#print axioms HeightTest.Search.honest
#check @HeightTest.Search.individual
#print axioms HeightTest.Search.individual
#check @HeightTest.Search.inquiries
#print axioms HeightTest.Search.inquiries
#check @HeightTest.Search.length
#print axioms HeightTest.Search.length
#check @HeightTest.Search.lower
#print axioms HeightTest.Search.lower
#check @HeightTest.Search.no_rounds
#print axioms HeightTest.Search.no_rounds
#check @HeightTest.Search.previously_yes
#print axioms HeightTest.Search.previously_yes
#check @HeightTest.Search.refused
#print axioms HeightTest.Search.refused
#check @HeightTest.Search.replies
#print axioms HeightTest.Search.replies
#check @HeightTest.Search.request
#print axioms HeightTest.Search.request
#check @HeightTest.Search.standard_bounds
#print axioms HeightTest.Search.standard_bounds
#check @HeightTest.Search.sum_bound
#print axioms HeightTest.Search.sum_bound
#check @HeightTest.Separates
#print axioms HeightTest.Separates
#check @HeightTest.Strip
#print axioms HeightTest.Strip
#check @HeightTest.Strip.add
#print axioms HeightTest.Strip.add
#check @HeightTest.Strip.cut
#print axioms HeightTest.Strip.cut
#check @HeightTest.Strip.move
#print axioms HeightTest.Strip.move
#check @HeightTest.Strip.project
#print axioms HeightTest.Strip.project
#check @HeightTest.Strip.pull
#print axioms HeightTest.Strip.pull
#check @HeightTest.Strip.seed
#print axioms HeightTest.Strip.seed
#check @HeightTest.Strip.unit
#print axioms HeightTest.Strip.unit
#check @HeightTest.Strip.widen
#print axioms HeightTest.Strip.widen
#check @HeightTest.Unary
#print axioms HeightTest.Unary
#check @HeightTest.Whole
#print axioms HeightTest.Whole
#check @HeightTest.Whole.flag_all
#print axioms HeightTest.Whole.flag_all
#check @HeightTest.Whole.integer_width
#print axioms HeightTest.Whole.integer_width
#check @HeightTest.Whole.layers
#print axioms HeightTest.Whole.layers
#check @HeightTest.Whole.normalize
#print axioms HeightTest.Whole.normalize
#check @HeightTest.Whole.partners_all
#print axioms HeightTest.Whole.partners_all
#check @HeightTest.Whole.peel_all
#print axioms HeightTest.Whole.peel_all
#check @HeightTest.Whole.seed_all
#print axioms HeightTest.Whole.seed_all
#check @HeightTest.Word
#print axioms HeightTest.Word
#check @HeightTest.Word.bound
#print axioms HeightTest.Word.bound
#check @HeightTest.Word.closed_form
#print axioms HeightTest.Word.closed_form
#check @HeightTest.Word.conservation
#print axioms HeightTest.Word.conservation
#check @HeightTest.Word.empty
#print axioms HeightTest.Word.empty
#check @HeightTest.Word.ground
#print axioms HeightTest.Word.ground
#check @HeightTest.Word.height
#print axioms HeightTest.Word.height
#check @HeightTest.Word.lastWord
#print axioms HeightTest.Word.lastWord
#check @HeightTest.Word.last_exact
#print axioms HeightTest.Word.last_exact
#check @HeightTest.Word.lat
#print axioms HeightTest.Word.lat
#check @HeightTest.Word.marked
#print axioms HeightTest.Word.marked
#check @HeightTest.Word.natural
#print axioms HeightTest.Word.natural
#check @HeightTest.Word.offset
#print axioms HeightTest.Word.offset
#check @HeightTest.Word.restWord
#print axioms HeightTest.Word.restWord
#check @HeightTest.Word.rest_exact
#print axioms HeightTest.Word.rest_exact
#check @HeightTest.Word.run
#print axioms HeightTest.Word.run
#check @HeightTest.Word.split_exact
#print axioms HeightTest.Word.split_exact
#check @HeightTest.Word.strip
#print axioms HeightTest.Word.strip
#check @HeightTest.Word.test
#print axioms HeightTest.Word.test
#check @HeightTest.Word.translate
#print axioms HeightTest.Word.translate
#check @HeightTest.Word.width
#print axioms HeightTest.Word.width
#check @HeightTest.Word.width_nonneg
#print axioms HeightTest.Word.width_nonneg
#check @HeightTest.absorb
#print axioms HeightTest.absorb
#check @HeightTest.accuracy
#print axioms HeightTest.accuracy
#check @HeightTest.action_tube
#print axioms HeightTest.action_tube
#check @HeightTest.adaptive_comparison
#print axioms HeightTest.adaptive_comparison
#check @HeightTest.adaptive_level
#print axioms HeightTest.adaptive_level
#check @HeightTest.adaptive_rejection
#print axioms HeightTest.adaptive_rejection
#check @HeightTest.all_meshes
#print axioms HeightTest.all_meshes
#check @HeightTest.all_tables
#print axioms HeightTest.all_tables
#check @HeightTest.antichain
#print axioms HeightTest.antichain
#check @HeightTest.apart
#print axioms HeightTest.apart
#check @HeightTest.assemble
#print axioms HeightTest.assemble
#check @HeightTest.batch
#print axioms HeightTest.batch
#check @HeightTest.batch_bound
#print axioms HeightTest.batch_bound
#check @HeightTest.batch_exact
#print axioms HeightTest.batch_exact
#check @HeightTest.blocks
#print axioms HeightTest.blocks
#check @HeightTest.code
#print axioms HeightTest.code
#check @HeightTest.constant_total
#print axioms HeightTest.constant_total
#check @HeightTest.containment
#print axioms HeightTest.containment
#check @HeightTest.continuous_scale
#print axioms HeightTest.continuous_scale
#check @HeightTest.converge
#print axioms HeightTest.converge
#check @HeightTest.coordinate
#print axioms HeightTest.coordinate
#check @HeightTest.covered_pair
#print axioms HeightTest.covered_pair
#check @HeightTest.criterion
#print axioms HeightTest.criterion
#check @HeightTest.cuts
#print axioms HeightTest.cuts
#check @HeightTest.decreasing
#print axioms HeightTest.decreasing
#check @HeightTest.direct
#print axioms HeightTest.direct
#check @HeightTest.embedding
#print axioms HeightTest.embedding
#check @HeightTest.equal_volume
#print axioms HeightTest.equal_volume
#check @HeightTest.finite_comparison
#print axioms HeightTest.finite_comparison
#check @HeightTest.finite_default
#print axioms HeightTest.finite_default
#check @HeightTest.finite_rejection
#print axioms HeightTest.finite_rejection
#check @HeightTest.first
#print axioms HeightTest.first
#check @HeightTest.flag
#print axioms HeightTest.flag
#check @HeightTest.flag_count
#print axioms HeightTest.flag_count
#check @HeightTest.flag_total
#print axioms HeightTest.flag_total
#check @HeightTest.flag_width
#print axioms HeightTest.flag_width
#check @HeightTest.flags
#print axioms HeightTest.flags
#check @HeightTest.forward_only
#print axioms HeightTest.forward_only
#check @HeightTest.frame
#print axioms HeightTest.frame
#check @HeightTest.from_data
#print axioms HeightTest.from_data
#check @HeightTest.from_positive
#print axioms HeightTest.from_positive
#check @HeightTest.full
#print axioms HeightTest.full
#check @HeightTest.gap
#print axioms HeightTest.gap
#check @HeightTest.graph
#print axioms HeightTest.graph
#check @HeightTest.grouped
#print axioms HeightTest.grouped
#check @HeightTest.heightSum
#print axioms HeightTest.heightSum
#check @HeightTest.holds
#print axioms HeightTest.holds
#check @HeightTest.image_tube
#print axioms HeightTest.image_tube
#check @HeightTest.insertion
#print axioms HeightTest.insertion
#check @HeightTest.integral_image
#print axioms HeightTest.integral_image
#check @HeightTest.internal
#print axioms HeightTest.internal
#check @HeightTest.lastSplit
#print axioms HeightTest.lastSplit
#check @HeightTest.lines
#print axioms HeightTest.lines
#check @HeightTest.marked_iff
#print axioms HeightTest.marked_iff
#check @HeightTest.measured
#print axioms HeightTest.measured
#check @HeightTest.necessary
#print axioms HeightTest.necessary
#check @HeightTest.nested_cut
#print axioms HeightTest.nested_cut
#check @HeightTest.no_map
#print axioms HeightTest.no_map
#check @HeightTest.on_line
#print axioms HeightTest.on_line
#check @HeightTest.onto
#print axioms HeightTest.onto
#check @HeightTest.opposite
#print axioms HeightTest.opposite
#check @HeightTest.original
#print axioms HeightTest.original
#check @HeightTest.original_pair
#print axioms HeightTest.original_pair
#check @HeightTest.paired
#print axioms HeightTest.paired
#check @HeightTest.partners
#print axioms HeightTest.partners
#check @HeightTest.partners_width
#print axioms HeightTest.partners_width
#check @HeightTest.peel
#print axioms HeightTest.peel
#check @HeightTest.peel_count
#print axioms HeightTest.peel_count
#check @HeightTest.peel_total
#print axioms HeightTest.peel_total
#check @HeightTest.peel_width
#print axioms HeightTest.peel_width
#check @HeightTest.preserves
#print axioms HeightTest.preserves
#check @HeightTest.profiles
#print axioms HeightTest.profiles
#check @HeightTest.projection
#print axioms HeightTest.projection
#check @HeightTest.question
#print axioms HeightTest.question
#check @HeightTest.radius
#print axioms HeightTest.radius
#check @HeightTest.radius_bound
#print axioms HeightTest.radius_bound
#check @HeightTest.rank_zero
#print axioms HeightTest.rank_zero
#check @HeightTest.ranks_pair
#print axioms HeightTest.ranks_pair
#check @HeightTest.reconstruction
#print axioms HeightTest.reconstruction
#check @HeightTest.restrict
#print axioms HeightTest.restrict
#check @HeightTest.reverse
#print axioms HeightTest.reverse
#check @HeightTest.seedPartners
#print axioms HeightTest.seedPartners
#check @HeightTest.seed_constant
#print axioms HeightTest.seed_constant
#check @HeightTest.seed_width
#print axioms HeightTest.seed_width
#check @HeightTest.send
#print axioms HeightTest.send
#check @HeightTest.send_eq
#print axioms HeightTest.send_eq
#check @HeightTest.separate
#print axioms HeightTest.separate
#check @HeightTest.separator
#print axioms HeightTest.separator
#check @HeightTest.shrink
#print axioms HeightTest.shrink
#check @HeightTest.signs
#print axioms HeightTest.signs
#check @HeightTest.spectrum
#print axioms HeightTest.spectrum
#check @HeightTest.split_off
#print axioms HeightTest.split_off
#check @HeightTest.stability
#print axioms HeightTest.stability
#check @HeightTest.step
#print axioms HeightTest.step
#check @HeightTest.subset
#print axioms HeightTest.subset
#check @HeightTest.symmetric
#print axioms HeightTest.symmetric
#check @HeightTest.total
#print axioms HeightTest.total
#check @HeightTest.total_append
#print axioms HeightTest.total_append
#check @HeightTest.total_cons
#print axioms HeightTest.total_cons
#check @HeightTest.total_nil
#print axioms HeightTest.total_nil
#check @HeightTest.transfer_one
#print axioms HeightTest.transfer_one
#check @HeightTest.transfer_sum
#print axioms HeightTest.transfer_sum
#check @HeightTest.two_sides
#print axioms HeightTest.two_sides
#check @HeightTest.unary
#print axioms HeightTest.unary
#check @HeightTest.unit_pair
#print axioms HeightTest.unit_pair
#check @HeightTest.universal_iff
#print axioms HeightTest.universal_iff
#check @HeightTest.upgrade
#print axioms HeightTest.upgrade
#check @HeightTest.witness
#print axioms HeightTest.witness
#check @HeightTest.yes
#print axioms HeightTest.yes
#check @IntegralRealization.Adm
#print axioms IntegralRealization.Adm
#check @IntegralRealization.AgreeOnCuts
#print axioms IntegralRealization.AgreeOnCuts
#check @IntegralRealization.Arithmetic
#print axioms IntegralRealization.Arithmetic
#check @IntegralRealization.Balance.Coincide
#print axioms IntegralRealization.Balance.Coincide
#check @IntegralRealization.Balance.Dominates
#print axioms IntegralRealization.Balance.Dominates
#check @IntegralRealization.Balance.Layer
#print axioms IntegralRealization.Balance.Layer
#check @IntegralRealization.Balance.Matches
#print axioms IntegralRealization.Balance.Matches
#check @IntegralRealization.Balance.NormAt
#print axioms IntegralRealization.Balance.NormAt
#check @IntegralRealization.Balance.across
#print axioms IntegralRealization.Balance.across
#check @IntegralRealization.Balance.all_integer
#print axioms IntegralRealization.Balance.all_integer
#check @IntegralRealization.Balance.balance
#print axioms IntegralRealization.Balance.balance
#check @IntegralRealization.Balance.criterion
#print axioms IntegralRealization.Balance.criterion
#check @IntegralRealization.Balance.dense_source
#print axioms IntegralRealization.Balance.dense_source
#check @IntegralRealization.Balance.dense_target
#print axioms IntegralRealization.Balance.dense_target
#check @IntegralRealization.Balance.distance
#print axioms IntegralRealization.Balance.distance
#check @IntegralRealization.Balance.equations
#print axioms IntegralRealization.Balance.equations
#check @IntegralRealization.Balance.opposite
#print axioms IntegralRealization.Balance.opposite
#check @IntegralRealization.Balance.rank
#print axioms IntegralRealization.Balance.rank
#check @IntegralRealization.Balance.rigid
#print axioms IntegralRealization.Balance.rigid
#check @IntegralRealization.Balance.send
#print axioms IntegralRealization.Balance.send
#check @IntegralRealization.Balance.solve
#print axioms IntegralRealization.Balance.solve
#check @IntegralRealization.Compatible
#print axioms IntegralRealization.Compatible
#check @IntegralRealization.Cuts
#print axioms IntegralRealization.Cuts
#check @IntegralRealization.Data
#print axioms IntegralRealization.Data
#check @IntegralRealization.Dimension
#print axioms IntegralRealization.Dimension
#check @IntegralRealization.FieldData
#print axioms IntegralRealization.FieldData
#check @IntegralRealization.Gaussian
#print axioms IntegralRealization.Gaussian
#check @IntegralRealization.Independent
#print axioms IntegralRealization.Independent
#check @IntegralRealization.LiftLaw
#print axioms IntegralRealization.LiftLaw
#check @IntegralRealization.Marked
#print axioms IntegralRealization.Marked
#check @IntegralRealization.On
#print axioms IntegralRealization.On
#check @IntegralRealization.Orbits.conjugate
#print axioms IntegralRealization.Orbits.conjugate
#check @IntegralRealization.Orbits.iso_iter
#print axioms IntegralRealization.Orbits.iso_iter
#check @IntegralRealization.Orbits.iterate_query
#print axioms IntegralRealization.Orbits.iterate_query
#check @IntegralRealization.Orbits.matrix_period
#print axioms IntegralRealization.Orbits.matrix_period
#check @IntegralRealization.Orbits.periodic
#print axioms IntegralRealization.Orbits.periodic
#check @IntegralRealization.Orbits.recurrence
#print axioms IntegralRealization.Orbits.recurrence
#check @IntegralRealization.Orbits.residues
#print axioms IntegralRealization.Orbits.residues
#check @IntegralRealization.Path
#print axioms IntegralRealization.Path
#check @IntegralRealization.Place
#print axioms IntegralRealization.Place
#check @IntegralRealization.Points.Connected
#print axioms IntegralRealization.Points.Connected
#check @IntegralRealization.Points.contract
#print axioms IntegralRealization.Points.contract
#check @IntegralRealization.Points.decode
#print axioms IntegralRealization.Points.decode
#check @IntegralRealization.Points.domain
#print axioms IntegralRealization.Points.domain
#check @IntegralRealization.Points.forced_counit
#print axioms IntegralRealization.Points.forced_counit
#check @IntegralRealization.Points.forced_diagonal
#print axioms IntegralRealization.Points.forced_diagonal
#check @IntegralRealization.Points.functorial
#print axioms IntegralRealization.Points.functorial
#check @IntegralRealization.Points.group_like
#print axioms IntegralRealization.Points.group_like
#check @IntegralRealization.Points.point
#print axioms IntegralRealization.Points.point
#check @IntegralRealization.Points.push
#print axioms IntegralRealization.Points.push
#check @IntegralRealization.Points.recognize
#print axioms IntegralRealization.Points.recognize
#check @IntegralRealization.Points.slice
#print axioms IntegralRealization.Points.slice
#check @IntegralRealization.ProductLaw
#print axioms IntegralRealization.ProductLaw
#check @IntegralRealization.Projections
#print axioms IntegralRealization.Projections
#check @IntegralRealization.RationalDensity
#print axioms IntegralRealization.RationalDensity
#check @IntegralRealization.Scaled
#print axioms IntegralRealization.Scaled
#check @IntegralRealization.Special
#print axioms IntegralRealization.Special
#check @IntegralRealization.Support
#print axioms IntegralRealization.Support
#check @IntegralRealization.Supported
#print axioms IntegralRealization.Supported
#check @IntegralRealization.Transport
#print axioms IntegralRealization.Transport
#check @IntegralRealization.absolute
#print axioms IntegralRealization.absolute
#check @IntegralRealization.absolute_verified
#print axioms IntegralRealization.absolute_verified
#check @IntegralRealization.alternative
#print axioms IntegralRealization.alternative
#check @IntegralRealization.augmented
#print axioms IntegralRealization.augmented
#check @IntegralRealization.automatic
#print axioms IntegralRealization.automatic
#check @IntegralRealization.blocks
#print axioms IntegralRealization.blocks
#check @IntegralRealization.build
#print axioms IntegralRealization.build
#check @IntegralRealization.check_laws
#print axioms IntegralRealization.check_laws
#check @IntegralRealization.classify_projections
#print axioms IntegralRealization.classify_projections
#check @IntegralRealization.closed_witness
#print axioms IntegralRealization.closed_witness
#check @IntegralRealization.covariance
#print axioms IntegralRealization.covariance
#check @IntegralRealization.cuts
#print axioms IntegralRealization.cuts
#check @IntegralRealization.dataOf
#print axioms IntegralRealization.dataOf
#check @IntegralRealization.descend
#print axioms IntegralRealization.descend
#check @IntegralRealization.determined
#print axioms IntegralRealization.determined
#check @IntegralRealization.dimension
#print axioms IntegralRealization.dimension
#check @IntegralRealization.eligible
#print axioms IntegralRealization.eligible
#check @IntegralRealization.embeddings
#print axioms IntegralRealization.embeddings
#check @IntegralRealization.entropyCost
#print axioms IntegralRealization.entropyCost
#check @IntegralRealization.evaluate_mul
#print axioms IntegralRealization.evaluate_mul
#check @IntegralRealization.evaluation
#print axioms IntegralRealization.evaluation
#check @IntegralRealization.exact_loss
#print axioms IntegralRealization.exact_loss
#check @IntegralRealization.exact_pair
#print axioms IntegralRealization.exact_pair
#check @IntegralRealization.exact_range
#print axioms IntegralRealization.exact_range
#check @IntegralRealization.exists_data
#print axioms IntegralRealization.exists_data
#check @IntegralRealization.factor
#print axioms IntegralRealization.factor
#check @IntegralRealization.finite_sp
#print axioms IntegralRealization.finite_sp
#check @IntegralRealization.forced
#print axioms IntegralRealization.forced
#check @IntegralRealization.forget
#print axioms IntegralRealization.forget
#check @IntegralRealization.gaussianTail
#print axioms IntegralRealization.gaussianTail
#check @IntegralRealization.gaussian_verified
#print axioms IntegralRealization.gaussian_verified
#check @IntegralRealization.globalCost
#print axioms IntegralRealization.globalCost
#check @IntegralRealization.graph_test
#print axioms IntegralRealization.graph_test
#check @IntegralRealization.inclusion
#print axioms IntegralRealization.inclusion
#check @IntegralRealization.initial
#print axioms IntegralRealization.initial
#check @IntegralRealization.initial_realized
#print axioms IntegralRealization.initial_realized
#check @IntegralRealization.integers
#print axioms IntegralRealization.integers
#check @IntegralRealization.invertible
#print axioms IntegralRealization.invertible
#check @IntegralRealization.iterates
#print axioms IntegralRealization.iterates
#check @IntegralRealization.kernel_bound
#print axioms IntegralRealization.kernel_bound
#check @IntegralRealization.length_one
#print axioms IntegralRealization.length_one
#check @IntegralRealization.lift_unique
#print axioms IntegralRealization.lift_unique
#check @IntegralRealization.localRank
#print axioms IntegralRealization.localRank
#check @IntegralRealization.minimal_arithmetic
#print axioms IntegralRealization.minimal_arithmetic
#check @IntegralRealization.minimal_unique
#print axioms IntegralRealization.minimal_unique
#check @IntegralRealization.object
#print axioms IntegralRealization.object
#check @IntegralRealization.on_iff
#print axioms IntegralRealization.on_iff
#check @IntegralRealization.orbit_sum
#print axioms IntegralRealization.orbit_sum
#check @IntegralRealization.overlap
#print axioms IntegralRealization.overlap
#check @IntegralRealization.pI
#print axioms IntegralRealization.pI
#check @IntegralRealization.p_i_id
#print axioms IntegralRealization.p_i_id
#check @IntegralRealization.p_i_local
#print axioms IntegralRealization.p_i_local
#check @IntegralRealization.p_i_zero
#print axioms IntegralRealization.p_i_zero
#check @IntegralRealization.product_verified
#print axioms IntegralRealization.product_verified
#check @IntegralRealization.projection_iff
#print axioms IntegralRealization.projection_iff
#check @IntegralRealization.quantile
#print axioms IntegralRealization.quantile
#check @IntegralRealization.reduction_blocks
#print axioms IntegralRealization.reduction_blocks
#check @IntegralRealization.remove_identity
#print axioms IntegralRealization.remove_identity
#check @IntegralRealization.same_build
#print axioms IntegralRealization.same_build
#check @IntegralRealization.same_integer
#print axioms IntegralRealization.same_integer
#check @IntegralRealization.saturated
#print axioms IntegralRealization.saturated
#check @IntegralRealization.scaled
#print axioms IntegralRealization.scaled
#check @IntegralRealization.sndZ
#print axioms IntegralRealization.sndZ
#check @IntegralRealization.sp_unique
#print axioms IntegralRealization.sp_unique
#check @IntegralRealization.split
#print axioms IntegralRealization.split
#check @IntegralRealization.split_image
#print axioms IntegralRealization.split_image
#check @IntegralRealization.stable
#print axioms IntegralRealization.stable
#check @IntegralRealization.test
#print axioms IntegralRealization.test
#check @IntegralRealization.trim
#print axioms IntegralRealization.trim
#check @IntegralRealization.trimmed
#print axioms IntegralRealization.trimmed
#check @IntegralRealization.universal
#print axioms IntegralRealization.universal
#check @IntegralRealization.universal_realized
#print axioms IntegralRealization.universal_realized
#check @IntegralRealization.ztest
#print axioms IntegralRealization.ztest
#check @LocalExtensions.Arrow
#print axioms LocalExtensions.Arrow
#check @LocalExtensions.Atlas
#print axioms LocalExtensions.Atlas
#check @LocalExtensions.Bound.Index
#print axioms LocalExtensions.Bound.Index
#check @LocalExtensions.Bound.agree
#print axioms LocalExtensions.Bound.agree
#check @LocalExtensions.Bound.bounded
#print axioms LocalExtensions.Bound.bounded
#check @LocalExtensions.Bound.cap
#print axioms LocalExtensions.Bound.cap
#check @LocalExtensions.Bound.exact_on
#print axioms LocalExtensions.Bound.exact_on
#check @LocalExtensions.Bound.frame
#print axioms LocalExtensions.Bound.frame
#check @LocalExtensions.Bound.gather
#print axioms LocalExtensions.Bound.gather
#check @LocalExtensions.Bound.index
#print axioms LocalExtensions.Bound.index
#check @LocalExtensions.Bound.layer
#print axioms LocalExtensions.Bound.layer
#check @LocalExtensions.Bound.le
#print axioms LocalExtensions.Bound.le
#check @LocalExtensions.Bound.lift
#print axioms LocalExtensions.Bound.lift
#check @LocalExtensions.Bound.no_kernel
#print axioms LocalExtensions.Bound.no_kernel
#check @LocalExtensions.Bound.no_pre_kernel
#print axioms LocalExtensions.Bound.no_pre_kernel
#check @LocalExtensions.Bound.on_layer
#print axioms LocalExtensions.Bound.on_layer
#check @LocalExtensions.Bound.pack
#print axioms LocalExtensions.Bound.pack
#check @LocalExtensions.Bound.pre
#print axioms LocalExtensions.Bound.pre
#check @LocalExtensions.Bound.pre_defect
#print axioms LocalExtensions.Bound.pre_defect
#check @LocalExtensions.Bound.same_index
#print axioms LocalExtensions.Bound.same_index
#check @LocalExtensions.Bound.u
#print axioms LocalExtensions.Bound.u
#check @LocalExtensions.Bound.unit_on_pre
#print axioms LocalExtensions.Bound.unit_on_pre
#check @LocalExtensions.Class
#print axioms LocalExtensions.Class
#check @LocalExtensions.Covered
#print axioms LocalExtensions.Covered
#check @LocalExtensions.Cut.bot
#print axioms LocalExtensions.Cut.bot
#check @LocalExtensions.Cut.cut
#print axioms LocalExtensions.Cut.cut
#check @LocalExtensions.Cut.image
#print axioms LocalExtensions.Cut.image
#check @LocalExtensions.Cut.inj
#print axioms LocalExtensions.Cut.inj
#check @LocalExtensions.Cut.inverse
#print axioms LocalExtensions.Cut.inverse
#check @LocalExtensions.Cut.join
#print axioms LocalExtensions.Cut.join
#check @LocalExtensions.Cut.lift
#print axioms LocalExtensions.Cut.lift
#check @LocalExtensions.Cut.meet
#print axioms LocalExtensions.Cut.meet
#check @LocalExtensions.Cut.part
#print axioms LocalExtensions.Cut.part
#check @LocalExtensions.Cut.rel
#print axioms LocalExtensions.Cut.rel
#check @LocalExtensions.Cut.round
#print axioms LocalExtensions.Cut.round
#check @LocalExtensions.Cut.top
#print axioms LocalExtensions.Cut.top
#check @LocalExtensions.Frame
#print axioms LocalExtensions.Frame
#check @LocalExtensions.Frame.C
#print axioms LocalExtensions.Frame.C
#check @LocalExtensions.Frame.L
#print axioms LocalExtensions.Frame.L
#check @LocalExtensions.Frame.action
#print axioms LocalExtensions.Frame.action
#check @LocalExtensions.Frame.add_map
#print axioms LocalExtensions.Frame.add_map
#check @LocalExtensions.Frame.as_shift
#print axioms LocalExtensions.Frame.as_shift
#check @LocalExtensions.Frame.backward
#print axioms LocalExtensions.Frame.backward
#check @LocalExtensions.Frame.basis
#print axioms LocalExtensions.Frame.basis
#check @LocalExtensions.Frame.cl
#print axioms LocalExtensions.Frame.cl
#check @LocalExtensions.Frame.closed
#print axioms LocalExtensions.Frame.closed
#check @LocalExtensions.Frame.direct
#print axioms LocalExtensions.Frame.direct
#check @LocalExtensions.Frame.exact_index
#print axioms LocalExtensions.Frame.exact_index
#check @LocalExtensions.Frame.in_c
#print axioms LocalExtensions.Frame.in_c
#check @LocalExtensions.Frame.inj
#print axioms LocalExtensions.Frame.inj
#check @LocalExtensions.Frame.inverse
#print axioms LocalExtensions.Frame.inverse
#check @LocalExtensions.Frame.iso
#print axioms LocalExtensions.Frame.iso
#check @LocalExtensions.Frame.lat
#print axioms LocalExtensions.Frame.lat
#check @LocalExtensions.Frame.meet
#print axioms LocalExtensions.Frame.meet
#check @LocalExtensions.Frame.mem_c
#print axioms LocalExtensions.Frame.mem_c
#check @LocalExtensions.Frame.mem_l
#print axioms LocalExtensions.Frame.mem_l
#check @LocalExtensions.Frame.model
#print axioms LocalExtensions.Frame.model
#check @LocalExtensions.Frame.move
#print axioms LocalExtensions.Frame.move
#check @LocalExtensions.Frame.move_j
#print axioms LocalExtensions.Frame.move_j
#check @LocalExtensions.Frame.ord
#print axioms LocalExtensions.Frame.ord
#check @LocalExtensions.Frame.origin
#print axioms LocalExtensions.Frame.origin
#check @LocalExtensions.Frame.power
#print axioms LocalExtensions.Frame.power
#check @LocalExtensions.Frame.pre_limit
#print axioms LocalExtensions.Frame.pre_limit
#check @LocalExtensions.Frame.pure
#print axioms LocalExtensions.Frame.pure
#check @LocalExtensions.Frame.rank
#print axioms LocalExtensions.Frame.rank
#check @LocalExtensions.Frame.read
#print axioms LocalExtensions.Frame.read
#check @LocalExtensions.Frame.read_eq
#print axioms LocalExtensions.Frame.read_eq
#check @LocalExtensions.Frame.restrict_eq
#print axioms LocalExtensions.Frame.restrict_eq
#check @LocalExtensions.Frame.scale
#print axioms LocalExtensions.Frame.scale
#check @LocalExtensions.Frame.scale_j
#print axioms LocalExtensions.Frame.scale_j
#check @LocalExtensions.Frame.scaled
#print axioms LocalExtensions.Frame.scaled
#check @LocalExtensions.Frame.send
#print axioms LocalExtensions.Frame.send
#check @LocalExtensions.Frame.shift
#print axioms LocalExtensions.Frame.shift
#check @LocalExtensions.Frame.shift_eq
#print axioms LocalExtensions.Frame.shift_eq
#check @LocalExtensions.Frame.shift_j
#print axioms LocalExtensions.Frame.shift_j
#check @LocalExtensions.Frame.split
#print axioms LocalExtensions.Frame.split
#check @LocalExtensions.Frame.tail
#print axioms LocalExtensions.Frame.tail
#check @LocalExtensions.Frame.thick
#print axioms LocalExtensions.Frame.thick
#check @LocalExtensions.Frame.tower
#print axioms LocalExtensions.Frame.tower
#check @LocalExtensions.Frame.tube_scale
#print axioms LocalExtensions.Frame.tube_scale
#check @LocalExtensions.Frame.typical
#print axioms LocalExtensions.Frame.typical
#check @LocalExtensions.Free.Local
#print axioms LocalExtensions.Free.Local
#check @LocalExtensions.Free.arithmetic
#print axioms LocalExtensions.Free.arithmetic
#check @LocalExtensions.Free.atlas
#print axioms LocalExtensions.Free.atlas
#check @LocalExtensions.Free.aug
#print axioms LocalExtensions.Free.aug
#check @LocalExtensions.Free.cancel
#print axioms LocalExtensions.Free.cancel
#check @LocalExtensions.Free.classified
#print axioms LocalExtensions.Free.classified
#check @LocalExtensions.Free.determines
#print axioms LocalExtensions.Free.determines
#check @LocalExtensions.Free.divides
#print axioms LocalExtensions.Free.divides
#check @LocalExtensions.Free.eval
#print axioms LocalExtensions.Free.eval
#check @LocalExtensions.Free.free_of_prime
#print axioms LocalExtensions.Free.free_of_prime
#check @LocalExtensions.Free.minimal
#print axioms LocalExtensions.Free.minimal
#check @LocalExtensions.Free.regular
#print axioms LocalExtensions.Free.regular
#check @LocalExtensions.Free.scalar_law
#print axioms LocalExtensions.Free.scalar_law
#check @LocalExtensions.Free.variant
#print axioms LocalExtensions.Free.variant
#check @LocalExtensions.InsertAt
#print axioms LocalExtensions.InsertAt
#check @LocalExtensions.Inside.U
#print axioms LocalExtensions.Inside.U
#check @LocalExtensions.Inside.division
#print axioms LocalExtensions.Inside.division
#check @LocalExtensions.Inside.faithful
#print axioms LocalExtensions.Inside.faithful
#check @LocalExtensions.Inside.inhabited
#print axioms LocalExtensions.Inside.inhabited
#check @LocalExtensions.Inside.least
#print axioms LocalExtensions.Inside.least
#check @LocalExtensions.Inside.localized
#print axioms LocalExtensions.Inside.localized
#check @LocalExtensions.Inside.prime
#print axioms LocalExtensions.Inside.prime
#check @LocalExtensions.Inside.rational
#print axioms LocalExtensions.Inside.rational
#check @LocalExtensions.Inside.sectionOf
#print axioms LocalExtensions.Inside.sectionOf
#check @LocalExtensions.Inside.supported
#print axioms LocalExtensions.Inside.supported
#check @LocalExtensions.Inside.unique
#print axioms LocalExtensions.Inside.unique
#check @LocalExtensions.Inside.units
#print axioms LocalExtensions.Inside.units
#check @LocalExtensions.LocalFrame
#print axioms LocalExtensions.LocalFrame
#check @LocalExtensions.Modify.F
#print axioms LocalExtensions.Modify.F
#check @LocalExtensions.Modify.T
#print axioms LocalExtensions.Modify.T
#check @LocalExtensions.Modify.certified
#print axioms LocalExtensions.Modify.certified
#check @LocalExtensions.Modify.chart
#print axioms LocalExtensions.Modify.chart
#check @LocalExtensions.Modify.cl
#print axioms LocalExtensions.Modify.cl
#check @LocalExtensions.Modify.down
#print axioms LocalExtensions.Modify.down
#check @LocalExtensions.Modify.exact_c
#print axioms LocalExtensions.Modify.exact_c
#check @LocalExtensions.Modify.exact_l
#print axioms LocalExtensions.Modify.exact_l
#check @LocalExtensions.Modify.generates
#print axioms LocalExtensions.Modify.generates
#check @LocalExtensions.Modify.levels
#print axioms LocalExtensions.Modify.levels
#check @LocalExtensions.Modify.marked
#print axioms LocalExtensions.Modify.marked
#check @LocalExtensions.Modify.matrix
#print axioms LocalExtensions.Modify.matrix
#check @LocalExtensions.Modify.minimal
#print axioms LocalExtensions.Modify.minimal
#check @LocalExtensions.Modify.moves
#print axioms LocalExtensions.Modify.moves
#check @LocalExtensions.Modify.price
#print axioms LocalExtensions.Modify.price
#check @LocalExtensions.Modify.pullback
#print axioms LocalExtensions.Modify.pullback
#check @LocalExtensions.Modify.pure
#print axioms LocalExtensions.Modify.pure
#check @LocalExtensions.Modify.raw
#print axioms LocalExtensions.Modify.raw
#check @LocalExtensions.Modify.reads
#print axioms LocalExtensions.Modify.reads
#check @LocalExtensions.Modify.reduced
#print axioms LocalExtensions.Modify.reduced
#check @LocalExtensions.Modify.retains
#print axioms LocalExtensions.Modify.retains
#check @LocalExtensions.Modify.round
#print axioms LocalExtensions.Modify.round
#check @LocalExtensions.Modify.scales
#print axioms LocalExtensions.Modify.scales
#check @LocalExtensions.Modify.send_c
#print axioms LocalExtensions.Modify.send_c
#check @LocalExtensions.Modify.sp
#print axioms LocalExtensions.Modify.sp
#check @LocalExtensions.Modify.unchanged
#print axioms LocalExtensions.Modify.unchanged
#check @LocalExtensions.Modify.up
#print axioms LocalExtensions.Modify.up
#check @LocalExtensions.Modify.up_injective
#print axioms LocalExtensions.Modify.up_injective
#check @LocalExtensions.Modify.visible
#print axioms LocalExtensions.Modify.visible
#check @LocalExtensions.Preserves
#print axioms LocalExtensions.Preserves
#check @LocalExtensions.Preserves.Marks
#print axioms LocalExtensions.Preserves.Marks
#check @LocalExtensions.Preserves.equal
#print axioms LocalExtensions.Preserves.equal
#check @LocalExtensions.Preserves.locus
#print axioms LocalExtensions.Preserves.locus
#check @LocalExtensions.Preserves.power
#print axioms LocalExtensions.Preserves.power
#check @LocalExtensions.Preserves.seq
#print axioms LocalExtensions.Preserves.seq
#check @LocalExtensions.Preserves.spec
#print axioms LocalExtensions.Preserves.spec
#check @LocalExtensions.Preserves.towers
#print axioms LocalExtensions.Preserves.towers
#check @LocalExtensions.Preserves.tube
#print axioms LocalExtensions.Preserves.tube
#check @LocalExtensions.Preserves.unique
#print axioms LocalExtensions.Preserves.unique
#check @LocalExtensions.Realization
#print axioms LocalExtensions.Realization
#check @LocalExtensions.Seen
#print axioms LocalExtensions.Seen
#check @LocalExtensions.Side.P
#print axioms LocalExtensions.Side.P
#check @LocalExtensions.Side.ext
#print axioms LocalExtensions.Side.ext
#check @LocalExtensions.Side.extend
#print axioms LocalExtensions.Side.extend
#check @LocalExtensions.Side.fst
#print axioms LocalExtensions.Side.fst
#check @LocalExtensions.Side.image
#print axioms LocalExtensions.Side.image
#check @LocalExtensions.Side.keep
#print axioms LocalExtensions.Side.keep
#check @LocalExtensions.Side.laws
#print axioms LocalExtensions.Side.laws
#check @LocalExtensions.Side.pieces
#print axioms LocalExtensions.Side.pieces
#check @LocalExtensions.Side.plus
#print axioms LocalExtensions.Side.plus
#check @LocalExtensions.Side.pull
#print axioms LocalExtensions.Side.pull
#check @LocalExtensions.Side.put
#print axioms LocalExtensions.Side.put
#check @LocalExtensions.Side.snd
#print axioms LocalExtensions.Side.snd
#check @LocalExtensions.Side.sum
#print axioms LocalExtensions.Side.sum
#check @LocalExtensions.Side.weights
#print axioms LocalExtensions.Side.weights
#check @LocalExtensions.Side.zero
#print axioms LocalExtensions.Side.zero
#check @LocalExtensions.Side.δ
#print axioms LocalExtensions.Side.δ
#check @LocalExtensions.Side.π₀
#print axioms LocalExtensions.Side.π₀
#check @LocalExtensions.Side.π₁
#print axioms LocalExtensions.Side.π₁
#check @LocalExtensions.Weights
#print axioms LocalExtensions.Weights
#check @LocalExtensions.alternate
#print axioms LocalExtensions.alternate
#check @LocalExtensions.apart
#print axioms LocalExtensions.apart
#check @LocalExtensions.arithmetic
#print axioms LocalExtensions.arithmetic
#check @LocalExtensions.away
#print axioms LocalExtensions.away
#check @LocalExtensions.bare
#print axioms LocalExtensions.bare
#check @LocalExtensions.classified
#print axioms LocalExtensions.classified
#check @LocalExtensions.collapse
#print axioms LocalExtensions.collapse
#check @LocalExtensions.contracted
#print axioms LocalExtensions.contracted
#check @LocalExtensions.core_comparison
#print axioms LocalExtensions.core_comparison
#check @LocalExtensions.defect
#print axioms LocalExtensions.defect
#check @LocalExtensions.detected
#print axioms LocalExtensions.detected
#check @LocalExtensions.excludes
#print axioms LocalExtensions.excludes
#check @LocalExtensions.explicit
#print axioms LocalExtensions.explicit
#check @LocalExtensions.family
#print axioms LocalExtensions.family
#check @LocalExtensions.fixed
#print axioms LocalExtensions.fixed
#check @LocalExtensions.flip
#print axioms LocalExtensions.flip
#check @LocalExtensions.foreignPart
#print axioms LocalExtensions.foreignPart
#check @LocalExtensions.fork
#print axioms LocalExtensions.fork
#check @LocalExtensions.free_failure
#print axioms LocalExtensions.free_failure
#check @LocalExtensions.from_cover
#print axioms LocalExtensions.from_cover
#check @LocalExtensions.incompatible
#print axioms LocalExtensions.incompatible
#check @LocalExtensions.injective
#print axioms LocalExtensions.injective
#check @LocalExtensions.internal
#print axioms LocalExtensions.internal
#check @LocalExtensions.invariant
#print axioms LocalExtensions.invariant
#check @LocalExtensions.ker
#print axioms LocalExtensions.ker
#check @LocalExtensions.killed
#print axioms LocalExtensions.killed
#check @LocalExtensions.mass
#print axioms LocalExtensions.mass
#check @LocalExtensions.minimal
#print axioms LocalExtensions.minimal
#check @LocalExtensions.necessary
#print axioms LocalExtensions.necessary
#check @LocalExtensions.no_map
#print axioms LocalExtensions.no_map
#check @LocalExtensions.no_universal
#print axioms LocalExtensions.no_universal
#check @LocalExtensions.obstruction
#print axioms LocalExtensions.obstruction
#check @LocalExtensions.opposite
#print axioms LocalExtensions.opposite
#check @LocalExtensions.other
#print axioms LocalExtensions.other
#check @LocalExtensions.partners
#print axioms LocalExtensions.partners
#check @LocalExtensions.prices
#print axioms LocalExtensions.prices
#check @LocalExtensions.realize
#print axioms LocalExtensions.realize
#check @LocalExtensions.residue
#print axioms LocalExtensions.residue
#check @LocalExtensions.ruled_out
#print axioms LocalExtensions.ruled_out
#check @LocalExtensions.same_read
#print axioms LocalExtensions.same_read
#check @LocalExtensions.saturation
#print axioms LocalExtensions.saturation
#check @LocalExtensions.scalar
#print axioms LocalExtensions.scalar
#check @LocalExtensions.separates
#print axioms LocalExtensions.separates
#check @LocalExtensions.value
#print axioms LocalExtensions.value
#check @LocalExtensions.δ
#print axioms LocalExtensions.δ
#check @LocalExtensions.κ
#print axioms LocalExtensions.κ
#check @MarkedSystem.Domain.Family
#print axioms MarkedSystem.Domain.Family
#check @MarkedSystem.Domain.NoSmaller
#print axioms MarkedSystem.Domain.NoSmaller
#check @MarkedSystem.Domain.approx
#print axioms MarkedSystem.Domain.approx
#check @MarkedSystem.Domain.back
#print axioms MarkedSystem.Domain.back
#check @MarkedSystem.Domain.base
#print axioms MarkedSystem.Domain.base
#check @MarkedSystem.Domain.basis
#print axioms MarkedSystem.Domain.basis
#check @MarkedSystem.Domain.chart
#print axioms MarkedSystem.Domain.chart
#check @MarkedSystem.Domain.closed_image
#print axioms MarkedSystem.Domain.closed_image
#check @MarkedSystem.Domain.cls
#print axioms MarkedSystem.Domain.cls
#check @MarkedSystem.Domain.complete_image
#print axioms MarkedSystem.Domain.complete_image
#check @MarkedSystem.Domain.core
#print axioms MarkedSystem.Domain.core
#check @MarkedSystem.Domain.embed
#print axioms MarkedSystem.Domain.embed
#check @MarkedSystem.Domain.image
#print axioms MarkedSystem.Domain.image
#check @MarkedSystem.Domain.imageL
#print axioms MarkedSystem.Domain.imageL
#check @MarkedSystem.Domain.imagePair
#print axioms MarkedSystem.Domain.imagePair
#check @MarkedSystem.Domain.image_closed
#print axioms MarkedSystem.Domain.image_closed
#check @MarkedSystem.Domain.image_limit
#print axioms MarkedSystem.Domain.image_limit
#check @MarkedSystem.Domain.inc
#print axioms MarkedSystem.Domain.inc
#check @MarkedSystem.Domain.inject
#print axioms MarkedSystem.Domain.inject
#check @MarkedSystem.Domain.latt
#print axioms MarkedSystem.Domain.latt
#check @MarkedSystem.Domain.least
#print axioms MarkedSystem.Domain.least
#check @MarkedSystem.Domain.liftL
#print axioms MarkedSystem.Domain.liftL
#check @MarkedSystem.Domain.lower
#print axioms MarkedSystem.Domain.lower
#check @MarkedSystem.Domain.lowerL
#print axioms MarkedSystem.Domain.lowerL
#check @MarkedSystem.Domain.mem
#print axioms MarkedSystem.Domain.mem
#check @MarkedSystem.Domain.minimal_local
#print axioms MarkedSystem.Domain.minimal_local
#check @MarkedSystem.Domain.model
#print axioms MarkedSystem.Domain.model
#check @MarkedSystem.Domain.motion
#print axioms MarkedSystem.Domain.motion
#check @MarkedSystem.Domain.move
#print axioms MarkedSystem.Domain.move
#check @MarkedSystem.Domain.moves
#print axioms MarkedSystem.Domain.moves
#check @MarkedSystem.Domain.no_domain
#print axioms MarkedSystem.Domain.no_domain
#check @MarkedSystem.Domain.pack
#print axioms MarkedSystem.Domain.pack
#check @MarkedSystem.Domain.parts
#print axioms MarkedSystem.Domain.parts
#check @MarkedSystem.Domain.preserves
#print axioms MarkedSystem.Domain.preserves
#check @MarkedSystem.Domain.pure_rank
#print axioms MarkedSystem.Domain.pure_rank
#check @MarkedSystem.Domain.reduce
#print axioms MarkedSystem.Domain.reduce
#check @MarkedSystem.Domain.restrict
#print axioms MarkedSystem.Domain.restrict
#check @MarkedSystem.Domain.rise
#print axioms MarkedSystem.Domain.rise
#check @MarkedSystem.Domain.scale
#print axioms MarkedSystem.Domain.scale
#check @MarkedSystem.Domain.scale_up
#print axioms MarkedSystem.Domain.scale_up
#check @MarkedSystem.Domain.scaled
#print axioms MarkedSystem.Domain.scaled
#check @MarkedSystem.Domain.shift
#print axioms MarkedSystem.Domain.shift
#check @MarkedSystem.Domain.sp
#print axioms MarkedSystem.Domain.sp
#check @MarkedSystem.Domain.space
#print axioms MarkedSystem.Domain.space
#check @MarkedSystem.Domain.stays
#print axioms MarkedSystem.Domain.stays
#check @MarkedSystem.Domain.sub
#print axioms MarkedSystem.Domain.sub
#check @MarkedSystem.Domain.up
#print axioms MarkedSystem.Domain.up
#check @MarkedSystem.Domain.up_back
#print axioms MarkedSystem.Domain.up_back
#check @MarkedSystem.Domain.up_direct
#print axioms MarkedSystem.Domain.up_direct
#check @MarkedSystem.Domain.up_map
#print axioms MarkedSystem.Domain.up_map
#check @MarkedSystem.Domain.up_pull
#print axioms MarkedSystem.Domain.up_pull
#check @MarkedSystem.Domain.up_sup
#print axioms MarkedSystem.Domain.up_sup
#check @MarkedSystem.LocalCore.Allowed
#print axioms MarkedSystem.LocalCore.Allowed
#check @MarkedSystem.LocalCore.Pair
#print axioms MarkedSystem.LocalCore.Pair
#check @MarkedSystem.LocalCore.ambient
#print axioms MarkedSystem.LocalCore.ambient
#check @MarkedSystem.LocalCore.chart
#print axioms MarkedSystem.LocalCore.chart
#check @MarkedSystem.LocalCore.cl
#print axioms MarkedSystem.LocalCore.cl
#check @MarkedSystem.LocalCore.full
#print axioms MarkedSystem.LocalCore.full
#check @MarkedSystem.LocalCore.is_pure
#print axioms MarkedSystem.LocalCore.is_pure
#check @MarkedSystem.LocalCore.lat
#print axioms MarkedSystem.LocalCore.lat
#check @MarkedSystem.LocalCore.least
#print axioms MarkedSystem.LocalCore.least
#check @MarkedSystem.LocalCore.minimal
#print axioms MarkedSystem.LocalCore.minimal
#check @MarkedSystem.LocalCore.motion
#print axioms MarkedSystem.LocalCore.motion
#check @MarkedSystem.LocalCore.narrow
#print axioms MarkedSystem.LocalCore.narrow
#check @MarkedSystem.LocalCore.parent
#print axioms MarkedSystem.LocalCore.parent
#check @MarkedSystem.LocalCore.place
#print axioms MarkedSystem.LocalCore.place
#check @MarkedSystem.LocalCore.preserves
#print axioms MarkedSystem.LocalCore.preserves
#check @MarkedSystem.LocalCore.restrict
#print axioms MarkedSystem.LocalCore.restrict
#check @MarkedSystem.LocalCore.shrink
#print axioms MarkedSystem.LocalCore.shrink
#check @MarkedSystem.LocalCore.small
#print axioms MarkedSystem.LocalCore.small
#check @MarkedSystem.LocalCore.stay
#print axioms MarkedSystem.LocalCore.stay
#check @MarkedSystem.LocalCore.unique_limit
#print axioms MarkedSystem.LocalCore.unique_limit
#check @MarkedSystem.LocalCore.zero_shift
#print axioms MarkedSystem.LocalCore.zero_shift
#check @MarkedSystem.Spec.Dimension
#print axioms MarkedSystem.Spec.Dimension
#check @MarkedSystem.Spec.LocalLaws
#print axioms MarkedSystem.Spec.LocalLaws
#check @MarkedSystem.Spec.all_scales
#print axioms MarkedSystem.Spec.all_scales
#check @MarkedSystem.Spec.indices
#print axioms MarkedSystem.Spec.indices
#check @MarkedSystem.Spec.scale
#print axioms MarkedSystem.Spec.scale
#check @MinimalSystems.Agreement
#print axioms MinimalSystems.Agreement
#check @MinimalSystems.Embeds
#print axioms MinimalSystems.Embeds
#check @MinimalSystems.FiniteQuery
#print axioms MinimalSystems.FiniteQuery
#check @MinimalSystems.LocalTests
#print axioms MinimalSystems.LocalTests
#check @MinimalSystems.MapAt
#print axioms MinimalSystems.MapAt
#check @MinimalSystems.Matches
#print axioms MinimalSystems.Matches
#check @MinimalSystems.Minimal
#print axioms MinimalSystems.Minimal
#check @MinimalSystems.OnMarks
#print axioms MinimalSystems.OnMarks
#check @MinimalSystems.Products.P
#print axioms MinimalSystems.Products.P
#check @MinimalSystems.Products.collapse
#print axioms MinimalSystems.Products.collapse
#check @MinimalSystems.Products.columns
#print axioms MinimalSystems.Products.columns
#check @MinimalSystems.Products.decompose
#print axioms MinimalSystems.Products.decompose
#check @MinimalSystems.Products.descent
#print axioms MinimalSystems.Products.descent
#check @MinimalSystems.Products.dimensions
#print axioms MinimalSystems.Products.dimensions
#check @MinimalSystems.Products.expansion
#print axioms MinimalSystems.Products.expansion
#check @MinimalSystems.Products.external
#print axioms MinimalSystems.Products.external
#check @MinimalSystems.Products.left
#print axioms MinimalSystems.Products.left
#check @MinimalSystems.Products.pairs
#print axioms MinimalSystems.Products.pairs
#check @MinimalSystems.Products.product_value
#print axioms MinimalSystems.Products.product_value
#check @MinimalSystems.Products.projection
#print axioms MinimalSystems.Products.projection
#check @MinimalSystems.Products.push
#print axioms MinimalSystems.Products.push
#check @MinimalSystems.Products.push_id
#print axioms MinimalSystems.Products.push_id
#check @MinimalSystems.Products.push_value
#print axioms MinimalSystems.Products.push_value
#check @MinimalSystems.Products.right
#print axioms MinimalSystems.Products.right
#check @MinimalSystems.Products.rotation
#print axioms MinimalSystems.Products.rotation
#check @MinimalSystems.Products.split
#print axioms MinimalSystems.Products.split
#check @MinimalSystems.Products.sumOver
#print axioms MinimalSystems.Products.sumOver
#check @MinimalSystems.Products.sum_step
#print axioms MinimalSystems.Products.sum_step
#check @MinimalSystems.Products.tensor
#print axioms MinimalSystems.Products.tensor
#check @MinimalSystems.Products.tensorEquiv
#print axioms MinimalSystems.Products.tensorEquiv
#check @MinimalSystems.Products.trace_formula
#print axioms MinimalSystems.Products.trace_formula
#check @MinimalSystems.Products.trace_unit
#print axioms MinimalSystems.Products.trace_unit
#check @MinimalSystems.Products.transfer_trace
#print axioms MinimalSystems.Products.transfer_trace
#check @MinimalSystems.Products.transitive
#print axioms MinimalSystems.Products.transitive
#check @MinimalSystems.Products.unique_coeff
#print axioms MinimalSystems.Products.unique_coeff
#check @MinimalSystems.Products.value
#print axioms MinimalSystems.Products.value
#check @MinimalSystems.RationalMinimal
#print axioms MinimalSystems.RationalMinimal
#check @MinimalSystems.Regular
#print axioms MinimalSystems.Regular
#check @MinimalSystems.Respects
#print axioms MinimalSystems.Respects
#check @MinimalSystems.Result
#print axioms MinimalSystems.Result
#check @MinimalSystems.Smallest
#print axioms MinimalSystems.Smallest
#check @MinimalSystems.SpecialMinimal
#print axioms MinimalSystems.SpecialMinimal
#check @MinimalSystems.TensorLaw
#print axioms MinimalSystems.TensorLaw
#check @MinimalSystems.Test
#print axioms MinimalSystems.Test
#check @MinimalSystems.Triple
#print axioms MinimalSystems.Triple
#check @MinimalSystems.Unchanged
#print axioms MinimalSystems.Unchanged
#check @MinimalSystems.absolute
#print axioms MinimalSystems.absolute
#check @MinimalSystems.all_sizes
#print axioms MinimalSystems.all_sizes
#check @MinimalSystems.alternatives
#print axioms MinimalSystems.alternatives
#check @MinimalSystems.automatic
#print axioms MinimalSystems.automatic
#check @MinimalSystems.base
#print axioms MinimalSystems.base
#check @MinimalSystems.bound
#print axioms MinimalSystems.bound
#check @MinimalSystems.canonical
#print axioms MinimalSystems.canonical
#check @MinimalSystems.complete
#print axioms MinimalSystems.complete
#check @MinimalSystems.cut
#print axioms MinimalSystems.cut
#check @MinimalSystems.detect
#print axioms MinimalSystems.detect
#check @MinimalSystems.detects
#print axioms MinimalSystems.detects
#check @MinimalSystems.determined
#print axioms MinimalSystems.determined
#check @MinimalSystems.diag
#print axioms MinimalSystems.diag
#check @MinimalSystems.different
#print axioms MinimalSystems.different
#check @MinimalSystems.eq_closed
#print axioms MinimalSystems.eq_closed
#check @MinimalSystems.eq_ops
#print axioms MinimalSystems.eq_ops
#check @MinimalSystems.eq_scale
#print axioms MinimalSystems.eq_scale
#check @MinimalSystems.equal
#print axioms MinimalSystems.equal
#check @MinimalSystems.equalizer
#print axioms MinimalSystems.equalizer
#check @MinimalSystems.existence
#print axioms MinimalSystems.existence
#check @MinimalSystems.finite_dense
#print axioms MinimalSystems.finite_dense
#check @MinimalSystems.finite_rigid
#print axioms MinimalSystems.finite_rigid
#check @MinimalSystems.fixed_iff
#print axioms MinimalSystems.fixed_iff
#check @MinimalSystems.from_finite
#print axioms MinimalSystems.from_finite
#check @MinimalSystems.from_rel
#print axioms MinimalSystems.from_rel
#check @MinimalSystems.good
#print axioms MinimalSystems.good
#check @MinimalSystems.half
#print axioms MinimalSystems.half
#check @MinimalSystems.idempotent
#print axioms MinimalSystems.idempotent
#check @MinimalSystems.identity
#print axioms MinimalSystems.identity
#check @MinimalSystems.include_laws
#print axioms MinimalSystems.include_laws
#check @MinimalSystems.inclusion
#print axioms MinimalSystems.inclusion
#check @MinimalSystems.infinite_carriers
#print axioms MinimalSystems.infinite_carriers
#check @MinimalSystems.infinite_half
#print axioms MinimalSystems.infinite_half
#check @MinimalSystems.infinite_step
#print axioms MinimalSystems.infinite_step
#check @MinimalSystems.into
#print axioms MinimalSystems.into
#check @MinimalSystems.invariant
#print axioms MinimalSystems.invariant
#check @MinimalSystems.lattice
#print axioms MinimalSystems.lattice
#check @MinimalSystems.lipschitz
#print axioms MinimalSystems.lipschitz
#check @MinimalSystems.local_to_global
#print axioms MinimalSystems.local_to_global
#check @MinimalSystems.marks
#print axioms MinimalSystems.marks
#check @MinimalSystems.no_hidden
#print axioms MinimalSystems.no_hidden
#check @MinimalSystems.preimage
#print axioms MinimalSystems.preimage
#check @MinimalSystems.rational_all
#print axioms MinimalSystems.rational_all
#check @MinimalSystems.realized
#print axioms MinimalSystems.realized
#check @MinimalSystems.recover
#print axioms MinimalSystems.recover
#check @MinimalSystems.reflection
#print axioms MinimalSystems.reflection
#check @MinimalSystems.rigid
#print axioms MinimalSystems.rigid
#check @MinimalSystems.same_half
#print axioms MinimalSystems.same_half
#check @MinimalSystems.same_places
#print axioms MinimalSystems.same_places
#check @MinimalSystems.second
#print axioms MinimalSystems.second
#check @MinimalSystems.special_all
#print axioms MinimalSystems.special_all
#check @MinimalSystems.special_finite
#print axioms MinimalSystems.special_finite
#check @MinimalSystems.tensor_all
#print axioms MinimalSystems.tensor_all
#check @MinimalSystems.trunc
#print axioms MinimalSystems.trunc
#check @MinimalSystems.tube
#print axioms MinimalSystems.tube
#check @MinimalSystems.unchanged
#print axioms MinimalSystems.unchanged
#check @MinimalSystems.unique_embedding
#print axioms MinimalSystems.unique_embedding
#check @MinimalSystems.unique_tests
#print axioms MinimalSystems.unique_tests
#check @MinimalSystems.Ψ
#print axioms MinimalSystems.Ψ
#check @MinimalSystems.Ω
#print axioms MinimalSystems.Ω
#check @RankComparison.Above
#print axioms RankComparison.Above
#check @RankComparison.Arrow
#print axioms RankComparison.Arrow
#check @RankComparison.Artin
#print axioms RankComparison.Artin
#check @RankComparison.Certified
#print axioms RankComparison.Certified
#check @RankComparison.Compatible
#print axioms RankComparison.Compatible
#check @RankComparison.Core
#print axioms RankComparison.Core
#check @RankComparison.Covers
#print axioms RankComparison.Covers
#check @RankComparison.Cycle.Arrow
#print axioms RankComparison.Cycle.Arrow
#check @RankComparison.Cycle.FieldAt
#print axioms RankComparison.Cycle.FieldAt
#check @RankComparison.Cycle.Orbit
#print axioms RankComparison.Cycle.Orbit
#check @RankComparison.Cycle.Points
#print axioms RankComparison.Cycle.Points
#check @RankComparison.Cycle.R
#print axioms RankComparison.Cycle.R
#check @RankComparison.Cycle.atDay
#print axioms RankComparison.Cycle.atDay
#check @RankComparison.Cycle.chart
#print axioms RankComparison.Cycle.chart
#check @RankComparison.Cycle.comp
#print axioms RankComparison.Cycle.comp
#check @RankComparison.Cycle.coordinate
#print axioms RankComparison.Cycle.coordinate
#check @RankComparison.Cycle.determined
#print axioms RankComparison.Cycle.determined
#check @RankComparison.Cycle.etale
#print axioms RankComparison.Cycle.etale
#check @RankComparison.Cycle.eval
#print axioms RankComparison.Cycle.eval
#check @RankComparison.Cycle.eval_step
#print axioms RankComparison.Cycle.eval_step
#check @RankComparison.Cycle.finite_etale
#print axioms RankComparison.Cycle.finite_etale
#check @RankComparison.Cycle.full
#print axioms RankComparison.Cycle.full
#check @RankComparison.Cycle.functions
#print axioms RankComparison.Cycle.functions
#check @RankComparison.Cycle.id
#print axioms RankComparison.Cycle.id
#check @RankComparison.Cycle.in_range
#print axioms RankComparison.Cycle.in_range
#check @RankComparison.Cycle.index
#print axioms RankComparison.Cycle.index
#check @RankComparison.Cycle.iterate
#print axioms RankComparison.Cycle.iterate
#check @RankComparison.Cycle.model
#print axioms RankComparison.Cycle.model
#check @RankComparison.Cycle.natural
#print axioms RankComparison.Cycle.natural
#check @RankComparison.Cycle.next
#print axioms RankComparison.Cycle.next
#check @RankComparison.Cycle.next_day
#print axioms RankComparison.Cycle.next_day
#check @RankComparison.Cycle.onto
#print axioms RankComparison.Cycle.onto
#check @RankComparison.Cycle.period
#print axioms RankComparison.Cycle.period
#check @RankComparison.Cycle.points
#print axioms RankComparison.Cycle.points
#check @RankComparison.Cycle.pull
#print axioms RankComparison.Cycle.pull
#check @RankComparison.Cycle.rep
#print axioms RankComparison.Cycle.rep
#check @RankComparison.Cycle.rep_eval
#print axioms RankComparison.Cycle.rep_eval
#check @RankComparison.Cycle.root
#print axioms RankComparison.Cycle.root
#check @RankComparison.Cycle.step
#print axioms RankComparison.Cycle.step
#check @RankComparison.Cycle.visits
#print axioms RankComparison.Cycle.visits
#check @RankComparison.Entire
#print axioms RankComparison.Entire
#check @RankComparison.Family
#print axioms RankComparison.Family
#check @RankComparison.Form
#print axioms RankComparison.Form
#check @RankComparison.Frob
#print axioms RankComparison.Frob
#check @RankComparison.Geometric
#print axioms RankComparison.Geometric
#check @RankComparison.Global
#print axioms RankComparison.Global
#check @RankComparison.Label
#print axioms RankComparison.Label
#check @RankComparison.Link
#print axioms RankComparison.Link
#check @RankComparison.Local
#print axioms RankComparison.Local
#check @RankComparison.Marked
#print axioms RankComparison.Marked
#check @RankComparison.Measured
#print axioms RankComparison.Measured
#check @RankComparison.PairAt
#print axioms RankComparison.PairAt
#check @RankComparison.Probe
#print axioms RankComparison.Probe
#check @RankComparison.Profiles
#print axioms RankComparison.Profiles
#check @RankComparison.Ranking
#print axioms RankComparison.Ranking
#check @RankComparison.Refines
#print axioms RankComparison.Refines
#check @RankComparison.Shadow
#print axioms RankComparison.Shadow
#check @RankComparison.Special
#print axioms RankComparison.Special
#check @RankComparison.Spectrum
#print axioms RankComparison.Spectrum
#check @RankComparison.Transfers
#print axioms RankComparison.Transfers
#check @RankComparison.Twist
#print axioms RankComparison.Twist
#check @RankComparison.absolute_artin
#print axioms RankComparison.absolute_artin
#check @RankComparison.act
#print axioms RankComparison.act
#check @RankComparison.action
#print axioms RankComparison.action
#check @RankComparison.all_degrees
#print axioms RankComparison.all_degrees
#check @RankComparison.all_le
#print axioms RankComparison.all_le
#check @RankComparison.amplify
#print axioms RankComparison.amplify
#check @RankComparison.arrow
#print axioms RankComparison.arrow
#check @RankComparison.at_most_one
#print axioms RankComparison.at_most_one
#check @RankComparison.at_prime
#print axioms RankComparison.at_prime
#check @RankComparison.automatic
#print axioms RankComparison.automatic
#check @RankComparison.between
#print axioms RankComparison.between
#check @RankComparison.bit
#print axioms RankComparison.bit
#check @RankComparison.both
#print axioms RankComparison.both
#check @RankComparison.bounded
#print axioms RankComparison.bounded
#check @RankComparison.box
#print axioms RankComparison.box
#check @RankComparison.calibrate
#print axioms RankComparison.calibrate
#check @RankComparison.canonical
#print axioms RankComparison.canonical
#check @RankComparison.certified
#print axioms RankComparison.certified
#check @RankComparison.certified_other
#print axioms RankComparison.certified_other
#check @RankComparison.classification
#print axioms RankComparison.classification
#check @RankComparison.cmp
#print axioms RankComparison.cmp
#check @RankComparison.cmp_ev
#print axioms RankComparison.cmp_ev
#check @RankComparison.cmp_iso
#print axioms RankComparison.cmp_iso
#check @RankComparison.cmp_map
#print axioms RankComparison.cmp_map
#check @RankComparison.cmp_order
#print axioms RankComparison.cmp_order
#check @RankComparison.cmp_pre
#print axioms RankComparison.cmp_pre
#check @RankComparison.cmp_sur
#print axioms RankComparison.cmp_sur
#check @RankComparison.collapse
#print axioms RankComparison.collapse
#check @RankComparison.column
#print axioms RankComparison.column
#check @RankComparison.compress
#print axioms RankComparison.compress
#check @RankComparison.compress_on
#print axioms RankComparison.compress_on
#check @RankComparison.conjugate
#print axioms RankComparison.conjugate
#check @RankComparison.constructed
#print axioms RankComparison.constructed
#check @RankComparison.continuous_cdf
#print axioms RankComparison.continuous_cdf
#check @RankComparison.contrast
#print axioms RankComparison.contrast
#check @RankComparison.cross_prime
#print axioms RankComparison.cross_prime
#check @RankComparison.cuts
#print axioms RankComparison.cuts
#check @RankComparison.degree_generator
#print axioms RankComparison.degree_generator
#check @RankComparison.dense
#print axioms RankComparison.dense
#check @RankComparison.determined
#print axioms RankComparison.determined
#check @RankComparison.dominates
#print axioms RankComparison.dominates
#check @RankComparison.either
#print axioms RankComparison.either
#check @RankComparison.equiv
#print axioms RankComparison.equiv
#check @RankComparison.ev
#print axioms RankComparison.ev
#check @RankComparison.extend
#print axioms RankComparison.extend
#check @RankComparison.failures
#print axioms RankComparison.failures
#check @RankComparison.finite_bound
#print axioms RankComparison.finite_bound
#check @RankComparison.flag
#print axioms RankComparison.flag
#check @RankComparison.forced_artin
#print axioms RankComparison.forced_artin
#check @RankComparison.formulas
#print axioms RankComparison.formulas
#check @RankComparison.from_axioms
#print axioms RankComparison.from_axioms
#check @RankComparison.full
#print axioms RankComparison.full
#check @RankComparison.full_ev
#print axioms RankComparison.full_ev
#check @RankComparison.gap
#print axioms RankComparison.gap
#check @RankComparison.gauge
#print axioms RankComparison.gauge
#check @RankComparison.generated_core
#print axioms RankComparison.generated_core
#check @RankComparison.geometric
#print axioms RankComparison.geometric
#check @RankComparison.global_conclusion
#print axioms RankComparison.global_conclusion
#check @RankComparison.global_iff
#print axioms RankComparison.global_iff
#check @RankComparison.identity
#print axioms RankComparison.identity
#check @RankComparison.imageAt
#print axioms RankComparison.imageAt
#check @RankComparison.integral
#print axioms RankComparison.integral
#check @RankComparison.intertwines
#print axioms RankComparison.intertwines
#check @RankComparison.law
#print axioms RankComparison.law
#check @RankComparison.lift
#print axioms RankComparison.lift
#check @RankComparison.liftTerm
#print axioms RankComparison.liftTerm
#check @RankComparison.lift_ev
#print axioms RankComparison.lift_ev
#check @RankComparison.line
#print axioms RankComparison.line
#check @RankComparison.lineQuery
#print axioms RankComparison.lineQuery
#check @RankComparison.line_iter
#print axioms RankComparison.line_iter
#check @RankComparison.link_unique
#print axioms RankComparison.link_unique
#check @RankComparison.marked
#print axioms RankComparison.marked
#check @RankComparison.move
#print axioms RankComparison.move
#check @RankComparison.natural
#print axioms RankComparison.natural
#check @RankComparison.near
#print axioms RankComparison.near
#check @RankComparison.necessary
#print axioms RankComparison.necessary
#check @RankComparison.no_vector_but_frobenius
#print axioms RankComparison.no_vector_but_frobenius
#check @RankComparison.normalized
#print axioms RankComparison.normalized
#check @RankComparison.normalized_other
#print axioms RankComparison.normalized_other
#check @RankComparison.num
#print axioms RankComparison.num
#check @RankComparison.numerical
#print axioms RankComparison.numerical
#check @RankComparison.omega
#print axioms RankComparison.omega
#check @RankComparison.on_query
#print axioms RankComparison.on_query
#check @RankComparison.on_terms
#print axioms RankComparison.on_terms
#check @RankComparison.order_ext
#print axioms RankComparison.order_ext
#check @RankComparison.other
#print axioms RankComparison.other
#check @RankComparison.path
#print axioms RankComparison.path
#check @RankComparison.peel
#print axioms RankComparison.peel
#check @RankComparison.periodic
#print axioms RankComparison.periodic
#check @RankComparison.point
#print axioms RankComparison.point
#check @RankComparison.positive
#print axioms RankComparison.positive
#check @RankComparison.pre
#print axioms RankComparison.pre
#check @RankComparison.profile
#print axioms RankComparison.profile
#check @RankComparison.ranking_iff
#print axioms RankComparison.ranking_iff
#check @RankComparison.rational
#print axioms RankComparison.rational
#check @RankComparison.read
#print axioms RankComparison.read
#check @RankComparison.read_eq
#print axioms RankComparison.read_eq
#check @RankComparison.read_row
#print axioms RankComparison.read_row
#check @RankComparison.red_join
#print axioms RankComparison.red_join
#check @RankComparison.reference
#print axioms RankComparison.reference
#check @RankComparison.reference_read
#print axioms RankComparison.reference_read
#check @RankComparison.reflects
#print axioms RankComparison.reflects
#check @RankComparison.reverse
#print axioms RankComparison.reverse
#check @RankComparison.row
#print axioms RankComparison.row
#check @RankComparison.same_rational
#print axioms RankComparison.same_rational
#check @RankComparison.sandwich
#print axioms RankComparison.sandwich
#check @RankComparison.separate
#print axioms RankComparison.separate
#check @RankComparison.shadow
#print axioms RankComparison.shadow
#check @RankComparison.slope
#print axioms RankComparison.slope
#check @RankComparison.spec
#print axioms RankComparison.spec
#check @RankComparison.spec_law
#print axioms RankComparison.spec_law
#check @RankComparison.spec_map
#print axioms RankComparison.spec_map
#check @RankComparison.spec_order
#print axioms RankComparison.spec_order
#check @RankComparison.spec_pre
#print axioms RankComparison.spec_pre
#check @RankComparison.spec_red
#print axioms RankComparison.spec_red
#check @RankComparison.spec_zero
#print axioms RankComparison.spec_zero
#check @RankComparison.special_exists
#print axioms RankComparison.special_exists
#check @RankComparison.spectrum_symm
#print axioms RankComparison.spectrum_symm
#check @RankComparison.split
#print axioms RankComparison.split
#check @RankComparison.squeeze_profile
#print axioms RankComparison.squeeze_profile
#check @RankComparison.tail_eq
#print axioms RankComparison.tail_eq
#check @RankComparison.terms
#print axioms RankComparison.terms
#check @RankComparison.transfer_iff
#print axioms RankComparison.transfer_iff
#check @RankComparison.twist_exists
#print axioms RankComparison.twist_exists
#check @RankComparison.twist_pre
#print axioms RankComparison.twist_pre
#check @RankComparison.twist_query
#print axioms RankComparison.twist_query
#check @RankComparison.twist_unique
#print axioms RankComparison.twist_unique
#check @RankComparison.two
#print axioms RankComparison.two
#check @RankComparison.unary_le
#print axioms RankComparison.unary_le
#check @RankComparison.unary_tensor
#print axioms RankComparison.unary_tensor
#check @RankComparison.unique
#print axioms RankComparison.unique
#check @RankComparison.valid
#print axioms RankComparison.valid
#check @RankComparison.value_line
#print axioms RankComparison.value_line
#check @RankComparison.witness
#print axioms RankComparison.witness
#check @RankConstruction.Carrier
#print axioms RankConstruction.Carrier
#check @RankConstruction.FixedRanks
#print axioms RankConstruction.FixedRanks
#check @RankConstruction.HasSymmetry
#print axioms RankConstruction.HasSymmetry
#check @RankConstruction.Hull.Arrow
#print axioms RankConstruction.Hull.Arrow
#check @RankConstruction.Hull.Covers
#print axioms RankConstruction.Hull.Covers
#check @RankConstruction.Hull.Generated
#print axioms RankConstruction.Hull.Generated
#check @RankConstruction.Hull.Made
#print axioms RankConstruction.Hull.Made
#check @RankConstruction.Hull.Preserves
#print axioms RankConstruction.Hull.Preserves
#check @RankConstruction.Hull.action
#print axioms RankConstruction.Hull.action
#check @RankConstruction.Hull.available
#print axioms RankConstruction.Hull.available
#check @RankConstruction.Hull.carried
#print axioms RankConstruction.Hull.carried
#check @RankConstruction.Hull.carrier
#print axioms RankConstruction.Hull.carrier
#check @RankConstruction.Hull.cut
#print axioms RankConstruction.Hull.cut
#check @RankConstruction.Hull.cut_eq
#print axioms RankConstruction.Hull.cut_eq
#check @RankConstruction.Hull.dense
#print axioms RankConstruction.Hull.dense
#check @RankConstruction.Hull.hull
#print axioms RankConstruction.Hull.hull
#check @RankConstruction.Hull.inc
#print axioms RankConstruction.Hull.inc
#check @RankConstruction.Hull.iso_dim
#print axioms RankConstruction.Hull.iso_dim
#check @RankConstruction.Hull.laws
#print axioms RankConstruction.Hull.laws
#check @RankConstruction.Hull.lift_made
#print axioms RankConstruction.Hull.lift_made
#check @RankConstruction.Hull.lift_red
#print axioms RankConstruction.Hull.lift_red
#check @RankConstruction.Hull.maps_terms
#print axioms RankConstruction.Hull.maps_terms
#check @RankConstruction.Hull.meet_eq
#print axioms RankConstruction.Hull.meet_eq
#check @RankConstruction.Hull.minimal
#print axioms RankConstruction.Hull.minimal
#check @RankConstruction.Hull.minimal_frob
#print axioms RankConstruction.Hull.minimal_frob
#check @RankConstruction.Hull.no_symmetry
#print axioms RankConstruction.Hull.no_symmetry
#check @RankConstruction.Hull.obj
#print axioms RankConstruction.Hull.obj
#check @RankConstruction.Hull.profile
#print axioms RankConstruction.Hull.profile
#check @RankConstruction.Hull.resMap
#print axioms RankConstruction.Hull.resMap
#check @RankConstruction.Hull.shift
#print axioms RankConstruction.Hull.shift
#check @RankConstruction.Hull.shift_eq
#print axioms RankConstruction.Hull.shift_eq
#check @RankConstruction.Hull.stable
#print axioms RankConstruction.Hull.stable
#check @RankConstruction.Hull.stable_move
#print axioms RankConstruction.Hull.stable_move
#check @RankConstruction.Hull.step_eq
#print axioms RankConstruction.Hull.step_eq
#check @RankConstruction.Hull.sum_eq
#print axioms RankConstruction.Hull.sum_eq
#check @RankConstruction.Hull.terms
#print axioms RankConstruction.Hull.terms
#check @RankConstruction.Hull.transports
#print axioms RankConstruction.Hull.transports
#check @RankConstruction.Hull.unique_map
#print axioms RankConstruction.Hull.unique_map
#check @RankConstruction.Prime
#print axioms RankConstruction.Prime
#check @RankConstruction.Query
#print axioms RankConstruction.Query
#check @RankConstruction.Query.Core
#print axioms RankConstruction.Query.Core
#check @RankConstruction.Query.action
#print axioms RankConstruction.Query.action
#check @RankConstruction.Query.apply_point
#print axioms RankConstruction.Query.apply_point
#check @RankConstruction.Query.combine
#print axioms RankConstruction.Query.combine
#check @RankConstruction.Query.completed_action
#print axioms RankConstruction.Query.completed_action
#check @RankConstruction.Query.distance
#print axioms RankConstruction.Query.distance
#check @RankConstruction.Query.equiv
#print axioms RankConstruction.Query.equiv
#check @RankConstruction.Query.extend
#print axioms RankConstruction.Query.extend
#check @RankConstruction.Query.frob
#print axioms RankConstruction.Query.frob
#check @RankConstruction.Query.join_rank
#print axioms RankConstruction.Query.join_rank
#check @RankConstruction.Query.le_iff
#print axioms RankConstruction.Query.le_iff
#check @RankConstruction.Query.onto
#print axioms RankConstruction.Query.onto
#check @RankConstruction.Query.point
#print axioms RankConstruction.Query.point
#check @RankConstruction.Query.presentation
#print axioms RankConstruction.Query.presentation
#check @RankConstruction.Query.rank
#print axioms RankConstruction.Query.rank
#check @RankConstruction.Query.twist
#print axioms RankConstruction.Query.twist
#check @RankConstruction.Query.twist_combine
#print axioms RankConstruction.Query.twist_combine
#check @RankConstruction.Query.value
#print axioms RankConstruction.Query.value
#check @RankConstruction.Query.value_combine
#print axioms RankConstruction.Query.value_combine
#check @RankConstruction.action_dim
#print axioms RankConstruction.action_dim
#check @RankConstruction.action_incl
#print axioms RankConstruction.action_incl
#check @RankConstruction.action_swap
#print axioms RankConstruction.action_swap
#check @RankConstruction.amplify
#print axioms RankConstruction.amplify
#check @RankConstruction.amplify_frob
#print axioms RankConstruction.amplify_frob
#check @RankConstruction.comp_ext
#print axioms RankConstruction.comp_ext
#check @RankConstruction.complement_local
#print axioms RankConstruction.complement_local
#check @RankConstruction.complement_product
#print axioms RankConstruction.complement_product
#check @RankConstruction.component
#print axioms RankConstruction.component
#check @RankConstruction.diagonalAction
#print axioms RankConstruction.diagonalAction
#check @RankConstruction.div_away
#print axioms RankConstruction.div_away
#check @RankConstruction.dupF
#print axioms RankConstruction.dupF
#check @RankConstruction.dup_meet
#print axioms RankConstruction.dup_meet
#check @RankConstruction.dup_step
#print axioms RankConstruction.dup_step
#check @RankConstruction.dup_sum
#print axioms RankConstruction.dup_sum
#check @RankConstruction.duplicate
#print axioms RankConstruction.duplicate
#check @RankConstruction.incl
#print axioms RankConstruction.incl
#check @RankConstruction.incl_dim
#print axioms RankConstruction.incl_dim
#check @RankConstruction.incl_proj
#print axioms RankConstruction.incl_proj
#check @RankConstruction.killed
#print axioms RankConstruction.killed
#check @RankConstruction.liftPair
#print axioms RankConstruction.liftPair
#check @RankConstruction.mean
#print axioms RankConstruction.mean
#check @RankConstruction.moved
#print axioms RankConstruction.moved
#check @RankConstruction.not_dense
#print axioms RankConstruction.not_dense
#check @RankConstruction.pairSpace
#print axioms RankConstruction.pairSpace
#check @RankConstruction.pair_proj
#print axioms RankConstruction.pair_proj
#check @RankConstruction.proj
#print axioms RankConstruction.proj
#check @RankConstruction.rational_image
#print axioms RankConstruction.rational_image
#check @RankConstruction.rational_kernel
#print axioms RankConstruction.rational_kernel
#check @RankConstruction.residue
#print axioms RankConstruction.residue
#check @RankConstruction.residue_kernel
#print axioms RankConstruction.residue_kernel
#check @RankConstruction.residue_loss
#print axioms RankConstruction.residue_loss
#check @RankConstruction.residue_onto
#print axioms RankConstruction.residue_onto
#check @RankConstruction.restricted
#print axioms RankConstruction.restricted
#check @RankConstruction.same_core
#print axioms RankConstruction.same_core
#check @RankConstruction.same_profile
#print axioms RankConstruction.same_profile
#check @RankConstruction.scalar_cast
#print axioms RankConstruction.scalar_cast
#check @RankConstruction.scalar_local
#print axioms RankConstruction.scalar_local
#check @RankConstruction.scalar_product
#print axioms RankConstruction.scalar_product
#check @RankConstruction.sign_rigidity
#print axioms RankConstruction.sign_rigidity
#check @RankConstruction.support_torsion
#print axioms RankConstruction.support_torsion
#check @RankConstruction.swap
#print axioms RankConstruction.swap
#check @RankConstruction.swap_dim
#print axioms RankConstruction.swap_dim
#check @RankConstruction.swap_incl
#print axioms RankConstruction.swap_incl
#check @RankConstruction.swap_twice
#print axioms RankConstruction.swap_twice
#check @RankConstruction.symmetry
#print axioms RankConstruction.symmetry
#check @RankConstruction.twin
#print axioms RankConstruction.twin
#check @StreamModel.B
#print axioms StreamModel.B
#check @StreamModel.Carriers.B
#print axioms StreamModel.Carriers.B
#check @StreamModel.Carriers.Subspace
#print axioms StreamModel.Carriers.Subspace
#check @StreamModel.Carriers.W
#print axioms StreamModel.Carriers.W
#check @StreamModel.Carriers.action
#print axioms StreamModel.Carriers.action
#check @StreamModel.Carriers.aligned
#print axioms StreamModel.Carriers.aligned
#check @StreamModel.Carriers.back
#print axioms StreamModel.Carriers.back
#check @StreamModel.Carriers.big
#print axioms StreamModel.Carriers.big
#check @StreamModel.Carriers.bijective
#print axioms StreamModel.Carriers.bijective
#check @StreamModel.Carriers.comparison
#print axioms StreamModel.Carriers.comparison
#check @StreamModel.Carriers.copies
#print axioms StreamModel.Carriers.copies
#check @StreamModel.Carriers.cover
#print axioms StreamModel.Carriers.cover
#check @StreamModel.Carriers.dense_large
#print axioms StreamModel.Carriers.dense_large
#check @StreamModel.Carriers.diagonal
#print axioms StreamModel.Carriers.diagonal
#check @StreamModel.Carriers.different
#print axioms StreamModel.Carriers.different
#check @StreamModel.Carriers.filtration
#print axioms StreamModel.Carriers.filtration
#check @StreamModel.Carriers.forward
#print axioms StreamModel.Carriers.forward
#check @StreamModel.Carriers.fx
#print axioms StreamModel.Carriers.fx
#check @StreamModel.Carriers.geometry
#print axioms StreamModel.Carriers.geometry
#check @StreamModel.Carriers.invariant
#print axioms StreamModel.Carriers.invariant
#check @StreamModel.Carriers.larger
#print axioms StreamModel.Carriers.larger
#check @StreamModel.Carriers.lattice
#print axioms StreamModel.Carriers.lattice
#check @StreamModel.Carriers.left
#print axioms StreamModel.Carriers.left
#check @StreamModel.Carriers.mat
#print axioms StreamModel.Carriers.mat
#check @StreamModel.Carriers.measured
#print axioms StreamModel.Carriers.measured
#check @StreamModel.Carriers.metric
#print axioms StreamModel.Carriers.metric
#check @StreamModel.Carriers.move
#print axioms StreamModel.Carriers.move
#check @StreamModel.Carriers.omega_profile
#print axioms StreamModel.Carriers.omega_profile
#check @StreamModel.Carriers.omega_valid
#print axioms StreamModel.Carriers.omega_valid
#check @StreamModel.Carriers.on_move
#print axioms StreamModel.Carriers.on_move
#check @StreamModel.Carriers.on_red
#print axioms StreamModel.Carriers.on_red
#check @StreamModel.Carriers.on_vectors
#print axioms StreamModel.Carriers.on_vectors
#check @StreamModel.Carriers.operate
#print axioms StreamModel.Carriers.operate
#check @StreamModel.Carriers.raw
#print axioms StreamModel.Carriers.raw
#check @StreamModel.Carriers.reaches
#print axioms StreamModel.Carriers.reaches
#check @StreamModel.Carriers.rel_preserved
#print axioms StreamModel.Carriers.rel_preserved
#check @StreamModel.Carriers.returns
#print axioms StreamModel.Carriers.returns
#check @StreamModel.Carriers.reverse_round
#print axioms StreamModel.Carriers.reverse_round
#check @StreamModel.Carriers.rotations
#print axioms StreamModel.Carriers.rotations
#check @StreamModel.Carriers.round
#print axioms StreamModel.Carriers.round
#check @StreamModel.Carriers.row_column_sum
#print axioms StreamModel.Carriers.row_column_sum
#check @StreamModel.Carriers.row_meet
#print axioms StreamModel.Carriers.row_meet
#check @StreamModel.Carriers.row_step
#print axioms StreamModel.Carriers.row_step
#check @StreamModel.Carriers.rows
#print axioms StreamModel.Carriers.rows
#check @StreamModel.Carriers.send
#print axioms StreamModel.Carriers.send
#check @StreamModel.Carriers.send_dim
#print axioms StreamModel.Carriers.send_dim
#check @StreamModel.Carriers.stable
#print axioms StreamModel.Carriers.stable
#check @StreamModel.Carriers.toRows
#print axioms StreamModel.Carriers.toRows
#check @StreamModel.Carriers.translated_distance
#print axioms StreamModel.Carriers.translated_distance
#check @StreamModel.Carriers.two_presentations
#print axioms StreamModel.Carriers.two_presentations
#check @StreamModel.Carriers.vector
#print axioms StreamModel.Carriers.vector
#check @StreamModel.D
#print axioms StreamModel.D
#check @StreamModel.F
#print axioms StreamModel.F
#check @StreamModel.J
#print axioms StreamModel.J
#check @StreamModel.Phi
#print axioms StreamModel.Phi
#check @StreamModel.Space
#print axioms StreamModel.Space
#check @StreamModel.Stream
#print axioms StreamModel.Stream
#check @StreamModel.Stream.atTime
#print axioms StreamModel.Stream.atTime
#check @StreamModel.Stream.eval_exact
#print axioms StreamModel.Stream.eval_exact
#check @StreamModel.Stream.faithful
#print axioms StreamModel.Stream.faithful
#check @StreamModel.Stream.present
#print axioms StreamModel.Stream.present
#check @StreamModel.Stream.rows
#print axioms StreamModel.Stream.rows
#check @StreamModel.Stream.rows_inj
#print axioms StreamModel.Stream.rows_inj
#check @StreamModel.Stream.shift
#print axioms StreamModel.Stream.shift
#check @StreamModel.Stream.vector_action
#print axioms StreamModel.Stream.vector_action
#check @StreamModel.Subspace
#print axioms StreamModel.Subspace
#check @StreamModel.VectorFrobenius
#print axioms StreamModel.VectorFrobenius
#check @StreamModel.aligned
#print axioms StreamModel.aligned
#check @StreamModel.back
#print axioms StreamModel.back
#check @StreamModel.bundle
#print axioms StreamModel.bundle
#check @StreamModel.canon
#print axioms StreamModel.canon
#check @StreamModel.canon_dense
#print axioms StreamModel.canon_dense
#check @StreamModel.canon_rank
#print axioms StreamModel.canon_rank
#check @StreamModel.component
#print axioms StreamModel.component
#check @StreamModel.cover
#print axioms StreamModel.cover
#check @StreamModel.embed
#print axioms StreamModel.embed
#check @StreamModel.exists_realized
#print axioms StreamModel.exists_realized
#check @StreamModel.express
#print axioms StreamModel.express
#check @StreamModel.filtration
#print axioms StreamModel.filtration
#check @StreamModel.fixes_reductions
#print axioms StreamModel.fixes_reductions
#check @StreamModel.forward
#print axioms StreamModel.forward
#check @StreamModel.full_fixed
#print axioms StreamModel.full_fixed
#check @StreamModel.full_image
#print axioms StreamModel.full_image
#check @StreamModel.full_inj
#print axioms StreamModel.full_inj
#check @StreamModel.full_isometry
#print axioms StreamModel.full_isometry
#check @StreamModel.full_matrix
#print axioms StreamModel.full_matrix
#check @StreamModel.full_vectors
#print axioms StreamModel.full_vectors
#check @StreamModel.generated
#print axioms StreamModel.generated
#check @StreamModel.geometry
#print axioms StreamModel.geometry
#check @StreamModel.implemented
#print axioms StreamModel.implemented
#check @StreamModel.invariant
#print axioms StreamModel.invariant
#check @StreamModel.j_bot
#print axioms StreamModel.j_bot
#check @StreamModel.j_inf
#print axioms StreamModel.j_inf
#check @StreamModel.j_pre
#print axioms StreamModel.j_pre
#check @StreamModel.j_rows
#print axioms StreamModel.j_rows
#check @StreamModel.j_sup
#print axioms StreamModel.j_sup
#check @StreamModel.lattice
#print axioms StreamModel.lattice
#check @StreamModel.length
#print axioms StreamModel.length
#check @StreamModel.lift_all
#print axioms StreamModel.lift_all
#check @StreamModel.measured
#print axioms StreamModel.measured
#check @StreamModel.move
#print axioms StreamModel.move
#check @StreamModel.natural
#print axioms StreamModel.natural
#check @StreamModel.omegaPrime
#print axioms StreamModel.omegaPrime
#check @StreamModel.omega_profile
#print axioms StreamModel.omega_profile
#check @StreamModel.omega_valid
#print axioms StreamModel.omega_valid
#check @StreamModel.on_move
#print axioms StreamModel.on_move
#check @StreamModel.onto
#print axioms StreamModel.onto
#check @StreamModel.operator
#print axioms StreamModel.operator
#check @StreamModel.orbit_eq
#print axioms StreamModel.orbit_eq
#check @StreamModel.orbit_mat
#print axioms StreamModel.orbit_mat
#check @StreamModel.orbit_pre
#print axioms StreamModel.orbit_pre
#check @StreamModel.ordered
#print axioms StreamModel.ordered
#check @StreamModel.pack
#print axioms StreamModel.pack
#check @StreamModel.power
#print axioms StreamModel.power
#check @StreamModel.powers
#print axioms StreamModel.powers
#check @StreamModel.raw
#print axioms StreamModel.raw
#check @StreamModel.rel_preserved
#print axioms StreamModel.rel_preserved
#check @StreamModel.result
#print axioms StreamModel.result
#check @StreamModel.reverse_round
#print axioms StreamModel.reverse_round
#check @StreamModel.rotations
#print axioms StreamModel.rotations
#check @StreamModel.round
#print axioms StreamModel.round
#check @StreamModel.row_column_sum
#print axioms StreamModel.row_column_sum
#check @StreamModel.row_image
#print axioms StreamModel.row_image
#check @StreamModel.row_meet
#print axioms StreamModel.row_meet
#check @StreamModel.row_pre
#print axioms StreamModel.row_pre
#check @StreamModel.row_step
#print axioms StreamModel.row_step
#check @StreamModel.row_sum
#print axioms StreamModel.row_sum
#check @StreamModel.semilinear
#print axioms StreamModel.semilinear
#check @StreamModel.send
#print axioms StreamModel.send
#check @StreamModel.send_dim
#print axioms StreamModel.send_dim
#check @StreamModel.sigma
#print axioms StreamModel.sigma
#check @StreamModel.toRows
#print axioms StreamModel.toRows
#check @StreamModel.transport
#print axioms StreamModel.transport
#check @StreamModel.transported
#print axioms StreamModel.transported
