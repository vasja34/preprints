import Observations
import Observations.Alternative
import Observations.BagTrials
import Observations.Connected
import Observations.Controls
import Observations.FractionNames
import Observations.Levels
import Observations.Margins
import Observations.Orbits
import Observations.PrimeLabels
import Observations.Reflection
import Observations.Reuse
import Observations.Scalars
import Observations.Stopping
import Observations.Substitution
import Observations.ThreeStates
import Observations.UniquePeriod
import Observations.Warnings
import Observations.ZeroCode

/-! Construction, limits, alternative tables and comparisons. -/
#print axioms Observations.Deduction.withhold_each
#print axioms Observations.Ideals.classify
#print axioms Observations.Rotor.transfer
#print axioms Observations.Rotor.same_start
#print axioms Observations.Rotor.slot_read
#print axioms Observations.Rotor.run_distinct
#print axioms Observations.Rotor.many_starts
#print axioms Observations.Rotor.short_example
#print axioms Observations.Rotor.long_example
#print axioms Observations.Rotor.triangle
#print axioms Observations.Rotor.third_mark
#print axioms Observations.Cycles.classification
#print axioms Observations.Cycles.pattern_sum
#print axioms Observations.Cycles.pattern_scale
#print axioms Observations.Alternative.arbitrary_cycle
#print axioms Observations.Tables.deterministic
#print axioms Observations.Tables.singular_iff
#print axioms Observations.Tables.least_period
#print axioms Observations.Tables.connected_presentation
#print axioms Observations.Tables.unbounded
#print axioms Observations.Tables.one_column
#print axioms Observations.Signed.additive_lift
#print axioms Observations.Signed.literal_failure
#print axioms Observations.Scalars.centre
#print axioms Observations.Scalars.detected
#print axioms Observations.Ratios.equivalent
#print axioms Observations.Ratios.ext
#print axioms Observations.Ratios.inverse
#print axioms Observations.Alternative.faithful
#print axioms Observations.Ratios.faithful
#print axioms Observations.Ratios.preserves_names
#print axioms Observations.Ideals.prime_interval
#print axioms Observations.Ideals.powers
#print axioms Observations.Ideals.levels
#print axioms Observations.Ideals.strict_gap
#print axioms Observations.Signed.unique_period
#print axioms Observations.Signed.stability_needed
#print axioms Observations.Cycles.unique_cycle
#print axioms Observations.Cycles.maps_orbit
#print axioms Observations.Cycles.word_orbit
#print axioms Observations.Tables.word_lift
#print axioms Observations.Tables.matrix_rule
#print axioms Observations.Signed.literal_success
#print axioms Observations.Ratios.positive_cone
#print axioms Observations.Ratios.fraction_rigid
#print axioms Observations.Ratios.field_laws
#print axioms Observations.Ratios.finite_failure
#print axioms Observations.Ideals.matrix_subgroups
#print axioms Observations.Ideals.matrix_prime
#print axioms Observations.Ideals.prime_exchange
#print axioms Observations.Rotor.repeated_starts
#print axioms Observations.Rotor.short_rows
#print axioms Observations.Rotor.long_rows
#print axioms Observations.Rotor.matching_margins
#print axioms Observations.Ground.row_counts
#print axioms Observations.Examples.all_rows
#print axioms Observations.Examples.sample_limit
#print axioms Observations.Trials.law_iff
#print axioms Observations.Trials.true_replies
#print axioms Observations.Trials.singleton_law
#print axioms Observations.Trials.feedback
#print axioms Observations.Trials.fixed_verdict
#print axioms Observations.Trials.rivals_exist
#print axioms Observations.Trials.hidden
#print axioms Observations.Trials.fixed_criterion
#print axioms Observations.Trials.no_fixed_pair
#print axioms Observations.Trials.fixed_three
#print axioms Observations.Trials.fixed_four
#print axioms Observations.Trials.unbounded_names
#print axioms Observations.Trials.both_ends
#print axioms Observations.Trials.search_written
#print axioms Observations.Examples.three_states
#print axioms Observations.Examples.three_example
#print axioms Observations.Examples.opposite_tie
