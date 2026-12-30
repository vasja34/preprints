import Observations.Decision
import Observations.Steps
import Observations.Recipes
import Observations.Logs
import Observations.Price
import Observations.Profile
import Observations.Width
import Observations.Definable
import Observations.Returns
import Observations.DecisionCost
import Observations.Windows
import Observations.Profiles
import Observations.Coefficients

/-! Rules, independent readings and the price of a question. -/
#print axioms Observations.Deduction.adequacy
#print axioms Observations.Deduction.separation
#print axioms Observations.Deduction.stable_iff_join
#print axioms Observations.Deduction.smallest
#print axioms Observations.Deduction.single_context
#print axioms Observations.Deduction.four_questions
#print axioms Observations.Deduction.completion
#print axioms Observations.Deduction.forced_equal
#print axioms Observations.Deduction.forced_different
#print axioms Observations.Deduction.independent
#print axioms Observations.Signed.signed_bridge
#print axioms Observations.Signed.forgotten
#print axioms Observations.Signed.hierarchy
#print axioms Observations.Signed.silence
#print axioms Observations.Signed.classify
#print axioms Observations.Signed.product_descends
#print axioms Observations.Signed.exactly_two
#print axioms Observations.Signed.internal_obstruction
#print axioms Observations.Ground.decision
#print axioms Observations.Ground.three_outcomes
#print axioms Observations.actual_paths
#print axioms Observations.early
#print axioms Observations.before_threshold
#print axioms Observations.early_profile
#print axioms Observations.first_profile
#print axioms Observations.price_necessary
#print axioms Observations.pack
#print axioms Observations.search_iff
#print axioms Observations.compile_read
#print axioms Observations.price
#print axioms Observations.decide_price
#print axioms Observations.all_pairs
#print axioms Observations.query_bound
#print axioms Observations.design_decides
#print axioms Observations.tabulation
#print axioms Observations.build_correct
#print axioms Observations.least_width
#print axioms Observations.least_depth
#print axioms Observations.threshold_price
#print axioms Observations.conflict
#print axioms Observations.two_markers
#print axioms Observations.restricted_depth
#print axioms Observations.active_record
#print axioms Observations.joins_hide
#print axioms Observations.joins_recover
#print axioms Observations.first_price
#print axioms Observations.definable
#print axioms Observations.insufficient_depth
#print axioms Observations.finite_price
#print axioms Observations.finite_restricted
#print axioms Observations.Examples.disappears
#print axioms Observations.Examples.changed
#print axioms Observations.Examples.permitted
#print axioms Observations.Examples.five_leaves
#print axioms Observations.Examples.local_parity
#print axioms Observations.Examples.parity_fails
#print axioms Observations.Signed.faithful
#print axioms Observations.fixed_pack
#print axioms Observations.flatten_exact
#print axioms Observations.balanced_plan
#print axioms Observations.Presentation.raw_bridge
#print axioms Observations.Presentation.splits_exactly
#print axioms Observations.Presentation.list_bridge
#print axioms Observations.right_regular
#print axioms Observations.stabilizer
#print axioms Observations.Examples.reads_cap
#print axioms Observations.Examples.parity_unbounded
#print axioms Observations.Examples.match_join
#print axioms Observations.Examples.sign_onset
#print axioms Observations.Examples.sign_price
#print axioms Observations.Examples.three_regions
#print axioms Observations.Examples.flat_below
#print axioms Observations.Examples.missing_correct
#print axioms Observations.Examples.buy_ray
#print axioms Observations.Examples.pick_optimal
#print axioms Observations.Examples.pair_decision
#print axioms Observations.Examples.sign_decision
#print axioms Observations.Examples.unrestricted_sets
#print axioms Observations.Examples.exposed_cases
#print axioms Observations.width_bound
#print axioms Observations.threshold_width
#print axioms Observations.block_width
#print axioms Observations.extra_width
#print axioms Observations.Examples.permitted_iff
#print axioms Observations.cap_budget
#print axioms Observations.cap_read
#print axioms Observations.Signed.enough_roots
#print axioms Observations.Signed.image_points
#print axioms Observations.Signed.identity_reference
#print axioms Observations.Signed.same_identities
#print axioms Observations.Signed.collapsed_square
#print axioms Observations.Signed.named_identity_bound
#print axioms Observations.Signed.named_mark
#print axioms Observations.Signed.scalar_language
#print axioms Observations.Signed.scalar_cancel
#print axioms Observations.Signed.nonzero_idempotent_iff_unit
#print axioms Observations.Signed.length_action
#print axioms Observations.Signed.success_question
#print axioms Observations.Signed.success_iff
#print axioms Observations.Signed.success_unique
#print axioms Observations.Signed.first_success
#print axioms Observations.Signed.none_neutral
#print axioms Observations.Signed.success_one
#print axioms Observations.Signed.successes_changed
#print axioms Observations.Signed.backwards
#print axioms Observations.Signed.every_profile
#print axioms Observations.no_extra_depth
#print axioms Observations.split_local
#print axioms Observations.generated_at
#print axioms Observations.shallow
#print axioms Observations.realize_gen
#print axioms Observations.next_width
#print axioms Observations.next_pair
#print axioms Observations.Examples.price_extra
