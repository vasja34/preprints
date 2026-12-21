import SymplecticTomography
import SymplecticTomography.Tilt
import SymplecticTomography.Consequences
import SymplecticTomography.Ambient
import SymplecticTomography.FixedDesigns
import SymplecticTomography.IndexBound
import SymplecticTomography.IndividualRanks

/-! All results, including the constructed arithmetic witness, exact lists and examples. -/
namespace SymplecticTomography

/-- A prescribed list works on arbitrary calibrated frames exactly when the
very same list works for the matrix target. This also covers a quotient. -/
theorem Marking.fixed_iff {ι W U V Q Y : Type} [Fintype ι] [LinearOrder ι]
    (m : Marking ι W U V) (label : Q → Probe (Phase ι)) (f : Form ι → Y) (qs : List Q) :
    Fixed (fun q => m.reply (label q)) (f ∘ gram) Set.univ qs ↔
      Fixed (fun q => readRank (label q)) f (model ι) qs := by
  refine ⟨?_,m.fixed label f⟩
  intro h G hg H hh he
  obtain ⟨T,rfl⟩ := realize hg
  obtain ⟨S,rfl⟩ := realize hh
  apply h T (Set.mem_univ _) S (Set.mem_univ _)
  intro q hq
  exact (m.calibration (label q) T).trans ((he q hq).trans (m.calibration (label q) S).symm)

#print axioms Marking.fixed_iff
#print axioms Local.smooth_lower
#print axioms Quadrant.optimal
#print axioms Quadrant.fixed
#print axioms Ambient.frame_mass
#print axioms Ambient.sharp
#print axioms Certificate.stable_of_invertible
#print axioms small_optimal
#print axioms Certificate.Design1.result
#print axioms Certificate.Design2.result
#print axioms Certificate.Design3.result
#print axioms Certificate.Design4.result
#print axioms Plane.two_answers
#print axioms Plane.boundary
#print axioms Four.disk
#print axioms schur_column
#print axioms schur_residual
#print axioms Four.exactly_four
#print axioms Four.changed_fibre
#print axioms Four.message_iff
#print axioms Four.envelope
#print axioms Four.endpoint
#print axioms Four.hemisphere
#print axioms Plane.dial_slot
#print axioms Plane.dial_count
#print axioms Three.reconstruction
#print axioms Three.recover_order
#print axioms Four.tilted
#print axioms Four.tilted_grid
#print axioms Four.tilted_scores
#print axioms Plane.decimal_collision
#print axioms Regular.closed_level
#print axioms Last.coercive_image
#print axioms collision_count
#print axioms SignedAxes.name_columns
#print axioms MarkedPaths.genuine
#print axioms Shtuka.joint_rank
#print axioms Shtuka.fixed_iff
#print axioms Shtuka.at_any_prime
#print axioms Shtuka.zero_cut
#print axioms Shtuka.two_tips
#print axioms Shtuka.designs
#print axioms Shtuka.absolute
#print axioms Shtuka.finite_layer
#print axioms Shtuka.threshold_places
#print axioms Shtuka.unary_small
#print axioms Shtuka.fixed_pairs
#print axioms Shtuka.all_marginals
#print axioms Shtuka.unseen
#print axioms Shtuka.curve
#print axioms Shtuka.no_decoder

end SymplecticTomography
