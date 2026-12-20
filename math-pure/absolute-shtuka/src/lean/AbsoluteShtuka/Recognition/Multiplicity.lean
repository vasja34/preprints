module

public import AbsoluteShtuka.Profiles.Boundary

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework AbsoluteShtuka.Laws AbsoluteShtuka.Profiles Cardinal

/-- Any two lifts satisfying the finite-step clause for the same specialization coincide. -/
theorem lift_unique (D : Data) (p : Nat.Primes) (h : Place D p)
    (g : D.q.M.F → (D.T p).toLatticeSystem.X) (hg : Continuous g)
    (hl : ∀ y : D.q.M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun b : ℝ => (D.T p).scale (-b) (D.sp p (y.step b))) (g y).pt.1) :
    D.lift p = g := by
  refine Continuous.ext_on L2Filtration.dense_range_in_proof h.continuous hg ?_
  intro y hy
  exact L2Point.ext (Subtype.ext ((h.least y hy).unique (hl y hy)))

/-- Counting the actual image uses injectivity, not only the size of the parameter set. -/
theorem mask_continuum : #(Set.range Construction.family) = 𝔠 := by
  have e := mk_range_eq_of_injective Construction.injective
  simpa [Construction.Mask, mk_arrow, mk_eq_aleph0 Nat.Primes] using e

/-- At the same prime a changed entry obstructs maps in both directions, for both prescriptions. -/
theorem separate_both (A B : ArithmeticGaussianGeometry) {r s : Profile} (h : r ≠ s) :
    ∃ p, ¬ MeasuredAt (realize A r) (realize B s) p ∧
      ¬ MeasuredAt (realize B s) (realize A r) p ∧
      ¬ MeasuredAt (regularModel A r) (regularModel B s) p ∧
      ¬ MeasuredAt (regularModel B s) (regularModel A r) p := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp h
  have a : amount (realize A r) p ≠ amount (realize B s) p := by
    intro e
    have b := congrArg ENNReal.toReal e
    rw [measured,measured,ENNReal.toReal_ofReal (r p).2.1,ENNReal.toReal_ofReal (s p).2.1] at b
    exact hp (Subtype.ext b)
  have d : width (regularModel A r) p ≠ width (regularModel B s) p := by
    intro e
    have b := congrArg ENNReal.toReal e
    rw [(widths A p r).2,(widths B p s).2,ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (r p).2.1,
      ENNReal.toReal_ofReal (s p).2.1] at b
    exact hp (Subtype.ext (add_left_cancel b))
  exact ⟨p, fun f => a (forced f), fun f => a (forced f).symm,
    fun f => d (width_forced f), fun f => d (width_forced f).symm⟩

theorem profile_continuum (A : ArithmeticGaussianGeometry) :
    #(Set.range (realize A)) = 𝔠 ∧ #(Set.range (regularModel A)) = 𝔠 := by
  have h : Function.Injective (realize A) := by
    intro r s e
    funext p
    apply Subtype.ext
    have a := congrArg (fun B => (amount B p).toReal) e
    simpa only [measured, ENNReal.toReal_ofReal (r p).2.1, ENNReal.toReal_ofReal (s p).2.1] using a
  have k : Function.Injective (regularModel A) := by
    intro r s e
    funext p
    apply Subtype.ext
    have a := congrArg (fun B => (width B p).toReal) e
    rw [(widths A p r).2,(widths A p s).2,ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (r p).2.1,
      ENNReal.toReal_ofReal (s p).2.1] at a
    exact add_left_cancel a
  have q : #Profile = 𝔠 := by
    simp [Profile, mk_Icc_real zero_lt_one]
  constructor
  · simpa [q] using mk_range_eq_of_injective h
  · simpa [q] using mk_range_eq_of_injective k

#print axioms lift_unique
#print axioms mask_continuum
#print axioms separate_both
#print axioms profile_continuum
end AbsoluteShtuka.Recognition
