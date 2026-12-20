module

public import AbsoluteShtuka.Profiles.Survival

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem AbsoluteShtuka.Realization
open scoped ENNReal
set_option maxHeartbeats 2000000
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

theorem sample (r : Set.Icc (0:ℝ) 1) : ∃ X : A.M.Sub Unit, rank X = r.val := by
  rcases r.2.1.eq_or_lt with h|h
  · exact ⟨⊥,rank_bot.trans h⟩
  rcases r.2.2.eq_or_lt with k|k
  · exact ⟨⊤,A.mass.trans k.symm⟩
  obtain ⟨b,e⟩ := AbsoluteShtuka.all_sizes r.val h k
  exact ⟨_,e A⟩

theorem fit (r : Set.Icc (0:ℝ) 1) :
    ∃ w : Window (A.pl p).T p, w.V.map (disc p) ≤ w.B ∧ w.M.rel w.V w.B = ENNReal.ofReal r.val := by
  obtain ⟨S,s⟩ := sample A r
  obtain ⟨b⟩ := uniform_bound A p
  let T := (A.pl p).T
  let X := A.realize p S
  let O := T.o.pow Unit
  let Y := T.scale 1 O
  have m : X ≤ O := (A.isPure_and_localRank_eq_rank p S).1.2.1
  have y : Y ≤ O := T.scale_le 1 zero_le_one O h_ss_identity_mem
  have u : ((b.d.app Unit X) ⊔ b.d.app Unit Y).map (disc p) ≤ b.d.app Unit Y := by
    rw [← b.d.app_sup,← b.d.app_map]
    exact b.d.mono ((Sub.mono_identity (disc p) (sup_le m y)).trans (disc_local A p).le)
  let w : Window T p := ⟨b,b.d.app Unit X ⊔ b.d.app Unit Y,b.d.app Unit Y,le_sup_right⟩
  refine ⟨w,u,?_⟩
  change b.M.rel (b.d.app Unit X ⊔ b.d.app Unit Y) (b.d.app Unit Y) = _
  rw [b.M.rel_identity,b.iso,← s,← (A.isPure_and_localRank_eq_rank p S).2]
  exact (ENNReal.ofReal_toReal (SubalgebraIsFractionRingCondition.rel_scale_ne_top m zero_le_one)).symm

abbrev Profile := Nat.Primes → Set.Icc (0:ℝ) 1

def chosen (r : Profile) : Family A := fun q => (fit A q (r q)).choose
def realize (r : Profile) := Family.result (chosen A r)

theorem measured (r : Profile) :
    amount (realize A r) p = ENNReal.ofReal (r p).val :=
  (Family.value (chosen A r) p (fit A p (r p)).choose_spec.1).trans (fit A p (r p)).choose_spec.2

theorem realized (ha : Verified A) (r : Profile) : Verified (realize A r) :=
  Family.verified _ ha

theorem same_price (r : Profile) {i : Type} [Fintype i] (X Y : A.M.Sub i) (v : i → ℤ) :
    ((realize A r).pl p).T.rel ((realize A r).realize p X)
      ((realize A r).realize p Y ⊔ Sub.columnImage v ((realize A r).pl p).T.o) =
      (A.pl p).T.rel (A.realize p X) (A.realize p Y ⊔ Sub.columnImage v (A.pl p).T.o) :=
  Family.charge (chosen A r) p X Y v

#print axioms sample
#print axioms fit
#print axioms chosen
#print axioms realize
#print axioms measured
#print axioms realized
#print axioms same_price
end AbsoluteShtuka.Profiles
