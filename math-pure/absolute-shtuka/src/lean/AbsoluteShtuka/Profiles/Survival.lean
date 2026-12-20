module

public import AbsoluteShtuka.Profiles.Rehouse

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Realization AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
open scoped ENNReal
set_option maxHeartbeats 2200000

def amount (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :=
  (A.pl p).T.rel (ker (A.pl p).T.toSubmoduleSystem p) ⊥

theorem survives (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : amount (Domain.reduce A) p = amount A p := by
  let T := ((LocalCore.shrink A).pl p).T
  let f := Domain.inc T
  change T.rel (f.app Unit (ker _ p)) (f.app Unit ⊥) = T.rel (ker _ p) ⊥
  rw [ker,Hom.app_comap,Hom.app_eq_bot]

namespace Family
variable {A : ArithmeticGaussianGeometry} (F : Family A)
def result := Domain.reduce (rehouse F)
theorem value (p : Nat.Primes) (k : (F p).V.map (disc p) ≤ (F p).B) : amount (result F) p = (F p).M.rel (F p).V (F p).B :=
  (survives _ p).trans ((F p).kernel_value k)

theorem generated (ha : Verified A) (p : Nat.Primes) : Generated (result F) p := by
  let f : Arrow A (result F) p := Hom.idImpl _
  refine transports (f:=f) ?_ (fun _ _ X => ⟨X,rfl⟩) (ha.generated p)
  exact ⟨fun _ _ _ => rfl,fun _ _ s => ⟨s,rfl⟩,fun x a => ⟨x,a,rfl⟩,
    fun g => ⟨g, fun _ _ _ => rfl⟩⟩

theorem verified (ha : Verified A) : Verified (result F) where
  rational := ha.rational
  allPlaces _ := Spec.all_scales _
  special := ha.special
  arithmetic := {
    A1 := ha.arithmetic.A1
    A2 := (result F).prod
    A3 := (result F).dense
    A4 := Spec.local_law _
    A5 := Spec.product_all _
    A6 := fun p => ⟨ha.arithmetic.A6 p |>.analytic,(result F).rank_red p,(result F).red_step_F p,
      (result F).red_act p,(result F).red_directSum p,(result F).map_red_le_and_rel_le p⟩
    frobenius := ha.arithmetic.frobenius }
  minimal := ⟨rational_all _,fun p => ⟨Domain.minimal_local (rehouse F) p,(ha.minimal.2 p).2⟩⟩
  vector := ha.vector
  generated := generated F ha
  rigid p := no_symmetry _ _ (generated F ha p)
  chart _ b := specialise_unique (result F) b _

#print axioms survives
#print axioms value
#print axioms verified
end Family
end AbsoluteShtuka.Profiles
