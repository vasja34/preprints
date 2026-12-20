module

public import AbsoluteShtuka.Profiles.Prescription

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Realization
open scoped ENNReal
set_option maxHeartbeats 2000000

abbrev localD (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := (A.pl p).T.toSubmoduleSystem
abbrev MapAt (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) := (localD A p).Hom (localD B p)
def MeasuredAt (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∃ f : MapAt A B p, ∀ X Y : (localD A p).Sub Unit,
    (B.pl p).T.rel (f.app Unit X) (f.app Unit Y) = (A.pl p).T.rel X Y
def InjectiveAt (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∃ f : MapAt A B p, Function.Injective (f.app Unit)

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes}
theorem natural (f : MapAt A B p) :
    f.app Unit (ker (localD A p) p) = ker (localD B p) p := by
  rw [ker,Hom.app_comap,Hom.app_eq_bot]

theorem forced (h : MeasuredAt A B p) : amount A p = amount B p := by
  obtain ⟨f,m⟩ := h
  have e := m (ker (localD A p) p) ⊥
  rw [natural f,Hom.app_eq_bot] at e
  exact e.symm

theorem trivial_iff : amount A p = 0 ↔ ker (localD A p) p = ⊥ :=
  ⟨fun h => le_bot_iff.mp ((A.pl p).T.strict h),
    fun h => (A.pl p).T.rel_eq_zero_of_le h.le⟩

theorem zero_forward (f : MapAt A B p) (z : amount A p = 0) : amount B p = 0 := by
  apply trivial_iff.mpr
  rw [← natural f,trivial_iff.mp z,Hom.app_eq_bot]

theorem zero_reflect (h : InjectiveAt A B p) (z : amount B p = 0) : amount A p = 0 := by
  obtain ⟨f,m⟩ := h
  apply trivial_iff.mpr
  apply m
  rw [natural f,Hom.app_eq_bot,trivial_iff.mp z]

def clear : Profile := fun _ => ⟨0,le_rfl,zero_le_one⟩
def full : Profile := fun _ => ⟨1,zero_le_one,le_rfl⟩

theorem empty_case (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : amount (realize A clear) p = 0 := by
  rw [measured]; exact ENNReal.ofReal_zero
theorem unit_case (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : amount (realize A full) p = 1 := by
  rw [measured]; exact ENNReal.ofReal_one

theorem no_morphism (z : amount A p = 0) (n : amount B p ≠ 0) :
    IsEmpty (MapAt A B p) ∧ ¬ InjectiveAt B A p :=
  ⟨⟨fun f => n (zero_forward f z)⟩,fun h => n (zero_reflect h z)⟩

theorem distinct (A B : ArithmeticGaussianGeometry) (r s : Profile) (d : r ≠ s) :
    ∃ p, ¬ MeasuredAt (realize A r) (realize B s) p := by
  by_contra! h
  apply d
  funext p
  apply Subtype.ext
  have e := congrArg ENNReal.toReal (forced (h p))
  rwa [measured,measured,ENNReal.toReal_ofReal (r p).2.1,ENNReal.toReal_ofReal (s p).2.1] at e

open Classical in
def opposite (A : ArithmeticGaussianGeometry) : Profile := fun p => if amount A p = 0 then full p else clear p

theorem alternative (ha : Verified A) :
    Verified (realize A (opposite A)) ∧ ∀ p, ¬ InjectiveAt A (realize A (opposite A)) p ∧
      ¬ InjectiveAt (realize A (opposite A)) A p := by
  refine ⟨realized _ ha _,fun p => ?_⟩
  by_cases z : amount A p = 0
  · have h : amount (realize A (opposite A)) p ≠ 0 := by
      simp only [measured,opposite,z,↓reduceIte,full,ENNReal.ofReal_one]
      exact one_ne_zero
    exact ⟨fun k => (no_morphism z h).1.false k.choose,(no_morphism z h).2⟩
  · have h : amount (realize A (opposite A)) p = 0 := by
      simp only [measured,opposite,z,↓reduceIte,clear,ENNReal.ofReal_zero]
    exact ⟨(no_morphism h z).2,fun k => (no_morphism h z).1.false k.choose⟩

#print axioms natural
#print axioms forced
#print axioms no_morphism
#print axioms distinct
#print axioms alternative
end AbsoluteShtuka.Profiles
