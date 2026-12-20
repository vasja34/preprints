module

public import AbsoluteShtuka.Profiles.FreeProfiles

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Realization
open scoped ENNReal
set_option maxHeartbeats 2400000
variable {A : ArithmeticGaussianGeometry}

def left := realize Ω clear
def right := realize Ω full

/-- Keep the unchanged projections explicit. Comparing both realizations
    directly can unfold their entire, unrelated local profiles in the kernel. -/
theorem retained (X : ArithmeticGaussianGeometry) (r : Profile) :
    (realize X r).toGaussianGeometry = X.toGaussianGeometry ∧ (realize X r).res = X.res :=
  ⟨rfl, rfl⟩

theorem counterexample :
    Verified left ∧ Verified right ∧
    left.toGaussianGeometry = right.toGaussianGeometry ∧ left.res = right.res ∧
    ∀ p, amount left p = 0 ∧ amount right p = 1 ∧
      IsEmpty (MapAt left right p) ∧ ¬ InjectiveAt right left p :=
  ⟨realized _ verified _, realized _ verified _,
    (retained Ω clear).1.trans (retained Ω full).1.symm,
    (retained Ω clear).2.trans (retained Ω full).2.symm,
    fun p => ⟨empty_case Ω p, unit_case Ω p,
      no_morphism (empty_case Ω p) ((unit_case Ω p).trans_ne one_ne_zero)⟩⟩

theorem against_original :
    Verified Ω ∧ Verified (realize Ω (opposite Ω)) ∧
    ∀ p, ¬ InjectiveAt Ω (realize Ω (opposite Ω)) p ∧ ¬ InjectiveAt (realize Ω (opposite Ω)) Ω p :=
  ⟨verified,alternative verified⟩

def Strong : Prop :=
  ∀ A B : ArithmeticGaussianGeometry, Verified A → Verified B →
    ∀ p, ∃ f : MapAt A B p, ∀ i [Fintype i], Function.Bijective (f.app i)

theorem not_strong : ¬ Strong := by
  intro h
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨f,_⟩ := h left right counterexample.1 counterexample.2.1 p
  exact (counterexample.2.2.2.2 p).2.2.1.false f

theorem spectrum (ha : Verified A) :
    (∀ r : Profile, Verified (realize A r) ∧ ∀ p,
      amount (realize A r) p = ENNReal.ofReal (r p).val) ∧
    (∀ r : Profile, Verified (regularModel A r) ∧ ∀ p,
      Regular (regularModel A r) p ∧ width (regularModel A r) p = 1 + ENNReal.ofReal (r p).val) ∧
    ∀ r s : Profile, r ≠ s →
      (∃ p, ¬ MeasuredAt (realize A r) (realize A s) p) ∧
      (∃ p, ¬ MeasuredAt (regularModel A r) (regularModel A s) p) :=
  ⟨fun r => ⟨realized A ha r,fun p => measured A p r⟩,
    fun r => ⟨Family.verified (freeFamily A r) ha,fun p => widths A p r⟩,
    fun r s d => ⟨distinct A A r s d,free_distinct A A r s d⟩⟩

theorem outside {p : Nat.Primes} (h : amount A p ≠ 0) :
    ker (localD A p) p ∉ (A.pl p).T.C Unit := by
  intro m
  have e := no_inner_kernel A p _ m
  rw [inf_idem] at e
  exact h (trivial_iff.mpr e)

#print axioms counterexample
#print axioms against_original
#print axioms Strong
#print axioms not_strong
#print axioms spectrum
#print axioms outside
end AbsoluteShtuka.Profiles
