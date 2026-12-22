module

public import UnaryHeights.Comparison.Shadow
public import UnaryHeights.Realization.Absolute

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework IntegralRealization.Balance
open StreamModel (VectorFrobenius)
open RankConstruction.Hull (Generated)

abbrev omega := IntegralRealization.absolute
abbrev other := StreamModel.Carriers.larger

theorem normalized (p : Nat.Primes) : NormAt omega p := fun x b =>
  congrArg ((StreamModel.forward p).app Unit) (GaussianModel.all_steps p x b)
theorem normalized_other (p : Nat.Primes) : NormAt other p := fun x b =>
  congrArg ((StreamModel.Carriers.forward p).app Unit) (normalized p x b)

def Certified (A : ArithmeticGaussianGeometry) : Prop :=
  IntegralRealization.Arithmetic (IntegralRealization.forget A) ∧ Entire A ∧
  ∀ p, NormAt A p ∧ Generated A p ∧ VectorFrobenius A p ∧
    (∃! f, IntegralRealization.LiftLaw A p f)

theorem certified : Certified omega := by
  obtain ⟨d,h,j,u,-⟩ := IntegralRealization.absolute_verified
  exact ⟨d,⟨h,fun p => generated_core (j p).1 (normalized p)⟩,
    fun p => ⟨normalized p,(j p).1,(j p).2.1,u p⟩⟩

theorem certified_other : Certified other := by
  obtain ⟨d,h,j⟩ := IntegralRealization.alternative
  exact ⟨d,⟨h,fun p => generated_core (j p).1 (normalized_other p)⟩,
    fun p => ⟨normalized_other p,(j p).1,(j p).2.1,IntegralRealization.lift_unique other p⟩⟩

-- Closed proof, including a universal property over the class determined by
-- observable comparisons. No shtuka or external existence premise as an input.
theorem constructed :
    ∃ A : ArithmeticGaussianGeometry, Certified A ∧
      (∀ B : ArithmeticGaussianGeometry, Entire B → (Spectrum A B ↔ ∃! u, Global A B u)) ∧
      (∀ B : ArithmeticGaussianGeometry, ∀ u v, Compatible A B u → Compatible A B v → u = v) := by
  refine ⟨omega,certified,fun _ b => global_iff certified.2.1 b,?_⟩
  exact fun _ _ _ a b => unique certified.2.1.2 a b

theorem two :
    Certified omega ∧ Certified other ∧ (∃! u, Global omega other u) ∧
      ∀ p, ∀ f : (omega.res p).M.W → (other.res p).M.W, ¬ Function.Surjective f := by
  have same : Spectrum omega other := fun _ _ _ => id
  exact ⟨certified,certified_other,(global_iff certified.2.1 certified_other.2.1).mp same,
    fun p => (IntegralRealization.alternative.2.2 p).2.2.2.2⟩

theorem no_vector_but_frobenius (p : Nat.Primes) :
    (∀ f : (omega.res p).M.W → (other.res p).M.W, ¬ Function.Surjective f) ∧
    ∃ u : Family omega other, Global omega other u ∧
      ∀ (a : Twist omega p (fun x => x ^ p.val)) (b : Twist other p (fun x => x ^ p.val))
        (i : Type) [Fintype i] (U : Layer omega p i),
        (u.2 p).app i (a.run i U) = b.run i ((u.2 p).app i U) := by
  obtain ⟨u,k,-⟩ := two.2.2.1
  exact ⟨two.2.2.2 p,u,k,fun a b _ _ U => intertwines (certified.2.1.2 p) (k.1.2 p) a b U⟩

theorem twist_exists {A : ArithmeticGaussianGeometry} (p : Nat.Primes) (h : Certified A) :
    Nonempty (Twist A p (fun x => x ^ p.val)) := by
  obtain ⟨_,_,_,_,g,_,r,m,_⟩ := (h.2.2 p).2.2.1
  exact ⟨⟨g,r,m⟩⟩

end RankComparison
