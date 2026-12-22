module

public import UnaryHeights.Construction.Marked
public import UnaryHeights.Construction.Entropy
public import UnaryHeights.Construction.Operators
public import UnaryHeights.Construction.Integral

@[expose] public section

-- Fail the main build if a ready-made arithmetic existence entry point leaks in.

noncomputable section
namespace GaussianModel
open ArithmeticProofFramework RankConstruction.Hull
open RankConstruction (FixedRanks HasSymmetry)

theorem complete_arithmetic :
    FixedRanks omega ∧ (∀ p, Generated omega p ∧ ¬HasSymmetry omega p) ∧
    (∀ p, ∃! _ : Operator (thin p), True) ∧
    (∀ (r : System) (p : Nat.Primes), Generated (model r) p ∧ Profile r p ↔ ∃! f, Strict r p f) :=
  ⟨frobenius, fun p => ⟨generated p,no_symmetry _ p (generated p)⟩,
    fun p => ⟨canonical p,trivial, fun g _ => operator_unique p g⟩, classify⟩

theorem alternatives :
    (∀ s : Mask, FixedRanks (family s) ∧ (family s).toGaussianGeometry = omega.toGaussianGeometry ∧
      (family s).pl = omega.pl ∧
      ∀ p, Nonempty (Operator (select p (s p))) ∧
        (Subsingleton (Operator (select p (s p))) ↔ Generated (family s) p)) ∧
    (∀ s t : Mask, (∀ p, Covers (family s) (family t) p ∧ Covers (family t) (family s) p) ↔ s = t) :=
  ⟨fun s => ⟨family_frobenius s,(common s).1,(common s).2,fun p =>
    ⟨(operator_iff p (s p)).1, (operator_iff p (s p)).2.trans (generated_iff s p).symm⟩⟩, recover⟩

def rotations (s : Mask) (p : Nat.Primes) : Operator (thick p) :=
  pairedOperator p (if s p then Equiv.swap true false else Equiv.refl Bool)

theorem rotations_injective : Function.Injective rotations := by
  intro s t e
  funext p
  have h := congrFun e p
  cases hs : s p <;> cases ht : t p <;> try rfl
  · exact (distinct p (by simpa only [rotations,hs,ht,Bool.false_eq_true,↓reduceIte] using h)).elim
  · exact (distinct p (by simpa only [rotations,hs,ht,Bool.false_eq_true,↓reduceIte] using h.symm)).elim

end GaussianModel
