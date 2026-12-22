module

public import UnaryHeights.Construction.Assembly

@[expose] public section

noncomputable section
namespace GaussianModel
open ArithmeticProofFramework
open RankConstruction (Carrier restricted residue Prime residue_onto residue_kernel rational_kernel killed)
section IntegralCarrier
variable {ι : Type} [Fintype ι] (S : omega.M.Sub ι)
abbrev residueSpace (p : Prime) := ↥(omega.red p S).val
abbrev integralCarrier := Carrier (residueSpace S) (↥S.val)

abbrev modAction (p : Prime) : Module (ZMod p.val) (residueSpace S p) :=
  Module.compHom _ (ZMod.castHom (dvd_refl p.val) (AlgebraicClosureZMod p))

theorem reductions (p : Prime) :
    Function.Surjective (residue (W := ↥S.val) (R := residueSpace S) p) ∧
    ∀ a : integralCarrier S, residue p a = 0 ↔ ∃ b : integralCarrier S, p.val • b = a := by
  let : ∀ l : Prime, Module (ZMod l.val) (residueSpace S l) := modAction S
  exact ⟨residue_onto p, residue_kernel p⟩

theorem rational (a : integralCarrier S) : a.1 = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ n • a = 0 := by
  let : ∀ l : Prime, Module (ZMod l.val) (residueSpace S l) := modAction S
  exact rational_kernel a

-- Every ordinary residue also occurs once as p-torsion.
theorem tor (p : Prime) (x : residueSpace S p) :
    ∃! a : integralCarrier S, p.val • a = 0 ∧ residue p a = x := by
  classical
  let : ∀ l : Prime, Module (ZMod l.val) (residueSpace S l) := modAction S
  let y : ∀ q, residueSpace S q := Pi.single p x
  have fin : {q | y q ≠ 0}.Finite := by
    refine (Set.finite_singleton p).subset ?_
    intro q h
    exact of_not_not fun ne => h (Pi.single_eq_of_ne ne _)
  let a : integralCarrier S := (0,⟨y,fin⟩)
  have atp : residue p a = x := Pi.single_eq_same _ _
  have ha : p.val • a = 0 := by
    refine Prod.ext (smul_zero _) (Subtype.ext (funext fun q => ?_))
    change p.val • y q = 0
    by_cases h : q = p
    · subst q
      exact killed p _
    · rw [show y q = 0 from Pi.single_eq_of_ne h _, smul_zero]
  refine ⟨a, ⟨ha,atp⟩, ?_⟩
  rintro b ⟨hb,hx⟩
  refine Prod.ext ((rational S b).mpr ⟨p.val,p.property.ne_zero,hb⟩) (Subtype.ext (funext fun q => ?_))
  by_cases e : q = p
  · subst q
    exact hx.trans atp.symm
  have hp : (p.val : ZMod q.val) ≠ 0 := by
    intro hz
    have d := (ZMod.natCast_eq_zero_iff p.val q.val).mp hz
    exact e (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp d))
  have hz : p.val • residue q b = 0 := by rw [← map_nsmul, hb, map_zero]
  have : Fact q.val.Prime := ⟨q.property⟩
  rw [← Nat.cast_smul_eq_nsmul (ZMod q.val), smul_eq_zero] at hz
  exact (hz.resolve_left hp).trans (Pi.single_eq_of_ne e x).symm
end IntegralCarrier

end GaussianModel
