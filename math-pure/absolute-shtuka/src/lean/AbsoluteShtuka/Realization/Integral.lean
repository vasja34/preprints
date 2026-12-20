module

public import Mathlib

@[expose] public section


/-! Integral carriers of systems of reductions, prior to motivic realization. -/
noncomputable section
namespace AbsoluteShtuka.Ranks
open Function

abbrev Prime := Nat.Primes
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable (R : Prime → Type) [∀ q, AddCommGroup (R q)]
  [∀ q, Module (ZMod q.val) (R q)]

def restricted : AddSubgroup (∀ q, R q) where
  carrier := {x | {q | x q ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine (Set.Finite.union ha hb).subset ?_
    intro i hi
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  neg_mem' := by
    intro a ha
    change {q | -a q ≠ 0}.Finite
    simpa using (show {q | a q ≠ 0}.Finite from ha)

abbrev Carrier (V : Type) := V × restricted R
variable {R}

def residue (p : Prime) : Carrier R W →+ R p :=
  (Pi.evalAddMonoidHom R p).comp ((restricted R).subtype.comp (AddMonoidHom.snd _ _))

omit [Module ℚ W] in
omit [∀ q, Module (ZMod q.val) (R q)] in
theorem residue_onto (p : Prime) : Surjective (residue (W := W) (R := R) p) := by
  classical
  intro x
  have h : {q | (Pi.single p x : ∀ q, R q) q ≠ 0}.Finite := by
    refine (Set.finite_singleton p).subset ?_
    intro q hq
    by_contra he
    exact hq (Pi.single_eq_of_ne he _)
  exact ⟨(0, ⟨Pi.single p x, h⟩), Pi.single_eq_same _ _⟩

theorem killed (p : Prime) (x : R p) : p.val • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p.val), ZMod.natCast_self, zero_smul]

theorem div_away (p q : Prime) (h : q ≠ p) (x : R q) :
    ∃ y : R q, p.val • y = x ∧ (x = 0 → y = 0) := by
  have : Fact q.val.Prime := ⟨q.property⟩
  have hp : (p.val : ZMod q.val) ≠ 0 := by
    intro hz
    have d := (ZMod.natCast_eq_zero_iff p.val q.val).mp hz
    exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp d))
  refine ⟨(p.val : ZMod q.val)⁻¹ • x, ?_, fun e => by rw [e, smul_zero]⟩
  rw [← Nat.cast_smul_eq_nsmul (ZMod q.val), smul_smul, mul_inv_cancel₀ hp, one_smul]

theorem residue_kernel (p : Prime) (a : Carrier R W) :
    residue p a = 0 ↔ ∃ b : Carrier R W, p.val • b = a := by
  constructor
  · intro h
    have ex : ∀ q, ∃ y : R q, p.val • y = a.2.val q ∧ (a.2.val q = 0 → y = 0) := by
      intro q
      by_cases e : q = p
      · subst q
        exact ⟨0, by rw [smul_zero]; exact h.symm, fun _ => rfl⟩
      exact div_away p q e _
    choose y hy hz using ex
    have fin : {q | y q ≠ 0}.Finite :=
      Set.Finite.subset a.2.property fun q hq he => hq (hz q he)
    refine ⟨((p.val : ℚ)⁻¹ • a.1, ⟨y, fin⟩), Prod.ext ?_ (Subtype.ext (funext hy))⟩
    change p.val • ((p.val : ℚ)⁻¹ • a.1) = a.1
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.property.ne_zero), one_smul]
  · rintro ⟨b, rfl⟩
    rw [map_nsmul, killed]

theorem support_torsion (r : restricted R) :
    ∃ n : ℕ, n ≠ 0 ∧ n • r = 0 := by
  classical
  let t := (show {q | r.val q ≠ 0}.Finite from r.property).toFinset
  refine ⟨∏ q ∈ t, q.val, Finset.prod_ne_zero_iff.mpr (fun q _ => q.property.ne_zero), ?_⟩
  apply Subtype.ext
  funext q
  change (∏ j ∈ t, j.val) • r.val q = 0
  by_cases h : r.val q = 0
  · rw [h, smul_zero]
  have hq : q ∈ t := by simpa [t, Set.mem_ofPred_eq] using h
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j : Prime => j.val) hq
  rw [hm, mul_comm, mul_smul, killed, smul_zero]

theorem rational_kernel (a : Carrier R W) :
    a.1 = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ n • a = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, e⟩ := support_torsion a.2
    exact ⟨n, hn, Prod.ext (show n • a.1 = 0 by rw [h, smul_zero]) e⟩
  · rintro ⟨n, hn, e⟩
    have h : n • a.1 = 0 := congrArg Prod.fst e
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at h
    exact h.resolve_left (Nat.cast_ne_zero.mpr hn)

-- A sign change on all residues detects exactly the split gluing class.
omit [Module ℚ W] in
theorem sign_rigidity {D : Type} [AddCommGroup D] [Module ℚ D]
    (c : W →+ D) (fixed : ∀ x, c x = -c x) : c = 0 := by
  ext x
  have h : (2 : ℚ) • c x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (fixed x)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

#print axioms residue_onto
#print axioms killed
#print axioms div_away
#print axioms residue_kernel
#print axioms support_torsion
#print axioms rational_kernel
#print axioms sign_rigidity
end AbsoluteShtuka.Ranks
