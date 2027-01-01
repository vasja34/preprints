import Klein.Isomorphism

/-! The conjugation and coset readings. We use left actions.
Conjugation by g on the left is conjugation by the inverse element
in the right-action convention. -/
namespace Klein
open MulAction
universe u
variable {G : Type u} [Group G]

def conjugate (g : G) (H : Subgroup G) : Subgroup G :=
  H.comap (MulAut.conj g⁻¹).toMonoidHom

theorem mem_conjugate (g x : G) (H : Subgroup G) :
    x ∈ conjugate g H ↔ g⁻¹ * x * g ∈ H := by
  change (MulAut.conj g⁻¹) x ∈ H ↔ _
  rw [MulAut.conj_apply,inv_inv]

theorem conjugate_one (H : Subgroup G) : conjugate 1 H = H := by
  ext
  simp [mem_conjugate]

theorem conjugate_mul (a b : G) (H : Subgroup G) :
    conjugate (a*b) H = conjugate a (conjugate b H) := by
  ext
  simp only [mem_conjugate,mul_inv_rev,mul_assoc]

def Conjugates (H : Subgroup G) := {J : Subgroup G // ∃ g : G, conjugate g H = J}

namespace Conjugates
variable {H : Subgroup G}

instance : MulAction G (Conjugates H) where
  smul g K := ⟨conjugate g K.val, by
    obtain ⟨a,e⟩ := K.property
    exact ⟨g*a,by rw [conjugate_mul,e]⟩⟩
  one_smul K := Subtype.ext (conjugate_one K.val)
  mul_smul a b K := Subtype.ext (conjugate_mul a b K.val)

def origin (H : Subgroup G) : Conjugates H := ⟨H,1,conjugate_one H⟩

theorem stated_action (g x : G) (J : Conjugates H) :
    x ∈ (g • J).val ↔ g⁻¹ * x * g ∈ J.val := mem_conjugate g x J.val

instance : IsPretransitive G (Conjugates H) := by
  rw [isPretransitive_iff_orbit_eq_univ (origin H), Set.eq_univ_iff_forall]
  rintro ⟨J,g,h⟩
  exact ⟨g,Subtype.ext h⟩

theorem stabilizer_origin (H : Subgroup G) :
    stabilizer G (origin H) = Subgroup.normalizer (H : Set G) := by
  ext g
  rw [mem_stabilizer_iff,Subgroup.mem_normalizer_iff'']
  constructor
  · intro e x
    exact (congrArg (fun J : Conjugates H => x ∈ J.val) e.symm).to_iff.trans
      (stated_action g x (origin H))
  · intro h
    apply Subtype.ext
    change conjugate g H = H
    ext x
    exact (mem_conjugate g x H).trans (h x).symm

theorem coset_equivalent (norm : Subgroup.normalizer (H : Set G) = H) :
    ActionIso G (G ⧸ H) G (Conjugates H) := by
  apply PairIso.action ((1 : G) : G ⧸ H) (origin H)
  rw [stabilizer_quotient,stabilizer_origin,norm]
  exact ⟨MulEquiv.refl _, fun _ => Iff.rfl⟩

end Conjugates
end Klein
