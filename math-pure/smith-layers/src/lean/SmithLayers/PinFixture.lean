module

public import SmithLayers.ObservePins

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

namespace Fixture

abbrev Space := ℤ × ℤ × ℤ

def eqn (a b c : ℤ) : Space →+ ℤ :=
  AddMonoidHom.mk' (fun v => a*v.1+b*v.2.1+c*v.2.2)
    (by intro u v; simp [mul_add];abel)

def A := (eqn 0 0 1).ker
def B := (eqn 0 1 0).ker
def C (q : ℕ) := (eqn (-(q:ℤ)) 1 (-1)).ker

theorem a_iff (v : Space) : v ∈ A ↔ v.2.2 = 0 := by simp [A,eqn]
theorem b_iff (v : Space) : v ∈ B ↔ v.2.1 = 0 := by simp [B,eqn]
theorem c_iff (v : Space) (q : ℕ) :
    v ∈ C q ↔ v.2.1 = q*v.1+v.2.2 := by
  simp [C,eqn]
  omega

theorem frames (v : Space) (q : ℕ) :
    (v ∈ A ↔ ∃ x y, v = (x,y,0)) ∧
    (v ∈ B ↔ ∃ x z, v = (x,0,z)) ∧
    (v ∈ C q ↔ ∃ x z, v = (x,(q:ℤ)*x+z,z)) := by
  rcases v with ⟨x,y,z⟩
  simp [a_iff,b_iff,c_iff]

theorem intersections (v : Space) (q : ℕ) :
    (v ∈ A ⊓ B ↔ ∃ x, v = (x,0,0)) ∧
    (v ∈ A ⊓ C q ↔ ∃ x, v = (x,(q:ℤ)*x,0)) := by
  rcases v with ⟨x,y,z⟩
  simp [a_iff,b_iff,c_iff]
  grind

theorem all (q : ℕ) : B ⊔ C q = ⊤ := by
  apply top_unique
  rintro ⟨x,y,z⟩ _
  exact AddSubgroup.mem_sup.mpr ⟨(x,0,z-y),(b_iff _).mpr rfl,(0,y,y),(c_iff _ _).mpr
    (by simp),by simp⟩

theorem lower (q : ℕ) : domain A B (C q) = A := by rw [domain,all,inf_top_eq]

def second (q : ℕ) : domain A B (C q) →+ ZMod q :=
  AddMonoidHom.mk' (fun v => (v.val.2.1 : ZMod q)) (fun _ _ => Int.cast_add _ _)

theorem ker_second (q : ℕ) (v : domain A B (C q)) :
    v ∈ old A B (C q) ↔ second q v = 0 := by
  change v.val ∈ (A ⊓ B) ⊔ (A ⊓ C q) ↔ (v.val.2.1 : ZMod q) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    obtain ⟨w,m,t,l,z⟩ := AddSubgroup.mem_sup.mp h
    obtain ⟨x,rfl⟩ := (intersections w q).1.mp m
    obtain ⟨y,rfl⟩ := (intersections t q).2.mp l
    exact ⟨y,by rw [←z];simp⟩
  rintro ⟨x,e⟩
  have t := (a_iff v.val).mp v.property.1
  refine AddSubgroup.mem_sup.mpr ⟨(v.val.1-x,0,0),(intersections _ q).1.mpr ⟨_,rfl⟩,
    (x,(q:ℤ)*x,0),(intersections _ q).2.mpr ⟨_,rfl⟩,?_⟩
  ext <;> simp [e,t]

def cyclic (q : ℕ) : Defect A B (C q) ≃+ ZMod q := by
  refine Integral.iso_quot _ _ ?_ (ker_second q)
  intro z
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z
  exact ⟨⟨(0,x,0),by rw [lower];exact (a_iff _).mpr rfl⟩,rfl⟩

theorem predicted (q : ℕ) [NeZero q] {n : ℕ} (p : Chain n) :
    index A B (C q) p = (p.a (Fin.last n)).gcd q := by
  rw [index_eq,Nat.card_congr (transportMod (cyclic q) _).toEquiv,mod_cyclic]

theorem examples :
    index A B (C 9) (consecutive 2) = 3 ∧ index A B (C 9) (consecutive 3) = 1 := by
  rw [predicted,predicted]
  decide

end Fixture

end SmithLayers.Pins
