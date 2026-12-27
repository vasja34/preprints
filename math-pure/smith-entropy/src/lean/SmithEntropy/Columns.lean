module

public import SmithEntropy.Gluing
public import SmithEntropy.Compare

@[expose] public section
noncomputable section

/-! The two row predicates record which axes each input contains. Thus their four truth patterns encode the four permitted subspaces. -/

namespace SmithEntropy

open AddSubgroup Function SmithEntropy.Flag Index
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u w : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

def Full : Prop := complete u v ∧ complete w v

def ambientFlag (I J : Type) (k : ℕ) : AddSubgroup (ArraySpace I J R) :=
  (copies I (sat u v k)).prod (copies J (sat w v k))

theorem mem_ambient {k : ℕ} {a : ArraySpace I J R} :
    a ∈ ambientFlag u w v I J k ↔
      (∀ s, a.1 s ∈ sat u v k) ∧ (∀ t, a.2 t ∈ sat w v k) := by
  rw [ambientFlag,mem_prod,mem_copies,mem_copies]

def column (I J : Type) (i : Fin n) : Ambient I J →+ ArraySpace I J R where
  toFun a := (fun s => axisMap v i (a.1 s),fun t => axisMap v i (a.2 t))
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem split_den (I J : Type) (i : Fin n) :
    ambientFlag u w v I J i.val ⊔ (column v I J i).range =
      (copies I (den u v i)).prod (copies J (den w v i)) := by
  ext x
  rw [mem_sup,mem_prod,mem_copies,mem_copies]
  constructor
  · rintro ⟨y,hy,_,⟨a,rfl⟩,rfl⟩
    obtain ⟨h,k⟩ := (mem_ambient ..).mp hy
    exact ⟨fun s => mem_sup.mpr ⟨_,h s,_,⟨a.1 s,rfl⟩,rfl⟩,
      fun t => mem_sup.mpr ⟨_,k t,_,⟨a.2 t,rfl⟩,rfl⟩⟩
  · rintro ⟨h,k⟩
    have rep {b : R → Prop} {z : R → ℤ} (hz : z ∈ den b v i) :
        ∃ a : ℤ, z - axisMap v i a ∈ sat b v i.val := by
      obtain ⟨y,hy,_,⟨a,rfl⟩,rfl⟩ := mem_sup.mp hz
      exact ⟨a,by simpa⟩
    choose a ha using fun s => rep (h s)
    choose b hb using fun t => rep (k t)
    refine ⟨x-column v I J i (a,b), (mem_ambient ..).mpr ⟨ha,hb⟩, _, ⟨(a,b),rfl⟩,
      sub_add_cancel _ _⟩

theorem into_next (I J : Type) (i : Fin n) :
    ambientFlag u w v I J i.val ⊔ (column v I J i).range ≤ ambientFlag u w v I J (i.val+1) := by
  rw [split_den]
  intro x hx
  rw [mem_prod,mem_copies,mem_copies] at hx
  exact (mem_ambient ..).mpr
    ⟨fun s => step_le u v i (hx.1 s),fun t => step_le w v i (hx.2 t)⟩

theorem split_step (I J : Type) [Fintype I] [Fintype J] (i : Fin n) :
    (ambientFlag u w v I J i.val ⊔ (column v I J i).range).relIndex
      (ambientFlag u w v I J (i.val+1)) =
      step u v i ^ Fintype.card I * step w v i ^ Fintype.card J := by
  rw [split_den,ambientFlag,Index.pair,power,power]
  rfl

theorem in_lattice (g : Gluing I J G) (i : Fin n) :
    g.lattice.map (column v I J i) ≤ g.integral R := by
  rintro _ ⟨a,ha,rfl⟩
  apply (g.integral_iff _).mpr
  intro j
  have e : Gluing.readRow (column v I J i a) j = v j i • a := by
    ext <;> simp [Gluing.readRow,column,axisMap,vector,mul_comm]
  rw [e]; exact g.lattice.zsmul_mem ha _

end SmithEntropy
