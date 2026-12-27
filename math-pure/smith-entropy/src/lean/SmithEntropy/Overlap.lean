module

public import SmithEntropy.Columns

@[expose] public section
noncomputable section

/-! In the projection lattice a column costs an extra copy of the defect group exactly when it grows on both sides. -/

namespace SmithEntropy

open AddSubgroup Function SmithEntropy.Flag Index
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u w : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

def both (i : Fin n) : Prop := active u v i ∧ active w v i

namespace Gluing
variable (g : Gluing I J G)

def restricted (k : ℕ) := ambientFlag u w v I J k ⊓ g.integral R

def jump (i : Fin n) :=
  (g.restricted u w v i.val ⊔ g.lattice.map (column v I J i)).relIndex
    (g.restricted u w v (i.val+1))

def change (k : ℕ) := (g.integral R).relIndex (ambientFlag u w v I J k)

theorem change_pos [Finite G] [Fintype R] (k : ℕ) : 0 < g.change u w v k := by
  rw [change,integral,relIndex_ker]
  exact Nat.card_pos

theorem both_kernel (i : Fin n) (h : both u w v i) :
    (ambientFlag u w v I J i.val).comap (column v I J i) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  rw [mem_comap,mem_ambient] at ha
  exact (mem_bot ..).mpr (Prod.ext
    (funext fun s => active_kernel u v h.1 (ha.1 s))
    (funext fun t => active_kernel w v h.2 (ha.2 t)))

theorem other_kernel (i : Fin n) (h : ¬ both u w v i) :
    (ambientFlag u w v I J i.val).comap (column v I J i) ⊔ g.lattice = ⊤ := by
  apply top_unique
  rintro ⟨x,y⟩ _
  by_cases l : active u v i
  · have r : ¬ active w v i := fun r => h ⟨l,r⟩
    obtain ⟨b,hb⟩ := g.ontoR (g.left x)
    refine mem_sup.mpr ⟨(0,y-b),?_, (x,b),g.aligned.mpr hb.symm,by simp⟩
    rw [mem_comap,mem_ambient]
    refine ⟨fun s => ?_,fun t => passive w v r ⟨(y-b) t,rfl⟩⟩
    simp [column]
  · obtain ⟨a,ha⟩ := g.ontoL (g.right y)
    refine mem_sup.mpr ⟨(x-a,0),?_, (a,y),g.aligned.mpr ha,by simp⟩
    rw [mem_comap,mem_ambient]
    refine ⟨fun s => passive u v l ⟨(x-a) s,rfl⟩,fun t => ?_⟩
    simp [column]

theorem shift (i : Fin n) :
    ((ambientFlag u w v I J i.val).comap (column v I J i) ⊔ g.lattice).index =
      Nat.card G ^ (if both u w v i then 1 else 0 : ℕ) := by
  split
  · rename_i h; simp [both_kernel u w v i h, g.index]
  · rename_i h; rw [g.other_kernel u w v i h,index_top,pow_zero]

theorem update [Fintype I] [Fintype J] (i : Fin n) :
    g.jump u w v i * g.change u w v (i.val+1) =
      (g.change u w v i.val * Nat.card G ^ (if both u w v i then 1 else 0 : ℕ)) *
        (step u v i ^ Fintype.card I * step w v i ^ Fintype.card J) := by
  have e := Index.square _ _ _ _ _ (in_lattice v g i) (into_next u w v I J i)
  rw [g.shift,split_step] at e
  exact e
end Gluing
end SmithEntropy
