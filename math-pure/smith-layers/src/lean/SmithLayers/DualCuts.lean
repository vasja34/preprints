module

public import SmithLayers.DefectGroup
public import SmithLayers.Ambient

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral SmithLayers.Tensor
set_option synthInstance.maxSize 256

abbrev cutA (n : ℕ) := (first (small n)).mulVecLin.range
abbrev cutB (n : ℕ) := (second (small n)).mulVecLin.range
abbrev cutC (n : ℕ) := (third (small n)).mulVecLin.range

abbrev DualDefect (n : ℕ) := Triple (cutA n).dualAnnihilator (cutB n).dualAnnihilator
  (cutC n).dualAnnihilator

theorem under_sum {M : Type} [AddCommGroup M] (U V : Lattice M) :
    (U ⊔ V).toAddSubgroup = U.toAddSubgroup ⊔ V.toAddSubgroup := by
  ext x
  rw [Submodule.mem_toAddSubgroup,Submodule.mem_sup,AddSubgroup.mem_sup]
  rfl

theorem separated_submodules {M : Type} [AddCommGroup M] {U V : Lattice M}
    (h : Separated U.toAddSubgroup V.toAddSubgroup) :
    Disjoint U V ∧ Pure (U ⊔ V) := by
  constructor
  · exact Submodule.disjoint_def.mpr (fun x u v => AddSubgroup.disjoint_def.mp h.1 (x:=x) u v)
  unfold Pure
  rw [under_sum]
  exact h.2

theorem actual_sum (n : ℕ) :
    columns (total n) = (cutA n ⊔ cutB n ⊔ cutC n).toAddSubgroup := by
  rw [total,axis,sum_columns,sum_columns,under_sum,under_sum]
  rfl

theorem original_free (n : ℕ) : Module.Free ℤ (Triple (cutA n) (cutB n) (cutC n)) := by
  obtain ⟨_,_,_,ab,ca,_⟩ := weighted_cuts n
  exact free_defect (separated_submodules ab).1 (separated_submodules ca).1.symm

/-- Apply duality to the annihilator triple, keeping the actual tensor embedding. -/
def dual_cuts (n : ℕ) : Perfect (Tor (DualDefect n)) (Tor (Coker (total n))) := by
  obtain ⟨a,b,c,ab,ca,cb⟩ := weighted_cuts n
  unfold Coker
  rw [actual_sum]
  refine recover (retract_primitive a) (retract_primitive b) (retract_primitive c)
    (separated_submodules ab).2 ?_ ?_
  · rw [sup_comm];exact (separated_submodules ca).2
  rw [sup_comm];exact (separated_submodules cb).2

theorem no_half {M : Type} [AddCommGroup M] (x : M) :
    ¬∃ f : Module.Dual ℤ M, f ((2 : ℤ) • x) = 1 := by
  rintro ⟨f,h⟩
  rw [map_smul,smul_eq_mul] at h
  omega

theorem lines_fail {M : Type} [AddCommGroup M] (x y : M) :
    ¬∃ f : Module.Dual ℤ M, f x = 1 ∧ f (x + (2 : ℤ) • y) = 0 := by
  rintro ⟨f,h,s⟩
  rw [map_add,map_smul,smul_eq_mul] at s
  omega

end SmithLayers.Duality
