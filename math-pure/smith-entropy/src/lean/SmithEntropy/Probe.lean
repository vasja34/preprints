module

public import SmithEntropy.Torsion
public import SmithEntropy.Product

@[expose] public section
noncomputable section

/-! A full two-column experiment whose first index measures m-torsion. Rows 0,1,2 start with U,W,0 respectively. -/

namespace SmithEntropy.Probe

open SmithEntropy.Flag
open scoped Pointwise
open Submodule

def columns (m : ℕ) : Matrix (Fin 3) (Fin 2) ℤ := !![1,0;1,0;(m:ℤ),1]
def left (r : Fin 3) := r = 0
def right (r : Fin 3) := r = 1

theorem basis0 (m : ℕ) (u : Fin 3 → Prop) {r : Fin 3} (h : u r) :
    col (columns m) (.inl r) ∈ space u (columns m) 0 :=
  Submodule.subset_span ⟨.inl r,h,rfl⟩

theorem first (m : ℕ) (u : Fin 3 → Prop) {j l : Fin 3} (a : j < 2) (b : l < 2)
    (diff : j ≠ l) (h : ∀ i, u i ↔ i = j) (x : Fin 3 → ℤ) :
    x ∈ sat u (columns m) 1 ↔ x 2 = (m:ℤ) * x l := by
  have st : space u (columns m) 1 =
      ℚ ∙ (col (columns m) (.inr 0)) ⊔ space u (columns m) 0 :=
    space_step u _ (0:Fin 2)
  have base : space u (columns m) 0 = ℚ ∙ (col (columns m) (.inl j)) := by
    have e : prior (n:=2) u 0 = {Sum.inl j} := by ext (r|r) <;> simp [prior,h]
    rw [space,e,Set.image_singleton]
  rw [mem_sat,st,base,Submodule.mem_sup]
  constructor
  · rintro ⟨_,hy,_,hz,e⟩
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have a2 := congrFun e 2
    have al := congrFun e l
    rw [axis] at a2 al
    have l2 : (columns m l 0 : ℚ) = 1 := by fin_cases l <;> simp_all [columns]
    have d : (2 : Fin 3) ≠ j := by omega
    simp [col,vector,rat,columns,d] at a2
    simp only [col,rat,vector,Sum.elim_inr, LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,
      Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm diff),smul_eq_mul,mul_zero, add_zero,l2,mul_one] at al
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,←al,Int.cast_natCast,mul_comm, a2]
  · intro eq
    refine ⟨_,Submodule.mem_span_singleton.mpr ⟨(x l:ℚ),rfl⟩,
      _,Submodule.mem_span_singleton.mpr ⟨(x j:ℚ) - (x l:ℚ),rfl⟩,?_⟩
    rw [axis]
    ext r
    fin_cases j <;> fin_cases l <;> simp_all [col,rat,vector,columns] <;>
      fin_cases r <;> simp [eq] <;> ring

theorem finish (m : ℕ) (u : Fin 3 → Prop) {j l : Fin 3} (a : j < 2) (b : l < 2)
    (diff : j ≠ l) (h : ∀ i, u i ↔ i = j) : complete u (columns m) := by
  have st : space u (columns m) 2 = ℚ ∙ (col (columns m) (.inr 1)) ⊔
    (ℚ ∙ (col (columns m) (.inr 0)) ⊔ space u (columns m) 0) := by
    exact (space_step u _ (1:Fin 2)).trans (congrArg _ (space_step u _ (0:Fin 2)))
  apply top_unique
  intro x _
  rw [st,Submodule.mem_sup]
  refine ⟨_,Submodule.mem_span_singleton.mpr ⟨x 2 - m * x l,rfl⟩,_,
    Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨x l,rfl⟩,_,
      Submodule.smul_mem _ (x j - x l) (basis0 m u ((h j).mpr rfl)),rfl⟩,?_⟩
  rw [axis]
  ext r
  fin_cases j <;> fin_cases l <;> simp_all [col,rat,vector,columns] <;>
    fin_cases r <;> simp <;> ring

theorem full (m : ℕ) : Full left right (columns m) :=
  ⟨finish m left (j:=0) (l:=1) (by decide) (by decide) (by decide) (fun _ => Iff.rfl),
   finish m right (j:=1) (l:=0) (by decide) (by decide) (by decide) (fun _ => Iff.rfl)⟩

end SmithEntropy.Probe
