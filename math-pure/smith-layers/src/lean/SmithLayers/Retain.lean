module

public import SmithLayers.Anchor
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Weighted Matrix
variable {n h : ℕ}

theorem full_minor (b : 3 ≤ n) (x : Fin 3 → ℤ) :
    (modulus n : ℤ) • x ∈ columns (rows n) := by
  let D := (rows n).submatrix id (chosen b)
  have t : columns D ≤ columns (rows n) := Equal.col_le fun i => Equal.col_mem _ (chosen b i)
  apply t
  exact ⟨D.adjugate.mulVec x,by
    rw [mulVecLin_apply,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
    exact congrArg (· • x) (det_anchor b)⟩

theorem recover (b : 3 ≤ n) (x : Fin 3 → ℤ) :
    x ∈ columns (rows n) ↔
      ∃ y, ∀ i, (x i : ZMod (modulus n)) = ((rows n).mulVec y i : ZMod (modulus n)) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,fun _ => rfl⟩
  rintro ⟨y,h⟩
  have d (i) : (modulus n : ℤ) ∣ (x - (rows n).mulVec y) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Pi.sub_apply,Int.cast_sub,h,sub_self]
  choose z hz using d
  have eq : x - (rows n).mulVec y = (modulus n : ℤ) • z := by
    funext i
    simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using hz i
  rw [sub_eq_iff_eq_add.mp eq]
  exact (columns _).add_mem (full_minor b z) ⟨y,rfl⟩

end SmithLayers.Controls
