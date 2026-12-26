module

public import SmithLayers.Triangular

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

set_option synthInstance.maxSize 256

/-- Read A-coordinates on words having ones at exactly the left endpoints. -/
def read (n : ℕ) : Kernel n →ₗ[ℤ] (FreeTags n → ℤ) :=
  (AddMonoidHom.mk' (fun (x : Kernel n) u => x.val (.inl (.inl (index (endpoint u)))))
    (fun _ _ => rfl)).toIntLinearMap

theorem read_relation (u v : FreeTags n) :
    read n (relation u) v = ∑ s : Choice u,
      if v.val = (oppositeSet (word u s)).val then sign u s else 0 := by
  change coefficients u atLeft (index (endpoint v)) = _
  simp only [coefficients,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  refine sum_congr rfl fun s _ => ?_
  have e : index (endpoint v) = atLeft (word u s) ↔
      v.val = (oppositeSet (word u s)).val := by
    unfold atLeft index
    rw [Sum.inr.injEq,Sum.inl.injEq,←Subtype.val_inj]
    rfl
  simp only [e,mul_ite,mul_one,mul_zero]

theorem leading_coeff (u v : FreeTags n) (p : height u.val ≤ height v.val) :
    read n (relation u) v = if u = v then (-1:ℤ) ^ (n+1) else 0 := by
  rw [read_relation,sum_eq_single (last u)]
  · rw [leading]
    have eq : v.val = (endpoint u).val ↔ u = v := ⟨fun h => Subtype.ext h.symm,
      fun h => by rw [h];rfl⟩
    have e : sign u (last u) = (-1 : ℤ) ^ (n+1) :=
      congrArg ((-1:ℤ)^·) (top_iff.mp u.property).2.2
    simp only [eq,e]
  · intro s _ h
    refine ite_eq_right fun t => ?_
    rw [t] at p
    exact (lower u s h).not_ge p
  simp

theorem leading_square (u : FreeTags n) :
    read n (relation u) u * read n (relation u) u = 1 := by
  rw [leading_coeff u u le_rfl,ite_eq_left rfl,←mul_pow,neg_one_mul,neg_neg,one_pow]

end SmithLayers.Matching
