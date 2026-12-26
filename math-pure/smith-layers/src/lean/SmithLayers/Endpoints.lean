module

public import SmithLayers.Alternating

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

set_option synthInstance.maxSize 256

def atLeft (S : Mid n) : Labels n := index (oppositeSet S)

theorem word_low (S : Mid n) : small n (atLeft S) = make n false S.val := by
  change make n false (lights n \ (lights n \ S.val)) = _
  rw [Finset.sdiff_sdiff_eq_self (mi S).1]

theorem word_high (S : Mid n) : opposite (small n (index S)) = make n true S.val := by
  change opposite (make n false (lights n \ S.val)) = _
  rw [make_flip,Finset.sdiff_sdiff_eq_self (mi S).1]
  rfl

theorem eq_make (w : HeavyWord n) (a : Bool) (S : Mid n) :
    w = make n a S.val ↔ w none = a ∧ S.val = leaves w := by
  constructor
  · rintro rfl
    exact ⟨rfl,(leaves_make _ (mi S).1).symm⟩
  rintro ⟨rfl,e⟩
  rw [e,recover]

theorem first_entry (w : HeavyWord n) (S : Mid n) :
    first (small n) w (atLeft S) = if w none = false ∧ S.val = leaves w then 1 else 0 := by
  simp only [first,Tensor.slice,power_one,Matrix.submatrix_apply,id_eq,Matrix.one_apply,
    word_low,eq_make]

theorem second_entry (w : HeavyWord n) (S : Mid n) :
    second (small n) w (index S) = if w none = true ∧ S.val = leaves w then 1 else 0 := by
  have h := switch (fun _ : Pos n => 1) (small n)
  simp only [Matrix.one_mul] at h
  rw [second,h]
  simp only [Tensor.slice,power_one,Matrix.submatrix_apply,id_eq,Matrix.one_apply,
    Function.comp_apply,word_high,eq_make]

theorem diag_entry (w : HeavyWord n) (S : Mid n) :
    third (small n) w (atLeft S) = if S.val ⊆ leaves w then 1 else 0 := by
  have m : make n false S.val ≤ w ↔ S.val ⊆ leaves w := by
    have b := make_order false (w none) (mi S).1 (T:=leaves w)
    rw [recover] at b
    simpa using b
  rw [third_entry,word_low]
  simp only [m]

def coefficients (u : FreeTags n) (f : Mid n → Labels n) : Labels n → ℤ :=
  ∑ s : Choice u, sign u s • Pi.single (f (word u s)) (1:ℤ)

theorem expand (u : FreeTags n) (f : Mid n → Labels n)
    (A : Matrix (HeavyWord n) (Labels n) ℤ) (w : HeavyWord n) :
    A.mulVec (coefficients u f) w = ∑ s : Choice u, sign u s * A w (f (word u s)) := by
  simp only [coefficients,Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]

theorem as_first (u : FreeTags n) (w : HeavyWord n) :
    (first (small n)).mulVec (coefficients u atLeft) w =
      if w none = false then alt u (leaves w) else 0 := by
  rw [expand,alt_singletons u (leaves_sub w)]
  cases e : w none <;> simp [first_entry,e,mul_ite]

theorem as_second (u : FreeTags n) (w : HeavyWord n) :
    (second (small n)).mulVec (coefficients u index) w =
      if w none = true then alt u (leaves w) else 0 := by
  rw [expand,alt_singletons u (leaves_sub w)]
  cases e : w none <;> simp [second_entry,e,mul_ite]

theorem as_third (u : FreeTags n) (w : HeavyWord n) :
    (third (small n)).mulVec (coefficients u atLeft) w = alt u (leaves w) := by
  rw [expand,alt_zeta]
  simp [diag_entry,mul_ite]

abbrev Kernel (n : ℕ) := ↥(total n).mulVecLin.ker

def relation (u : FreeTags n) : Kernel n := by
  refine ⟨Sum.elim (Sum.elim (coefficients u atLeft) (coefficients u index))
    (-coefficients u atLeft),?_⟩
  change (Matrix.fromCols (Matrix.fromCols (first (small n)) (second (small n)))
    (third (small n))).mulVec _ = 0
  rw [Matrix.fromCols_mulVec,Matrix.fromCols_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr,
    Sum.elim_comp_inl,Sum.elim_comp_inr,Matrix.mulVec_neg]
  funext w
  simp only [Pi.add_apply,Pi.neg_apply,as_first,as_second,as_third,Pi.zero_apply]
  cases w none <;> simp

end SmithLayers.Matching
