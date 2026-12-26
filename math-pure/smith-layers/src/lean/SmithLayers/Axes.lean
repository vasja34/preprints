module

public import SmithLayers.Cones

@[expose] public section

noncomputable section
namespace SmithLayers.Equal

open Finset SmithLayers.Integral SmithLayers.Tensor
variable {a b c d e n j k m : ℕ} {T : Mask}
open Matrix

theorem col_mem {B E : Type} [Fintype B] (M : Matrix E B ℤ) (i : B) :
    M.col i ∈ columns M := by
  classical
  refine ⟨Pi.single i 1,?_⟩
  rw [mulVecLin_apply,mulVec_single,MulOpposite.op_one,one_smul]

theorem col_le {B E : Type} [Fintype B] {H : AddSubgroup (E → ℤ)} {M : Matrix E B ℤ}
    (h : ∀ i, M.col i ∈ H) : columns M ≤ H := by
  rintro f ⟨x,rfl⟩
  rw [mulVecLin_apply,mulVec_eq_sum]
  apply H.sum_mem
  intro i _
  have e : MulOpposite.op (x i) • M.transpose i = x i • M.col i := by
    funext j
    simp [col,mul_comm]
  rw [e]
  exact H.zsmul_mem (h i) _

abbrev Small (n a : ℕ) := {w : Word (Sites n) // (marks w).card ≤ a}
abbrev labels (n a : ℕ) : Small n a → Word (Sites n) := Subtype.val

theorem lower (n a : ℕ) : Down (labels n a) :=
  fun i x h => ⟨⟨x,(card_le_card (marks_mono h)).trans i.property⟩,rfl⟩

theorem first_col (i : Small n a) :
    (first (labels n a)).col i = Pi.single i.val (1:ℤ) := by
  funext w
  simp [col,first,Tensor.slice,power_one,Matrix.one_apply,Pi.single_apply,labels]

theorem second_col (i : Small n b) :
    (second (labels n b)).col i = Pi.single (opposite i.val) (1:ℤ) := by
  have e := switch (fun _ => 1) (labels n b)
  simp only [one_mul] at e
  unfold second
  rw [e]
  funext w
  simp [col,Tensor.slice,power_one,Matrix.one_apply,Pi.single_apply,labels]

theorem third_col (i : Small n c) :
    (third (labels n c)).col i = cone n (marks i.val) := by
  funext w
  have e := bits_order (T:=marks w) (marks_sub i.val)
  rw [bits_read,bits_read] at e
  simp [col,third_entry,labels,e,cone]

def axes (n a b : ℕ) :=
  columns (first (labels n a)) ⊔ columns (second (labels n b))

def cuts (n a b c : ℕ) :=
  axes n a b ⊔ columns (third (labels n c))

theorem axes_zero {f : Vector n} (h : ∀ R, middle n a b R → f (bits R) = 0) :
    f ∈ axes n a b := by
  have e : f = ∑ w, f w • Pi.single w (1:ℤ) := by
    funext w
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [e]
  refine AddSubgroup.sum_mem _ fun w _ => ?_
  by_cases s : (marks w).card ≤ a
  · have l := col_mem (first (labels n a)) ⟨w,s⟩
    rw [first_col] at l
    exact AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ l _)
  by_cases t : (marks (opposite w)).card ≤ b
  · have l := col_mem (second (labels n b)) ⟨opposite w,t⟩
    rw [second_col] at l
    simp only [opposite_twice] at l
    exact AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ l _)
  rw [flip_marks,card_sdiff_of_subset (marks_sub w),card_range] at t
  have l := h (marks w) ⟨marks_sub w,lt_of_not_ge s,lt_of_not_ge t⟩
  rw [bits_read] at l
  rw [l,zero_smul]
  exact AddSubgroup.zero_mem _

theorem support_mem {w : Word (Sites n)} (s : ¬ middle n a b (marks w)) :
    Pi.single w (1:ℤ) ∈ bands n a b c := by
  refine ⟨0,fun R r => ?_⟩
  have e : bits R ≠ w := by
    rintro rfl
    rw [read_bits r.1] at s
    exact s r
  simp [e,synth,evaluated,testSum,value]

theorem cuts_eq (n : ℕ) (s : c ≤ a) (t : c ≤ b) :
    cuts n a b c = bands n a b c := by
  apply le_antisymm
  · refine sup_le (sup_le (col_le ?_) (col_le ?_)) (col_le ?_)
    · intro i
      rw [first_col]
      exact support_mem fun h => not_lt_of_ge i.property h.2.1
    · intro i
      rw [second_col]
      apply support_mem
      intro h
      have d := h.2.2
      rw [flip_marks,card_sdiff_of_subset (marks_sub i.val),card_range] at d
      have := i.property
      omega
    intro i
    rw [third_col]
    exact cone_mem (marks_sub i.val) i.property s t
  rintro f ⟨x,h⟩
  have l : f - build n c x ∈ axes n a b := by
    refine axes_zero fun R r => ?_
    rw [Pi.sub_apply,build_apply,read_bits r.1,h R r,sub_self]
  have g : build n c x ∈ columns (third (labels n c)) := by
    refine build_mem x fun T p k => ?_
    have e := col_mem (third (labels n c)) ⟨bits T,by rw [read_bits p];exact k⟩
    rw [third_col] at e
    change cone n (marks (bits T)) ∈ _ at e
    rw [read_bits p] at e
    exact e
  exact AddSubgroup.mem_sup.mpr ⟨_,l,_,g,sub_add_cancel f _⟩

end SmithLayers.Equal
