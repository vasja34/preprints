module

public import SmithLayers.Slices
public import SmithLayers.Clearing

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

set_option synthInstance.maxSize 256

variable {n : ℕ}

def axis (n : ℕ) := Matrix.fromCols (first (small n)) (second (small n))
def diagLine (n : ℕ) := third (small n)
def project (n : ℕ) := select (central n)
def total (n : ℕ) := Matrix.fromCols (axis n) (diagLine n)

theorem axis_eq (n : ℕ) : axis n = inject (outer n) := by
  have s := switch (fun _ : Pos n => 1) (small n)
  simp only [Matrix.one_mul] at s
  rw [axis,second,s,first,slice,slice,power_one]
  ext i j
  cases j <;> rfl

theorem presented (n : ℕ) : QuotientRows (axis n) (project n) := by
  rw [axis_eq]
  exact quotient_by_rest (labelEquiv n)

theorem section_of_project (n : ℕ) : Retracts (project n).transpose :=
  proj_split ((labelEquiv n).injective.comp Sum.inr_injective)

theorem diagonal_split (n : ℕ) : Retracts (diagLine n) :=
  (single_cuts (small_inj n)).2.2

theorem centre_cold (i : Low n) :
    central n (.inr i) = make n false (lights n \ i.val) := make_flip true i.val

theorem quotient_matrix (n : ℕ) :
    project n * diagLine n = cut n plain := by
  rw [project,diagLine,pick]
  ext i j
  rw [Matrix.submatrix_apply,id_eq,third_entry]
  rcases i with i|i
  · change (if small n j ≤ warm i then (1 : ℤ) else 0) = _
    rcases j with j|j|_|_|j
    · simp [warm,small,shortWord,make_order false true (lo j).1,cut]
    · have h : ¬ (lights n \ j.val) ⊆ i.val := by
        intro t
        have a := card_le_card t
        rw [mid_inv] at a
        have := (lo i).2
        omega
      simp [warm,small,midWord,make_order false true
        (show lights n \ j.val ⊆ lights n from sdiff_subset), h,cut]
    · simp [warm,small,make_order false true (empty_subset (lights n)),cut]
    · simp [warm,small,make_order true true (empty_subset (lights n)),cut]
    cases j
  rw [centre_cold]
  rcases j with j|j|_|_|j
  · simp [small,shortWord,make_order false false (lo j).1,cut]
  · simp [small,midWord,make_order false false (show lights n \ j.val ⊆ lights n from
      sdiff_subset), Finset.sdiff_subset_sdiff_iff_subset (mi j).1 (lo i).1,cut]
  · simp [small,make_order false false (empty_subset (lights n)),cut]
  · simp [small,make_order true false (empty_subset (lights n)),cut]
  cases j

theorem quotient_smith (a : 1 ≤ n) : Smith (project n * diagLine n) (entries n) := by
  rw [quotient_matrix]
  exact cut_smith a

theorem ambient_smith (a : 1 ≤ n) :
    Smith (total n) (padded (Outside n) Empty (entries n)) :=
  padded_total (presented n) (quotient_smith a)

theorem triple_sum (n : ℕ) :
    columns (total n) = columns (first (small n)) ⊔ columns (second (small n)) ⊔
      columns (third (small n)) := by rw [total,axis,sum_columns,sum_columns]; rfl

def ambientIso (n : ℕ) : Coker (total n) ≃+ Coker (cut n plain) := by
  have e := eraseIso (presented n) (section_of_project n) (diagLine n)
  rw [quotient_matrix] at e
  exact e

theorem ambient_rank (a : 1 ≤ n) (K : Type) [Field K] :
    (intMatrixCast K (total n)).rank =
      2 * Fintype.card (Labels n) + (intMatrixCast K (cut n plain)).rank := by
  classical
  rw [field_sum (ambient_smith a).1.reform,field_sum (cut_diagonal a)]
  simp [Outside,padded,Fintype.sum_sum_type,two_mul]
  rfl


end SmithLayers.Tensor
