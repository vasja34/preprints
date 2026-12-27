module

public import SmithEntropy.Product

@[expose] public section
noncomputable section

/-! How many factors of the gluing index survive? Count pivots on the common zero rows as well as on each side. -/

namespace SmithEntropy

open AddSubgroup Function SmithEntropy.Flag Index
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u w : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

variable [Fintype R]

theorem count_mono {T : Type} [Fintype T] {a b : T → Prop} (h : ∀ j, a j → b j) :
    count a ≤ count b := by
  apply Finset.sum_le_sum
  intro j _
  by_cases e : a j
  · simp [e,h j e]
  · simp [e]

theorem start_rank :
    Module.finrank ℚ (space u v 0) = count u := by
  have e : chosen u v 0 = Sum.inl '' {j | u j} := by
    ext (j|i) <;> simp [chosen]
  rw [rank_chosen _ _ (Nat.zero_le _),Set.toFinset_card,←Nat.card_eq_fintype_card,count_eq]
  change (chosen u v 0).ncard = _
  rw [e, Set.ncard_image_of_injective _ Sum.inl_injective]
  rfl

theorem count_active (h : complete u v) :
    count (active u v) + count u = Fintype.card R := by
  let d (k : ℕ) : ℤ := Module.finrank ℚ (space u v k)
  have e (i : Fin n) : (↑(if active u v i then 1 else (0:ℕ)) : ℤ) = d (i.val+1) - d i.val := by
    dsimp [d]; rw [gain,Nat.cast_add];ring
  zify
  rw [count,Nat.cast_sum]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun k => d (k+1) - d k),Finset.sum_range_sub]
  dsimp only [d]
  rw [h,finrank_top,Module.finrank_pi,start_rank];ring

def onlyL := count (fun j => u j ∧ ¬w j)
def onlyR := count (fun j => w j ∧ ¬u j)

omit [DecidableEq R] in
theorem count_decompose : count u + zeros u w + onlyR u w = Fintype.card R := by
  unfold zeros onlyR count
  rw [← Finset.sum_add_distrib,←Finset.sum_add_distrib]
  trans ∑ _ : R, (1:ℕ)
  · apply Finset.sum_congr rfl
    intro j _
    by_cases l : u j <;> by_cases r : w j <;> simp [l,r,filled]
  · simp

theorem overlap_bounds (h : Full u w v) :
    zeros u w ≤ joints u w v ∧ joints u w v ≤ zeros u w + min (onlyL u w) (onlyR u w) := by
  have top := full_of_more u v (w := filled u w) (fun _ a => .inl a) h.1
  have co := count_active (filled u w) v top
  have ze := count_compl (filled u w)
  have lo : count (active (filled u w) v) ≤ joints u w v := by
    apply count_mono
    intro i hi
    exact ⟨lift_active u v (fun _ a => .inl a) i hi,lift_active w v (fun _ b => .inr b) i hi⟩
  have a := count_active u v h.1
  have b := count_active w v h.2
  have l : joints u w v ≤ count (active u v) := count_mono fun _ h => h.1
  have r : joints u w v ≤ count (active w v) := count_mono fun _ h => h.2
  have c := count_decompose u w
  have d := count_decompose w u
  have eq : zeros w u = zeros u w := by simp [zeros,filled,or_comm]
  rw [eq] at d
  change count w + zeros u w + onlyL u w = _ at d
  change count (filled u w) + zeros u w = _ at ze
  omega

end SmithEntropy
