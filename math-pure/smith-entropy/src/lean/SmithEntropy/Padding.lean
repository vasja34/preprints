module

public import SmithEntropy.Counts
public import SmithEntropy.Transport

@[expose] public section
noncomputable section

/-! Restore the column labels and remove the filled axes. These identity columns carry no cost. -/

namespace SmithEntropy.Flag.Order

open Module Submodule Function
variable {R : Type} [DecidableEq R] {n : ℕ}
variable [Fintype R] {u : R → Prop} {v : Matrix R (Fin n) ℤ}
open scoped Classical
variable (o : Order u v)

def weight (j : R) : Label R n → ℝ :=
  extend o.list (Matching.marginal (o.block u v) j) (fun _ => 0)

def plan : Matrix R (Fin n) ℝ := Matrix.of fun j i => o.weight j (.inr i)

theorem inside (j i : R) : o.weight j (o.list i) = Matching.marginal (o.block u v) j i :=
  o.inj.extend_apply _ _ i

theorem outside {i : Label R n} (hi : i ∉ Set.range o.list) (j : R) :
    o.weight j i = 0 := extend_apply' _ _ _ hi

theorem allowed (j : R) (i : Label R n) (e : vector v i j = 0) :
    o.weight j i = 0 := by
  by_cases h : i ∈ Set.range o.list
  · obtain ⟨k,rfl⟩ := h
    rw [o.inside]
    exact Matching.supported _ j k e
  exact o.outside h j

theorem possible (j : R) (i : Fin n) (e : v j i = 0) : o.plan j i = 0 :=
  o.allowed j (.inr i) e

theorem nonnegative (j : R) (i : Fin n) : 0 ≤ o.plan j i := by
  change 0 ≤ o.weight j (.inr i)
  by_cases h : Sum.inr i ∈ Set.range o.list
  · obtain ⟨k,hk⟩ := h
    rw [←hk,o.inside]
    exact Matching.marg_nonneg _ _ _
  exact le_of_eq (o.outside h j).symm

theorem column (h : complete u v) (i : Label R n) :
    ∑ j, o.weight j i = if i ∈ chosen u v n then 1 else 0 := by
  rw [← o.all]
  split
  · rename_i hi
    obtain ⟨k,rfl⟩ := hi
    simp_rw [inside]
    exact Matching.column _ (o.nonsingular h) k
  · rename_i hi; simp [o.outside hi]

theorem gain_column (h : complete u v) (i : Fin n) :
    ∑ j, o.plan j i = if active u v i then 1 else 0 := by
  change ∑ j, o.weight j (.inr i) = _
  rw [column o h]
  simp [chosen]

theorem identity (h : complete u v) (j l : R) :
    o.weight j (.inl l) = if j = l ∧ u j then 1 else 0 := by
  have off (r : R) (k : r ≠ l) : o.weight r (.inl l) = 0 := by
    apply o.allowed
    simp [vector,k]
  by_cases e : j = l
  · subst l
    have m := o.column h (.inl j)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun r _ => off r)] at m
    simpa [chosen] using m
  · simp [e,off j e]

theorem pad_sum (f : Label R n → ℝ → ℝ) (hz : ∀ i, f i 0 = 0) (j : R) :
    ∑ i, f i (o.weight j i) =
      ∑ i, f (o.list i) (Matching.marginal (o.block u v) j i) := by
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image o.list))
       (fun i _ hi => by
          have e : i ∉ Set.range o.list := by simpa using hi
          rw [o.outside e,hz]),Finset.sum_image o.inj.injOn]
  simp_rw [o.inside]

theorem row (h : complete u v) (j : R) :
    ∑ i, o.plan j i = if u j then 0 else 1 := by
  have a := o.pad_sum (fun _ t => t) (fun _ => rfl) j
  rw [Fintype.sum_sum_type,Matching.row _ (o.nonsingular h)] at a
  change ∑ i, o.weight j (.inr i) = _
  simp_rw [o.identity h] at a
  by_cases e : u j <;> simp [e] at a ⊢ <;> linarith

theorem cost (h : complete u v) :
    Real.log (↑(∏ i, step u v i) : ℝ) ≤ ∑ j, ∑ i, term (v j i) (o.plan j i) := by
  rw [o.det_product h,show (↑(o.block u v).det.natAbs : ℝ) = |((o.block u v).det : ℝ)| by
       rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
  apply (Matching.entropy_bound _ (o.nonsingular h)).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  have a := o.pad_sum (fun i t => term (vector v i j) t) (fun _ => term_zero _) j
  change (∑ i, term (vector v (o.list i) j) (Matching.marginal (o.block u v) j i)) = _
  rw [←a,Fintype.sum_sum_type]
  have z (l : R) : term (vector v (.inl l) j) (o.weight j (.inl l)) = 0 := by
    rw [o.identity h]
    split
    · rename_i e; rw [e.1];simp [vector,term]
    · exact term_zero _
  simp_rw [z]
  rw [Finset.sum_const_zero,zero_add]; rfl

end SmithEntropy.Flag.Order
