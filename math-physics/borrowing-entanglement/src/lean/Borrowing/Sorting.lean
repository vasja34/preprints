module

public import Borrowing.Lists

@[expose] public section

/-! Permutations, contraction and continuity on finite nonnegative lists. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {n : ℕ}

theorem permutation_overlap {a c : Fin n → ℝ} (ha : Antitone a) (hc : Antitone c)
    (ha' : ∀ i, 0 ≤ a i) (hc' : ∀ i, 0 ≤ c i) (σ : Equiv.Perm (Fin n)) :
    ∑ i, a i*c (σ i) ≤ ∑ i, a i*c i := by
  let T := fun i j => if σ i = j then (1:ℝ) else 0
  have hs : Admissible T := by
    refine ⟨fun _ _ => by dsimp [T]; split <;> norm_num,fun i => ?_,fun j => ?_⟩
    · simp [T]
    · simp [T,← Equiv.eq_symm_apply]
  simpa [T,mul_ite] using ordered_matching ha hc ha' hc' hs

theorem sorting_overlap {a c : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, a i*c i ≤ ∑ i, sorted a i*sorted c i := by
  let u := Tuple.sortDesc a
  let v := Tuple.sortDesc c
  have h := permutation_overlap (Tuple.antitone_sortDesc a) (Tuple.antitone_sortDesc c)
    (fun i => ha (u i)) (fun i => hc (v i)) (u.trans v.symm)
  rw [← Equiv.sum_comp u (fun i => a i*c i)]
  simpa only [sorted,Function.comp_apply,Equiv.trans_apply,v,u,Equiv.apply_symm_apply] using h

theorem sorting_contraction {a c : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, (sorted a i-sorted c i)^2 ≤ ∑ i, (a i-c i)^2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [sum_sorted a (fun x => x^2),sum_sorted c (fun x => x^2)]
  linarith only [sorting_overlap ha hc]

theorem continuous_sorted {X : Type*} [TopologicalSpace X] {a : X → Fin n → ℝ}
    (hc : Continuous a) (ha : ∀ x i, 0 ≤ a x i) (i : Fin n) :
    Continuous (fun x => sorted (a x) i) := by
  rw [continuous_iff_continuousAt]
  intro x
  have he : Continuous (fun y => √(∑ j, (a y j-a x j)^2)) :=
    (continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp hc).sub continuous_const).pow 2).sqrt
  have hv := he.tendsto x
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero,sqrt_zero] at hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hv
  rw [Real.norm_eq_abs,← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt ((single_le_sum (f:=fun j => (sorted (a y) j-sorted (a x) j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (sorting_contraction (ha y) (ha x)))

end Borrowing
