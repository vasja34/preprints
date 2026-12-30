import SplitArithmetic.Leaves

/-! The returning leaves impose just one extra equation. -/
namespace SplitArithmetic.Discovery
open Module Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι] {r : ι → ι × ι}

theorem tree_equality (h : reaches r) (t : returnTree r) :
    2*free r ∅+1 = Fintype.card ι := by
  refine le_antisymm (rank_cost h) ?_
  obtain ⟨o,f,k,p⟩ := t
  have n := k.cardinality
  rw [card_univ] at n
  let e := fun i => (LinearMap.proj i : (ι → ℚ) →ₗ[ℚ] ℚ)
  let d : (ι → ℚ) →ₗ[ℚ] (f → ℚ) := LinearMap.pi
    fun i => e i.val - (e (r i.val).1 + e (r i.val).2)
  let b := d.prod (e o)
  have g : b.ker ≤ silent r ∅ := by
    intro w l
    have a : d w = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp l)
    have z : w o = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp l)
    refine ⟨fun i => ?_,by simp⟩
    by_cases u : i ∈ f
    · have m : w i - (w (r i).1 + w (r i).2) = 0 := congrFun a ⟨i,u⟩
      exact sub_eq_zero.mp m
    rcases p i u with ⟨x,y⟩|⟨x,y⟩ <;> simp [x,y,z]
  have l := Submodule.finrank_mono g
  have a := b.finrank_range_add_finrank_ker
  have c := b.range.finrank_le
  rw [finrank_pi] at a
  rw [finrank_prod,finrank_pi,finrank_self,Fintype.card_coe] at c
  unfold free
  omega

theorem sharp (h : Sheet (fork r)) :
    2*free r ∅ + 1 ≤ Fintype.card ι ∧
    (2*free r ∅ + 1 = Fintype.card ι ↔ returnTree r) :=
  ⟨rank_cost (forward h),equality_tree (forward h),tree_equality (forward h)⟩

end SplitArithmetic.Discovery
