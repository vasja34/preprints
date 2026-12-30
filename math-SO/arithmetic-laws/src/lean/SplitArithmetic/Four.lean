import SplitArithmetic.Realization
import SplitArithmetic.WeightRank
import SplitArithmetic.Five

/-! A small test of the arity condition, and the exact price of the
opening free plane. -/
namespace SplitArithmetic

theorem Chart.presents {ι : Type} [Fintype ι] {P : ArrayZ ι} {q : Label ι}
    (c : Chart P q) : Build.Presents P q := by
  refine ⟨c.onto,?_⟩
  ext x
  exact (c.exactness x).trans ⟨fun ⟨z,h⟩ => ⟨z,h.symm⟩,fun ⟨z,h⟩ => ⟨z,h.symm⟩⟩

theorem plane_rank : Module.finrank ℤ Plane = 2 := by
  change Module.finrank ℤ (ℤ × ℤ) = 2
  rw [Module.finrank_prod,Module.finrank_self]

theorem opening_minimum :
    Discovery.returnTree Five.rules ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {r : ι → ι × ι} {q : Label ι}, Sheet (fork r) → Chart (fork r) q → 5 ≤ Fintype.card ι := by
  refine ⟨(Discovery.minimum Five.reach Five.coordinates.presents).2.mp ?_,?_⟩
  · rw [plane_rank]; decide
  intro ι _ _ _ r q s c
  simpa [plane_rank] using (Discovery.minimum s c.presents).1

namespace Four

def rule : Fin 4 → Fin 4 × Fin 4 := ![(0,2),(1,3),(0,1),(3,2)]
def label : Fin 4 → ℤ := ![1,-1,0,0]
abbrev P := fork rule
abbrev q := weights label

theorem sheet : Sheet P := by
  apply closure
  intro S h v
  have a : S 0 → S 0 ∧ S 2 := h 0
  have b : S 1 → S 1 ∧ S 3 := h 1
  have x : S 2 → S 0 ∧ S 1 := h 2
  have y : S 3 → S 3 ∧ S 2 := h 3
  have t : S 2 := by
    obtain ⟨i,k⟩ := v
    fin_cases i
    · exact (a k).2
    · exact (y (b k).2).2
    · exact k
    exact (y k).2
  intro i
  fin_cases i <;> first | exact (x t).1 | exact (x t).2 | exact t | exact (b (x t).2).2

theorem distinct : Build.Distinct P := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem chart : Build.Presents P q := by
  refine ⟨fun x => ⟨x • piece 0, by rw [map_zsmul,weights_single];simp [label]⟩,?_⟩
  let f := fun i => project P (piece i)
  have a : f 0 = f 0 + f 2 := fork_relation rule 0
  have b : f 1 = f 1 + f 3 := fork_relation rule 1
  have v : f 2 = f 0 + f 1 := fork_relation rule 2
  have x : f 2 = 0 := add_left_cancel (a.symm.trans (add_zero _).symm)
  have y : f 3 = 0 := add_left_cancel (b.symm.trans (add_zero _).symm)
  have h : f 1 = -f 0 := eq_neg_of_add_eq_zero_right (v.symm.trans x)
  have u : project P = q.smulRight (f 0) := by
    apply linear_columns
    intro i
    rw [LinearMap.smulRight_apply,weights_single]
    change f i = label i • f 0
    fin_cases i <;> simp [label,x,y,h]
  have z : q ∘ₗ relations P = 0 := by
    apply linear_columns
    intro i
    rw [LinearMap.comp_apply,relations_at,boundary,fork_step,map_sub,map_add,weights_single,
        weights_single,weights_single]
    fin_cases i <;> decide
  apply le_antisymm
  · intro w t
    have e : project P w = 0 := by rw [u,LinearMap.smulRight_apply,LinearMap.mem_ker.mp t,zero_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mp e
  rintro _ ⟨w,rfl⟩
  exact LinearMap.congr_fun z w

theorem full_mark : Build.Realizes P q ⊤ := by
  have u : q (piece 0 - piece 3) = 1 := by rw [map_sub,weights_single,weights_single];decide
  have a : relations P (piece 0-piece 3) = 0 := by
    rw [relations_at,boundary,Matrix.mulVec_sub,fork_step,fork_step]
    change piece (0:Fin 4)-piece 3-(piece 0+piece 2-(piece 3+piece 2)) = 0
    abel
  refine ⟨chart,eq_top_iff.mpr (fun x _ => ⟨x • (piece 0-piece 3),?_,?_⟩)⟩
  · exact (relations P).ker.smul_mem x (LinearMap.mem_ker.mpr a)
  rw [map_zsmul,u,zsmul_eq_mul,Int.cast_id,mul_one]

end Four
end SplitArithmetic
