import SplitArithmetic.Five

/-! The positive table used in the five-name calculation. -/
namespace SplitArithmetic

open Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem check_labels {P M : ArrayZ ι} {v : ι → Plane} {T : Op}
    (legal : Legal M) (h : M * P = P * M)
    (g : ∀ j, weights v (M.col j) = act T (v j)) :
    (∀ x, weights v (M *ᵥ x) = act T (weights v x)) ∧ Strict P (weights v) (act T) := by
  let f : Plane →ₗ[ℤ] Plane := {
    toFun := act T
    map_add' := act_add T
    map_smul' := act_scale T
  }
  have e : weights v ∘ₗ M.mulVecLin = f ∘ₗ weights v := by
    apply linear_columns
    intro j
    rw [LinearMap.comp_apply, mulVecLin_apply, LinearMap.comp_apply, weights_single,
      piece, mulVec_single_one]
    exact g j
  exact ⟨fun x => congrArg (fun a : Label ι => a x) e,M, legal, commutes_at_once.mpr h,
    fun x _ => congrArg (fun a : Label ι => a x) e⟩

namespace Five

def move : Op := ⟨0,-1,3,0⟩
def table : ArrayZ (Fin 5) :=
  !![11,9,10,10,9; 8,3,4,5,2; 1,8,6,5,9; 10,10,10,10,10; 5,5,5,5,5]

theorem checked_move : (∀ i j, 0 < table i j) ∧ table * child = child * table ∧
    (∀ x, q (table *ᵥ x) = act move (q x)) ∧ Strict child q (act move) ∧ (∀ v, act move (act move v) = (-3 : ℤ) • v) := by
  have pos : ∀ i j, 0 < table i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have lit : table * child = child * table := by
    exact Matrix.ext (by decide : ∀ i j, (table * child) i j = (child * table) i j)
  have g : ∀ j, weights labels (table.col j) = act move (labels j) := by
    intro j
    change ∑ i, table i j • labels i = act move (labels j)
    fin_cases j <;> simp [Fin.sum_univ_succ, table, labels, move, act] <;> decide
  obtain ⟨out,h⟩ := check_labels (positive_legal pos) lit g
  refine ⟨pos, lit, out, h, ?_⟩
  intro v
  rw [← act_compose, show compose move move = scalar (-3) by decide, act_scalar]

end Five
end SplitArithmetic
