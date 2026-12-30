import SplitArithmetic.Compass

/-! Only two of the signed coordinate permutations pass the turn test. -/
namespace SplitArithmetic

def columns (x y : Plane) : Op := ⟨x.1,y.1,x.2,y.2⟩

theorem named_columns {v : Fin 6 → Plane} {r : Fin 6 → Fin 6 × Fin 6} {T : Op}
    (a : v 0 = right) (b : v 1 = up) (g : shuffle r v T) :
    det T ≠ 0 ∧ ∃ i j, T = columns (v i) (v j) := by
  obtain ⟨f,p,_,e⟩ := g
  obtain ⟨i,x⟩ := p.2 0
  obtain ⟨j,y⟩ := p.2 1
  constructor
  · have u : compose T (columns (v i) (v j)) = scalar 1 := by
      have l := e i
      have k := e j
      rw [x,a] at l
      rw [y,b] at k
      exact op_ext (congrArg Prod.fst l) (congrArg Prod.fst k)
        (congrArg Prod.snd l) (congrArg Prod.snd k)
    have z := congrArg det u
    rw [det_compose,show det (scalar 1) = 1 by decide] at z
    exact left_ne_zero_of_mul_eq_one z
  have l := e 0
  have k := e 1
  rw [a,act_right] at l
  rw [b,act_up] at k
  exact ⟨f 0,f 1,by rw [← l,← k];rfl⟩

namespace Compass

theorem only_two (T : Op) (g : turns rule value T) : T = J ∨ T = mix J 0 (-1) := by
  obtain ⟨a,i,j,e⟩ := named_columns rfl rfl g.1
  have h : ∀ i j : Fin 6, let S := columns (value i) (value j)
                         det S ≠ 0 → compose S S ≠ scalar 1 → S = J ∨ S = mix J 0 (-1) := by
    decide
  subst T
  exact h _ _ a g.2

theorem square_order (T : Op) :
    FromTurns rule value T ↔ Generated J T := by
  apply turn_order rotation
  intro A u
  rcases only_two A u with rfl|rfl
  · exact .generator
  exact normal_form.mpr ⟨0,-1,rfl⟩

theorem gaussian :
    compose J J = scalar (-1) ∧ delta J = 4 ∧ reachAll J right ∧ reachAll J up := by
  rw [eval_test,at_unit]
  decide

theorem all_strict {T : Op} (u : Generated J T) :
    Strict (fork rule) (weights value) (act T) :=
  strict_combinations sheet chart (raw_shuffle rotation.1) u

end Compass
end SplitArithmetic
