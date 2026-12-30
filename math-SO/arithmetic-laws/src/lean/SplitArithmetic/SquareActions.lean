import SplitArithmetic.SquareMark
import SplitArithmetic.Discriminants

/-! The extra constraint on the square comes from the raw column
equation. A single identity and its images suffice. -/
namespace SplitArithmetic.Compass
open Matrix

def jump (x : Col (Fin 6)) := P *ᵥ x - x

theorem first_jump : jump (piece 0) = piece 4 ∧ jump (piece 1) = piece 5 := by
  constructor <;> funext i <;> fin_cases i <;> simp [jump,children,piece_at]

theorem crossed :
    P *ᵥ jump (jump (piece 0)) = (2:ℤ) • jump (piece 1) := by
  rw [first_jump.1,first_jump.2]
  funext i
  fin_cases i <;> decide

theorem cross_values {x y : Col (Fin 6)} (e : P *ᵥ jump (jump x) = (2:ℤ) • jump y) :
    x 0+x 2=y 1+y 3 ∧ x 1+x 3=y 0+y 2 := by
  have f (i : Fin 6) := congrFun e i
  have a := f 0
  have b := f 1
  have c := f 4
  have d := f 5
  simp [jump,children] at a b c d
  constructor <;> linarith!

def pattern (T : Op) := 2 ∣ T.c+T.b ∧ 2 ∣ T.d-T.a

theorem constraint {T : Op} (u : Strict P q (act T)) : pattern T := by
  obtain ⟨M,_,e,a⟩ := extends_signed sheet chart u
  have k (x : Col (Fin 6)) : M *ᵥ (P *ᵥ x) = P *ᵥ (M *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_mulVec,e]
  have t (x : Col (Fin 6)) : M *ᵥ jump x = jump (M *ᵥ x) := by rw [jump,jump,mulVec_sub,k]
  have c := congrArg (fun x => M *ᵥ x) crossed
  simp only [k,t,mulVec_smul] at c
  obtain ⟨l,r⟩ := cross_values c
  have b := a (piece 0)
  have d := a (piece 1)
  change q _ = act T (weights value (piece 0)) at b
  change q _ = act T (weights value (piece 1)) at d
  rw [labels,weights_single,show value 0 = right from rfl,act_right,Prod.mk.injEq] at b
  rw [labels,weights_single,show value 1 = up from rfl,act_up,Prod.mk.injEq] at d
  unfold pattern
  omega

theorem actions (T : Op) : Strict P q (act T) ↔ pattern T := by
  refine ⟨constraint,?_⟩
  rintro ⟨⟨x,a⟩,⟨y,b⟩⟩
  have e := strict_add (all_strict (normal_form.mpr ⟨T.a,-T.b,rfl⟩)) (even_actions x y)
  convert e using 2
  apply op_ext <;> simp [mix,J] <;> omega

theorem all_d (d : ℤ) :
    ∃ T, Strict P q (act T) ∧ compose T T = scalar (-d) := by
  refine ⟨⟨1-d,-((1-d)^2+d),1,d-1⟩,?_,?_⟩
  · rw [actions,pattern]
    dsimp
    have l := parity_square (1-d)
    omega
  apply op_ext <;> simp [compose,scalar] <;> ring

theorem even_trace {T : Op} (u : Strict P q (act T)) : 2 ∣ trace T := by
  obtain ⟨_,b⟩ := constraint u
  unfold trace
  omega

end SplitArithmetic.Compass
