import SymplecticTomography.Examples

/-! One successful final question can fail on a different fibre.
Changing one step count restores separation on the new fibre. -/
noncomputable section
open Matrix Set Real

namespace SymplecticTomography.Four

def walk (k : ℤ) : Grid (Phase I) :=
  Sum.elim (fun _ => 1) (fun j => if j = 0 then 1 else k)

theorem walk_one : walk 1 = seventh := by
  funext i
  cases i <;> simp [walk,seventh]

theorem walk_value (s u : ℝ) (k : ℤ) :
    integerEnergy (walk k) (matrix s u) = (1+s+k)^2 + (2+k*u)^2 + 1 + (k:ℝ)^2 := by
  rw [entries]
  norm_num [S,I,integerEnergy,walk,realLabel,energy,pair,Matrix.mulVec,dotProduct,
    Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

theorem walk_prefix (s u : ℝ) :
    let G := matrix s u
    energy (axis (y 0)) G = 2+s^2 ∧ energy (axis (y 1)) G = 2+u^2 ∧
    energy (axis (x 0) + axis (y 1)) G = 5+u^2 ∧
    columnCode G 1 0 = 1/√(2+u^2) ∧ columnCode G 1 1 = u/√(2+u^2) ∧
    columnCode G 0 0 = s/√(2+s^2) ∧ G (y 0) (y 1) = s+u := by
  dsimp only
  simp only [energy_add (symmetric (mem s u).1),energy_axis,pair_axis]
  norm_num [entries,columnCode,x,y,S]
  ring

def equalSizes (a : Bool × Bool) : Form I :=
  matrix (if a.1 then 1 else -1) (if a.2 then 1 else -1)

theorem changed_values :
    integerEnergy seventh (matrix 1 1) = 20 ∧ integerEnergy seventh (matrix 1 (-1)) = 12 ∧
    integerEnergy seventh (matrix (-1) 1) = 12 ∧ integerEnergy seventh (matrix (-1) (-1)) = 4 ∧
    integerEnergy (walk 2) (matrix 1 1) = 37 ∧ integerEnergy (walk 2) (matrix 1 (-1)) = 21 ∧
    integerEnergy (walk 2) (matrix (-1) 1) = 25 ∧ integerEnergy (walk 2) (matrix (-1) (-1)) = 9 := by
  norm_num [← walk_one,walk_value]

theorem changed_fibre :
    Quadratic.fibre (matrix 1 1) = range equalSizes ∧
    (Quadratic.fibre (matrix 1 1)).ncard = 4 ∧
    ¬ InjOn (integerEnergy seventh) (Quadratic.fibre (matrix 1 1)) ∧
    InjOn (integerEnergy (walk 2)) (Quadratic.fibre (matrix 1 1)) := by
  obtain ⟨_,t,u,_,a,b,c,d⟩ := changed_values
  have hi : Function.Injective (fun p => integerEnergy (walk 2) (equalSizes p)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    cases i <;> cases j <;> cases k <;> cases l <;>
      first | rfl | norm_num [equalSizes,a,b,c,d] at h
  have he : Function.Injective equalSizes := fun _ _ h => hi (congrArg (integerEnergy (walk 2)) h)
  have hs : range equalSizes ⊆ Quadratic.fibre (matrix 1 1) := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    refine ⟨mem _ _,(Quadratic.initial_iff (mem _ _) (mem _ _)).mpr ?_⟩
    rw [entries,entries]
    refine ⟨rfl,fun k => ?_,fun k l h => ?_⟩
    · fin_cases k <;> cases i <;> cases j <;> norm_num [Quadratic.Iy]
    · fin_cases k <;> fin_cases l <;> first | rfl | exact absurd h (by decide)
  have hn : (range equalSizes).ncard = 4 := by
    rw [ncard_range_of_injective he,Nat.card_eq_fintype_card]
    decide
  have hr := eq_of_subset_of_ncard_le hs (by
    rw [hn]
    simpa [I] using (Quadratic.fibre_bound (matrix 1 1)).2)
    (Quadratic.fibre_bound _).1
  rw [← hr]
  refine ⟨rfl,hn,?_,?_⟩
  · intro hin
    have bad := he (hin (mem_range_self (f := equalSizes) (true,false))
      (mem_range_self (f := equalSizes) (false,true)) (t.trans u.symm))
    exact absurd bad (by decide)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact congrArg equalSizes (hi h)

end SymplecticTomography.Four
