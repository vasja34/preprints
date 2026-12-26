module

public import SmithLayers.Counts

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral Finset
open scoped ENNReal

namespace Hand
variable {G : Type} [AddCommGroup G]

def singles : Fin 4 → Low 1 :=
  ![⟨{0},by decide⟩,⟨{1},by decide⟩,⟨{2},by decide⟩,⟨{3},by decide⟩]

def pairs : Fin 6 → Mid 1 :=
  ![⟨{0,1},by decide⟩,⟨{0,2},by decide⟩,⟨{0,3},by decide⟩,
    ⟨{1,2},by decide⟩,⟨{1,3},by decide⟩,⟨{2,3},by decide⟩]

def one : Fin 4 ≃ Low 1 := Equiv.ofBijective singles <| by
  rw [Fintype.bijective_iff_injective_and_card,low_count]
  exact ⟨show ∀ a b, singles a = singles b → a = b by decide,by decide⟩

def two : Fin 6 ≃ Mid 1 := Equiv.ofBijective pairs <| by
  rw [Fintype.bijective_iff_injective_and_card,mid_count]
  exact ⟨show ∀ a b, pairs a = pairs b → a = b by decide,by decide⟩

def coefficients (x t u v : G) : Fin 6 → G :=
  ![x-2 • t+v,x-2 • t+u,t-u-v,3 • t-u-v-x,u,v]

def totalAt (w : Fin 6 → G) (i : Fin 4) :=
  ∑ k, if (one i).val ⊆ (two k).val then w k else 0

theorem sums (w : Fin 6 → G) :
    totalAt w = ![w 0+w 1+w 2,w 0+w 3+w 4,w 1+w 3+w 5,w 2+w 4+w 5] := by
  funext i
  fin_cases i <;> simp [totalAt,Fin.sum_univ_six,one,two,singles,pairs]

theorem prescribed (x t u v : G) :
    totalAt (coefficients x t u v) = ![2 • x-3 • t,t,t,t] ∧
    ∑ i, coefficients x t u v i = x := by
  constructor
  · rw [sums]
    funext i
    fin_cases i <;> simp [coefficients] <;> abel
  rw [Fin.sum_univ_six]
  simp [coefficients]
  abel

theorem recover (w : Fin 6 → G) (t : G)
    (b : totalAt w 1 = t) (c : totalAt w 2 = t) (d : totalAt w 3 = t) :
    w = coefficients (∑ k, w k) t (w 4) (w 5) := by
  rw [sums] at b c d
  change w 0+w 3+w 4 = t at b
  change w 1+w 3+w 5 = t at c
  change w 2+w 4+w 5 = t at d
  rw [Fin.sum_univ_six]
  funext k
  fin_cases k <;> simp [coefficients]
  · change w 0 = _
    rw [two_smul,← (congrArg₂ (·+·) c d)]
    abel
  · rw [two_smul,← (congrArg₂ (·+·) b d)]
    abel
  · rw [← d]; abel
  · rw [show (3:ℕ) • t = t+t+t by abel,← congrArg₂ (·+·) (congrArg₂ (·+·) b c) d]; abel

def solution (x y z u v : G) : Cols 1 Empty → G :=
  Sum.elim (fun _ => -z) (Sum.elim (fun R => coefficients x (2 • z-y) u v (two.symm R))
    (Sum.elim (fun _ => y+z) (Sum.elim (fun _ => -y) Empty.elim)))

theorem heavy (x y z u v : G) (i : Fin 4) :
    act (cut 1 plain) (solution x y z u v) (.inl (one i)) = 0 := by
  rw [act,Fintype.sum_sum_type,← one.sum_comp]
  simp [cut,solution,Fintype.sum_sum_type,ite_smul]
  fin_cases i <;> simp [Fin.sum_univ_four, one,singles]

theorem light (x y z u v : G) (i : Fin 4) :
    act (cut 1 plain) (solution x y z u v) (.inr (one i)) =
      totalAt (coefficients x (2 • z - y) u v) i - (2 • z - y) := by
  rw [act,Fintype.sum_sum_type,← one.sum_comp,Fintype.sum_sum_type,← two.sum_comp]
  simp [cut,solution,Fintype.sum_sum_type,ite_smul,totalAt]
  fin_cases i <;> simp [Fin.sum_univ_four,one,singles,lights] <;> abel

theorem table :
    coefficients (0:ZMod 4) 1 1 2 = ![0,3,2,0,1,2] ∧
    coefficients (1:ZMod 4) 1 1 2 = ![1,0,2,3,1,2] ∧
    coefficients (2:ZMod 4) 1 1 2 = ![2,1,2,2,1,2] := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> decide

theorem allowed (x t : ZMod 4) : 2 • (x-2 • t) = 0 ↔ x = 2 • t ∨ x = 2 • t + 2 := by
  exact (show ∀ x t : ZMod 4, 2 • (x-2 • t) = 0 ↔ x = 2 • t ∨ x = 2 • t + 2 by decide) x t

theorem test (x y z u v : G) (i : Fin 4) :
    act (cut 1 plain) (solution x y z u v) (.inr (one i)) =
      if i = 0 then 2 • (x - 2 • (2 • z-y)) else 0 := by
  rw [light,(prescribed _ _ _ _).1]
  fin_cases i <;> simp
  abel

theorem exact_test (x y z u v : G) :
    act (cut 1 plain) (solution x y z u v) = 0 ↔ 2 • (x - 2 • (2 • z-y)) = 0 := by
  constructor
  · intro e
    have a := test x y z u v 0
    simpa [e] using a.symm
  intro e
  funext i
  rcases i with i|i <;> obtain ⟨j,rfl⟩ := one.surjective i
  · exact heavy _ _ _ _ _ _
  rw [test,e,ite_self,Pi.zero_apply]

theorem repair :
    act (cut 1 plain) (solution (0:ZMod 4) 1 1 1 2) = 0 ∧
    act (cut 1 plain) (solution (1:ZMod 4) 1 1 1 2) (.inr (one 0)) = 2 ∧
    act (cut 1 plain) (solution (2:ZMod 4) 1 1 1 2) = 0 := by
  rw [exact_test,test,exact_test]
  decide


end Hand

end SmithLayers.Weighted
