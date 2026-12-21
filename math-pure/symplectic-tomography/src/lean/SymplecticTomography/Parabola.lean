import SymplecticTomography.Plane

/-! A direct two-answer adversary in the plane. The first answer
is fixed before the second direction is revealed. -/
noncomputable section
open Set Matrix Real
namespace SymplecticTomography.Plane

theorem parabola (v : Label I) (b : ℝ) :
    energy v (sample b) = (v x + b * v y)^2 + (v y)^2 := by
  simp [x,y,energy,pair,sample,assemble, Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    I]
  ring

theorem reflecting (a t c r : ℝ) (hc : t = 0 ∨ a+c*t = 0) :
    (a+(c+r)*t)^2 + t^2 = (a+(c-r)*t)^2 + t^2 := by
  rcases hc with h|h
  · rw [h]; ring
  · linear_combination 4*t*r*h

theorem many_pairs (v : Label I) (c r : ℝ) (hr : 0 < r) (hc : v y = 0 ∨ v x + c*v y = 0) :
    sample (c+r) ≠ sample (c-r) ∧
    energy v (sample (c+r)) = energy v (sample (c-r)) := by
  constructor
  · intro he
    have h := congrArg (fun G : Form I => G x y) he
    simp only [cross] at h
    linarith
  · rw [parabola,parabola]
    exact reflecting _ _ _ _ hc

def aligner (p q u v : ℝ) : Form I :=
  fromBlocks (p • (1 : Sq I)) (q • (1 : Sq I)) ((-v) • (1 : Sq I)) (u • (1 : Sq I))

theorem basis (p q u v : ℝ) (h : p*u+q*v=1) :
    aligner p q u v ∈ symplecticGroup I ℝ := by
  rw [frame_iff]
  ext i j
  cases i <;> cases j <;>
    norm_num [aligner,J,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_sum_type,I,Subsingleton.elim (α := Fin 1) _ 0]
    <;> first | ring1 | linear_combination h | linear_combination -h

theorem aligned (w : Label I) :
    ∃ T : Frame I, (T.val *ᵥ w) y = 0 := by
  by_cases hz : w = 0
  · exact ⟨1,by simp [hz]⟩
  have he : w x ≠ 0 ∨ w y ≠ 0 := by
    by_contra! hall
    apply hz
    funext i
    cases i with
    | inl k => fin_cases k; exact hall.1
    | inr k => fin_cases k; exact hall.2
  obtain ⟨p,q,h⟩ : ∃ p q : ℝ, p*w x+q*w y=1 := by
    rcases he with he|he
    · exact ⟨(w x)⁻¹,0,by simp [he]⟩
    · exact ⟨0,(w y)⁻¹,by simp [he]⟩
  refine ⟨⟨_,basis _ _ _ _ h⟩,?_⟩
  simp [aligner, Matrix.mulVec,dotProduct,Fintype.sum_sum_type, I,x,y]
  ring

theorem two_answers (w : Label I) :
    ∃ a : ℝ, ∀ z : Label I, ∃ G ∈ model I, ∃ H ∈ model I,
      G ≠ H ∧ energy w G = a ∧ energy w H = a ∧ energy z G = energy z H := by
  obtain ⟨T,ht⟩ := aligned w
  refine ⟨((T.val *ᵥ w) x)^2,?_⟩
  intro z
  let v := T.val *ᵥ z
  let c := -(v x) / v y
  have hc : v y = 0 ∨ v x + c*v y = 0 := by
    by_cases he : v y = 0
    · exact Or.inl he
    · exact Or.inr (by unfold c; rw [div_mul_cancel₀ _ he,add_neg_cancel])
  obtain ⟨hne,he⟩ := many_pairs v c 1 one_pos hc
  refine ⟨_,congruence (sample_mem (c+1)) T.property,_,
    congruence (sample_mem (c-1)) T.property,?_,?_,?_,?_⟩
  · have hu := (Matrix.isUnit_iff_isUnit_det T.val).mpr (SymplecticGroup.symplectic_det T.property)
    exact fun h => hne (((isUnit_transpose _).mpr hu).mul_left_cancel (hu.mul_right_cancel h))
  · rw [energy_congr,parabola,ht]; ring
  · rw [energy_congr,parabola,ht]; ring
  · rw [energy_congr,energy_congr]; exact he

end SymplecticTomography.Plane
