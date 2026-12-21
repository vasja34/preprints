import SymplecticTomography.Lab
import SymplecticTomography.Schur

/-! From the pictures to the exact equations. The two small inverse
problems include their converse statements. -/
noncomputable section
open Matrix Real Set

namespace SymplecticTomography

theorem last_tail {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sq ι}
    (ha : A.PosDef) (z : Vec ι) :
    residual A Finset.univ z = 0 := by
  apply principal_unique ha (I := Finset.univ)
  · simp
  · intro i hi
    rw [residual_read ha z hi, mulVec_zero, Pi.zero_apply]

theorem shear_picture {ι : Type} [Fintype ι] [DecidableEq ι] {B : Sq ι} :
    (fromBlocks 1 B 0 1 ∈ symplecticGroup ι ℝ ↔ Bᵀ = B) ∧
    (Bᵀ = B → (fromBlocks 1 B 0 1)ᵀ * fromBlocks 1 B 0 1 = assemble 1 B) := by
  constructor
  · rw [frame_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp [fromBlocks_inj,add_neg_eq_zero,eq_comm]
  · intro h
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [h, assemble, add_comm]

theorem example_counts :
    budget (Fin 1) = 2 ∧ budget (Fin 2) = 6 ∧
    Fintype.card (Up (Fin 4)) = 10 ∧
    Fintype.card (Fin 1) ^ 2 = 1 ∧ Fintype.card (Fin 2) ^ 2 = 4 := by
  have he := up_card (ι := Fin 4)
  norm_num [budget] at he ⊢
  omega

namespace Plane

theorem align_nonzero (w : Label I) (p q : ℝ) (hp : p*w x+q*w y = 1) :
    let T := aligner p q (w x) (w y)
    T ∈ symplecticGroup I ℝ ∧ (T *ᵥ w) x = 1 ∧ (T *ᵥ w) y = 0 ∧
    ∀ b, energy w (Tᵀ * sample b * T) = 1 := by
  let T := aligner p q (w x) (w y)
  have hx : (T *ᵥ w) x = 1 := by
    simpa [T,aligner, Matrix.mulVec,dotProduct,Fintype.sum_sum_type, I,x,y] using hp
  have hy : (T *ᵥ w) y = 0 := by
    simp [T,aligner, Matrix.mulVec,dotProduct,Fintype.sum_sum_type, I,x,y]
    ring
  refine ⟨basis _ _ _ _ hp, hx, hy, ?_⟩
  intro b
  change energy w (Tᵀ * sample b * T) = _
  rw [energy_congr,parabola,hx,hy]
  norm_num

theorem companion_steps (u v : ℝ) :
    (u ≠ 0 → u*(1/u)-v*0=1) ∧ (u = 0 → v ≠ 0 → u*0-v*(-1/v)=1) := by
  constructor
  · intro hu
    field_simp
    ring
  · intro _ hv
    field_simp
    ring

theorem reflected_endpoints (p t : ℝ) (h : t ≠ 0) :
    p + t * (-p/t - 1) = -t ∧ p + t * (-p/t + 1) = t := by
  constructor <;> field_simp <;> ring

theorem sum_tie :
    energy (axis x + axis y) (sample (-2)) = 2 ∧
    energy (axis x + axis y) (sample 0) = 2 := by
  norm_num [energy_add (symmetric (sample_mem _).1),energy_axis,pair_axis]

theorem slope {a : ℝ} (ha : 0 < a) :
    (1/a)/(a + 1/a) = 1/(a^2+1) ∧ ((1/a)/(a + 1/a) = 1/5 ↔ a = 2) := by
  have he : (1/a)/(a + 1/a) = 1/(a^2+1) := by field_simp
  refine ⟨he, ?_⟩
  rw [he]
  constructor
  · intro h
    field_simp at h
    nlinarith
  · rintro rfl
    norm_num

theorem sum_increases (b : ℝ) {a c : ℝ} (ha : 0 < a) (hc : a < c) :
    overlap (axis x) (axis x + axis y) (scaled a b) <
    overlap (axis x) (axis x + axis y) (scaled c b) := by
  rw [sum_rank ha, sum_rank (ha.trans hc)]
  exact div_lt_div_of_pos_right (add_lt_add_right
    (arctan_strictMono (add_lt_add_left (pow_lt_pow_left₀ hc ha.le (by decide : 2 ≠ 0)) _)) _)
    (by positivity)

end Plane
end SymplecticTomography

namespace SymplecticTomography.Four

def candidates (b : Bool × Bool) : Form I :=
  matrix (if b.1 then 1 else -1) (if b.2 then 2 else -2)

theorem separates : Function.Injective (fun b => integerEnergy seventh (candidates b)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := seventh_values
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | norm_num [candidates,h₁,h₂,h₃,h₄] at h

theorem exactly_four :
    Quadratic.fibre (matrix 1 2) = range candidates ∧
    (Quadratic.fibre (matrix 1 2)).ncard = 4 ∧
    InjOn (integerEnergy seventh) (Quadratic.fibre (matrix 1 2)) := by
  have h : range candidates ⊆ Quadratic.fibre (matrix 1 2) := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    apply And.intro (mem _ _)
    apply same_six
    · cases a <;> norm_num
    · cases b <;> norm_num
  have hi : Function.Injective candidates := fun _ _ e => separates (congrArg (integerEnergy seventh) e)
  have hn : (range candidates).ncard = 4 := by
    rw [ncard_range_of_injective hi, Nat.card_eq_fintype_card]
    decide
  have he := eq_of_subset_of_ncard_le h (by
    rw [hn]
    simpa [I] using (Quadratic.fibre_bound (matrix 1 2)).2)
    (Quadratic.fibre_bound _).1
  rw [← he]
  refine ⟨rfl,hn,?_⟩
  rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ e
  exact congrArg candidates (separates e)

theorem signed_area (s h k u : ℝ) :
    let B : Sq I := !![s,h;k,u]
    (fromBlocks 1 B 0 1 ∈ symplecticGroup I ℝ ↔ h = k) ∧
    (s*0-1*h)+(k*1-0*u) = k-h := by
  dsimp only
  rw [(shear_picture).1]
  refine ⟨⟨fun he => congrArg (fun M : Sq I => M 1 0) he,?_⟩,by ring⟩
  rintro rfl
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem movable (r : I → Vec I) (h : r 0 0 = 1/√3) :
    ((∃! G, represents 1 r G) ↔ (r 1 0)^2 + (r 1 1)^2 < 1) ∧
    (∀ z : Vec I, (r 1 0)^2 + (r 1 1)^2 < 1 →
      recoveredScale 1 (headSet 1) 1 z (r 1) ^ 2 = 1 / (1 - ((r 1 0)^2 + (r 1 1)^2))) := by
  rw [disk,h,div_pow,sq_sqrt (by norm_num),and_iff_right (by norm_num : (1:ℝ)^2/3 < 1)]
  refine ⟨Iff.rfl,fun z hz => ?_⟩
  rw [recoveredScale, (radii _).2, (tail_term _).2, sq_sqrt (by
    exact (one_div_pos.mpr (sub_pos.mpr hz)).le)]

theorem inside (r : I → Vec I) (h : r 0 0 = 1/√3)
    (hp : r 1 0 = 3/5) (hq : r 1 1 = 3/5) :
    (∃! G, represents 1 r G) ∧
    1 - radiusSq 1 (headSet 1) (r 1) = 7/25 ∧
    recoveredScale 1 (headSet 1) 1 0 (r 1)^2 = 25/7 := by
  have ht : (r 1 0)^2 + (r 1 1)^2 < 1 := by norm_num [hp,hq]
  refine ⟨(movable r h).1.mpr ht, ?_⟩
  norm_num [(movable r h).2 0 ht,(radii _).2,hp,hq]

end SymplecticTomography.Four
