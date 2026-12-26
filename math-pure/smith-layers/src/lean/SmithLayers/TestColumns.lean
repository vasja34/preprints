module

public import SmithLayers.PrimalDefect

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor Matrix
variable {I E : Type} {A B C : Matrix E I ℤ}

abbrev Form (E : Type) := Module.Dual ℤ (E → ℤ)
def values (A : Matrix E I ℤ) : Form E →+ (I → ℤ) :=
  AddMonoidHom.mk' (fun f i => f (A.col i)) (fun _ _ => rfl)

variable [Fintype E]

def linearForm (v : E → ℤ) : Form E :=
  (AddMonoidHom.mk' (fun z => dotProduct v z) (dotProduct_add v)).toIntLinearMap

theorem realize (f : Form E) : ∃ v, linearForm v = f := by
  classical
  let v : E → ℤ := fun i => f (Pi.single i 1)
  refine ⟨v,?_⟩
  apply LinearMap.ext
  intro x
  have h : ∑ i, x i • Pi.single i (1:ℤ) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  change ∑ i, v i * x i = f x
  exact (show ∑ i, v i * x i = f (∑ i, x i • Pi.single i (1:ℤ)) by
    simp only [v,_root_.map_sum,map_smul,smul_eq_mul,mul_comm]).trans (congrArg f h)

theorem transposed (A : Matrix E I ℤ) (z : E → ℤ) :
    A.transpose.mulVec z = values A (linearForm z) := by
  rw [mulVec_transpose]
  rfl

variable [Fintype I]

abbrev perp (A : Matrix E I ℤ) := A.mulVecLin.range.dualAnnihilator.toAddSubgroup

theorem perp_iff (f : Form E) : f ∈ perp A ↔ values A f = 0 := by
  classical
  change f ∈ A.mulVecLin.range.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    funext i
    exact h _ ⟨Pi.single i 1,mulVec_single_one _ _⟩
  obtain ⟨z,rfl⟩ := realize f
  rw [←transposed,mulVec_transpose]
  rintro h _ ⟨x,rfl⟩
  change z ⬝ᵥ A *ᵥ x = 0
  rw [dotProduct_mulVec,h,zero_dotProduct]

theorem lift_values [DecidableEq I] (a : Retracts A) (v : I → ℤ) :
    ∃ f : Form E, values A f = v := by
  obtain ⟨L,h⟩ := a
  refine ⟨linearForm (L.transpose.mulVec v),?_⟩
  rw [←transposed,mulVec_mulVec,←transpose_mul,h,transpose_one,one_mulVec]

theorem dual_covers (p : Separated (columns A) (columns B)) :
    perp A ⊔ perp B = ⊤ := by
  obtain ⟨d,u⟩ := Duality.separated_submodules p
  unfold perp
  rw [←Duality.under_sum,←Duality.ann_sum u,d.eq_bot,Submodule.dualAnnihilator_bot]
  rfl

theorem restricted [DecidableEq I] (b : Retracts B)
    (p : Separated (columns A) (columns B)) (v : I → ℤ) :
    ∃ f ∈ perp A, values B f = v := by
  obtain ⟨f,rfl⟩ := lift_values b v
  obtain ⟨g,u,h,z,rfl⟩ := AddSubgroup.mem_sup.mp (show f ∈ perp A ⊔ perp B by
    rw [dual_covers p];trivial)
  exact ⟨g,u,by rw [map_add,(perp_iff h).mp z,add_zero]⟩

end SmithLayers.Pins
