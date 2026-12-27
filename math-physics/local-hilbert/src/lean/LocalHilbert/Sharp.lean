module

public import LocalHilbert.Matching

/-! A saturated matching on the finite set. Coordinates corresponding
to nonprojectors are identically zero and may be left out. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset
open scoped Classical
variable {k : ℕ}

abbrev Screen (k : ℕ) := EuclideanSpace ℝ (Vec k × Form k)

def model (A : Mat k) : Screen k := WithLp.toLp 2 fun p =>
  hit (p.2 p.1) * chi (dyad p.1 p.2) A / (2*Real.sqrt (threshold k))

theorem model_difference (A B : Mat k) (u : Vec k) (v : Form k) :
    dist (model (A+B) (u,v)) (model A (u,v)) ^ 2 =
      hit (v u) * hit (tr (B * dyad u v)) / threshold k := by
  have hx : 0 < threshold k := threshold_pos k
  have eq : chi (dyad u v) B = sign (tr (B * dyad u v)) := by
    rw [chi,tr,tr,LinearMap.trace_mul_comm]
  simp only [model,WithLp.ofLp_toLp,Real.dist_eq,sq_abs,chi_right,eq]
  rw [div_sub_div_same,div_pow,mul_pow,Real.sq_sqrt hx.le]
  have hw : chi (dyad u v) A ^ 2 = 1 := by rw [sq]; exact sign_sq _
  rcases bit_cases (v u) with a|a <;>
    rcases bit_cases (tr (B * dyad u v)) with b|b <;>
    rw [a,b] <;> simp only [hit_zero,hit_one,sign_zero,sign_one] <;>
    field_simp <;> nlinarith

theorem model_sq (A B : Mat k) :
    dist (model (A+B)) (model A)^2 = changes B / threshold k := by
  rw [EuclideanSpace.dist_sq_eq,Fintype.sum_prod_type]
  simp_rw [model_difference,div_eq_mul_inv]
  rw [changes]
  simp_rw [sum_mul]

theorem model_short (k : ℕ) : Short (model (k:=k)) 1 := by
  intro A B h
  rw [model_sq,div_le_iff₀ (threshold_pos k),one_mul]
  exact changes_le h

theorem model_full (A : Mat k) : dist (model (A+1)) (model A)^2 = ratio k := by
  rw [model_sq,changes_id,div_eq_iff (threshold_pos k).ne',ratio_mul]

theorem model_step (A B : Mat k) (hr : rank B = 1) :
    dist (model (A+B)) (model A)^2 =
      if tr B = 1 then 1 else size k / (size k+2) := by
  have := size_pos k
  rw [model_sq,unit_changes hr,threshold]
  rcases bit_cases (tr B) with he|he <;> rw [he] <;> norm_num <;> field_simp <;> ring

theorem sharp (T : Vec k ≃ₗ[Bit] Vec k) :
    ∃ f : Mat k → Screen k, Short f 1 ∧ ∀ A, dist (f (A+T.toLinearMap)) (f A)^2 = ratio k := by
  refine ⟨fun A => model (post T.symm A),?_,?_⟩
  · intro A B h
    simp only [post_add]
    exact model_short k _ _ ((post_rank _ _).trans h)
  intro A
  have inv : post T.symm T.toLinearMap = 1 := by
    apply LinearMap.ext
    exact T.symm_apply_apply
  simp only [post_add,inv,model_full]

end LocalHilbert
