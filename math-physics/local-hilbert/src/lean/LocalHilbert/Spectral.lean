module

public import LocalHilbert.Positive

/-! A sign is completed by +1 at zero, so that it squares to the identity. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Quantum
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X Y : Op ι}

def total (hX : X.IsHermitian) : ℝ := ∑ i, |hX.eigenvalues i|

structure Test (B : Op ι) : Prop where
  square : B * B = 1
  herm : B.IsHermitian
  below : PosSemidef (1-B)
  above : PosSemidef (1+B)

theorem spectral (hX : X.IsHermitian) :
    ∃ B : Op ι, Test B ∧ B*X = X*B ∧ rt (B*X) = total hX ∧
      PosSemidef (B*X-X) ∧ PosSemidef (B*X+X) := by
  let U := hX.eigenvectorUnitary
  let x := hX.eigenvalues
  let s (i) : ℝ := if 0 ≤ x i then 1 else -1
  have h : X = rotate U x := hX.spectral_theorem
  have hm : (fun i => s i * x i) = fun i => |x i| := by
    funext i
    unfold s
    split_ifs with he
    · rw [one_mul,abs_of_nonneg he]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge he)]
  have hm' : rotate U s * X = rotate U (fun i => |x i|) := by rw [h,rotate_mul,hm]
  have hu : PosSemidef (1 + rotate U s) := by
    rw [← rotate_one U,rotate_add]
    apply rotate_pos
    intro i
    unfold s
    split <;> norm_num
  refine ⟨rotate U s,⟨?_,?_,?_,hu⟩,?_,?_,?_,?_⟩
  · rw [rotate_mul,← rotate_one U]
    congr 1
    funext i
    unfold s
    split <;> norm_num
  · have he := hu.isHermitian.sub (isHermitian_one (n:=ι))
    simpa using he
  · rw [← rotate_one U,rotate_sub]
    apply rotate_pos
    intro i
    unfold s
    split <;> norm_num
  · rw [h,rotate_mul,rotate_mul]
    simp only [mul_comm]
  · rw [hm',rotate_trace]
    rfl
  · rw [hm',h,rotate_sub]
    exact rotate_pos _ (fun i => sub_nonneg.mpr (le_abs_self _))
  · rw [hm',h,rotate_add]
    exact rotate_pos _ (fun i => neg_le_iff_add_nonneg.mp (neg_le_abs _))

theorem variational (hX : X.IsHermitian) {S : Op ι} (hS : Test S) :
    rt (S*X) ≤ total hX := by
  obtain ⟨B,_,_,h,h₁,h₂⟩ := spectral hX
  have h₃ := positive_product hS.above h₁
  have h₄ := positive_product hS.below h₂
  rw [← h]
  simp only [add_mul,sub_mul,one_mul,mul_add,mul_sub,rt,trace_add,trace_sub,
    Complex.add_re,Complex.sub_re] at *
  linarith only [h₃,h₄]

end LocalHilbert.Quantum
