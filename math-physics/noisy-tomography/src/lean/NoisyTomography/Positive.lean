import NoisyTomography.Gains

/-! Positivity on the unobserved coordinates and a common positive central table. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


theorem kernel_pos (h : ConvexRange V l) (hx : Xᵀ = X) (hv : values V X = 0)
    (hn : X ≠ 0) : 0 < B X X := by
  have b := h.lower X hx
  rw [quadratic,hv,zero_dotProduct,mul_zero,add_zero] at b
  apply b.lt_of_ne
  intro e
  have a := h.cauchy hx (turn_symm hx)
  rw [quadratic, quadratic,hv,zero_dotProduct,zero_dotProduct,mul_zero,add_zero,
    add_zero,← e,zero_mul,B_comm, B,turn_twice] at a
  have eq : trace (X*X) = 0 := by nlinarith
  exact hn (fro_eq.mp (by rw [froSq,hx,eq]))

theorem Sharp.definite (h : Sharp V γ) (hl : γ < l) (hx : Xᵀ = X) (hn : X ≠ 0) :
    0 < quadratic V l X X := by
  by_cases hv : values V X = 0
  · rw [quadratic,hv,zero_dotProduct,mul_zero,add_zero]
    exact kernel_pos (h.admissible hl.le) hx hv hn
  exact (mul_pos (sub_pos.mpr hl)
    ((Certificate.norm_nonneg _).lt_of_ne (fun e => hv (norm_zero.mp e.symm)))).trans_le
      (h.control l hx)

omit [LinearOrder ι] in
theorem outer_read (v w : Label ι) : energy v (outer w) = (v ⬝ᵥ w)^2 := by
  rw [energy,pair,outer,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm w,sq]
  rfl

theorem outer_null (v : Label ι) : B (outer v) (outer v) = 0 := by
  rw [B_generators,pair,dotProduct_mulVec,← mulVec_transpose,J_transpose,neg_mulVec,
    neg_dotProduct,dotProduct_comm]
  have e : v ⬝ᵥ J ι ℝ *ᵥ v = 0 := by
    have eq : v ⬝ᵥ J ι ℝ *ᵥ v = -(v ⬝ᵥ J ι ℝ *ᵥ v) := by
      conv_lhs => rw [dotProduct_mulVec,← mulVec_transpose,J_transpose,neg_mulVec,neg_dotProduct,dotProduct_comm]
    linarith
  simp [e]

theorem total_positive (h : ConvexRange V l) : (syn V 1).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (syn_symm V 1)) ?_
  intro v hv
  have hs : (outer v)ᵀ = outer v := by simp only [outer,transpose_vecMulVec]
  have hn : outer v ≠ 0 := by
    intro e
    have b := outer_read v v
    rw [e,energy,pair,zero_mulVec,dotProduct_zero] at b
    exact hv (dotProduct_self_eq_zero.mp (by nlinarith))
  have nz : values V (outer v) ≠ 0 := fun he =>
    (kernel_pos h hs he hn).ne' (outer_null v)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have hvp (j : μ) : 0 ≤ values V (outer v) j := by
    change 0 ≤ energy _ _
    rw [outer_read]; positivity
  have a : B (turn (outer v)) (syn V 1) = pair (syn V 1) v v := by
    rw [B,turn_twice,trace_mul_comm,outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    rfl
  have b := B_syn (turn (outer v)) V 1
  rw [a,turn_twice] at b
  simp only [star_trivial]
  change 0 < pair (syn V 1) v v
  rw [b,dotProduct]
  simp only [Pi.one_apply,one_mul]
  exact Finset.sum_pos' (fun j _ => hvp j)
    ⟨i,Finset.mem_univ i,(hvp i).lt_of_ne (Ne.symm hi)⟩

def center (V : μ → Label ι) := turn (syn V 1)

theorem center_positive (h : ConvexRange V l) : (center V).PosDef :=
  rotate_pd (total_positive h)

theorem center_pair (V : μ → Label ι) (X : Form ι) :
    B (center V) X = (1 : Vec μ) ⬝ᵥ values V X := by
  have a := B_syn (turn X) V 1
  rw [turn_twice,B,turn_twice,trace_mul_comm] at a
  rwa [center,B,turn_twice]

end NoisyTomography
