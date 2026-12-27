import NoisyTomography.Reconstruction

/-! Reusing the same spectral step to return to the pure model. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

def restore (X : Form ι) := spectralStep 1 (X - turn X)

theorem restore_pd (X : Form ι) : (restore X).PosDef := spectral_positive one_pos _

theorem odd_identity (hx : Xᵀ = X) : restore X - (restore X)⁻¹ = X - turn X := by
  have s : (X-turn X)ᵀ = X-turn X := by rw [transpose_sub,hx,turn_symm hx]
  simpa only [restore,one_smul] using spectral_equation one_pos s

theorem inverse_injective (hx : X.PosDef) (hy : Y.PosDef)
    (e : X-X⁻¹ = Y-Y⁻¹) : X = Y := by
  by_contra h
  have d := gap_pos hx hy h
  have a : Y⁻¹-X⁻¹ = -(X-Y) := by
    have w := sub_eq_sub_iff_sub_eq_sub.mp e
    rw [w,neg_sub]
  rw [gap,a,Matrix.neg_mul,trace_neg] at d
  have n := fro_nonneg (X-Y)
  rw [froSq,transpose_sub,symmetric hx,symmetric hy] at n
  linarith

theorem turn_sub (X Y : Form ι) : turn (X-Y) = turn X-turn Y := by
  rw [turn,Matrix.mul_sub,Matrix.sub_mul]
  rfl

theorem turn_mul (X Y : Form ι) : turn X * turn Y = turn (X * Y) := by
  have e : J ι ℝ * (J ι ℝ)ᵀ = 1 := by rw [J_transpose,Matrix.mul_neg,J_squared,neg_neg]
  rw [turn,turn,turn,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (J ι ℝ),
    e,Matrix.mul_one,← Matrix.mul_assoc]

theorem turn_inverse (hx : X.PosDef) : (turn X)⁻¹ = turn X⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [turn_mul,mul_nonsing_inv _ (det_unit hx),rotate_one]

theorem pure_test (hx : X.PosDef) (h : turn X = X⁻¹) : X ∈ model ι := by
  apply model_iff.mpr
  refine ⟨hx,?_⟩
  have a := congrArg (fun D => J ι ℝ * D * X) h
  rw [turn,← Matrix.mul_assoc,← Matrix.mul_assoc,J_transpose,Matrix.mul_neg,
    J_squared,neg_neg,Matrix.one_mul,Matrix.mul_assoc (J ι ℝ),
    nonsing_inv_mul _ (det_unit hx),Matrix.mul_one] at a
  exact a

theorem restored (hx : Xᵀ = X) : restore X ∈ model ι := by
  have p := restore_pd X
  apply pure_test p
  apply inverse_injective (rotate_pd p) p.inv
  rw [turn_inverse p,← turn_sub,odd_identity hx,turn_sub,turn_twice,
    nonsing_inv_nonsing_inv _ (det_unit p),← neg_sub (restore X) (restore X)⁻¹,
    odd_identity hx,neg_sub]

theorem fixes_pure (hg : G ∈ model ι) : restore G = G := by
  apply inverse_injective (restore_pd _) hg.1
  rw [odd_identity (symmetric hg.1),turn_inv hg]


theorem fro_odd (hx : Xᵀ = X) :
    froSq (X-turn X) = 2*(froSq X - B X X) := by
  have u := fro_turn hx
  rw [froSq,turn_symm hx,froSq,hx] at u
  rw [froSq,transpose_sub,hx,turn_symm hx,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,trace_mul_comm X (turn X),froSq,hx,B,u]
  ring

theorem even_pos (hx : Xᵀ = X) : 0 ≤ froSq X + B X X := by
  have u := fro_turn hx
  rw [froSq,turn_symm hx,froSq,hx] at u
  have n := fro_nonneg (X+turn X)
  rw [froSq,transpose_add,hx,turn_symm hx,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    trace_add,trace_add,trace_add,trace_mul_comm X (turn X),u] at n
  rw [froSq,hx,B]
  linarith

theorem same_odd (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    (restore X-restore Y)-turn (restore X-restore Y) = (X-Y)-turn (X-Y) := by
  rw [turn_sub,turn_sub,turn_inv (restored hx),turn_inv (restored hy),
    sub_sub_sub_comm,odd_identity hx,odd_identity hy,sub_sub_sub_comm]

theorem restore_bounds (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    froSq ((X-Y)-turn (X-Y)) ≤ 4*froSq (restore X-restore Y) ∧
    2*froSq (restore X-restore Y) ≤ froSq ((X-Y)-turn (X-Y)) := by
  have z : (restore X-restore Y)ᵀ = restore X-restore Y :=
    by rw [transpose_sub,symmetric (restore_pd X),symmetric (restore_pd Y)]
  have b : B (restore X-restore Y) (restore X-restore Y) ≤ 0 := by
    by_cases eq : restore X = restore Y
    · simp [eq,B]
    exact (secant (restored hx) (restored hy) eq).le
  rw [← same_odd hx hy,fro_odd z]
  constructor <;> linarith [even_pos z]

theorem restore_compare (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    -B (X-Y) (X-Y) ≤ froSq (restore X-restore Y) ∧
    froSq (restore X-restore Y) ≤ 2*froSq (X-Y) := by
  have s : (X-Y)ᵀ = X-Y := by rw [transpose_sub,hx,hy]
  have r := restore_bounds hx hy
  rw [fro_odd s] at r
  constructor <;> linarith [even_pos s]

theorem corrected_lower (hx : Fits V l y X) (hy : Fits V l z Y)
    (h : ConvexRange V l) :
    l * size (values V X-values V Y) * (size (values V X-values V Y)-size (y-z)) ≤
      froSq (restore X-restore Y) := by
  apply le_trans _ (restore_compare (symmetric hx.1) (symmetric hy.1)).1
  have d := (hx.secant hy).le.trans (mul_le_mul_of_nonneg_left
    (dot_size (y-z) (values V (X-Y))) h.pos.le)
  rw [quadratic,← norm_dot,← size_sq] at d
  rw [← values_sub]
  linarith only [d,gap_nonneg hx.1 hy.1]

end NoisyTomography
