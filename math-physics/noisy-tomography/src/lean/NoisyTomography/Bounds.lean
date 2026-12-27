import NoisyTomography.Barrier

/-! The positive cone is coercive even when the ambient quadratic is singular. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {α : Type} [Fintype α] {A : Sq α}

theorem fro_product (A C : Sq α) : froSq (A*C) ≤ froSq A * froSq C := by
  rw [fro_sum,fro_sum,fro_sum,show (∑ i, ∑ j, C i j ^ 2) = ∑ j, ∑ i, C i j ^ 2 from Finset.sum_comm,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => C k j)

theorem fro_trans (A : Sq α) : froSq Aᵀ = froSq A := by
  rw [froSq,transpose_transpose,trace_mul_comm]; rfl

theorem fro_trace [DecidableEq α] (ha : A.PosDef) : froSq A ≤ trace A ^ 2 := by
  obtain ⟨P,_,rfl⟩ := gram_factor ha
  have b := fro_product Pᵀ P
  rw [fro_trans] at b
  simpa only [sq,froSq] using b

theorem fro_entry (A : Sq α) (i j : α) : (A i j)^2 ≤ froSq A := by
  rw [fro_sum]
  exact (Finset.single_le_sum (f := fun k => A i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, A l k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

theorem rotate_one : turn (1 : Form ι) = 1 := by
  rw [turn,Matrix.mul_one,J_transpose,Matrix.neg_mul,J_squared,neg_neg]

theorem rotate_det (X : Form ι) : (turn X).det = X.det := by
  have h := congrArg Matrix.det (rotate_one (ι := ι))
  rw [turn,Matrix.mul_one,det_mul,det_one] at h
  rw [turn,det_mul,det_mul,mul_right_comm, h,one_mul]

theorem rotate_pd (hx : X.PosDef) : (turn X).PosDef := by
  have hu : IsUnit (J ι ℝ) := by
    have h : ((J ι ℝ)ᵀ * J ι ℝ) = 1 := by simpa only [turn,Matrix.mul_one] using rotate_one (ι := ι)
    exact isUnit_of_mul_isUnit_right (by rw [h]; exact isUnit_one)
  simpa only [turn,conjTranspose_eq_transpose_of_trivial] using
    hx.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hu)

theorem base_energy (hx : X.PosDef) :
    0 ≤ B X X / 2 - log X.det - Fintype.card ι := by
  have b := product_support (rotate_pd hx) hx
  rw [rotate_det, Fintype.card_sum, Nat.cast_add] at b
  rw [B]
  linarith

theorem base_nonneg (hx : X.PosDef) : 0 ≤ B X X :=
  trace_pair_nonneg (rotate_pd hx) hx.posSemidef

theorem trace_bound (h : ConvexRange V l) (hx : X.PosDef) :
    trace X ^ 2 ≤ quadratic V l X X * quadratic V l 1 1 := by
  have e : 0 ≤ values V X ⬝ᵥ values V 1 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pair_nonneg hx _) (pair_nonneg PosDef.one _)
  have r : trace X ≤ quadratic V l X 1 := by
    rw [quadratic,B_comm,B,rotate_one,Matrix.one_mul]
    exact le_add_of_nonneg_right (mul_nonneg h.pos.le e)
  exact (pow_le_pow_left₀ hx.posSemidef.trace_nonneg r 2).trans
    (h.cauchy (symmetric hx) (transpose_one))

theorem loss_lower (hx : X.PosDef) :
    l / 2 * normSq (values V X - y) ≤ loss V l y X :=
  le_add_of_nonneg_left (base_energy hx)

theorem penalty_growth (h : ConvexRange V l) (hx : X.PosDef) :
    quadratic V l X X ≤ 4 * (loss V l y X + trace X) + 2 * l * normSq y := by
  have e := norm_add_le (values V X - y) y
  rw [sub_add_cancel] at e
  have b := log_trace hx
  rw [Fintype.card_sum,Nat.cast_add] at b
  have g : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  rw [loss,quadratic,← norm_dot]
  linarith only [b,g,base_nonneg hx,mul_le_mul_of_nonneg_left e h.pos.le]

end NoisyTomography
