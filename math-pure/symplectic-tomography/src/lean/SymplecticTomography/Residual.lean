import SymplecticTomography.Signature

/-! Subtract the component measured by a fixed design. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography.Certificate

variable {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ] [LinearOrder ι]
  {V : μ → Label ι} {T : Matrix κ μ ℝ} {H : Sq μ} {X Y : Form ι}

def residualForm (V : μ → Label ι) (H : Sq μ) (X Y : Form ι) :=
  B X Y - pair H (values V X) (values V Y)

def correction (V : μ → Label ι) (H : Sq μ) (X : Form ι) :=
  syn V (H *ᵥ values V X)

omit [LinearOrder ι] [Fintype μ] in
theorem values_add (V : μ → Label ι) (X Y : Form ι) (t : ℝ) :
    values V (X + t • Y) = values V X + t • values V Y := by
  ext
  simp [values,energy,pair,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]

theorem residual_pos [DecidableEq μ] (hw : witness V T) (hi : M V * H = 1)
    (hx : Xᵀ = X) : 0 ≤ residualForm V H X X := by
  let y := values V X
  let z := H *ᵥ y
  have hm : M V *ᵥ z = y := by rw [show z = H *ᵥ y from rfl,mulVec_mulVec,hi,one_mulVec]
  let C := turn X + (-1 : ℝ) • syn V z
  have hc : Cᵀ = C := by rw [show C = _ from rfl, transpose_add, transpose_smul, turn_symm hx, syn_symm]
  have hv : values V (turn C) = 0 := by
    have hsub (X Y : Form ι) : values V (X - Y) = values V X - values V Y := by
      ext; simp [values, energy, pair, Matrix.sub_mulVec, dotProduct_sub]
    have hturn (X Y : Form ι) : turn (X-Y) = turn X - turn Y := by
      simp only [turn,Matrix.sub_mul,Matrix.mul_sub]
    unfold C
    rw [neg_one_smul, ← sub_eq_add_neg, hturn, turn_twice, hsub, values_syn, hm, sub_self]
  have hp := kernel_nonneg hw (turn_symm hc) hv
  rw [B_self_turn] at hp
  unfold C at hp
  rw [B_expansion,B_self_turn,B_syn,turn_twice,B_syn_syn,pair,hm] at hp
  change 0 ≤ B X X - y ⬝ᵥ z
  change 0 ≤ B X X + _ * (z ⬝ᵥ y) + _ * (z ⬝ᵥ y) at hp
  rw [dotProduct_comm z] at hp
  linarith

theorem residual_expansion (V : μ → Label ι) (hs : Hᵀ = H) (X Y : Form ι) (t : ℝ) :
    residualForm V H (X+t • Y) (X+t • Y) =
      residualForm V H X X + 2*t*residualForm V H X Y + t^2*residualForm V H Y Y := by
  simp only [residualForm, B_expansion, values_add, pair_add_l, pair_add_r, pair_smul_l,
    pair_smul_r, pair_comm hs (values V Y) (values V X)]
  ring

theorem discriminant {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ a + 2*t*b + t^2*c) :
    b^2 ≤ a*c := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    by_cases hb : b = 0
    · simp [hb]
    have hz := h (-(a+1)/(2*b))
    rw [show 2*(-(a+1)/(2*b))*b = -(a+1) by field_simp] at hz
    linarith
  · have hz := h (-b/c)
    have ht : a + 2*(-b/c)*b + (-b/c)^2*c = (a*c-b^2)/c := by field_simp; ring
    rw [ht] at hz
    rw [le_div_iff₀ hp, zero_mul] at hz
    exact sub_nonneg.mp hz

theorem residual_cauchy [DecidableEq μ] (hw : witness V T) (hi : M V * H = 1)
    (hs : Hᵀ = H) (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    residualForm V H X Y ^ 2 ≤ residualForm V H X X * residualForm V H Y Y := by
  apply discriminant (residual_pos hw hi hy)
  intro t
  rw [← residual_expansion _ hs]
  exact residual_pos hw hi (by rw [transpose_add, transpose_smul, hx,hy])

end SymplecticTomography.Certificate
