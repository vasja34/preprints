import SymplecticTomography.Stability

/-! Real calibrated data and the quadratic part of the loss. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography


variable {α : Type} [Fintype α] {x : Vec α}

theorem norm_dot (a : Vec α) : normSq a = a ⬝ᵥ a := by
  simp [normSq, dotProduct, sq]

theorem norm_zero : normSq x = 0 ↔ x = 0 := by
  rw [norm_dot, dotProduct_self_eq_zero]

theorem norm_scale (r : ℝ) (a : Vec α) : normSq (r • a) = r^2 * normSq a := by
  simp only [norm_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem norm_add_le (a b : Vec α) : normSq (a + b) ≤ 2 * (normSq a + normSq b) := by
  have h := Certificate.norm_nonneg (a - b)
  rw [norm_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b a] at h
  rw [norm_dot, norm_dot, norm_dot, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a]
  linarith

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


def quadratic (V : μ → Label ι) (l : ℝ) (X Y : Form ι) :=
  B X Y + l * (values V X ⬝ᵥ values V Y)

def loss (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X : Form ι) :=
  B X X / 2 - log X.det - Fintype.card ι + l / 2 * normSq (values V X - y)

def Fits (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X : Form ι) :=
  X.PosDef ∧ ∀ Y : Form ι, Y.PosDef → loss V l y X ≤ loss V l y Y

def Flat (V : μ → Label ι) (γ : ℝ) (Z : Form ι) :=
  Zᵀ = Z ∧ quadratic V γ Z Z = 0 ∧ normSq (values V Z) = 1

structure Sharp (V : μ → Label ι) (γ : ℝ) : Prop where
  pos : 0 < γ
  lower : ∀ X : Form ι, Xᵀ = X → 0 ≤ quadratic V γ X X
  flat : ∃ Z, Flat V γ Z

structure ConvexRange (V : μ → Label ι) (l : ℝ) : Prop where
  pos : 0 < l
  lower : ∀ X : Form ι, Xᵀ = X → 0 ≤ quadratic V l X X

def Stationary (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X : Form ι) :=
  X.PosDef ∧ ∀ Z : Form ι, Zᵀ = Z →
    quadratic V l X Z - l * (y ⬝ᵥ values V Z) = trace (X⁻¹ * Z)

omit [LinearOrder ι] [Fintype μ] in
theorem read_scale (V : μ → Label ι) (r : ℝ) (X : Form ι) :
    values V (r • X) = r • values V X := by
  ext i
  simp [values,energy,pair,Matrix.smul_mulVec,dotProduct_smul]

omit [LinearOrder ι] [Fintype μ] in
theorem read_add (V : μ → Label ι) (X Y : Form ι) :
    values V (X + Y) = values V X + values V Y := by
  simpa using values_add V X Y 1

theorem quad_comm (V : μ → Label ι) (l : ℝ) (X Y : Form ι) :
    quadratic V l X Y = quadratic V l Y X := by
  rw [quadratic, quadratic, B_comm, dotProduct_comm]

theorem quad_add (V : μ → Label ι) (l : ℝ) (X Y Z : Form ι) :
    quadratic V l X (Y + Z) = quadratic V l X Y + quadratic V l X Z := by
  simp only [quadratic, B_add, read_add, dotProduct_add]
  ring

theorem quad_sub (V : μ → Label ι) (l : ℝ) (X Y Z : Form ι) :
    quadratic V l X (Y - Z) = quadratic V l X Y - quadratic V l X Z := by
  simp only [quadratic, B_sub, values_sub, dotProduct_sub]
  ring

theorem quad_scale (V : μ → Label ι) (l : ℝ) (X Y : Form ι) (r : ℝ) :
    quadratic V l X (r • Y) = r * quadratic V l X Y := by
  simp only [quadratic, B_smul, read_scale, dotProduct_smul, smul_eq_mul]
  ring

theorem quad_expand (V : μ → Label ι) (l : ℝ) (X Y : Form ι) (r : ℝ) :
    quadratic V l (X+r • Y) (X+r • Y) =
      quadratic V l X X + 2*r*quadratic V l X Y + r^2*quadratic V l Y Y := by
  rw [quad_add, quad_scale, quad_comm _ _ _ X, quad_comm _ _ _ Y,
    quad_add, quad_scale, quad_add, quad_scale, quad_comm _ _ Y X]
  ring

theorem quad_shift (V : μ → Label ι) (l γ : ℝ) (X : Form ι) :
    quadratic V l X X = quadratic V γ X X + (l - γ) * normSq (values V X) := by
  rw [quadratic, quadratic, norm_dot]
  ring

theorem Sharp.control (h : Sharp V γ) (l : ℝ) (hx : Xᵀ = X) :
    (l-γ) * normSq (values V X) ≤ quadratic V l X X := by
  rw [quad_shift V l γ]
  exact le_add_of_nonneg_left (h.lower _ hx)

theorem Sharp.admissible (h : Sharp V γ) (hl : γ ≤ l) : ConvexRange V l :=
  ⟨h.pos.trans_le hl, fun _ hx =>
    (mul_nonneg (sub_nonneg.mpr hl) (Certificate.norm_nonneg _)).trans (h.control _ hx)⟩

theorem ConvexRange.cauchy (h : ConvexRange V l) (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    quadratic V l X Y ^ 2 ≤ quadratic V l X X * quadratic V l Y Y := by
  apply discriminant (h.lower _ hy)
  intro r
  rw [← quad_expand]
  exact h.lower _ (by rw [transpose_add,transpose_smul,hx,hy])

theorem Flat.polar (hz : Flat V γ Z) (h : Sharp V γ) (hx : Xᵀ = X) :
    quadratic V l Z X = (l-γ)*(values V Z ⬝ᵥ values V X) := by
  have b := (h.admissible le_rfl).cauchy hz.1 hx
  rw [hz.2.1, zero_mul] at b
  have e : quadratic V γ Z X = 0 := by nlinarith
  unfold quadratic at *
  linarith

end NoisyTomography
