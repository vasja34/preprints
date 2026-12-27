import NoisyTomography.Positive

/-! The two-ray estimate uses stationary equations at the actual fits. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

variable {s t b : ℝ}

def drive (V : μ → Label ι) (l : ℝ) := values V (center V) + l⁻¹ • (1 : Vec μ)

def data (V : μ → Label ι) (l : ℝ) (Z : Form ι) (t b : ℝ) :=
  t • drive V l + b • values V Z

def PositiveData (y : Vec μ) := ∀ i, 0 < y i

def dim (ι : Type) [Fintype ι] : ℝ := Fintype.card (Phase ι)

theorem comparison_equation (h : Sharp V γ) (hl : γ ≤ l) (hz : Flat V γ Z)
    (hx : Xᵀ = X) (s t b : ℝ) :
    quadratic V l (t • (center V+s • Z)) X - l*(data V l Z t b ⬝ᵥ values V X) =
      - (l*b - (l-γ)*t*s) * (values V Z ⬝ᵥ values V X) := by
  have h0 : quadratic V l (center V) X = l * (drive V l ⬝ᵥ values V X) := by
    rw [quadratic,center_pair,drive,add_dotProduct,smul_dotProduct,smul_eq_mul]
    have hp := (h.pos.trans_le hl).ne'
    field_simp
    ring
  rw [quad_comm,quad_scale,quad_add,quad_scale,quad_comm _ _ X (center V),h0,
    quad_comm _ _ X Z,hz.polar h hx,data,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul]
  ring

theorem Fits.compare (hx : Fits V l y X) (h : ConvexRange V l) (hd : Y.PosDef) :
    quadratic V l Y (X-Y) - l * (y ⬝ᵥ values V (X-Y)) ≤ dim ι := by
  have hs : (X-Y)ᵀ = X-Y := by rw [transpose_sub,symmetric hx.1,symmetric hd]
  have f := hx.stationary.2 _ hs
  rw [Matrix.mul_sub,trace_sub,nonsing_inv_mul _ (det_unit hx.1),trace_one] at f
  have q := h.lower (X-Y) hs
  rw [quad_sub,quad_comm _ _ (X-Y) X,quad_comm _ _ (X-Y) Y] at q
  unfold dim
  linarith only [trace_pair_nonneg hx.1.inv hd.posSemidef, f, q]

theorem ray_bound (h : Sharp V γ) (hl : γ ≤ l) (hz : Flat V γ Z)
    (ht : 0 < t) (ha : (center V + s • Z).PosDef)
    (b : ℝ) (hx : Fits V l (data V l Z t b) X) :
    (l*b - (l-γ)*t*s) * (t * ((values V Z ⬝ᵥ values V (center V))+s) -
      values V Z ⬝ᵥ values V X) ≤ dim ι := by
  have a := hx.compare (h.admissible hl) (ha.smul ht)
  rw [comparison_equation h hl hz
    (by rw [transpose_sub,symmetric hx.1,symmetric (ha.smul ht)]),values_sub,dotProduct_sub,
    read_scale,read_add,read_scale,dotProduct_smul,smul_eq_mul,dotProduct_add,dotProduct_smul,
    smul_eq_mul,← norm_dot,hz.2.2] at a
  linarith only [a]

theorem ray_pair (h : Sharp V γ) (hl : γ ≤ l) (hz : Flat V γ Z)
    (ht : 0 < t) (ha : (center V+s • Z).PosDef) (hd : (center V+(-s) • Z).PosDef)
    (hb : 0 ≤ l*b - (l-γ)*t*s)
    (hx : Fits V l (data V l Z t b) X) (hy : Fits V l (data V l Z t (-b)) Y) :
    (l*b - (l-γ)*t*s) * (2*t*s - size (values V X-values V Y)) ≤ 2 * dim ι := by
  have c := dot_size (values V Z) (values V X-values V Y)
  rw [dotProduct_sub, show size (values V Z) = √(normSq (values V Z)) from rfl,hz.2.2,Real.sqrt_one,one_mul] at c
  linarith only [ray_bound h hl hz ht ha b hx,ray_bound h hl hz ht hd (-b) hy,
    mul_le_mul_of_nonneg_left c hb]

theorem data_positive (h : ConvexRange V l) (ht : 0 < t)
    (ha : (center V+s • Z).PosDef) (hd : (center V+(-s) • Z).PosDef)
    (hb : |b| ≤ t*s) : PositiveData (data V l Z t b) := by
  intro i
  have f (r : ℝ) (hp : (center V+r • Z).PosDef) :
      0 ≤ values V (center V) i + r * values V Z i := by
    have a : 0 ≤ values V (center V+r • Z) i := pair_nonneg hp _
    rwa [read_add,read_scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at a
  have hi : 0 < t*l⁻¹ := mul_pos ht (inv_pos.mpr h.pos)
  simp only [data,drive,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
  rcases le_total 0 (values V Z i) with e|e
  · linarith only [hi,mul_nonneg ht.le (f (-s) hd),mul_le_mul_of_nonneg_right (abs_le.mp hb).1 e]
  · linarith only [hi,mul_nonneg ht.le (f s ha),mul_le_mul_of_nonpos_right (abs_le.mp hb).2 e]

theorem data_gap (hz : Flat V γ Z) (l t : ℝ) (hb : 0 ≤ b) :
    size (data V l Z t b - data V l Z t (-b)) = 2*b := by
  rw [data,data,add_sub_add_left_eq_sub,← sub_smul,size_scale _ (by linarith : 0 ≤ b- -b),
    size,hz.2.2,Real.sqrt_one]
  ring

end NoisyTomography
