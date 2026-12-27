import NoisyTomography.Rays

/-! No smaller gain works, even if every calibrated reading is strictly positive. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


theorem data_sharp (h : Sharp V γ) (hl : γ < l) {c : ℝ} (hc : c < l/(l-γ)) :
    ∃ y z X Y, PositiveData y ∧ PositiveData z ∧ Fits V l y X ∧ Fits V l z Y ∧
      0 < size (y-z) ∧ c * size (y-z) < size (values V X-values V Y) := by
  have g := h.pos
  have hd := sub_pos.mpr hl
  have h1 : 1 < l/(l-γ) := (lt_div_iff₀ hd).mpr (by linarith)
  obtain ⟨m,hm,hm'⟩ := exists_between (max_lt h1 hc)
  have hm1 := (max_lt_iff.mp hm).1
  have hm2 := (max_lt_iff.mp hm).2
  have mp : 0 < m := by linarith
  have ml := (lt_div_iff₀ hd).mp hm'
  obtain ⟨Z,hz⟩ := h.flat
  have ok := h.admissible hl.le
  obtain ⟨s,hs,ha,hb⟩ := two_sides (center_positive ok) hz.1
  let d := s/m
  have pd : 0 < d := div_pos hs mp
  have dm : d*m = s := div_mul_cancel₀ s mp.ne'
  have ds : d < s := by nlinarith
  let a := s - c*d
  let k := l*d - (l-γ)*s
  have pa : 0 < a := by unfold a; nlinarith
  have pk : 0 < k := by
    unfold k
    rw [←dm]
    linarith only [mul_lt_mul_of_pos_left ml pd]
  let t := √((dim ι + 1)/(a*k))
  have hp : 0 < dim ι + 1 := by unfold dim; positivity
  have pt : 0 < t := Real.sqrt_pos.mpr (div_pos hp (mul_pos pa pk))
  have eq : t^2*(a*k) = dim ι + 1 := by
    unfold t
    rw [Real.sq_sqrt (div_pos hp (mul_pos pa pk)).le,div_mul_cancel₀ _ (mul_pos pa pk).ne']
  let b := t*d
  have pb : 0 < b := mul_pos pt pd
  have bs : |b| ≤ t*s := by rw [abs_of_pos pb]; exact mul_le_mul_of_nonneg_left ds.le pt.le
  have f : l*b - (l-γ)*t*s = t*k := by unfold b k; ring
  have pf : 0 < l*b - (l-γ)*t*s := f.symm ▸ mul_pos pt pk
  obtain ⟨X,hx⟩ := exists_fit ok (data V l Z t b)
  obtain ⟨Y,hy⟩ := exists_fit ok (data V l Z t (-b))
  refine ⟨_,_,_,_,data_positive ok pt ha hb bs,
    data_positive ok pt ha hb (by rw [abs_neg]; exact bs),hx,hy,?_⟩
  rw [data_gap hz l t pb.le]
  refine ⟨by positivity,?_⟩
  have u := ray_pair h hl.le hz pt ha hb pf.le hx hy
  apply lt_of_mul_lt_mul_left _ pf.le
  rw [f] at u ⊢
  unfold a at eq
  unfold b
  linarith only [eq,u]

theorem energy_sharp (h : Sharp V γ) (hl : γ < l) {c : ℝ} (hc : c < l/√(l-γ)) :
    ∃ y z X Y, PositiveData y ∧ PositiveData z ∧ Fits V l y X ∧ Fits V l z Y ∧
      0 < size (y-z) ∧ c * size (y-z) < √(quadratic V l (X-Y) (X-Y)) := by
  have hd := sub_pos.mpr hl
  have hp := Real.sqrt_pos.mpr hd
  have m : c/√(l-γ) < l/(l-γ) := by
    rw [div_lt_iff₀ hp]
    convert hc using 1
    field_simp
    rw [Real.sq_sqrt hd.le]
  obtain ⟨y,z,X,Y,py,pz,hx,hy,hp',b⟩ := data_sharp h hl m
  refine ⟨y,z,X,Y,py,pz,hx,hy,hp',?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp,mul_comm (size _) _] at b
  apply b.trans_le
  rw [← values_sub,size,← Real.sqrt_mul hd.le]
  exact Real.sqrt_le_sqrt (h.control _ (by rw [transpose_sub,symmetric hx.1,symmetric hy.1]))

theorem ray_size (hz : Flat V γ Z) (l : ℝ) {s t b : ℝ} (ht : 0 < t) (hb : |b| ≤ t*s) :
    size (data V l Z t b) ≤ (size (drive V l)+s)*t := by
  refine (size_triangle _ _).trans ?_
  rw [size_scale _ ht.le, show size (b • values V Z) = √(normSq (b • values V Z)) from rfl, norm_scale,hz.2.2,mul_one,Real.sqrt_sq_eq_abs]
  linarith

end NoisyTomography
