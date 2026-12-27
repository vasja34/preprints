import SymplecticTomography.Thresholds

/-! A single probability space realizes all the tests simultaneously.
The cuts are actual half-spaces and the meet is ordinary set intersection.
This model does not claim to construct a geometric host. -/
noncomputable section
open Matrix Set MeasureTheory ProbabilityTheory Real
namespace SymplecticTomography.Ambient
open Quadrant

abbrev Space (α : Type) := EuclideanSpace ℝ α

variable {α : Type} [Fintype α]

def samplePair (x y : Vec α) (z : Space α) : ℝ × ℝ :=
  (x ⬝ᵥ z.ofLp, y ⬝ᵥ z.ofLp)

def draw (l m s : ℝ) (p : ℝ × ℝ) := (l*p.1, m*p.1-s*p.2)

theorem sample_measurable (x y : Vec α) : Measurable (samplePair x y) := by
  unfold samplePair dotProduct
  fun_prop

theorem draw_measurable (l m s : ℝ) : Measurable (draw l m s) := by
  unfold draw
  fun_prop

theorem split_dual (L : StrongDual ℝ (ℝ × ℝ)) (t u : ℝ) :
    L (t,u) = L (1,0) * t + L (0,1) * u := by
  have e : (t,u) = t • ((1,0) : ℝ × ℝ) + u • (0,1) := by ext <;> simp
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm t,mul_comm u]

theorem sample_characteristic (x y : Vec α) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((stdGaussian (Space α)).map (samplePair x y)) L =
      Complex.exp (-((↑((L (1,0) • x + L (0,1) • y) ⬝ᵥ
        (L (1,0) • x + L (0,1) • y))) : ℂ) / 2) := by
  let u := L (1,0) • x + L (0,1) • y
  let v : Space α := WithLp.toLp 2 u
  have h : ∀ z, L (samplePair x y z) = inner ℝ z v := by
    intro z
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, samplePair, split_dual]
    simp [v,u,add_dotProduct,smul_dotProduct]
  rw [charFunDual_apply,integral_map (sample_measurable x y).aemeasurable (by fun_prop)]
  simp_rw [h]
  rw [← charFun_apply,charFun_stdGaussian, ← Complex.ofReal_pow, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

omit [Fintype α] in
theorem draw_characteristic (l m s : ℝ) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((normal.prod normal).map (draw l m s)) L =
      Complex.exp (-((↑((l*L (1,0)+m*L (0,1))^2 + (s*L (0,1))^2)) : ℂ) / 2) := by
  let c := l*L (1,0)+m*L (0,1)
  let d := -(s*L (0,1))
  have h (z : ℝ × ℝ) : Complex.exp (↑(L (draw l m s z)) * Complex.I) =
      Complex.exp (↑(inner ℝ z.1 c) * Complex.I) *
      Complex.exp (↑(inner ℝ z.2 d) * Complex.I) := by
    rw [← Complex.exp_add, draw, split_dual, Real.inner_apply, Real.inner_apply]
    unfold c d
    push_cast
    ring_nf
  rw [charFunDual_apply,integral_map (draw_measurable l m s).aemeasurable (by fun_prop)]
  simp_rw [h]
  rw [integral_prod_mul (fun t => Complex.exp (↑(inner ℝ t c) * Complex.I))
      (fun t => Complex.exp (↑(inner ℝ t d) * Complex.I)), ← charFun_apply, ← charFun_apply,
      normal,charFun_gaussianReal,charFun_gaussianReal, ← Complex.exp_add]
  unfold c d
  push_cast
  ring_nf

end SymplecticTomography.Ambient

namespace SymplecticTomography.Ambient
open Quadrant

variable {α : Type} [Fintype α]

theorem pair_law (x y : Vec α) (l m s : ℝ) (hx : l^2 = x ⬝ᵥ x)
    (hxy : l*m = x ⬝ᵥ y) (hy : m^2 + s^2 = y ⬝ᵥ y) :
    (stdGaussian (Space α)).map (samplePair x y) =
      (normal.prod normal).map (draw l m s) := by
  apply Measure.ext_of_charFunDual
  funext L
  have he (a b : ℝ) : (a • x + b • y) ⬝ᵥ (a • x + b • y) = (l*a+m*b)^2 + (s*b)^2 := by
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      dotProduct_comm y x,← hx,← hxy,← hy,smul_eq_mul]
    ring
  rw [sample_characteristic, draw_characteristic, he]

def halfspace (x : Vec α) (a : ℝ) : Set (Space α) := {z | a ≤ x ⬝ᵥ z.ofLp}

theorem event_mass (x y : Vec α) (l m s a b : ℝ) (hx : l^2 = x ⬝ᵥ x)
    (hxy : l*m = x ⬝ᵥ y) (hy : m^2 + s^2 = y ⬝ᵥ y) :
    (stdGaussian (Space α)).real (halfspace x a ∩ halfspace y b) = prob l m s a b := by
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ (Ici a ×ˢ Ici b)) (pair_law x y l m s hx hxy hy)
  have hm := (measurableSet_Ici (a := a)).prod (measurableSet_Ici (a := b))
  rw [Measure.map_apply (sample_measurable x y) hm,Measure.map_apply (draw_measurable l m s) hm] at h
  exact congrArg ENNReal.toReal h

theorem joint_mass [DecidableEq α] (x y : Vec α) (a b : ℝ) :
    (stdGaussian (Space α)).real (halfspace x a ∩ halfspace y b) =
      joint x y a b 1 := by
  have hr := rows PosDef.one x y
  simp only [energy,pair,one_mulVec] at hr
  exact event_mass x y _ _ _ _ _ hr.1 hr.2.1 hr.2.2

theorem frame_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Frame ι) (v w : Label ι) (a b : ℝ) :
    (stdGaussian (Space (Phase ι))).real
      (halfspace (T.val *ᵥ v) a ∩ halfspace (T.val *ᵥ w) b) = joint v w a b (gram T) := by
  have hr := rows (gram_mem T).1 v w
  rw [gram_energy,gram_pair,gram_energy] at hr
  exact event_mass _ _ _ _ _ _ _ hr.1 hr.2.1 hr.2.2

theorem positive [DecidableEq α] (x : Vec α) :
    (stdGaussian (Space α)).real (halfspace x 1) = tailRank (x ⬝ᵥ x) := by
  have e : halfspace (0 : Vec α) 0 = univ := by ext; simp [halfspace]
  have he : joint x 0 1 0 1 = tailRank (energy x 1) := matches_rank PosDef.one (.cut x)
  simpa [e,energy,pair] using (joint_mass x 0 1 0).trans he

theorem angular [DecidableEq α] (x y : Vec α) :
    (stdGaussian (Space α)).real (halfspace x 0 ∩ halfspace y 0) = overlap x y 1 :=
  (joint_mass x y 0 0).trans (zero_pair PosDef.one x y)

/-- A concrete probability model with set intersection and identity specialization. -/
def marking (ι : Type) [Fintype ι] [LinearOrder ι] :
    Marking ι (Label ι) (Set (Space (Phase ι))) (Set (Space (Phase ι))) where
  embed := id
  cut := halfspace
  meet := (· ∩ ·)
  specialize := id
  localRank := (stdGaussian (Space (Phase ι))).real
  positive := positive
  angular := angular

end SymplecticTomography.Ambient

namespace SymplecticTomography.Ambient
open Quadrant
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def response (q : Request (Phase ι)) (T : Frame ι) :=
  (stdGaussian (Space (Phase ι))).real
    (halfspace (T.val *ᵥ q.x) q.a ∩ halfspace (T.val *ᵥ q.y) q.b)

theorem response_eq : response (ι := ι) = fun q => query q ∘ gram := by
  funext q T
  exact frame_mass T q.x q.y q.a q.b

theorem sharp [Nonempty ι] (n : ℕ) :
    Solves response (gram (ι := ι)) n univ ↔ budget ι ≤ n := by
  have he := Solves.onto (query (α := Phase ι)) id (gram (ι := ι))
    (t := univ) (s := model ι) (n := n) (by rw [image_univ,gram_range])
  rw [response_eq]
  exact he.trans (optimal n)

theorem fixed_list :
    Fixed response (gram (ι := ι)) univ ((Mixed.design ι).map encode) ∧
    ((Mixed.design ι).map encode).length = budget ι := by
  rw [response_eq,List.length_map,Mixed.design_length]
  refine ⟨?_,rfl⟩
  intro T _ U _ he
  exact Quadrant.fixed _ (gram_mem T) _ (gram_mem U) he

end SymplecticTomography.Ambient
